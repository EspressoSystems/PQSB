"""Tests of SegWit PQSB's lock, the P2WSH lock with pins (qsb2/p2wsh_pins.py). python3 tests/pins.py; about a minute. No node.

Every check runs through the model of the script (qsb2/model.py), and through Bitcoin Core's consensus library where
verifier/ is built."""
import hashlib
import itertools
import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from qsb2 import check, ecc, model, p2wsh_pins as pins, predicate as pr
from qsb2.script import count_ops, encode_num, hash160
from qsb2.tx import Tx, Input

FAILED = 0
LIBRARY = os.path.exists(check.VERIFIER)
AMOUNT = 100_000


def test(name, good, detail=''):
    global FAILED
    FAILED += not good
    print(f"  {'ok  ' if good else 'FAIL'} {name}" + (f'   [{detail}]' if detail else ''))


def new_tx(value=99_000):
    tx = Tx(2, 0); tx.inputs.append(Input('aa' * 32, 0, 0xfffffffd)); tx.outputs.append((value, b'\x00\x14' + bytes(20)))
    return tx


def judge(script, tx, wit):
    """(the model accepts, the consensus library accepts or None)."""
    good = model.run(script, wit[:-1], tx, 0, AMOUNT, legacy=False)[0]
    if not LIBRARY: return good, None
    t = Tx(2, tx.locktime); t.inputs.append(Input(tx.inputs[0].txid, 0, tx.inputs[0].sequence, witness=wit)); t.outputs = tx.outputs
    spk = b'\x00\x20' + hashlib.sha256(script).digest()
    return good, check.consensus_output(t.serialize().hex(), spk, AMOUNT)


def both(script, tx, wit, want):
    m, c = judge(script, tx, wit)
    return m == want and c in (None, want)


def figures():
    print('The levels')
    want = {64: (1_985, 64.09, 15.79), 72: (1_985, 72.09, 23.79), 77: (2_402, 77.42, 28.11), 79: (2_176, 79.00, 29.79),
            80: (1_985, 80.09, 31.79), 85: (2_402, 85.42, 36.11), 87: (2_176, 87.00, 37.79), 88: (1_985, 88.09, 39.79),
            93: (2_402, 93.42, 44.11), 95: (2_176, 95.00, 45.79)}
    for bits, (size, f, t) in want.items():
        lk = pins.PinLock.level(bits)
        hist = pins.sample(lk.n, lk.h, lk.k, 4000)
        kept = sum(v for a, v in hist.items() if a <= lk.cutoff) / sum(hist.values())
        got = (len(lk.script), -math.log2(lk.forgery_bound()), math.log2(lk.owner_tries(kept)))
        test(f'level {bits}: {lk.h} positions, {lk.n} commitments, {lk.k} pins, 201 operations; the bound 2^-{f}, '
             f'the signer about 2^{t}', lk.ops() == 201 and got[0] == size and abs(got[1] - f) < 0.02 and abs(got[2] - t) < 0.1,
             f'{got[0]:,} bytes, 2^-{got[1]:.2f}, 2^{got[2]:.2f}; {100 * kept:.1f}% of solutions kept; arrangements {hist}')


def arrangements_by_hand():
    print('The count of arrangements against trying every order')
    rng = random.Random(3); same = 0; runs = 60
    for _ in range(runs):
        n, h, k = 12, 4, 2
        while True:
            entries = rng.sample(range(n), h); got = pins.picks(n, k, entries)
            if got: break
        tag_of = list(range(n))                                           # a tag stands for its entry
        brute = sum(any(pins.accepts(n, k, order, shown, tag_of) for shown in itertools.permutations(got[1], k))
                    for order in itertools.permutations(entries))
        same += brute == pins.arrangements(n, h, k, entries, got[1])
    test(f'{runs} spends of a pool of 12, 4 positions, 2 pinned: the count is the number of orders the model accepts', same == runs)


def picks_against_the_script():
    print('The picks and pins of the script against the model, every order a forger could try (a pool of 14)')
    rng = random.Random(5); tx = new_tx(); n, h, k = 14, 5, 2
    tried = agree = 0; counts = []
    for _ in range(3):
        openings = [ecc.der(pr.r, rng.randrange(1 << 250, 1 << 254)) for _ in range(n)]
        tag_of = [hashlib.sha256(o).digest() for o in openings]
        script = pins.script_of([hash160(o) for o in openings], bytes(33), (59,) * h, k, gates=False)
        while True:
            entries = rng.sample(range(n), h); got = pins.picks(n, k, entries)
            if got: break
        known = [tag_of[t] for t in got[1]] + [tag_of[e] for e in entries]        # a forger has every opening's own tag too
        ok = 0
        for order in itertools.permutations(entries):
            for shown in itertools.product(known, repeat=k):
                want = pins.accepts(n, k, order, shown, tag_of)
                tried += 1; agree += both(script, tx, _picks_witness(n, k, order, shown, openings, script), want); ok += want
        counts.append((ok, pins.arrangements(n, h, k, entries, got[1])))
    test(f'{tried:,} tries: the script takes exactly those the model takes', agree == tried)
    test('the orders taken are the count of arrangements, each with one choice of tags', all(a == b for a, b in counts), f'{counts}')


def _picks_witness(n, k, order, shown, openings, script):
    pool, groups = list(range(n)), []
    for i, e in enumerate(order):
        d = pool.index(e) if e in pool else 0
        if e in pool: pool.pop(d)
        if i < k and d + i < len(pool): pool.pop(d + i)
        groups.append(([shown[i]] if i < k else []) + [openings[e], encode_num(d)])
    return [x for g in reversed(groups) for x in g] + [script]


def damaged_witnesses():
    print('Damaged witnesses: indexes changed, items put in, taken out and exchanged, with what a forger has')
    rng = random.Random(21); tx = new_tx(); n, h, k = 14, 5, 2
    ripemd = lambda b: hashlib.new('ripemd160', b).digest()
    tried = taken = strange = 0
    for _ in range(4):
        openings = [ecc.der(pr.r, rng.randrange(1 << 250, 1 << 254)) for _ in range(n)]
        coms = [hash160(o) for o in openings]; tag_of = [hashlib.sha256(o).digest() for o in openings]
        script = pins.script_of(coms, bytes(33), (59,) * h, k, gates=False)
        while True:
            entries = rng.sample(range(n), h); got = pins.picks(n, k, entries)
            if got: break
        known = [tag_of[t] for t in got[1]] + [tag_of[e] for e in entries]
        good = {tuple(_picks_witness(n, k, order, shown, openings, script))
                for order in itertools.permutations(entries) for shown in itertools.product(known, repeat=k)
                if pins.accepts(n, k, order, shown, tag_of)}
        stuff = known + coms + [ripemd(c) for c in coms] + [ripemd(x) for x in known] + [openings[e] for e in entries] \
            + [encode_num(v) for v in range(n + 8)]
        for _ in range(1500):
            order = list(entries)
            if rng.random() < 0.5: rng.shuffle(order)
            w = _picks_witness(n, k, order, [rng.choice(known) for _ in range(k)], openings, script)[:-1]
            for _ in range(rng.choice((1, 1, 2, 3))):
                m = rng.random(); p = rng.randrange(len(w))
                if m < 0.35: w[p] = rng.choice(stuff)
                elif m < 0.6: w.insert(p, rng.choice(stuff))
                elif m < 0.75 and len(w) > 1: w.pop(p)
                elif m < 0.9: q = rng.randrange(len(w)); w[p], w[q] = w[q], w[p]
                else: w[p] = encode_num(rng.randrange(n + 8))
            w.append(script); tried += 1
            m, c = judge(script, tx, w)
            if m != (c if c is not None else m): strange += 1          # the model and the library differ
            if m or c:
                taken += 1; strange += tuple(w) not in good
    test(f'{tried:,} damaged witnesses: every one taken is an arrangement the model allows', strange == 0, f'{taken} taken')


def whole_lock():
    print('A whole lock at test limits: level 80\'s layout, every position at 59 bytes')
    lock = pins.PinLock.level(80, test=True)
    tx = new_tx()
    sol, tries = lock.search(tx, AMOUNT)
    wit = lock.witness(tx, AMOUNT, sol)
    entries = [j for j, _ in sol]; tags = pins.picks(lock.n, lock.k, entries)[1]
    test('found by Python; accepted; the relay limits hold', both(lock.script, tx, wit, True) and not model.p2wsh_relay_rules(wit),
         f'{tries:,} tries; {len(wit) - 1} witness items; the consensus library {"ran" if LIBRARY else "is not built"}')
    test('the spend leaves a forger (h - k)! arrangements', pins.arrangements(lock.n, lock.h, lock.k, entries, tags) == math.factorial(lock.h - lock.k))
    refused = []
    for change in ('cutoff', 'pins', 'signs'):
        try:
            if change == 'cutoff':                           # the same solution under a lower cutoff
                low = pins.PinLock(lock.s, lock.key, lock.D, lock.k, cutoff=lock.left - 1); low.witness(tx, AMOUNT, sol)
            elif change == 'pins':                           # the first pin has no entry below it
                    last = [(lock.n - 1, sol[0][1])] + [(j, e) for j, e in sol[1:] if j != lock.n - 1]
                lock.witness(tx, AMOUNT, last + sol[len(last):])
        else:                                            # every pair with the other sign: its T is not of  the position's length
            lock.witness(tx, AMOUNT, [(j, -e) for j, e in sol])
        except ValueError: refused.append(change)
    test('the witness is not built for a solution over the cutoff, nor for one whose pins cannot be met, nor for one '
              'whose pairs do not pass', refused == ['cutoff', 'pins', 'signs'])
    bad = new_tx(98_999); bad.locktime = tx.locktime; bad.inputs[0].sequence = tx.inputs[0].sequence
    test('refused: one satoshi less paid', both(lock.script, bad, wit, False))))
    at = [i for i, x in enumerate(wit[:-1]) if len(x) == 32]             # the tags
    w = list(wit); w[at[0]], w[at[1]] = w[at[1]], w[at[0]]
    test('refused: two pins\' tags exchanged', len(at) == lock.k and both(lock.script, tx, w, False))
    w = list(wit); w[at[-1]] = hashlib.sha256(lock.openings[entries[0]]).digest()
    test('refused: a pin met with the tag of a gate\'s own opening', both(lock.script, tx, w, False))
    w = list(wit); w[at[-1]] = hashlib.sha256(lock.openings[next(j for j in range(lock.n) if j not in entries + tags)]).digest()
    test('refused: a pin met with the tag of another entry', both(lock.script, tx, w, False))
    i = at[-1] + 5; w = list(wit); w[i] = encode_num((int.from_bytes(w[i], 'little') if w[i] else 0) + 1)
    test('refused: the index of a pinned position moved by one', both(lock.script, tx, w, False))


def mainnet_spend():
    """The spend on mainnet (docs/pins.md), checked from its two transactions alone, with no secret."""
    from qsb2.script import parse, push_value
    from qsb2.tx import parse_tx
    print('The spend on mainnet, from mainnet/pins-88-1-funding.hex and mainnet/pins-88-1-spend.hex')
    d = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'mainnet')
    fund_hex = open(os.path.join(d, 'pins-88-1-funding.hex')).read().strip()
    spend_hex = open(os.path.join(d, 'pins-88-1-spend.hex')).read().strip()
    fund, tx = parse_tx(bytes.fromhex(fund_hex)), parse_tx(bytes.fromhex(spend_hex))
    inp = tx.inputs[0]; wit = inp.witness; script = wit[-1]
    amount, spk = fund.outputs[inp.vout]
    test('the spend names the funding, and its witness script hashes to that output\'s program',
         inp.txid == fund.txid() and spk == b'\x00\x20' + hashlib.sha256(script).digest(), f'{amount:,} sats')
    limits, n, k = pins.LEVELS[88]
    items = list(parse(script))
    coms = [push_value(o, it) for o, it in items[:n]][::-1]                 # C_n pushed first
    pub = push_value(*items[-2])
    test('the script is level 88\'s, rebuilt from its 79 commitments and its key', pins.script_of(coms, pub, limits, k) == script,
         f'{len(script):,} bytes, {count_ops(script)} operations')
    good, why, _ = model.run(script, wit[:-1], tx, 0, amount, legacy=False)
    test('the model accepts', good, why)
    c = check.consensus(spend_hex, fund_hex, inp.vout)
    test('Bitcoin Core\'s consensus library accepts', c is not False, 'verifier/ not built' if c is None else '')
    test('the relay rules for P2WSH hold', not model.p2wsh_relay_rules(wit))
    at, idx, opens, Ts = 1, [None] * len(limits), [None] * len(limits), [None] * len(limits)
    for i in reversed(range(len(limits))):                              # [tag] T A opening B index, the last position first
        g = wit[at:at + (6 if i < k else 5)]; at += len(g)
        Ts[i], opens[i], idx[i] = g[-5], g[-3], int.from_bytes(g[-1], 'little')
    pool, entries, tags = list(range(n)), [], []
    for i, dd in enumerate(idx):                                        # the picks, as the script takes them
        entries.append(pool.pop(dd))
        if i < k: tags.append(pool.pop(dd + i))
    test('each position opens the commitment its index picks, with T of its exact length',
         all(hash160(opens[i]) == coms[entries[i]] and len(Ts[i]) == limits[i] for i in range(len(limits))),
         f'T of {[len(t) for t in Ts]} bytes')
    left = pins.arrangements(n, len(limits), k, entries, tags)
    test('the spend leaves a forger 120 arrangements of its openings', left == 120, f'{left}')
    bad = Tx(2, tx.locktime); bad.inputs.append(Input(inp.txid, inp.vout, inp.sequence, witness=wit))
    bad.outputs = [(tx.outputs[0][0] - 1, tx.outputs[0][1])]
    test('refused: the same witness paying one satoshi less',
         not model.run(script, wit[:-1], bad, 0, amount, legacy=False)[0] and check.consensus(bad.serialize().hex(), fund_hex, inp.vout) is not True)


def spend_sizes():
    """The most a spend can take, from the lock's own sizes: what the builder multiplies a fee rate by, so that the fee
    never comes out under that rate (a spend at 1 sat/vB on a size 7 vB short was refused by a node's relay floor)."""
    from qsb2 import legacy_four
    from qsb2.tx import parse_tx
    print('The size of a spend, bounded before the search')
    d = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'mainnet')
    tx = parse_tx(bytes.fromhex(open(os.path.join(d, 'pins-88-1-spend.hex')).read().strip()))
    most = pins.PinLock.level(88).spend_vsize(tx.outputs[0][1])
    test('SegWit, level 88: the mainnet spend is at most 1 vB under the bound', 0 <= most - tx.vsize() <= 1, f'{tx.vsize():,} of {most:,} vB')
    p2wpkh, p2wsh = bytes(22), bytes(34)
    got = {b: (pins.PinLock.level(b).spend_vsize(p2wpkh), pins.PinLock.level(b).spend_vsize(p2wsh)) for b in sorted(pins.LEVELS)}
    want = lambda b: {88: 1077, 99: 1125}.get(pins.LEVELS[b][1], 1060 if b == 88 else 1061)
    test('SegWit: 1,060 or 1,061 vB with 9 positions, 1,077 with 8 and 6 pins, 1,125 with 8 and 5 pins, to P2WPKH; '
         '12 more to P2WSH or Taproot', all(a == want(b) and w == a + 12 for b, (a, w) in got.items()), f'{got}')
    raw = bytes.fromhex(open(os.path.join(d, 'legacy-124-1-spend.hex')).read().strip())
    ltx = parse_tx(raw)
    most = legacy_four.Lock.level(124).spend_size(ltx.outputs[0][1])
    test('Legacy, level 124: the mainnet spend is within its bound of 1,750 bytes', most == 1750 and 0 <= most - len(raw) <= 8,
         f'{len(raw):,} of {most:,} bytes')
    got = {b: legacy_four.Lock.level(b).spend_size(p2wpkh) for b in sorted(legacy_four.LEVELS)}
    test('Legacy: 1,748 to 1,754 bytes across the levels, a byte for each byte of T', got == {92: 1754, 100: 1753, 108: 1752, 116: 1751, 124: 1750, 132: 1749, 140: 1748}, f'{got}')


if __name__ == '__main__':
    figures(); arrangements_by_hand(); picks_against_the_script(); damaged_witnesses(); whole_lock(); mainnet_spend(); spend_sizes()
    print(f'\n{FAILED} failed' + ('' if LIBRARY else '; the consensus library was not built, so only the model judged'))
    sys.exit(1 if FAILED else 0)
