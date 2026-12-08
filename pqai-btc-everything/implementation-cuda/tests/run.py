#!/usr/bin/env python3
"""Tests. python3 tests/run.py: the quick tier, about a minute, no node. With --regtest and BITCOIN_BIN set: both locks
funded, spent and mined on a regtest node as well. The consensus checks run where verifier/ is built, and the
solver's where solver/ is built; otherwise they are reported as skipped."""
import argparse
import hashlib
import json
import math
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
from qsb2 import check, ecc, legacy, legacy_four, legacy_four_solver, legacy_scalars, legacy_shared, legacy_solver as ls, model, p2wsh, predicate as pr, solver  # noqa: E402
from qsb2.script import find_and_delete, push, parse, push_value, encode_num, decode_num, is_strict_der, hash160, count_ops  # noqa: E402
from qsb2.tx import Tx, Input, parse_tx, script_of_address, segwit_address  # noqa: E402

failed, skipped = [], []


def test(name, good, detail=''):
    print(f"  {'ok  ' if good else 'FAIL'} {name}" + (f'   [{detail}]' if detail else ''))
    if not good: failed.append(name)


def skip(name, why):
    print(f'  skip {name}   [{why}]'); skipped.append(name)


def near(x, want, places=3):
    return round(x, places) == want


def basics():
    print('basics')
    key = 0x1e99423a4ed27608a15a2616a2b0e9e52ced330ac530edcc32c8ffc6a526aedd
    z = int.from_bytes(hashlib.sha256(b'qsb2').digest(), 'big')
    r, s = ecc.sign(key, z)
    test('ECDSA: a signature verifies, low s, and fails for another digest',
         ecc.verify(ecc.mul(key), z, r, s) and s <= ecc.N // 2 and not ecc.verify(ecc.mul(key), z + 1, r, s))
    sig = ecc.der(r, s)
    test('DER: encode and parse back', ecc.parse_der(sig) == (r, s, 1))
    test('bech32: the BIP 173 vector', segwit_address('main', 0, bytes.fromhex('751e76e8199196d454941c45d1b3a323f1433bd6'))
         == 'bc1qw508d6qejxtdg4y5r3zarvary0c5xw7kv8f3t4')
    test('bech32: decoded back to its script', script_of_address('bc1qw508d6qejxtdg4y5r3zarvary0c5xw7kv8f3t4', 'main')
         == bytes.fromhex('0014751e76e8199196d454941c45d1b3a323f1433bd6'))
    a, b = b'\x01\x02', b'\x03'
    s = push(a) + push(b) + push(a) + bytes([0x4c, 3]) + push(a)[:3]       # the third push of a sits inside PUSHDATA1
    test('FindAndDelete: removes pushes at opcode boundaries only', find_and_delete(s, a) == push(b) + bytes([0x4c, 3]) + push(a)[:3])
    def refused(script):
        try: list(parse(script))
        except ValueError: return True
        return False
    test('parse: a push whose length runs past the end is a ValueError, the length bytes included',
         all(refused(x) for x in (b'\x4c', b'\x51\x4c', b'\x4d\x01', b'\x4e\x01\x00', b'\x4c\x05ab')))
    test('FindAndDelete: a cut push at the end is kept as it is, as in Bitcoin Core',
         find_and_delete(push(a) + b'\x51\x4c', a) == b'\x51\x4c' and find_and_delete(push(a) + b'\x4d\x01', a) == b'\x4d\x01')
    from qsb2.tx import dust
    test('dust: Bitcoin Core\'s thresholds at 3 sat/vB: P2WPKH 294, P2WSH and Taproot 330, P2PKH 546, P2SH 540',
         [dust(x) for x in (b'\x00\x14' + bytes(20), b'\x00\x20' + bytes(32), b'\x51\x20' + bytes(32),
                            b'\x76\xa9\x14' + bytes(20) + b'\x88\xac', b'\xa9\x14' + bytes(20) + b'\x87')] == [294, 330, 330, 546, 540])
    test('the fixed r: X(((q + 1) / 2) G), 21 bytes', pr.r == ecc.mul((ecc.N + 1) // 2)[0] % ecc.N and ecc.der_len(pr.r) == 21)


def figures():
    print('the figures of the clamped P2WSH lock')
    lock = p2wsh.Lock.generate()
    test('P2WSH script: 2,165 bytes and 201 operations', (len(lock.script), lock.ops()) == (2165, 201))
    test('the correction delta: 2^-90.197 at 58 and 2^-82.304 at 59', near(math.log2(pr.delta(58)), -90.197) and near(math.log2(pr.delta(59)), -82.304))
    test('the forger\'s bound 2^-80.195', near(math.log2(lock.forgery_bound()), -80.195))
    test('the signer: 2^38.23 tries', near(math.log2(lock.owner_tries()), 38.23, 2), f'2^{math.log2(lock.owner_tries()):.3f}')


def mainnet():
    print('the P2WSH spend on mainnet, from public data')
    out = subprocess.run([sys.executable, '-m', 'qsb2', 'check-mainnet'], cwd=ROOT, capture_output=True, text=True).stdout
    test('check-mainnet', 'RESULT: matches the clamped lock' in out, out.strip().splitlines()[-1] if out else 'no output')


def p2wsh_spends():
    print('P2WSH: spends at test limits')
    lock = p2wsh.Lock.generate(p2wsh.TEST_LIMITS)
    amount = 100_000
    fund = Tx(2, 0); fund.inputs.append(Input('aa' * 32, 0))
    fund.outputs = [(amount, b'\x00\x20' + hashlib.sha256(lock.script).digest())]
    tx = Tx(2, 0); tx.inputs.append(Input(fund.txid(), 0)); tx.outputs.append((98_000, b'\x00\x14' + bytes(range(20))))
    sol, tries = lock.search(tx, amount)
    tx.inputs[0].witness = lock.witness(tx, amount, sol)
    w = tx.inputs[0].witness
    good, why, _ = model.run(lock.script, w[:-1], tx, 0, amount, legacy=False)
    test('found by Python, accepted by the model', good, f'{tries} tries; {why}')
    test('relay rules hold', not model.p2wsh_relay_rules(w))
    c = check.consensus(tx.serialize().hex(), fund.serialize().hex(), 0)
    (skip if c is None else test)('accepted by Bitcoin Core\'s consensus library', *(('verifier/ not built',) if c is None else (c,)))

    def refused(name, wit=None, outputs=None):
        t2 = Tx(2, tx.locktime); t2.inputs.append(Input(tx.inputs[0].txid, 0, tx.inputs[0].sequence, witness=wit or w))
        t2.outputs = outputs or tx.outputs
        good, why, _ = model.run(lock.script, t2.inputs[0].witness[:-1], t2, 0, amount, legacy=False)
        c = check.consensus(t2.serialize().hex(), fund.serialize().hex(), 0)
        test(f'refused: {name}', not good and c is not True, why)
    refused('one satoshi less paid', outputs=[(97_999, tx.outputs[0][1])])
    j0 = lock.indexes([sol[0][0]])[0]
    other = (j0 + 1) % (lock.n - 0)
    w2 = list(w); w2[-2] = __import__('qsb2.script', fromlist=['encode_num']).encode_num(other)
    refused('the first index pointing at another commitment', w2)
    w3 = list(w); w3[-3 - 5], w3[-3] = w3[-3], w3[-3 - 5]                   # the openings of the first two positions swapped
    refused('the openings of two positions swapped', w3)
    w4 = list(w); w4[-5] = w4[-5][:-2] + bytes([w4[-5][-2] ^ 1, w4[-5][-1]])
    refused('T of the first position changed in its last byte', w4)
    path = solver.default_solver()
    if not path: return skip('the solver finds a spend', 'solver/ not built')
    lock2 = p2wsh.Lock.generate((58, 58) + (59,) * 8)
    t3 = Tx(2, 0); t3.inputs.append(Input('bb' * 32, 1)); t3.outputs.append((90_000, b'\x00\x14' + bytes(20)))
    sol, tries, secs = solver.search(lock2, t3, amount, path)
    t3.inputs[0].witness = lock2.witness(t3, amount, sol)
    good, why, _ = model.run(lock2.script, t3.inputs[0].witness[:-1], t3, 0, amount, legacy=False)
    test(f'{os.path.basename(path)} finds a spend with two positions at 58 bytes, 2^{math.log2(lock2.owner_tries()):.1f} expected',
         good, f'{tries:,} tries, {secs:.0f} s')


def legacy_fundtx_key():
    """legacy fundtx --key: the funding signed here from an ordinary P2WPKH key, checked against its paying output."""
    print('legacy: the funding transaction signed from a key')
    import json, tempfile
    with tempfile.TemporaryDirectory() as d:
        key = 0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a     # a test key, for this test only
        pub = ecc.compress(ecc.mul(key)); h = __import__('qsb2.script', fromlist=['hash160']).hash160(pub)
        json.dump(dict(network='regtest', key='%064x' % key), open(os.path.join(d, 'key.json'), 'w'))
        prev = Tx(2, 0); prev.inputs.append(Input('ee' * 32, 1)); prev.outputs = [(1_000, b'\x51'), (63_000, b'\x00\x14' + h)]
        open(os.path.join(d, 'prev.hex'), 'w').write(prev.serialize().hex())
        lock = legacy_four.Lock.level(124, (58, 58, 58, 58))
        json.dump(legacy_four.to_json(lock, 'regtest'), open(os.path.join(d, 'lock.json'), 'w'))
        args = ['legacy', 'fundtx', os.path.join(d, 'lock.json'), '--input', f'{prev.txid()}:1', '--input-sats', '63000',
                '--value', '18288', '--change', segwit_address('regtest', 0, h), '--fee', '44712',
                '--key', os.path.join(d, 'key.json'), '--prev', os.path.join(d, 'prev.hex')]
        p = subprocess.run([sys.executable, '-m', 'qsb2'] + args, cwd=ROOT, capture_output=True, text=True)
        c = check.consensus(p.stdout.strip(), prev.serialize().hex(), 1) if p.returncode == 0 else False
        (skip if c is None else test)('signed from the key, one output paying the lock: the consensus library accepts the input',
                                      *(('verifier/ not built',) if c is None else (c and 'change 0' in p.stderr, p.stderr.strip()[-80:])))
        bad = list(args); bad[bad.index('--input-sats') + 1] = '63001'; bad[bad.index('--fee') + 1] = '44713'
        p = subprocess.run([sys.executable, '-m', 'qsb2'] + bad, cwd=ROOT, capture_output=True, text=True)
        test('refused: an amount that is not the paying output\'s', p.returncode != 0 and 'does not pay this key' in p.stderr,
             p.stderr.strip()[-60:])


def legacy_solver_builds():
    builds = [os.path.join(solver.SOLVER_DIR, b) for b in ('search_cpu', 'search')]
    return [b for b in builds if os.path.exists(b)]


def legacy_solver_hits():
    """The solver's legacy modes against Python, at D = 59 where about one try in 256 passes: over a fixed range of
    sequence numbers and two ranges of subset ranks for each component, the reported hits must be exactly the set
    that Python finds."""
    print('the solver\'s legacy modes 5 and 6 against Python, at D = 59')
    builds = legacy_solver_builds()
    if not builds: return skip('the solver\'s legacy modes', 'solver/ not built')
    lock = legacy.Lock.generate((59, 59, 59))
    pre = legacy._Pre(('d1' * 32, 3), [(77_000, b'\x00\x14' + bytes(range(20)))])
    lt, seq0, nseq = 600_000_123, 40_000, 1 << 15
    want = {s for s in range(seq0, seq0 + nseq) if ls.passes(*ls.nonce_digests(lock, pre, s, lt), 1, 59)}
    tl = pre.tail(seq0 + 7, lt)
    comps = [ls.Component(lock, c, pre, tl) for c in (0, 1)]
    ranges = [(0, 1 << 13), (ls.SUBSETS // 3 + 12_345, 1 << 13), (ls.SUBSETS - (1 << 12), 1 << 12)]
    sub_want = {(c, r0): {r for r in range(r0, r0 + n) if ls.passes(comps[c].z0, comps[c].z1(ls.unrank(r)), c + 2, 59)}
                for c in (0, 1) for r0, n in ranges}
    # one job, three nonces: two sequence numbers and another locktime
    tails = [tl, pre.tail(seq0 + 8, lt), pre.tail(5, lt + 1)]
    multi = [[ls.Component(lock, c, pre, t) for t in tails] for c in (0, 1)]
    multi_ranges = [(0, 1 << 12), (ls.SUBSETS - (1 << 12), 1 << 12)]
    multi_want = {(c, r0): {(r, v) for r in range(r0, r0 + n) for v in range(3)
                            if ls.passes(multi[c][v].z0, multi[c][v].z1(ls.unrank(r)), c + 2, 59)}
                  for c in (0, 1) for r0, n in multi_ranges}
    test('unrank and rank are inverse, and rank 0 and the last rank are the first and last subsets',
         all(ls.rank(ls.unrank(r)) == r for r in (0, 1, 7, 99_999, ls.SUBSETS // 2, ls.SUBSETS - 1))
         and ls.unrank(0) == list(range(7)) and ls.unrank(ls.SUBSETS - 1) == list(range(143, 150)))
    for b in builds:
        name = os.path.basename(b)
        small = [] if solver.is_cpu(b) else ['--batch', 4096]          # at most 256 hits a batch are kept
        got, (n, _) = ls.run_nonce(lock, pre, lt, seq0, nseq, b, 1 << 30, small)
        test(f'{name}, transaction-only component: {len(want)} hits over {nseq:,} sequence numbers, as Python',
             set(got) == want and n == nseq, f'{len(got)} reported')
        for c in (0, 1):
            for r0, cnt in ranges:
                w = sub_want[(c, r0)]
                for run in (1, 7, 16, 100):          # ranks a thread tries in turn; 1 is the kernel without runs
                    got, (n, _) = ls.run_subset(comps[c], r0, cnt, b, 1 << 30, small + ['--run', run])
                    test(f'{name}, subset component {c + 1}, runs of {run}: {len(w)} hits over ranks {r0:,} to '
                         f'{r0 + cnt - 1:,}, as Python', set(got) == w and n == cnt, f'{len(got)} reported')
            for r0, cnt in multi_ranges:
                w = multi_want[(c, r0)]
                for run in (1, 16):
                    got, (n, _) = ls.run_subset(multi[c][0], r0, cnt, b, 1 << 30, small + ['--run', run], nonces=multi[c][1:])
                    test(f'{name}, subset component {c + 1} at three nonces, runs of {run}: {len(w)} hits (rank, nonce) '
                         f'over ranks {r0:,} to {r0 + cnt - 1:,}, as Python', set(got) == w and n == cnt,
                         f'{len(got)} reported')


def legacy_four_solver_hits():
    """The solver's modes 7 and 8 against Python, at D = 59 where about one try in three or four passes, for the sizes
    of level 124 (t = 4, 4, 4; K = 206) and of level 140 (t = 3, 4, 5; K = 230): over a range of sequence numbers and
    three ranges of subset ranks for each component, the reported hits (with the scalar and its sign) must be exactly
    those Python finds; and the first find of the Python search itself must be the solver's first hit."""
    print('the solver\'s modes 7 and 8, the legacy lock with four components, against Python, at D = 59')
    builds = legacy_solver_builds()
    if not builds: return skip('the solver\'s modes 7 and 8', 'solver/ not built')
    f4 = legacy_four_solver
    for level in (124, 140):
        lock = legacy_four.Lock.level(level, (59,) * 4)
        pre = legacy._Pre(('d4' * 32, 1), [(66_000, b'\x00\x14' + bytes(range(20)))])
        lt, seq0, nseq = 600_000_321, 70_000, 1 << 12
        want = {(s,) + h for s in range(seq0, seq0 + nseq) for h in [f4.nonce_hit(lock, pre, s, lt)] if h}
        tl = pre.tail(seq0 + 3, lt)
        taken, comps = set(), []
        for i in (1, 2, 3):                                  # each component among the entries the earlier ones left
            comps.append(f4.Component(lock, i, pre, tl, taken)); taken |= set(comps[-1].entry[-lock.t[i - 1]:])
        sub_want = {}
        for comp in comps:
            for r0 in (0, comp.subsets // 3 + 4_321, comp.subsets - 1024):
                sub_want[(comp.i, r0)] = {(r,) + h for r in range(r0, r0 + 1024) for h in [comp.hit(comp.unrank(r))] if h}
        # the Python search's own functions: its first nonce, and its first subset for the last few first positions
        codeX, codeY = f4._codes(lock)
        hX = pre.state(len(codeX)); hX.update(codeX); hY = pre.state(len(codeY)); hY.update(codeY)
        keys, meta = lock.table(0)
        legacy_scalars._init({'hX': hX, 'hY': hY, 'D0': 59, 'outs': pre.outs, 'keys': keys, 'meta': meta})
        py_seq, py_hit, _ = legacy_scalars._search_nonce((seq0, 1, nseq, lt))
        firsts = []
        for comp in comps:
            q = legacy_four._subset_state(lock, comp.i, pre, tl, set(range(1, lock.K + 1)) - set(comp.entry))
            legacy_scalars._init({'sub': {comp.i: q}})
            c0 = comp.n - comp.t - 6
            got, _ = legacy_scalars._search_subset((comp.i, c0))
            firsts.append((comp, c0, got))
        test(f'level {level} sizes: unrank and rank are inverse; the Python search\'s positions are the components\'',
             all(f4.rank(c.unrank(r), c.n) == r for c in comps for r in (0, 1, c.subsets // 2, c.subsets - 1))
             and all([p for p, _ in legacy_four._subset_state(lock, c.i, pre, tl, set(range(1, lock.K + 1)) - set(c.entry))['pos']] == c.pos
                     for c in comps))
        for b in builds:
            name = os.path.basename(b)
            small = [] if solver.is_cpu(b) else ['--batch', f4.SMALL_BATCH]
            got, (n, _) = f4.run_nonce(lock, pre, lt, seq0, nseq, b, 1 << 30, small, cpu_batch=f4.SMALL_BATCH)
            test(f'{name}, level {level} sizes, component 0: {len(want)} hits over {nseq:,} sequence numbers, scalars and '
                 'signs as Python', set(got) == want and n == nseq, f'{len(got)} reported')
            got, _ = f4.run_nonce(lock, pre, lt, seq0, nseq, b, 1, small, cpu_batch=f4.SMALL_BATCH)
            test(f'{name}, level {level} sizes, component 0: the first hit is the Python search\'s first nonce',
                 got and (got[0][0], got[0][1:]) == (py_seq, py_hit), f'{got[:1]} against {py_seq}, {py_hit}')
            for comp in comps:
                for (i, r0), w in sub_want.items():
                    if i != comp.i: continue
                    for run in (1, 7, 16):
                        got, (n, _) = f4.run_subset(comp, r0, 1024, b, 1 << 30, small + ['--run', run], cpu_batch=f4.SMALL_BATCH)
                        test(f'{name}, level {level} sizes, component {i} (t = {comp.t}, {comp.n} entries free), runs of '
                             f'{run}: {len(w)} hits over ranks {r0:,} to {r0 + 1023:,}, as Python', set(got) == w and n == 1024,
                             f'{len(got)} reported')
            for comp, c0, py in firsts:
                r0 = f4.rank(list(range(c0, c0 + comp.t)), comp.n)
                got, _ = f4.run_subset(comp, r0, comp.subsets - r0, b, 1, small, cpu_batch=f4.SMALL_BATCH)
                mine = (comp.subset(comp.unrank(got[0][0])), got[0][1:]) if got else None
                theirs = (sorted(py[0]), py[1]) if py else None
                test(f'{name}, level {level} sizes, component {comp.i}: the first hit from first position {c0} is the '
                     'Python search\'s', mine == theirs and theirs is not None, f'{mine} against {theirs}')


def legacy_four_solver_spend():
    """A spend at D = 58 found by the solver, for the sizes of level 124 and of level 140."""
    print('legacy, four components: spends at D = 58 found by the solver')
    path = solver.default_solver()
    if not path: return skip('a spend found by the solver', 'solver/ not built')
    for level in (124, 140):
        lock = legacy_four.Lock.level(level, (58,) * 4)
        fund = Tx(2, 0); fund.inputs.append(Input('5e' * 32, level)); fund.outputs = [(50_000, lock.script)]
        fh = fund.serialize().hex()
        outputs = [(45_000, b'\x00\x14' + bytes(range(20)))]
        seq, lt, sol, fig = legacy_four_solver.search(lock, (fund.txid(), 0), outputs, path, log=None)
        tx = legacy.spend_tx((fund.txid(), 0), seq, lt, outputs)
        tx.inputs[0].script_sig = lock.script_sig(tx, sol)
        stack = [push_value(o, it) for o, it in parse(tx.inputs[0].script_sig)]
        ok, why, _ = model.run(lock.script, stack, tx, 0)
        cc = check.consensus(tx.serialize().hex(), fh, 0)
        test(f'level {level} sizes, {os.path.basename(path)}: found ({fig["nonces"]} nonce(s), {fig["nonce_tries"]:,} nonce '
             f'and {sum(fig["subset_tries"]):,} subset tries), accepted by the model and the consensus library',
             ok and cc is not False, f'{why}; consensus {cc}')
        t2 = legacy.spend_tx((fund.txid(), 0), seq, lt, [(44_999, outputs[0][1])]); t2.inputs[0].script_sig = tx.inputs[0].script_sig
        test(f'level {level} sizes: refused with one satoshi less', not model.run(lock.script, stack, t2, 0)[0]
             and check.consensus(t2.serialize().hex(), fh, 0) is not True)


def p2wsh90_spends():
    print('P2WSH with 90 commitments and no clamp on the last index')
    lock = p2wsh.Lock.generate(p2wsh.TEST_LIMITS, 90, clamp=False)
    real = p2wsh.Lock.generate(p2wsh.LIMITS, 90, clamp=False)
    test('2,205 bytes and 201 operations; the signer 2^37.89 at level 80\'s lengths, the bound unchanged',
         (len(real.script), real.ops()) == (2205, 201) and near(math.log2(real.owner_tries()), 37.89, 2)
         and near(math.log2(real.forgery_bound()), -80.195), f'2^{math.log2(real.owner_tries()):.3f}')
    amount = 100_000
    fund = Tx(2, 0); fund.inputs.append(Input('ee' * 32, 0))
    fund.outputs = [(amount, b'\x00\x20' + hashlib.sha256(lock.script).digest())]
    fh = fund.serialize().hex()
    tx = Tx(2, 0); tx.inputs.append(Input(fund.txid(), 0)); tx.outputs.append((98_000, b'\x00\x14' + bytes(range(20))))
    sol, tries = lock.search(tx, amount)
    w = lock.witness(tx, amount, sol)
    tx.inputs[0].witness = w
    good, why, _ = model.run(lock.script, w[:-1], tx, 0, amount, legacy=False)
    c = check.consensus(tx.serialize().hex(), fh, 0)
    test('a spend at test limits: accepted by the model and the consensus library', good and c is not False, why)

    def run_with(items):
        t2 = Tx(2, tx.locktime); t2.inputs.append(Input(fund.txid(), 0, tx.inputs[0].sequence, witness=items + [lock.script]))
        t2.outputs = tx.outputs
        return model.run(lock.script, items, t2, 0, amount, legacy=False), t2
    last = 5                                           # the witness: the ordinary signature, then T A Sigma B index of position 9
    passed = []
    for v in range(0, 200):
        items = list(w[:-1]); items[last] = encode_num(v)
        (good, why, _), _ = run_with(items)
        if good: passed.append(v)
    test('the last index: of the values 0 to 199 only the honest one is accepted', passed == [decode_num(w[last])], f'accepted {passed}')
    # a forger's try: one item more at the bottom, the HASH160 of some witness item, and the last index on it. Taking
    # it shifts every item above it, so the copy a selection checks against moves too: try the hash of every item.
    honest = decode_num(w[last])
    reached, accepted = [], []
    for x in range(len(w) - 1):
        planted = hash160(w[x])
        for v in range(0, 200):
            if v == honest: continue
            items = [planted] + list(w[:-1]); items[last + 1] = encode_num(v)
            (good, why, _), t2 = run_with(items)
            if good: accepted.append((x, v))
            elif 'OP_EQUALVERIFY' not in why and 'OP_ROLL' not in why and 'OP_PICK' not in why: reached.append((x, v, why, t2))
    detail = f'{len(reached)} reached past the selections, every one refused at ' + \
        ', '.join(sorted({r[2] for r in reached})) if reached else 'none reached past the selections'
    c_ok = all(check.consensus(r[3].serialize().hex(), fh, 0) is not True for r in reached[:3])
    first = lock.codes[1] - 13                         # the first position's block, up to its separator: 13 bytes
    at = lambda why: int(why.rsplit('byte ', 1)[1]) if 'byte ' in why else -1
    test('a planted hash under the witness, taken by the last selection: refused in the first position, where the '
         'commitment left on top shifts the items it checks', not accepted and c_ok and all(first <= at(r[2]) < lock.codes[1] for r in reached),
         detail)
    path = solver.default_solver()
    if not path: return skip('the solver finds a spend with 90 commitments', 'solver/ not built')
    lock2 = p2wsh.Lock.generate((58, 58) + (59,) * 8, 90, clamp=False)
    t3 = Tx(2, 0); t3.inputs.append(Input('bb' * 32, 1)); t3.outputs.append((90_000, b'\x00\x14' + bytes(20)))
    sol, tries, secs = solver.search(lock2, t3, amount, path)
    t3.inputs[0].witness = lock2.witness(t3, amount, sol)
    good, why, _ = model.run(lock2.script, t3.inputs[0].witness[:-1], t3, 0, amount, legacy=False)
    test(f'{os.path.basename(path)} finds a spend with 90 commitments and two positions at 58 bytes', good, f'{tries:,} tries')


def p2wsh_levels():
    print('P2WSH: the eight levels')
    want = {64: (2205, 21.89, -64.21), 68: (2861, 25.22, -68.53), 72: (2205, 29.89, -72.21), 76: (2861, 33.22, -76.53),
            80: (2205, 37.89, -80.19), 84: (2861, 41.22, -84.53), 88: (2205, 45.89, -88.19), 92: (2861, 49.22, -92.53)}
    for b, (size, t, f) in want.items():
        lk = p2wsh.Lock.level(b)
        got = (len(lk.script), round(math.log2(lk.owner_tries()), 2), round(math.log2(lk.forgery_bound()), 2))
        test(f'level {b}: {size:,} bytes, 201 operations, no clamp; the signer 2^{t}, the bound 2^{f}', got == (size, t, f)
             and lk.ops() == 201 and not lk.clamp and lk.D == p2wsh.LEVELS[b][0], f'{got}')


def p2wsh_nine_spends():
    print('P2WSH with nine positions and 121 commitments, no clamp on the last index')
    real = p2wsh.Lock.generate((57,) + (58,) * 3 + (59,) * 5, 121, clamp=False)
    test('2,861 bytes and 201 operations; the signer 2^41.22, the bound 2^-84.53',
         (len(real.script), real.ops()) == (2861, 201) and near(math.log2(real.owner_tries()), 41.22, 2)
         and near(math.log2(real.forgery_bound()), -84.53, 2),
         f'2^{math.log2(real.owner_tries()):.3f}, 2^{math.log2(real.forgery_bound()):.3f}')
    for k, limits in enumerate(((59,) * 9, (58,) + (59,) * 8)):
        lock = p2wsh.Lock.generate(limits, 121, clamp=False)
        amount = 100_000
        fund = Tx(2, 0); fund.inputs.append(Input(('a%d' % k) * 32, 0))
        fund.outputs = [(amount, b'\x00\x20' + hashlib.sha256(lock.script).digest())]
        fh = fund.serialize().hex()
        tx = Tx(2, 0); tx.inputs.append(Input(fund.txid(), 0)); tx.outputs.append((98_000, b'\x00\x14' + bytes(range(20))))
        sol, tries = lock.search(tx, amount)
        w = lock.witness(tx, amount, sol)
        tx.inputs[0].witness = w
        good, why, _ = model.run(lock.script, w[:-1], tx, 0, amount, legacy=False)
        c = check.consensus(tx.serialize().hex(), fh, 0)
        test(f'a spend at test limits, {"every position at 59 bytes" if k == 0 else "the first at 58, the others at 59"}: '
             'accepted by the model and the consensus library',
             good and c is not False and len(w) == 1 + 5 * 9 + 1, f'{why}, {tries} tries')
    passed = []
    for v in range(0, 250):
        items = list(w[:-1]); items[5] = encode_num(v)
        t2 = Tx(2, tx.locktime); t2.inputs.append(Input(fund.txid(), 0, tx.inputs[0].sequence, witness=items + [lock.script]))
        t2.outputs = tx.outputs
        if model.run(lock.script, items, t2, 0, amount, legacy=False)[0]: passed.append(v)
    test('the last index: of the values 0 to 249 only the honest one is accepted', passed == [decode_num(w[5])], f'accepted {passed}')


def legacy_scalars_spends():
    print('legacy, committed scalars: the levels, the lookup, a spend at D = 58, and what the script must refuse')
    want = {98: (9969, 30.68, 98.42), 106: (9989, 32.08, 106.42), 114: (9996, 33.31, 114.42), 122: (9995, 39.66, 122.42),
            130: (9986, 43.45, 130.42)}
    for b, (size, tries, forge) in want.items():
        lk = legacy_scalars.Lock.level(b); f = lk.figures()
        test(f'level {b}: {size:,} bytes and 201 operations at D = {lk.D}: 2^{tries} signing trials, 2^{forge} forgery work',
             (len(lk.script), lk.ops()) == (size, 201) and near(f['log2_tries'], tries, 2) and near(f['forgery'], forge, 2),
             f"{len(lk.script):,} bytes, {lk.ops()} ops, 2^{f['log2_tries']:.3f}, 2^{f['forgery']:.3f}")
    lock = legacy_scalars.Lock.level(122, (58, 58, 58))
    # the sorted lookup against every scalar, for digests near a window and far from one
    a, L = pr.bounds(58)
    keys, meta = lock.table(used=(3,))
    rnd = __import__('random').Random(5)
    bad = 0
    for i in range(3000):
        j = rnd.randrange(lock.N); e = rnd.choice((1, -1))
        d = (-e * lock.s[j] + rnd.choice((1, -1)) * rnd.randrange(L + (1 << 230))) % pr.N if i % 3 else rnd.randrange(pr.N)
        brute = [(k, f) for k in range(lock.N) if k != 3 for f in (1, -1)
                 if a <= min((d + f * lock.s[k]) % pr.N, pr.N - (d + f * lock.s[k]) % pr.N) <= L]
        got = legacy_scalars._lookup(keys, meta, d, a, L)
        bad += (got is None) != (not brute) or (got is not None and got not in brute)
    test('the sorted lookup finds exactly the scalar a brute-force test finds, 3,000 digests, one scalar left out', bad == 0, f'{bad} differ')
    fund = Tx(2, 0); fund.inputs.append(Input('cd' * 32, 0)); fund.outputs = [(50_000, lock.script)]
    outputs = [(45_000, b'\x00\x14' + bytes(20))]
    seq, lt, sol, fig = legacy_scalars.search(lock, (fund.txid(), 0), outputs, log=None)
    tx = legacy.spend_tx((fund.txid(), 0), seq, lt, outputs)
    tx.inputs[0].script_sig = lock.script_sig(tx, sol)
    stack = [push_value(o, it) for o, it in parse(tx.inputs[0].script_sig)]
    good, why, peak = model.run(lock.script, stack, tx, 0)
    test('found, accepted by the model, 57 items, three distinct scalars', good and len(stack) == 57 and len(set(sol['pool'])) == 3,
         f'{why}, peak stack {peak}')
    fh = fund.serialize().hex()
    c = check.consensus(tx.serialize().hex(), fh, 0)
    (skip if c is None else test)("accepted by Bitcoin Core's consensus library", *(('verifier/ not built',) if c is None else (c,)))
    from qsb2.script import strip_separators
    digests = []
    for comp in (0, 1, 2):
        a_, b_ = lock.seps[comp]
        sel = [lock.J[comp - 1][j - 1] for j in sol['subs'][comp - 1]] if comp else []
        code = legacy._delete(lock.script[a_:], sel)
        if comp: test(f'subset component {comp}: FindAndDelete removes exactly its 7 dummy signatures, 70 bytes',
                      len(lock.script[a_:]) - len(code) == 70)
        digests += [tx.legacy_digest(0, strip_separators(code)), tx.legacy_digest(0, strip_separators(lock.script[b_:]))]
    test('the six digests of the spend are distinct, though a subset component has no separator of its own', len(set(digests)) == 6)
    labels = lock.witness_labels()
    at = labels.index

    def run_with(st):
        t2 = legacy.spend_tx((fund.txid(), 0), seq, lt, outputs)
        t2.inputs[0].script_sig = b''.join(push(x) for x in st)
        return model.run(lock.script, st, t2, 0), t2

    def scan(label, values, change=None):
        out = []
        for v in values:
            st = list(stack); st[at(label)] = encode_num(v)
            if change: change(st)
            (good, why, _), _ = run_with(st)
            if good: out.append(v)
        return out

    def around(honest, bound):
        # the ends of the range, the honest value and its neighbours, and values past the bound, which OP_MIN clamps
        return sorted(set(range(0, 4)) | set(range(max(0, honest - 3), honest + 4)) | set(range(bound - 3, bound + 12)) | {1000, 70000})

    for g in (0, 1, 2):
        honest = decode_num(stack[at(('pidx', g))])
        vals = around(honest, lock.N - 1 - g)
        got = scan(('pidx', g), vals)
        test(f'component {g}: of {len(vals)} scalar indices, past the bound included, only the honest one is accepted',
             got == [honest], f'accepted {got}')
    sigma0 = stack[at(('S', 0))]
    def reuse(st): st[at(('S', 1))] = sigma0
    got = scan(('pidx', 1), around(decode_num(stack[at(('pidx', 1))]), lock.N - 2), reuse)
    test("the first component's scalar again in the second: no index is accepted", got == [], f'accepted {got}')
    for c in (1, 2):
        honest = decode_num(stack[at(('idx', c, 1))])
        vals = around(honest, 2 * lock.n[c - 1] + 1)
        got = scan(('idx', c, 1), vals)
        test(f'subset component {c}: of {len(vals)} table indices for its first opening, past the bound included, only the '
             'honest one is accepted', got == [honest], f'accepted {got}')
    # one table entry twice: the second selection names the first one's commitment, with the first opening
    found = None
    first = decode_num(stack[at(('idx', 1, 1))])
    for v in sorted(range(0, 2 * lock.n[0] + 2), key=lambda v: abs(v - first)):
        st = list(stack); st[at(('idx', 1, 2))] = encode_num(v); st[at(('open', 1, 2))] = stack[at(('open', 1, 1))]
        (good, why, _), t2 = run_with(st)
        if 'OP_EQUALVERIFY' not in why:
            found = (v, good, why, t2); break
    if found is None: test('one table entry twice: refused', False, 'no index reached the commitment again')
    else:
        v, good, why, t2 = found
        c = check.consensus(t2.serialize().hex(), fh, 0)
        test('one table entry twice: refused by the model and the consensus library', not good and c is not True, f'index {v}: {why}')
    (good, why, _), t2 = run_with(list(stack)[1:])
    test('refused: one scriptSig item fewer', not good and check.consensus(t2.serialize().hex(), fh, 0) is not True, why)
    # Every item is read from the top, so an item added under the scriptSig is never read: accepted. A legacy scriptSig
    # can be changed this way by anyone who relays it; the txid changes, the payment does not.
    (good, why, _), t2 = run_with([b'\x01'] + list(stack))
    test('one item added under the scriptSig: never read, and accepted', good, why)
    t2 = legacy.spend_tx((fund.txid(), 0), seq, lt, [(44_999, outputs[0][1])]); t2.inputs[0].script_sig = tx.inputs[0].script_sig
    test('refused: one satoshi less paid', not model.run(lock.script, stack, t2, 0)[0] and check.consensus(t2.serialize().hex(), fh, 0) is not True)


def legacy_shared_spends():
    """The lock with one table shared by both subset components (qsb2/legacy_shared.py)."""
    print('legacy, one shared table: a spend at D = 58, and the openings moved between the components')
    import hashlib
    lock = legacy_shared.Lock.generate((58, 58, 58), 176, 189)
    test('9,995 bytes and 201 operations, the bytes of level 122 with its two tables as one of 189 entries',
         (len(lock.script), lock.ops()) == (9995, 201), f'{len(lock.script):,} bytes, {lock.ops()} ops')
    fund = Tx(2, 0); fund.inputs.append(Input('ce' * 32, 0)); fund.outputs = [(50_000, lock.script)]
    outputs = [(45_000, b'\x00\x14' + bytes(20))]
    seq, lt, sol, fig = legacy_shared.search(lock, (fund.txid(), 0), outputs, log=None)
    tx = legacy.spend_tx((fund.txid(), 0), seq, lt, outputs)
    tx.inputs[0].script_sig = lock.script_sig(tx, sol)
    stack = [push_value(o, it) for o, it in parse(tx.inputs[0].script_sig)]
    fh = fund.serialize().hex()
    good, why, peak = model.run(lock.script, stack, tx, 0)
    test('found, accepted by the model, 57 items, two disjoint subsets', good and len(stack) == 57
         and not set(sol['subs'][0]) & set(sol['subs'][1]), f'{why}, peak stack {peak}')
    c = check.consensus(tx.serialize().hex(), fh, 0)
    (skip if c is None else test)("accepted by Bitcoin Core's consensus library", *(('verifier/ not built',) if c is None else (c,)))
    from qsb2.script import strip_separators
    digests = []
    for comp in (0, 1, 2):
        a_, b_ = lock.seps[comp]
        sel = [lock.J_one[j - 1] for j in sol['subs'][comp - 1]] if comp else []
        digests += [tx.legacy_digest(0, strip_separators(legacy._delete(lock.script[a_:], sel))),
                    tx.legacy_digest(0, strip_separators(lock.script[b_:]))]
    test('the six digests are distinct: both subset components begin at one separator, with different entries deleted',
         len(set(digests)) == 6)
    labels = lock.witness_labels(); at = labels.index

    def run_with(st):
        t2 = legacy.spend_tx((fund.txid(), 0), seq, lt, outputs)
        t2.inputs[0].script_sig = b''.join(push(x) for x in st)
        return model.run(lock.script, st, t2, 0), t2

    def accepted_indices(c, k, opening, values):
        out = []
        for v in values:
            st = list(stack); st[at(('idx', c, k))] = encode_num(v); st[at(('open', c, k))] = opening
            (good, why, _), t2 = run_with(st)
            if good: out.append(v)
        return out

    depths = {}
    lock._layout((sol['pool'], sol['subs']), depths=depths)
    edges = lambda bound: set(range(0, 3)) | set(range(bound - 2, bound + 4)) | {1000, 70000}
    near = lambda d: set(range(max(0, d - 2), d + 3))
    bounds = {1: 2 * lock.size + 1, 2: 2 * lock.size - lock.picks[0] + 1}
    for c in (1, 2):
        honest = decode_num(stack[at(('idx', c, 1))])
        test(f'subset component {c}: the model gives the honest index the depth of its entry', depths[c][sol['subs'][c - 1][0]] == honest)
        vals = sorted(edges(bounds[c]) | near(honest) | {depths[c][j] for j in list(depths[c])[::9]})
        got = accepted_indices(c, 1, stack[at(('open', c, 1))], vals)
        test(f'subset component {c}: of {len(vals)} indices for its first opening, past the bound included, only the '
             'honest one is accepted', got == [honest], f'accepted {got}')
    # What a forger has after this spend: x for component 1's entries, SHA256(x) for component 2's.
    got = []
    for j in sol['subs'][1][:3]:
        got += accepted_indices(1, 1, lock.opens[1][j - 1], sorted(near(depths[1][j]) | edges(bounds[1])))
    test("component 1 with an entry of component 2, opened by its SHA256(x), at that entry's index: refused, at three "
         "entries", got == [], f'accepted {got}')
    # component 2 with an entry of component 1, opened by SHA256(x), which the forger can compute: refused, because
    # component 1 already took that entry's dummy signature out of the table
    got, why_all = [], []
    for j in sol['subs'][0]:
        vals = sorted(near(depths[2][j]) | edges(bounds[2]))
        got += accepted_indices(2, 1, hashlib.sha256(lock.secrets[j - 1]).digest(), vals)
        st = list(stack); st[at(('idx', 2, 1))] = encode_num(depths[2][j]); st[at(('open', 2, 1))] = hashlib.sha256(lock.secrets[j - 1]).digest()
        (good, why, _), t2 = run_with(st)
        why_all.append((why, check.consensus(t2.serialize().hex(), fh, 0)))
    test("component 2 with an entry of component 1, opened by SHA256(x): refused at every one of the seven entries",
         got == [], f'accepted {got}')
    # At that index the opening check itself passes: the run stops later, at a following selection or at
    # OP_CHECKMULTISIG. The item that OP_ROLL hands on is no dummy signature, since component 1 took that entry's, and
    # every commitment is screened at key generation not to read as a strict DER signature.
    notes = []
    lock._layout((sol['pool'], sol['subs']), notes)
    second = next(o for o, txt in notes if txt == 'subset component 2: opening 2 of 7')
    stops = [int(w.rsplit(' ', 1)[1]) for w, _ in why_all]
    first_eq = next(o for o, txt in notes if txt == 'subset component 2: opening 1 of 7')
    # where the entry is the deepest of the table, its commitment lies below what the clamp lets an index reach, and
    # the run stops at this selection's own check
    deep = [depths[2][j] > bounds[2] for j in sol['subs'][0]]
    good = all((first_eq <= s < second) if d else s >= second for s, d in zip(stops, deep))
    test("at the index of that entry's commitment the opening check passes, unless the clamp keeps the index above it, "
         "and every spend is refused by the model and by the consensus library", good and all(c is not True for _, c in why_all),
         f'stops at bytes {stops}, the second selection begins at {second}')
    # the two subsets exchanged, each with its own kind of opening
    st = list(stack)
    for k in range(1, 8):
        st[at(('open', 1, k))], st[at(('open', 2, k))] = stack[at(('open', 2, k))], stack[at(('open', 1, k))]
    (good, why, _), t2 = run_with(st)
    test('the two subsets exchanged with their openings: refused', not good and check.consensus(t2.serialize().hex(), fh, 0) is not True, why)
    t2 = legacy.spend_tx((fund.txid(), 0), seq, lt, [(44_999, outputs[0][1])]); t2.inputs[0].script_sig = tx.inputs[0].script_sig
    test('refused: one satoshi less paid', not model.run(lock.script, stack, t2, 0)[0] and check.consensus(t2.serialize().hex(), fh, 0) is not True)


_F4 = {}


def _f4_run(args):
    """One modified witness of the four-component lock, run by the model (in a worker)."""
    lock, tx_parts, stack, label, value, opening = _F4['lock'], _F4['tx'], _F4['stack'], *args[:2], args[2] if len(args) > 2 else None
    st = list(stack)
    if label is not None: st[_F4['at'](label)] = encode_num(value) if isinstance(value, int) else value
    if opening is not None: st[_F4['at'](opening[0])] = opening[1]
    outpoint, seq, lt, outputs = tx_parts
    t2 = legacy.spend_tx(outpoint, seq, lt, outputs); t2.inputs[0].script_sig = b''.join(push(x) for x in st)
    good, why, _ = model.run(lock.script, st, t2, 0)
    return value, good, why


def legacy_four_spends():
    """The legacy lock with four components (qsb2/legacy_four.py): its size, its depth constants, a spend, and the
    witnesses an attacker could try: indices of the selectors without a clamp, openings moved between repetitions,
    scalars of another vector, the depth guard."""
    print('legacy, four components: the settings, the depths, a spend at D = 58, and what the script must refuse')
    import hashlib, multiprocessing
    want = {124: (9987, 199, 28.712), 132: (10000, 199, 35.152), 140: (9995, 198, 41.275)}
    for b, (size, ops, tries) in want.items():
        lk = legacy_four.Lock.level(b); fg = lk.figures()
        test(f'setting {b}: {size:,} bytes and {ops} operations, 2^{tries} signing trials, 2^{b}.00 forgery work',
             (len(lk.script), lk.ops()) == (size, ops) and near(fg['log2_tries'], tries) and near(fg['forgery'], b, 2),
             f"{len(lk.script):,} bytes, {lk.ops()} ops, 2^{fg['log2_tries']:.3f}, 2^{fg['forgery']:.2f}")
    lock = legacy_four.Lock.level(124, (58, 58, 58, 58))
    c, U = lock.consts, 2 * lock.K + sum(lock.Ns)
    good = True
    for i in (1, 2, 3):
        G = sum(lock.t[:i - 1]); H = U + 2 + 3 * (i - 1) - G; tt = lock.t[i - 1]
        good &= (c[('a', i)], c[('b', i)], c[('c', i)], c[('H', i)]) == (H + 3 * tt + 4, H + 3 * tt + 3,
                 2 * lock.K + sum(lock.Ns[1:i + 1]) - G - (i - 1), H)
        good &= [c[('idx', i, k)] for k in range(tt)] == [H + tt - j for j in range(tt)]
        good &= [c[('open', i, k)] for k in range(tt)] == [H + 2 * tt + 1 - 2 * j for j in range(tt)]
        good &= [c[('late', i, x)] for x in 'TASB'] == [U - 11, U - 11, U - 10, U - 10]
    test('every depth the model of the stack gives equals its closed form: a_i, b_i, c_i, H_i, the index and opening '
         'fetches, and C', good)
    fund = Tx(2, 0); fund.inputs.append(Input('cf' * 32, 0)); fund.outputs = [(50_000, lock.script)]
    outputs = [(45_000, b'\x00\x14' + bytes(20))]
    seq, lt, sol, fig = legacy_four.search(lock, (fund.txid(), 0), outputs, log=None)
    tx = legacy.spend_tx((fund.txid(), 0), seq, lt, outputs)
    tx.inputs[0].script_sig = lock.script_sig(tx, sol)
    stack = [push_value(o, it) for o, it in parse(tx.inputs[0].script_sig)]
    fh = fund.serialize().hex()
    ok, why, peak = model.run(lock.script, stack, tx, 0)
    test('found, accepted by the model: 57 items, a peak stack of 617', ok and len(stack) == 57 and peak == 617,
         f'{why}, {len(stack)} items, peak {peak}')
    cc = check.consensus(tx.serialize().hex(), fh, 0)
    (skip if cc is None else test)("accepted by Bitcoin Core's consensus library", *(('verifier/ not built',) if cc is None else (cc,)))
    from qsb2.script import strip_separators
    digests = [tx.legacy_digest(0, strip_separators(lock.script)), tx.legacy_digest(0, strip_separators(lock.script[lock.seps[0][1]:]))]
    for i in (1, 2, 3):
        a_, b_ = lock.seps[i]
        digests += [tx.legacy_digest(0, strip_separators(legacy._delete(lock.script[a_:], [lock.J[e - 1] for e in sol['subs'][i - 1]]))),
                    tx.legacy_digest(0, strip_separators(lock.script[b_:]))]
    test('the eight digests are distinct', len(set(digests)) == 8)
    at = lock.witness_labels().index
    _F4.update(lock=lock, tx=((fund.txid(), 0), seq, lt, outputs), stack=stack, at=at)
    pool = multiprocessing.get_context('fork').Pool(os.cpu_count() or 1)

    def accepted(label, values, opening=None):
        return [v for v, g, _ in pool.map(_f4_run, [(label, v, opening) for v in values]) if g]

    try:
        maxd = len(stack) + U + 40
        for i in (1, 2, 3):
            H, tt = c[('H', i)], lock.t[i - 1]
            for k in (0, tt - 1):
                honest = decode_num(stack[at(('idx', i, k))])
                vals = sorted(set(range(H - 6, H + 2 * tt + 14)) | set(range(0, maxd, 5)) | set(range(honest - 3, honest + 4))
                              | {maxd, 1000, 70000, 2 ** 31 - 1})
                got = accepted(('idx', i, k), vals)
                test(f'repetition {i}, selector {k + 1} of {tt}, no clamp: of {len(vals)} indices, the retained signatures and the '
                     f'scriptSig items included, only the honest one is accepted', got == [honest], f'accepted {got}')
            honest = decode_num(stack[at(('mi', i))])
            vals = sorted(set(range(0, 12)) | set(range(honest - 3, honest + 4)) | set(range(c[('c', i)] - 3, c[('c', i)] + 12)) | {1000})
            got = accepted(('mi', i), vals)
            test(f'repetition {i}: of {len(vals)} scalar indices, past the clamp included, only the honest one is accepted',
                 got == [honest], f'accepted {got}')
        # openings moved between repetitions, at the index of the entry they open
        moves = []
        x = lambda e: lock.x[e - 1]
        sha = lambda b: hashlib.sha256(b).digest()
        e1, e2, e3 = sol['subs'][0][0], sol['subs'][1][0], sol['subs'][2][0]
        moves.append(('repetition 2 with an entry of repetition 1, opened by SHA256(x)', 2, e1, sha(x(e1))))
        moves.append(('repetition 3 with an entry of repetition 1, opened by SHA256(SHA256(x))', 3, e1, sha(sha(x(e1)))))
        moves.append(('repetition 3 with an entry of repetition 2, opened by SHA256(SHA256(x))', 3, e2, sha(sha(x(e2)))))
        moves.append(('repetition 1 with an entry of repetition 2, opened by what the spend showed, SHA256(x)', 1, e2, lock.opens[2][e2 - 1]))
        moves.append(('repetition 2 with an entry of repetition 3, opened by what the spend showed', 2, e3, lock.opens[3][e3 - 1]))
        for name, i, e, opening in moves:
            d = lock.entry_depth(sol, i, e)
            vals = sorted(set(range(max(0, d - 3), d + 4)) | {0, 1, 2})
            got = accepted(('idx', i, 0), vals, (('open', i, 0), opening))
            test(f'{name}: refused at that entry\'s index and around it', got == [], f'accepted {got}')
        # a scalar of another repetition: repetition 2 shown the scalar that repetition 1 opened
        got = accepted(('mi', 2), list(range(0, c[('c', 2)] + 12)), (('S', 2), stack[at(('S', 1))]))
        test("repetition 2 given repetition 1's scalar: no scalar index is accepted", got == [], f'accepted {got}')
        # the depth guard
        _, g1, w1 = _f4_run((None, None))
        _F4['stack'] = [b'\x01'] + stack; _, g2, w2 = _f4_run((None, None))
        _F4['stack'] = stack[1:]; _, g3, w3 = _f4_run((None, None))
        _F4['stack'] = stack
        test('the depth guard: the honest scriptSig is accepted, one item more or fewer refused', g1 and not g2 and not g3, (w2, w3))
        # the co-signature
        st2 = list(stack); st2[at(('cosig',))] = ecc.der(*ecc.sign(lock.key ^ 1, 12345))
        _F4['stack'] = st2; _, g4, w4 = _f4_run((None, None)); _F4['stack'] = stack
        test('a wrong co-signature: refused', not g4, w4)
    finally:
        pool.terminate()
    t2 = legacy.spend_tx((fund.txid(), 0), seq, lt, [(44_999, outputs[0][1])]); t2.inputs[0].script_sig = tx.inputs[0].script_sig
    test('refused: one satoshi less paid', not model.run(lock.script, stack, t2, 0)[0] and check.consensus(t2.serialize().hex(), fh, 0) is not True)


def legacy_scalars_gpu_spend():
    print('legacy, committed scalars: a spend at the real lengths found on an RTX 5090, checked here')
    d = json.load(open(os.path.join(ROOT, 'tests', 'data', 'legacy-scalars-5090-spend.json')))
    spk, tx = bytes.fromhex(d['script']), parse_tx(bytes.fromhex(d['tx']))
    stack = [push_value(o, it) for o, it in parse(tx.inputs[0].script_sig)]
    good, why, peak = model.run(spk, stack, tx, 0)
    sizes = sorted(len(x) for x in stack if len(x) in (54, 55))
    test('9,975 bytes and 201 operations; T of 54, 55 and 55 bytes; accepted by the model',
         (len(spk), count_ops(spk)) == (9975, 201) and sizes == [54, 55, 55] and good, f'{why}, peak stack {peak}')
    c = check.consensus_output(tx.serialize().hex(), spk, d['amount'])      # the spent output is synthetic
    (skip if c is None else test)("accepted by Bitcoin Core's consensus library", *(('verifier/ not built',) if c is None else (c,)))
    v, s_ = tx.outputs[0]; tx.outputs[0] = (v - 1, s_)
    c = check.consensus_output(tx.serialize().hex(), spk, d['amount'])
    (skip if c is None else test)('refused with one satoshi less', *(('verifier/ not built',) if c is None else (c is False,)))


def regtest():
    print('regtest')
    for args in (['p2wsh', 'demo', '--python', '--level', 'clamped'], ['p2wsh', 'demo'], ['p2wsh', 'demo', '--python', '--level', '84'],
                 ['p2wsh', 'demo', '--level', '68', '--real'],
                 ['legacy', 'demo', '--level', '124', '--D', '58'], ['legacy', 'demo', '--python', '--level', '124', '--D', '58'],
                 ['legacy', 'demo', '--level', '116', '--D', '57', '57', '57', '57'],
                 ['legacy', 'demo', '--shared', '--level', '122', '--D', '58'], ['legacy', 'demo', '--shared', '--level', '98', '--D', '57', '56', '56']):
        if args == ['p2wsh', 'demo'] and not solver.default_solver():
            skip('p2wsh demo with the solver', 'solver/ not built'); continue
        p = subprocess.run([sys.executable, '-m', 'qsb2'] + args, cwd=ROOT, capture_output=True, text=True)
        out = p.stdout
        good = p.returncode == 0 and 'REFUSED' in out and 'mined' in out and 'model: accepted' in out and 'True' in out
        if args[0] == 'p2wsh': good = good and 'relay rules: accepted' in out.replace('mempool under default relay rules: accepted', 'relay rules: accepted')
        test(' '.join(args), good, (p.stderr.strip().splitlines() or [''])[-1] if p.returncode else '')


def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--regtest', action='store_true'); a = ap.parse_args()
    basics(); figures(); mainnet(); p2wsh_spends(); legacy_fundtx_key(); legacy_solver_hits(); legacy_four_solver_hits(); legacy_four_solver_spend(); p2wsh90_spends(); p2wsh_levels(); p2wsh_nine_spends(); legacy_scalars_spends(); legacy_shared_spends(); legacy_four_spends(); legacy_scalars_gpu_spend()
    if a.regtest: regtest()
    print(f'\n{len(failed)} failed, {len(skipped)} skipped')
    return 1 if failed else 0


if __name__ == '__main__':
    sys.exit(main())
