"""Tests of SegWit PQSB's lock, the P2WSH lock with tags over groups (qsb2/p2wsh_tags.py), and of the earlier locks
it still loads and spends. python3 tests/tags.py; a few minutes. No node.

Every check runs through the model of the script (qsb2/model.py), and through Bitcoin Core's consensus library where
verifier/ is built."""
import hashlib
import itertools
import json
import math
import os
import random
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
from qsb2 import check, ecc, model, p2wsh, p2wsh_pins as pins, p2wsh_tags as tags, predicate as pr
from qsb2.script import count_ops, encode_num, hash160
from qsb2.tx import Tx, Input, p2wsh_address, script_of_address, segwit_address

FAILED = 0
LIBRARY = os.path.exists(check.VERIFIER)
AMOUNT = 100_000
SMALL = (('AlBlllf', '22'), ('AllBlll', '42'), ('AlBllCllllf', '224'))        # schedules small enough to try every order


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
    # level: (bytes, the bound, the signer's tries, positions, commitments, groups, the earlier lock's tries)
    want = {64: (2_686, 64.00, 11.46, 8, 113, 3), 72: (2_686, 72.00, 19.46, 8, 113, 3), 77: (2_036, 77.00, 24.90, 9, 82, 3),
            79: (2_686, 79.00, 26.99, 8, 113, 3), 80: (2_686, 80.00, 27.46, 8, 113, 3), 85: (2_036, 85.00, 32.90, 9, 82, 3),
            87: (2_686, 87.00, 34.99, 8, 113, 3), 88: (2_686, 88.00, 35.46, 8, 113, 3), 93: (2_036, 93.00, 40.90, 9, 82, 3),
            95: (2_686, 95.00, 42.99, 8, 113, 3)}
    test('the levels are those of the earlier lock, by name', sorted(tags.LEVELS) == sorted(pins.LEVELS) == sorted(want))
    for bits, (size, f, t, h, n, g) in want.items():
        lk = tags.TagLock.level(bits)
        got = (len(lk.script), -math.log2(lk.forgery_bound()), math.log2(lk.owner_tries()))
        test(f'level {bits}: {h} positions, {n} commitments, {g} groups, 201 operations; the bound 2^-{f:.2f}, the signer about 2^{t}',
             lk.ops() == 201 and got[0] == size and abs(got[1] - f) < 0.005 and abs(got[2] - t) < 0.01
             and (lk.h, lk.n, lk.groups) == (h, n, g) and lk.D == tags.LEVELS[bits][0],
             f'{got[0]:,} bytes, 2^-{got[1]:.3f}, 2^{got[2]:.2f}; {100 * lk.kept():.1f}% of solutions kept at cap {lk.cutoff}')
    near = []
    for bits in sorted(want):
        new, old = tags.TagLock.level(bits), pins.PinLock.level(bits)
        off = math.log2(old.forgery_bound()) - math.log2(new.forgery_bound())      # bits the new bound is stronger by
        near.append((bits, round(off, 2), round(old.owner_tries() / new.owner_tries(), 1)))
    test('each is within half a bit of the earlier lock\'s bound at that level, with 6.9 times fewer tries or better',
         all(abs(off) <= 0.5 and fewer >= 6.9 for _, off, fewer in near), f'{near}')
    lk = tags.TagLock.generate((59,) * 5, 30, 'AlBlllf', '22', 2)
    hist = tags.sample(30, 'AlBlllf', '22', 400, 2)
    test('a layout of no table: the part kept is sampled, and the tries follow it',
         abs(lk.kept() - (hist.get(1, 0) + hist.get(2, 0)) / 400) < 1e-9 and 0 < lk.kept() < 1
         and abs(lk.owner_tries() * lk.kept() - lk.owner_tries(1.0)) < 1e-6 * lk.owner_tries(1.0), f'{hist}')


def research_bytes():
    """The class against the builder of the research: research/tagfirst/ilock.py for the same secrets."""
    print('The scripts against the builder of the research')
    sys.path.insert(0, os.path.join(ROOT, 'research', 'tagfirst'))
    import ilock
    same = [ilock.script_of(lk.coms, lk.pub, lk.D, lk.sched, lk.sizes) == lk.script
            for lk in (tags.TagLock.level(b) for b in sorted(tags.LEVELS))]
    test('every level: the script is the one research/tagfirst/ilock.py builds from the same commitments and key', all(same))


def arrangements_by_hand():
    print('The count of arrangements against trying every order and every aim of the tags')
    rng = random.Random(3); same = runs = 0; counts = []
    for sched, sizes in SMALL[:2]:
        h, groups = tags.events(sched, sizes)[2], sorted(tags.events(sched, sizes)[1])
        for _ in range(30):
            n = 12
            while True:
                entries = tuple(rng.sample(range(n), h)); got = tags.solve_tags(n, sched, sizes, entries)
                if got: break
            spend_tags = [got[0][g] for g in groups]
            brute = 0
            for order in itertools.permutations(entries):
                for aim in itertools.permutations(spend_tags):
                    p = tags.run(n, sched, sizes, order, dict(zip(groups, aim)))
                    brute += bool(p and p[1])
            count = tags.arrangements(n, sched, sizes, list(entries), spend_tags)
            runs += 1; same += brute == count; counts.append(count)
            w, ok = tags.run(n, sched, sizes, entries, got[0])
            same -= not (ok and w == got[1])                              # the signer's own spend is one of them
    test(f'{runs} spends of a pool of 12, two schedules: the count is the number of orders and aims the model accepts',
         same == runs, f'counts {sorted(set(counts))}')
    capped = tags.arrangements(16, 'AllBlll', '42', [0, 3, 5, 9, 11], [1, 2], cap=0)
    test('the count stops one above its cap', capped <= 1)


def _picks_witness(n, sched, sizes, order, aim, openings, tag_of, script):
    """The witness of the picks alone for openings in this order and the groups aimed at these tags' entries, with the
    numbers the model gives; None where an entry is gone from the pool when it is wanted."""
    groups = sorted(tags.events(sched, sizes)[1])
    p = tags.run(n, sched, sizes, order, dict(zip(groups, aim)))
    if p is None: return None, False
    w, ok = p
    return [tag_of[t] for t in aim] + [x for i in reversed(range(len(order))) for x in (openings[order[i]], encode_num(w[i]))] + [script], ok


def picks_against_the_script():
    print('The tag checks and lookups of the script against the model, every order a forger could try (a pool of 14)')
    rng = random.Random(5); tx = new_tx(); n = 14
    tried = agree = unplaced = 0; counts = []
    for sched, sizes in SMALL[:2]:
        h, groups = tags.events(sched, sizes)[2], sorted(tags.events(sched, sizes)[1])
        openings = [ecc.der(pr.r, rng.randrange(1 << 250, 1 << 254)) for _ in range(n)]
        tag_of = [hashlib.sha256(o).digest() for o in openings]
        script = tags.script_of([hash160(o) for o in openings], bytes(33), (59,) * h, sched, sizes, gates=False)
        while True:
            entries = tuple(rng.sample(range(n), h)); got = tags.solve_tags(n, sched, sizes, entries)
            if got: break
        spend_tags = [got[0][g] for g in groups]
        known = spend_tags + list(entries)                    # a forger has every opening's own tag too
        ok = 0
        for order in itertools.permutations(entries):
            for aim in itertools.permutations(known, len(groups)):
                wit, want = _picks_witness(n, sched, sizes, order, aim, openings, tag_of, script)
                if wit is None: unplaced += 1; continue
                tried += 1; agree += both(script, tx, wit, want); ok += want
        counts.append((ok, tags.arrangements(n, sched, sizes, list(entries), spend_tags)))
    test(f'{tried:,} tries: the script takes exactly those the model takes', agree == tried,
         f'{unplaced:,} more aim a tag at an entry a position needs, which no numbers can show')
    test('the tries taken are the count of arrangements', all(a == b for a, b in counts), f'{counts}')


def damaged_witnesses():
    print('Damaged witnesses: numbers changed, items put in, taken out and exchanged, with what a forger has')
    rng = random.Random(21); tx = new_tx(); n = 14
    ripemd = lambda b: hashlib.new('ripemd160', b).digest()
    tried = taken = strange = 0
    for sched, sizes in SMALL[:2] * 2:
        h, groups = tags.events(sched, sizes)[2], sorted(tags.events(sched, sizes)[1])
        openings = [ecc.der(pr.r, rng.randrange(1 << 250, 1 << 254)) for _ in range(n)]
        coms = [hash160(o) for o in openings]; tag_of = [hashlib.sha256(o).digest() for o in openings]
        script = tags.script_of(coms, bytes(33), (59,) * h, sched, sizes, gates=False)
        while True:
            entries = tuple(rng.sample(range(n), h)); got = tags.solve_tags(n, sched, sizes, entries)
            if got: break
        spend_tags = [got[0][g] for g in groups]
        good = set()
        for order in itertools.permutations(entries):
            for aim in itertools.permutations(spend_tags):
                wit, ok = _picks_witness(n, sched, sizes, order, aim, openings, tag_of, script)
                if ok: good.add(tuple(wit))
        known = [tag_of[t] for t in spend_tags] + [tag_of[e] for e in entries]
        stuff = known + coms + [ripemd(c) for c in coms] + [ripemd(x) for x in known] + [openings[e] for e in entries] \
            + [encode_num(v) for v in range(-3, n + 8)]
        base = _picks_witness(n, sched, sizes, entries, spend_tags, openings, tag_of, script)[0]
        for _ in range(1500):
            w = list(base[:-1])
            if rng.random() < 0.5:
                order = list(entries); rng.shuffle(order)
                other = _picks_witness(n, sched, sizes, order, rng.sample(spend_tags, len(spend_tags)), openings, tag_of, script)[0]
                if other: w = list(other[:-1])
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


def whole_locks():
    print('Whole locks at test limits: the three layouts of the levels, every position at 59 bytes')
    for bits in (80, 79, 77):
        lock = tags.TagLock.level(bits, test=True)
        tx = new_tx()
        sol, tries = lock.search(tx, AMOUNT)
        wit = lock.witness(tx, AMOUNT, sol)
        entries = [j for j, _ in sol]; plan = lock.plan(tuple(entries))
        name = f'{lock.sched} {lock.sizes}, cap {lock.cutoff}'
        test(f'{name}: found by Python; accepted; the relay limits hold; at most the cap of arrangements left',
             both(lock.script, tx, wit, True) and not model.p2wsh_relay_rules(wit) and 1 <= lock.left <= lock.cutoff
             and lock.left == tags.arrangements(lock.n, lock.sched, lock.sizes, entries, list(plan[0].values())),
             f'{tries:,} tries; {len(wit) - 1} witness items; {lock.left} left; the consensus library {"ran" if LIBRARY else "is not built"}')
        t = Tx(2, tx.locktime); t.inputs.append(Input(tx.inputs[0].txid, 0, tx.inputs[0].sequence, witness=wit)); t.outputs = tx.outputs
        most = lock.spend_vsize(tx.outputs[0][1])
        test(f'{name}: the spend is at most 2 vB under the bound on its size', 0 <= most - t.vsize() <= 2, f'{t.vsize():,} of {most:,} vB')
        bad = new_tx(98_999); bad.locktime = tx.locktime; bad.inputs[0].sequence = tx.inputs[0].sequence
        test(f'{name}: refused: one satoshi less paid', both(lock.script, bad, wit, False))
        at = [i for i, x in enumerate(wit[:-1]) if len(x) == 32]             # the tags
        w = list(wit); w[at[0]], w[at[1]] = w[at[1]], w[at[0]]
        test(f'{name}: refused: two groups\' tags exchanged', len(at) == lock.groups and both(lock.script, tx, w, False))
        w = list(wit); w[at[-1]] = hashlib.sha256(lock.openings[entries[0]]).digest()
        test(f'{name}: refused: a group met with the tag of a gate\'s own opening', both(lock.script, tx, w, False))
        other = next(j for j in range(lock.n) if j not in entries and j not in plan[0].values())
        w = list(wit); w[at[-1]] = hashlib.sha256(lock.openings[other]).digest()
        test(f'{name}: refused: a group met with the tag of another entry', both(lock.script, tx, w, False))
        moved = 0
        for i in range(at[-1] + 5, len(wit) - 1, 5):                         # each position's number, moved by one
            w = list(wit); w[i] = encode_num((int.from_bytes(w[i], 'little') if w[i] else 0) + 1)
            moved += both(lock.script, tx, w, False)
        test(f'{name}: refused: the number of any one position moved by one', moved == lock.h)
    lock = tags.TagLock.level(77, test=True); tx = new_tx(); rng = random.Random(9)
    refused = []
    while len(refused) < 2:
        entries = tuple(rng.sample(range(lock.n), lock.h)); sol = [(j, 1) for j in entries]
        got = tags.solve_tags(lock.n, lock.sched, lock.sizes, entries)
        if not got and 'tags' not in refused:
            try: lock.witness(tx, AMOUNT, sol)
            except ValueError: refused.append('tags')
        elif got and 'cutoff' not in refused:
            left = tags.arrangements(lock.n, lock.sched, lock.sizes, list(entries), list(got[0].values()))
            if left < 2: continue
            low = tags.TagLock(lock.s, lock.key, lock.D, lock.sched, lock.sizes, left - 1)
            try: low.witness(tx, AMOUNT, sol)
            except ValueError: refused.append('cutoff')
    test('the witness is not built for a solution over the cutoff, nor for one whose tags cannot be met', sorted(refused) == ['cutoff', 'tags'])


def spend_sizes():
    print('The size of a spend, bounded before the search')
    p2wpkh, p2wsh_ = bytes(22), bytes(34)
    got = {b: (tags.TagLock.level(b).spend_vsize(p2wpkh), tags.TagLock.level(b).spend_vsize(p2wsh_)) for b in sorted(tags.LEVELS)}
    want = lambda b: 1065 if tags.LEVELS[b][1] == 82 else 1179 if b == 95 else 1180
    test('1,179 or 1,180 vB with 8 positions and 1,065 with 9, to P2WPKH; 12 more to P2WSH or Taproot',
         all(a == want(b) and w == a + 12 for b, (a, w) in got.items()), f'{got}')


def lock_files():
    print('Lock files: the lock with tags, and the earlier locks, which are still loaded')
    lk = tags.TagLock.level(64)
    d = json.loads(json.dumps(tags.to_json(lk, 'regtest')))
    back = tags.from_json(d)
    test('a lock file that `p2wsh new` writes loads again as the lock with tags, with the same script',
         isinstance(back, tags.TagLock) and back.script == lk.script and tags.kind_of(back) == 'tags'
         and (back.sched, back.sizes, back.cutoff) == (lk.sched, lk.sizes, lk.cutoff) and d['lock'] == 'p2wsh-tags')
    refused = []
    for name, change in (('script', dict(script=d['script'][:-2] + '00')), ('schedule', dict(schedule='AlBllCllllf')),
                         ('joins', dict(joins='424')), ('a schedule of other letters', dict(schedule='AllBlCllllx')),
                         ('a join of 5', dict(joins='522')), ('a cap of 0', dict(cap=0)), ('a cap that is no number', dict(cap='1')),
                         ('a length', dict(limits=[57] + d['limits'][1:]))):
        try: tags.from_json(dict(d, **change))
        except (ValueError, KeyError): refused.append(name)
    test('refused: a file whose script, schedule, joins, cap or lengths are not those of its secrets', len(refused) == 8, f'{refused}')
    try: pins.from_json(d); old = False
    except ValueError: old = True
    test('refused by the loader of the earlier release: it takes a file of the lock with tags for no lock of its own', old)
    pk = pins.PinLock.level(80)
    pd = json.loads(json.dumps(pins.to_json(pk, 'main')))
    back = tags.from_json(pd)
    test('a lock file of the earlier lock, with pins, loads as that lock, with the same script and address',
         type(back) is pins.PinLock and back.script == pk.script and back.k == 4 and tags.kind_of(back) == 'pins'
         and p2wsh_address('main', back.script) == p2wsh_address('main', pk.script))
    plain = p2wsh.Lock.generate((59,) * 10, 88)
    back = tags.from_json(json.loads(json.dumps(p2wsh.to_json(plain, 'main'))))
    test('a lock file of the first lock, with no pins, loads as that lock', type(back) is p2wsh.Lock and back.script == plain.script
         and tags.kind_of(back) == 'plain')
    try: tags.from_json(dict(pd, script=pd['script'][:-2] + '00')); wrong = False
    except ValueError: wrong = True
    test('refused: a file of the earlier lock whose script is not that of its secrets', wrong)


def earlier_lock_spends():
    """An earlier lock funded before the change: `p2wsh spend` signs it as it did. Test limits, the Python search."""
    print('`p2wsh spend` on a LOCK.json of the earlier lock, with pins, and on one of the lock with tags')
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1')
    q = lambda *a: subprocess.run([sys.executable, '-m', 'qsb2'] + [str(x) for x in a], cwd=ROOT, env=env, capture_output=True, text=True)
    to = segwit_address('regtest', 0, bytes([1]) * 20)
    with tempfile.TemporaryDirectory(prefix='qsb2-tags-') as tmp:
        def funded(L, addr):
            f = Tx(2, 0); f.inputs.append(Input('11' * 32, 0)); f.outputs.append((AMOUNT, script_of_address(addr, 'regtest')))
            F = L + '.fund.hex'; open(F, 'w').write(f.serialize().hex() + '\n')
            return F, f.txid()
        for bits in (64, 87):                              # 9 positions and 4 pins; 8 positions and 6 pins
            lk = pins.PinLock.level(bits, test=True)
            L = os.path.join(tmp, f'pins-{bits}.json')
            fd = os.open(L, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
            with os.fdopen(fd, 'w') as f: json.dump(pins.to_json(lk, 'regtest'), f)
            F, fid = funded(L, p2wsh_address('regtest', lk.script))
            r = q('p2wsh', 'spend', L, '--outpoint', f'{fid}:0', '--amount', AMOUNT, '--to', to, '--fee', 2000, '--python', '--funding', F)
            out = L[:-5] + '.spend.hex'
            good = r.returncode == 0 and 'an earlier SegWit PQSB lock' in r.stdout and 'model: accepted' in r.stdout \
                and ('consensus library: accepted' in r.stdout or not LIBRARY) and os.path.exists(out)
            wit = Tx_witness(out) if good else []
            test(f'the earlier lock of level {bits}: its file is spent as before, with its {lk.k} pins\' tags in the witness',
                 good and wit[-1] == lk.script and sum(len(x) == 32 for x in wit[:-1]) == lk.k
                 and json.load(open(L))['spent_by'], (r.stdout.strip().splitlines() or r.stderr.strip().splitlines() or [''])[-1][:100])
        L = os.path.join(tmp, 'tags.json')
        r = q('p2wsh', 'new', L, '--network', 'regtest', '--test-limits', '--level', 80)
        d = json.load(open(L))
        F, fid = funded(L, r.stdout.split('fund once:')[1].strip())
        r = q('p2wsh', 'spend', L, '--outpoint', f'{fid}:0', '--amount', AMOUNT, '--to', to, '--fee', 2000, '--python', '--funding', F)
        test('`p2wsh new` makes the lock with tags, and `p2wsh spend` spends it', d['lock'] == 'p2wsh-tags' and 'pins' not in d
             and r.returncode == 0 and 'an earlier' not in r.stdout and 'model: accepted' in r.stdout
             and ('consensus library: accepted' in r.stdout or not LIBRARY), (r.stdout.strip().splitlines() or [''])[-1][:100])


def solver_search():
    print('The search on the solver: a report the lock refuses does not end the run')
    from qsb2 import solver
    path = solver.default_solver()
    if not path:
        print('  skip the search on the solver   [solver/ not built]'); return
    name = os.path.basename(path)
    lock = tags.TagLock.level(72)                                       # its real lengths: 2^19.46 expected tries
    batch = solver.launch_tries(lock.owner_tries(), path, solver.CPU_FULL_BATCH if solver.is_cpu(path) else solver.FULL_LOAD_BATCH)
    run, starts = solver._run_until, []
    solver._run_until = lambda *a: starts.append(1) or run(*a)
    good = first = counted = True; refused = runs = 0
    try:
        for i in range(12):
            tx = Tx(2, 0); tx.inputs.append(Input('%064x' % (i + 1), 0)); tx.outputs.append((99_000, b'\x00\x14' + bytes(20)))
            log = []; del starts[:]
            sol, tries, secs = solver.search(lock, tx, AMOUNT, path, log=log.append)
            seq, lt = tx.inputs[0].sequence, tx.locktime
            good &= both(lock.script, tx, lock.witness(tx, AMOUNT, sol), True) and secs >= 0
            refused += sum('does not pass' in x for x in log); runs += len(starts)
            if seq != 0x80000000 | 1: continue                                   # found past the first sequence number: not recounted
            n = lt - solver.LOCKTIME_START + 1                                    # every report up to it, from a run of its own
            tx.inputs[0].sequence = seq
            lines = solver._run(path, [solver.job(lock, tx, AMOUNT, count=n)], ['--max-hits', 1 << 30] + ([] if solver.is_cpu(path) else ['--batch', batch]), cpu_batch=batch)
            hits = [int(x[1].split('=')[1]) for x in lines if x and x[0] == 'HIT']
            passing = []
            for h in hits:
                tx.locktime = h
                got = lock.try_tx(tx, AMOUNT)
                if got and lock.items_ok(tx, AMOUNT, got): passing.append(h)
            first &= passing[:1] == [lt] and len(hits) - 1 == sum('does not pass' in x for x in log)
            counted &= n <= tries < n + batch and tries % batch == 0
    finally:
        solver._run_until = run
    test(f'{name}: 12 spends of level 72 at its real lengths, each accepted', good)
    test(f'{name}: one start of the solver a spend, the refused reports included', runs == 12 and refused > 0,
         f'{runs} starts for 12 spends; {refused} reports refused on the way')
    test(f'{name}: the solution is the first report in the order searched that the lock takes, and every report before it was refused', first)
    test(f'{name}: the tries are the launches up to the one with the solution', counted, f'launches of {batch:,}')
    tx = new_tx()
    got = solver._run_until(path, [solver.job(lock, tx, AMOUNT, count=4096)], ['--max-hits', 1 << 30] + ([] if solver.is_cpu(path) else ['--batch', 1024]), 1024,
                            lambda k, d: None)
    test(f'{name}: a run in which nothing passes ends by itself, with the solver\'s own count', got[:2] == (None, 4096) and got[2] >= 0, str(got))
    easy = tags.TagLock.level(64, test=True)                              # every position at 59 bytes: reports at once
    held, was, popen = tempfile.mkdtemp(), tempfile.tempdir, subprocess.Popen
    made = []
    tempfile.tempdir = held
    subprocess.Popen = lambda *a, **k: made.append(popen(*a, **k)) or made[-1]

    def stop(k, d): raise KeyError('stopped by the test')
    try:
        try: solver._run_until(path, [solver.job(easy, new_tx(), AMOUNT)], ['--max-hits', 1 << 30] + ([] if solver.is_cpu(path) else ['--batch', 4096]), 4096, stop)
        except KeyError: pass
        solver.search(easy, new_tx(), AMOUNT, path)
    finally:
        tempfile.tempdir, subprocess.Popen = was, popen
    test(f'{name}: after a stop, by an error or by a solution, no solver is left running and no job file is left',
         len(made) == 2 and all(p.poll() is not None for p in made) and not os.listdir(held), f'{len(made)} solvers started')
    os.rmdir(held)


def Tx_witness(path):
    from qsb2.tx import parse_tx
    return parse_tx(bytes.fromhex(open(path).read().strip())).inputs[0].witness


if __name__ == '__main__':
    figures(); research_bytes(); arrangements_by_hand(); picks_against_the_script(); damaged_witnesses(); whole_locks()
    spend_sizes(); lock_files(); earlier_lock_spends(); solver_search()
    print(f'\n{FAILED} failed' + ('' if LIBRARY else '; the consensus library was not built, so only the model judged'))
    sys.exit(1 if FAILED else 0)
