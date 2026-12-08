#!/usr/bin/env python3
"""Tests of the hybrid search (qsb2/hybrid.py, docs/hybrid.md): python3 tests/hybrid.py. No node, no network; about a
minute. They need a CPU build of the solver (solver/build.sh) and run on a machine with no GPU.

The GPU build is stood in for by a copy of the CPU build under a name that does not end in _cpu, in a temporary
folder: hybrid.py then gives it a GPU build's arguments, and it runs on one thread. Where a real pair is built
(search_metal or search, beside a CPU build), the two whole searches run on it as well. What needs a solver to behave
in one exact way (one that hangs, ends early, reports a rank that does not pass) uses a small program that prints
what a test tells it to, in place of the solver.

1. The pair --hybrid takes, and the errors when a build is missing or named for the wrong side.
2. SegWit: a spend found by both at once passes Lock.try_tx, items_ok and the model; the two solvers had disjoint
   sequence numbers; the stopped one is gone and no job file is left.
3. Legacy: a scriptSig found by both at once is accepted by the model; each job's ranks were cut in two disjoint
   parts that cover it, as the job files themselves say; on small locks, where nonces often run out of subsets, every
   nonce reported out of subsets has none (all of its ranks tried here in Python), every hit passes and is the lowest
   of its part, and ranks not known to be searched stay with their nonce.
4. With the scripted solver: a hit for a later nonce leaves the earlier nonce's unfinished part to be searched, and
   the search does search it; a part that ends short of its ranks, a solver that fails, a report that does not pass.
5. No solver process and no job file is left after an exception, an interrupt, SIGTERM or SIGHUP; a solver that does
   not stop when asked is killed.
6. Without --hybrid: the same solution and figures as before this change, for three fixed locks and transactions.
7. The measurements: both at once, the calibration, rate --hybrid; and spends through the command line.
"""
import hashlib
import itertools
import json
import os
import random
import shutil
import signal
import struct
import subprocess
import sys
import tempfile
import time
from unittest.mock import patch

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
from qsb2 import cli, hybrid, legacy, legacy_four, legacy_four_solver as f4, model, p2wsh, p2wsh_pins, p2wsh_tags, solver  # noqa: E402
from qsb2.script import parse, push_value  # noqa: E402
from qsb2.tx import Tx, Input, segwit_address  # noqa: E402

failed, skipped = [], []
ENV = dict(os.environ, PYTHONDONTWRITEBYTECODE='1')
TMP = tempfile.mkdtemp(prefix='qsb2-hybrid-')
JOBS = os.path.join(TMP, 'jobs'); os.mkdir(JOBS)
solver._job_dir.set(JOBS)                        # every job file of this process goes here, so that leftovers show
OUTPUTS = [(45_000, b'\x00\x14' + bytes(range(20)))]


def test(name, good, detail=''):
    print(f"  {'ok  ' if good else 'FAIL'} {name}" + (f'   [{detail}]' if detail else ''))
    if not good: failed.append(name)


def skip(name, why):
    print(f'  skip {name}   [{why}]'); skipped.append(name)


def job_files(where=JOBS):
    return sorted(f for f in os.listdir(where) if f.endswith('.qsbjob')) if os.path.isdir(where) else []


def gone(pid):
    try: os.kill(pid, 0)
    except ProcessLookupError: return True
    except PermissionError: return False
    return False


# ---------------------------------------------------------------- fixed locks
class Seeded:
    """Stands in for the `secrets` module and os.urandom while a test lock is made: the same lock every time."""
    def __init__(self, seed): self.r = random.Random(seed)
    def SystemRandom(self): return self.r
    def randbelow(self, n): return self.r.randrange(n)
    def urandom(self, n): return self.r.randbytes(n)
    def __getattr__(self, name): return getattr(os, name)


def fixed_p2wsh(seed, limits):
    with patch.object(p2wsh, 'secrets', Seeded(seed)): return p2wsh.Lock.generate(limits)


def fixed_pins(seed, bits):
    with patch.object(p2wsh, 'secrets', Seeded(seed)): return p2wsh_pins.PinLock.level(bits, test=True)


def fixed_legacy(seed, D, t=None, K=None, Ns=None, bits=124):
    s = Seeded(seed)
    with patch.object(legacy_four, 'secrets', s), patch.object(legacy_four, 'os', s):
        return legacy_four.Lock.generate(D, t, K, Ns) if t else legacy_four.Lock.level(bits, D)


def small_lock(seed, n1=6):
    """A legacy lock with a list of 32 entries opening 3 a component, at D = 58: components of a few thousand ranks,
    where a nonce has a subset for a component about six times in ten (n1 = 6) or one time in four (n1 = 2)."""
    return fixed_legacy(seed, (58,) * 4, (3, 3, 3), 32, (30, n1, 8, 11))


def funding(lock, k=0):
    fund = Tx(2, 0); fund.inputs.append(Input('5e' * 32, k)); fund.outputs = [(50_000, lock.script)]
    return fund.txid(), 0


def accepted(lock, outpoint, seq, lt, sol):
    tx = legacy.spend_tx(outpoint, seq, lt, OUTPUTS)
    tx.inputs[0].script_sig = lock.script_sig(tx, sol)
    return model.run(lock.script, [push_value(o, it) for o, it in parse(tx.inputs[0].script_sig)], tx, 0)[:2]


def passing(comp, memo={}):
    """{rank: (scalar, sign)} of every subset of a component that passes, by Python alone."""
    if id(comp) not in memo:
        memo[id(comp)] = (comp, {r: h for r, c in enumerate(itertools.combinations(range(comp.n), comp.t)) for h in [comp.hit(c)] if h})
    return memo[id(comp)][1]


# ---------------------------------------------------------------- the solvers of the tests
def head(b):
    """(mode, start, count) of a job file's bytes."""
    mode = struct.unpack_from('<I', b, 8)[0]
    if mode == 8: return (mode,) + struct.unpack_from('<QQ', b, 12)
    if mode == 7: return (mode,) + struct.unpack_from('<IQ', b, 12)
    return (mode,) + struct.unpack_from('<IQ', b, 228)


class Spy:
    """Records every start of a solver by hybrid.py: the build, the run, and the (mode, start, count) of its jobs."""
    def __enter__(self):
        self.calls, orig = [], hybrid._Runs.start

        def start(runs, path, jobs, args, cpu_batch):
            name = solver.build_name(path)
            os.environ['QSB_PLAY'] = str(sum(c['solver'] == name for c in self.calls))       # for Fake: its next play
            run = orig(runs, path, jobs, args, cpu_batch)
            self.calls.append(dict(solver=name, run=run, pid=run.p.pid, jobs=[head(b) for b in jobs], args=list(args)))
            return run
        self.patch = patch.object(hybrid._Runs, 'start', start); self.patch.start()
        return self

    def __exit__(self, *a):
        self.patch.stop()
        os.environ.pop('QSB_PLAY', None)

    def all_gone(self):
        return all(c['run'].p.poll() is not None and gone(c['pid']) for c in self.calls)


FAKE = r'''
import json, os, signal, struct, sys, time
me = os.path.abspath(sys.argv[0])
plays = json.load(open(me + '.plays'))
n = int(os.environ.get('QSB_PLAY', 0))      # which start of this program it is: counted by the test, not here, since a
heads = []                                  # start that is stopped at once would count nothing
for f in (a for a in sys.argv[1:] if a.endswith('.qsbjob')):
    b = open(f, 'rb').read()
    mode = struct.unpack_from('<I', b, 8)[0]
    heads.append((mode,) + (struct.unpack_from('<QQ', b, 12) if mode == 8 else struct.unpack_from('<IQ', b, 12 if mode == 7 else 228)))
with open(me + '.calls', 'a') as f: f.write(json.dumps(dict(pid=os.getpid(), argv=sys.argv[1:], jobs=heads)) + '\n')
if n >= len(plays):
    sys.stderr.write('search: no play left\n'); sys.exit(3)
p = plays[n]
if p.get('deaf'): signal.signal(signal.SIGTERM, signal.SIG_IGN)
sys.stderr.write('search, as the test says\n'); sys.stderr.flush()
time.sleep(p.get('sleep', 0))
for line in p.get('lines', []): print(line)
sys.stdout.flush()
if p.get('hang'):           # until it is stopped; a test that fails to stop it sees an error, not an hour's wait
    time.sleep(120); sys.exit(4)
if p.get('done', 'all') is not None:
    total = sum(h[2] for h in heads) if p.get('done', 'all') == 'all' else p['done']
    print(f'DONE searched={total} seconds={p.get("seconds", 0.01)} hits=0')
sys.exit(p.get('code', 0))
'''


class Fake:
    """A program in the solver's place: its k-th start under a Spy plays entry k of `plays` (the lines to print, then
    a DONE over every try of its jobs, or `done` tries, or none; `hang`, `sleep`, `code`, `deaf` to SIGTERM), and
    writes its pid and the (mode, start, count) of its job files to a log. Without a Spy every start plays entry 0."""

    def __init__(self, name):
        self.path = os.path.join(TMP, name)
        with open(self.path, 'w') as f: f.write(f'#!{sys.executable}\n' + FAKE)
        os.chmod(self.path, 0o700)

    def play(self, *plays):
        for f in os.listdir(TMP):
            if f.startswith(os.path.basename(self.path) + '.'): os.unlink(os.path.join(TMP, f))
        with open(self.path + '.plays', 'w') as f: json.dump(list(plays), f)

    def calls(self):
        """The starts that got as far as their log: one stopped at once may be missing. Spy has every start."""
        if not os.path.exists(self.path + '.calls'): return []
        return [json.loads(x) for x in open(self.path + '.calls') if x.endswith('\n')]

    def all_gone(self):
        return all(gone(c['pid']) for c in self.calls())


def builds():
    """(the stand-in for a GPU build, the CPU build) of these tests, or None where no CPU build is."""
    cpu = next((p for p in (os.path.join(solver.SOLVER_DIR, n) for n in hybrid.CPU_BUILDS) if os.path.exists(p)), None)
    if not cpu: return None
    gpu = os.path.join(TMP, 'search_standin')
    shutil.copy(cpu, gpu)
    return gpu, cpu


def real_pair():
    try: return hybrid.pair()
    except SystemExit: return None


# ---------------------------------------------------------------- 1
def the_pair():
    print('the two solvers --hybrid takes')
    d = tempfile.mkdtemp(dir=TMP)

    def have(*names):
        for f in os.listdir(d): os.unlink(os.path.join(d, f))
        for n in names:
            open(os.path.join(d, n), 'w').close(); os.chmod(os.path.join(d, n), 0o700)

    def got(*a):
        try: return tuple(os.path.basename(p) for p in hybrid.pair(*a))
        except SystemExit as e: return str(e)
    with patch.object(solver, 'SOLVER_DIR', d):
        have('search_metal', 'search', 'search_armsha_cpu', 'search_shani_cpu', 'search_cpu')
        test('every build there: search_metal with search_armsha_cpu', got() == ('search_metal', 'search_armsha_cpu'), str(got()))
        have('search', 'search_shani_cpu', 'search_cpu')
        test('no Metal build, no ARM build: search with search_shani_cpu', got() == ('search', 'search_shani_cpu'), str(got()))
        have('search', 'search_cpu')
        test('only search_cpu beside search: taken', got() == ('search', 'search_cpu'), str(got()))
        have('search_shani_cpu', 'search_cpu')
        test('no GPU build: an error that says so', 'no GPU build' in str(got()) and '--solver' in str(got()), str(got()))
        have('search_metal')
        test('no CPU build: an error that says so', 'no CPU build' in str(got()) and '--cpu-solver' in str(got()), str(got()))
        have('search_cpu', 'other')
        test('both named: taken as named', got(os.path.join(d, 'other'), os.path.join(d, 'search_cpu')) == ('other', 'search_cpu'))
        test('a named build that is not there: an error', 'no solver at' in str(got(os.path.join(d, 'absent'))))
        test('a CPU build named as the GPU build: refused', 'is a CPU build' in str(got(os.path.join(d, 'search_cpu'))))
        test('a build named as the CPU build whose name does not end in _cpu: refused',
             'not a CPU build' in str(got(os.path.join(d, 'other'), os.path.join(d, 'other'))))
    ns = lambda **k: type('A', (), dict(dict(hybrid=False, solver=None, cpu_solver=None, cpu_share=None, cpu_threads=None, python=False), **k))()

    def refused(**k):
        try: cli._pair(ns(**k))
        except SystemExit as e: return str(e)
    test('without --hybrid: no pair, and the search is the single one', cli._pair(ns()) is None)
    test('--cpu-solver, --cpu-share or --cpu-threads without --hybrid: refused',
         all('only with --hybrid' in str(refused(**k)) for k in (dict(cpu_solver='x'), dict(cpu_share=0.5), dict(cpu_threads=2))))
    test('--hybrid with --python: refused', 'not with --python' in str(refused(hybrid=True, python=True)))
    test('--cpu-share outside 0 to 1: refused', 'from 0 to 1' in str(refused(hybrid=True, cpu_share=1.5)))


# ---------------------------------------------------------------- 2
def segwit(gpu, cpu, what):
    print(f'SegWit, both at once: {what}')
    amount = 100_000
    for lock, name in ((fixed_p2wsh(1, (58, 58) + (59,) * 8), 'two positions at 58 bytes'), (fixed_pins(2, 64), 'the lock with pins, level 64 at test limits'),
                       (p2wsh_tags.TagLock.level(72), 'the lock with tags, level 72 at its real lengths')):
        tx = Tx(2, 0); tx.inputs.append(Input('bb' * 32, 1)); tx.outputs.append((90_000, b'\x00\x14' + bytes(20)))
        trace = []
        with Spy() as spy:
            sol, fig = hybrid.search_p2wsh(lock, tx, amount, gpu, cpu, trace=trace)
        again = lock.try_tx(tx, amount)
        tx.inputs[0].witness = lock.witness(tx, amount, sol)
        good, why, _ = model.run(lock.script, tx.inputs[0].witness[:-1], tx, 0, amount, legacy=False)
        test(f'{name}: the solution passes try_tx and items_ok, and the model accepts the spend',
             bool(again) and lock.items_ok(tx, amount, sol) and lock.items_ok(tx, amount, again) and good,
             f'found by {fig["winner"]}; {why}')
        seqs = {s: [q for e in trace if e['solver'] == s for q in e['sequences']] for s in fig['tries_by']}
        g, c = (solver.build_name(p) for p in (gpu, cpu))
        seq = tx.inputs[0].sequence & 0x7fffffff
        test(f'{name}: disjoint sequence numbers, the odd ones to the GPU build and the even ones to the CPU build',
             all(q % 2 == 1 for q in seqs[g]) and all(q % 2 == 0 for q in seqs[c]) and len(set(seqs[g] + seqs[c])) == len(seqs[g] + seqs[c])
             and seq in seqs[fig['winner']] and fig['sequence'] == seq and [len(x['jobs']) for x in spy.calls] == [len(e['sequences']) for e in trace],
             f'{seqs}, found at {seq}')
        n, least, est = hybrid.not_counted(fig)
        wpath = gpu if fig['winner'] == g else cpu
        batch = solver.launch_tries(lock.owner_tries(), wpath, solver.CPU_FULL_BATCH if solver.is_cpu(wpath) else solver.FULL_LOAD_BATCH)
        k = [e for e in trace if e['solver'] == fig['winner']][-1]['sequences'].index(seq)
        won = k * solver.LOCKTIME_COUNT + min(solver.LOCKTIME_COUNT, -(-(tx.locktime - solver.LOCKTIME_START + 1) // batch) * batch)
        last = [x for x in spy.calls if x['run'].name == fig['winner']][-1]['run']
        test(f'{name}: the tries counted are those of runs that printed DONE and the launches up to the solution; the stopped runs are listed apart',
             fig['tries'] == sum(fig['tries_by'].values()) == sum(x['run'].done[0] for x in spy.calls if x['run'].done) + (0 if last.done else won)
             and fig['tries'] > 0 and n == len([x for x in spy.calls if not x['run'].done]) == len(fig['stopped']) and least >= 0,
             f'{fig["tries"]:,} counted; {n} stopped, at least {least:,}, estimate {est}')
        test(f'{name}: no solver process and no job file is left', spy.all_gone() and not job_files(), f'{len(spy.calls)} starts')
    lock = fixed_pins(2, 64)                                 # reports refused on the way must not start a solver again
    tx = Tx(2, 0); tx.inputs.append(Input('bc' * 32, 1)); tx.outputs.append((90_000, b'\x00\x14' + bytes(20)))
    real, turned, log = lock.items_ok, [], []

    def items_ok(t, a, sol):                                 # the first three solutions are refused, as a lock refuses
        if len(turned) < 3: turned.append((t.inputs[0].sequence, t.locktime)); return False
        return real(t, a, sol)
    lock.items_ok = items_ok
    try:
        with Spy() as spy:
            sol, fig = hybrid.search_p2wsh(lock, tx, amount, gpu, cpu, log=log.append)
    finally:
        del lock.items_ok
    test('three reports refused on the way: each solver is started once all the same, and the solution is a later report',
         len(turned) == 3 and sum('does not pass' in x for x in log) >= 3 and fig['runs'] == {g: 1, c: 1} and len(spy.calls) == 2
         and (tx.inputs[0].sequence, tx.locktime) not in turned and lock.items_ok(tx, amount, sol) and spy.all_gone() and not job_files(),
         f'{fig["runs"]}; {sum("does not pass" in x for x in log)} reports refused')


# ---------------------------------------------------------------- 3
def parts_fit(trace, spy):
    """The problems of a search's rounds: in each, the first run of each solver must cut every nonce's ranks into two
    parts that do not overlap and together are the round's range; a later run of a solver, after a report that did
    not pass, must stay inside its first; and the job files must say the same ranks."""
    bad, ranges, first = [], None, {}
    starts = [c for c in spy.calls if c['jobs'] and c['jobs'][0][0] == 8]
    notes = [e for e in trace if e['stage'] == 'subset']
    if [[(a, z - a) for _, a, z in e['parts']] for e in notes] != [[(s, n) for _, s, n in c['jobs']] for c in starts]:
        bad.append('the job files do not hold the ranks the search noted')
    for e in trace:
        if e['stage'] == 'subset':
            mine = first.setdefault(e['solver'], e['parts'])
            if mine is not e['parts'] and not all(any(i == k and a <= x and y <= z for i, a, z in mine) for k, x, y in e['parts']):
                bad.append(f'a later run of {e["solver"]} left its part')
        elif e['stage'] == 'result':
            for k, (lo, hi) in e['ranges'].items():
                cut = sorted((a, z) for parts in first.values() for i, a, z in parts if i == k)
                if not cut or cut[0][0] != lo or cut[-1][1] != hi or any(x[1] != y[0] for x, y in zip(cut, cut[1:])):
                    bad.append(f'component {e["component"]} at {k}: {cut} is not {lo} to {hi} cut in parts')
            first = {}
    return bad


def claims_hold(trace):
    """The problems of a search's results against Python alone: a nonce out of subsets must have no subset that passes
    among all of its ranks; a hit must pass, and be the lowest that passes of the range (a run that reports every
    hit) or of the part it was found in; ranks left to search must lie in the round's range."""
    bad, first, n = [], {}, dict(exhausted=0, hits=0, kept=0)
    for e in trace:
        if e['stage'] == 'subset': first.setdefault(e['solver'], e['parts'])
        if e['stage'] != 'result': continue
        for k in e['exhausted']:
            n['exhausted'] += 1
            if passing(e['comps'][k]): bad.append(f'component {e["component"]} at {k}: said out of subsets, {len(passing(e["comps"][k]))} pass')
        for k, r in e['hits'].items():
            n['hits'] += 1
            good, (lo, hi) = passing(e['comps'][k]), e['ranges'][k]
            if not e['all_hits']: lo, hi = next((a, z) for parts in first.values() for i, a, z in parts if i == k and a <= r < z)
            if r not in good or min(x for x in good if lo <= x < hi) != r: bad.append(f'component {e["component"]} at {k}: rank {r} is not the first that passes')
        for k, (a, z) in e['todo'].items():
            n['kept'] += 1
            lo, hi = e['ranges'][k]
            if not lo <= a < z <= hi or k in e['exhausted']: bad.append(f'component {e["component"]} at {k}: ranks kept outside the range')
        first = {}
    return bad, n


def legacy_real(gpu, cpu, what):
    print(f'Legacy, both at once: {what}')
    lock = fixed_legacy(4, (57,) * 4)
    for share in (0.5, 0.2):
        op, trace = funding(lock, int(share * 10)), []
        with Spy() as spy:
            seq, lt, sol, fig = hybrid.search_legacy(lock, op, OUTPUTS, gpu, cpu, log=None, cpu_share=share, trace=trace)
        good, why = accepted(lock, op, seq, lt, sol)
        test(f'level 124 sizes at D = 57, the CPU build on {share} of the ranks: the model accepts the scriptSig', good,
             f'{why}; {fig["nonce_tries"]:,} nonce and {sum(fig["subset_tries"]):,} subset tries counted, {len(fig["stopped"])} run(s) stopped')
        bad = parts_fit(trace, spy)
        seqs = {s: {e['sequence'] for e in trace if e['stage'] == 'nonce' and e['solver'] == s} for s in fig['starts']}
        test(f'share {share}: each job\'s ranks cut in two disjoint parts that cover it, and each solver at sequence numbers of its own',
             not bad and not set.intersection(*seqs.values()) and all(seqs.values()), '; '.join(bad[:2]) or str(seqs))
        cut = [e['parts'][0] for e in trace if e['stage'] == 'subset']
        test(f'share {share}: the GPU build takes the first {1 - share:.1f} of the ranks',
             all(abs((z - a) / lock.figures()['subsets'][i // 2] - (share if i % 2 else 1 - share)) < 1e-6 for i, (_, a, z) in enumerate(cut[:6])),
             str(cut[:2]))
        test(f'share {share}: the counted tries add up by solver, and every start is counted',
             fig['nonce_tries'] == sum(v[0] for v in fig['tries_by'].values()) and fig['subset_tries'] == [sum(v[i] for v in fig['tries_by'].values()) for i in (1, 2, 3)]
             and sum(fig['starts'].values()) == fig['runs'] == len(spy.calls))
        test(f'share {share}: no solver process and no job file is left', spy.all_gone() and not job_files())
    for sweep, n1, batch in ((False, 6, 4), (True, 6, 5), (None, 2, None)):
        lock = small_lock(5, n1)
        total, bad, fits, ok, left = dict(exhausted=0, hits=0, kept=0), [], [], True, True
        for k in range(6):
            op, trace = funding(lock, k), []
            with Spy() as spy:
                seq, lt, sol, fig = hybrid.search_legacy(lock, op, OUTPUTS, gpu, cpu, log=None, cpu_share=0.4, batch=batch, sweep=sweep, trace=trace)
            ok &= accepted(lock, op, seq, lt, sol)[0]
            b, n = claims_hold(trace)
            bad += b; fits += parts_fit(trace, spy)
            for x in total: total[x] += n[x]
            left &= spy.all_gone() and not job_files()
        mode = 'every hit of a run reported' if fig['sweep'] else 'a run stops at its first hit'
        test(f'small locks, a subset about {"6 times in 10" if n1 == 6 else "1 time in 4"}, {mode}: six scriptSigs accepted by the model',
             ok and (sweep is not None or fig['sweep']))
        test(f'{mode}: every nonce said out of subsets has none in Python, every hit is the first of its ranks that passes',
             not bad and total['exhausted'] > 0 and total['hits'] >= 18, f'{total}; ' + '; '.join(bad[:2]))
        test(f'{mode}: the parts are disjoint and cover each range; nothing is left running', not fits and left, '; '.join(fits[:2]))


# ---------------------------------------------------------------- 4 and 5
def scripted():
    print('a scripted program in each solver\'s place')
    if os.name != 'posix': return skip('the scripted solver', 'needs a POSIX system')
    g, c = Fake('fakegpu'), Fake('fake_cpu')
    lock = small_lock(6)
    op = funding(lock)
    pre = legacy._Pre(op, OUTPUTS)
    lt0, seq, share, made = 500_000_000, 0, 0.5, {}

    def comp(lt):
        if lt not in made: made[lt] = f4.Component(lock, 1, pre, pre.tail(seq, lt))
        return made[lt]

    def of(spy, fake):
        return [x for x in spy.calls if x['solver'] == os.path.basename(fake.path)]
    nonces = [(lt,) + h for lt in range(lt0, lt0 + 12_000) for h in [f4.nonce_hit(lock, pre, seq, lt)] if h]
    N = comp(lt0).subsets; mid = round(N * (1 - share))
    b = next(i for i in range(1, len(nonces)) if any(r < mid for r in passing(comp(nonces[i][0]))))
    (la, ja, ea), (lb, jb, eb) = nonces[b - 1], nonces[b]
    r, (j, e) = min((r, h) for r, h in passing(comp(lb)).items() if r < mid)
    ida, idb = (seq, la), (seq, lb)
    first = ['JOB 0', 'JOB 1', f'HIT r={r} j={j} e={e}']        # the GPU build's part of the first nonce has ended, then a hit

    # a hit for the second nonce while the other solver, which says nothing, is still on its part of the first
    g.play(dict(lines=[f'HIT b={la} j={ja} e={ea}', f'HIT b={lb} j={jb} e={eb}'], hang=True), dict(lines=first), dict(), dict())
    c.play(dict(hang=True), dict(hang=True), dict(), dict())
    trace, logs = [], []
    st = hybrid._Legacy(lock, op, OUTPUTS, g.path, c.path, logs.append, lt0, 2, share, False, trace)
    with Spy() as spy:
        try:
            st.search(); err = None
        except RuntimeError as x: err = str(x)
    res = [x for x in trace if x['stage'] == 'result']
    test('two nonces, a hit for the second from the GPU build while the CPU build is on the first: the first nonce is not out of '
         'subsets, and the CPU build\'s part of it is kept', len(res) >= 1 and res[0]['hits'] == {idb: r} and res[0]['todo'] == {ida: (mid, N)}
         and res[0]['exhausted'] == [], str({k: res[0][k] for k in ('hits', 'todo', 'exhausted')}) if res else 'no round')
    test('the second nonce then has no subset for component 2 (both parts ran to their end): said so',
         len(res) >= 2 and res[1]['component'] == 2 and res[1]['exhausted'] == [idb] and any('component 2 has no passing subset' in x for x in logs))
    cut = mid + round((N - mid) * (1 - share))
    test('the search then goes back to the first nonce and searches exactly the ranks that were kept, cut in two again',
         len(res) >= 3 and res[2]['component'] == 1 and res[2]['ranges'] == {ida: (mid, N)} and res[2]['exhausted'] == [ida]
         and [x['jobs'] for x in of(spy, g)[3:4]] == [[(8, mid, cut - mid)]] and [x['jobs'] for x in of(spy, c)[3:4]] == [[(8, cut, N - cut)]],
         f'{[x["jobs"] for x in of(spy, g)[3:4]]} {[x["jobs"] for x in of(spy, c)[3:4]]}')
    test('the nonces used up: two, the second at its hit and the first only once both parts of what was kept ran to their end',
         st.fig['nonces'] == 2 and st.fig['subset_tries'][0] == mid + r + 1 + N - mid and 'solver failed (3)' in str(err),
         f'{st.fig["nonces"]}, {st.fig["subset_tries"]}; {err}')
    kinds = sorted((x['stage'], x['solver'], x['at_least'], x['estimate']) for x in st.fig['stopped'] if x['stage'] != 'nonce' or x['counted'] == 0)
    test('the runs that were stopped are listed apart, with no tries made up for them: the CPU build\'s on the nonce and on component 1',
         kinds[:2] == [('nonce', 'fake_cpu', 0, None), ('subset 1', 'fake_cpu', 0, None)] and st.fig['nonce_tries'] == lb - lt0 + 1
         and hybrid.not_counted(st.fig)[1:] == (0, None), f'{kinds}; nonce tries {st.fig["nonce_tries"]}')
    test('no solver process and no job file is left', spy.all_gone() and len(spy.calls) == 10 and not job_files(), f'{len(spy.calls)} starts')

    def one_round(gplay, cplay, lts=None, all_hits=False, log=None):
        g.play(*gplay); c.play(*cplay)
        st = hybrid._Legacy(lock, op, OUTPUTS, g.path, c.path, log, lt0, 2, share, False, [])
        comps = [comp(lt) for lt in lts or (la, lb)]
        with Spy() as spy:
            try: return st, st.round(1, comps, [(0, x.subsets) for x in comps], [(seq, lt) for lt in lts or (la, lb)], all_hits), None, spy
            except BaseException as x: return st, None, x, spy

    st, got, err, spy = one_round([dict()], [dict()])
    test('both parts run to their end with no report: out of subsets, every rank counted',
         got == ({}, {}) and st.fig['subset_tries'][0] == 2 * N and not st.fig['stopped'], f'{got} {err}')
    st, got, err, spy = one_round([dict(done=2 * mid - 1)], [dict()])
    test('a part whose DONE is one try short of its ranks: an error, and nothing is said to be out of subsets',
         got is None and isinstance(err, RuntimeError) and 'nothing of it is taken as searched' in str(err), str(err))
    st, got, err, spy = one_round([dict()], [dict(done=None, code=3)])
    test('a part whose solver fails: an error', got is None and isinstance(err, RuntimeError) and 'solver failed (3)' in str(err), str(err))
    st, got, err, spy = one_round([dict(done=None)], [dict()])
    test('a part whose solver ends without DONE: an error', got is None and isinstance(err, RuntimeError), str(err))
    ll = next(lt for lt, _, _ in nonces if max(passing(comp(lt)), default=0) >= mid)
    late = max(passing(comp(ll)))
    t0 = time.time()
    st, got, err, spy = one_round([dict()], [dict(sleep=1.0, lines=['HIT r=%d j=%d e=%d' % ((late,) + passing(comp(ll))[late])])], lts=(ll,))
    test('one part at its end with no report, the other still running: the round waits for it, and takes its hit',
         got == ({0: (late, passing(comp(ll))[late][0])}, {}) and time.time() - t0 >= 1.0, f'{got} {err}')
    logs = []
    wrong = next(x for x in range(mid) if x not in passing(comp(la)))
    st, got, err, spy = one_round([dict(lines=[f'HIT r={wrong} j=0 e=1']), dict()], [dict()], log=logs.append)
    test('a report that does not pass in Python: skipped, the solver started again on the ranks after it, and those before it not searched twice',
         got == ({}, {}) and [x['jobs'] for x in of(spy, g)] == [[(8, 0, mid), (8, 0, mid)], [(8, wrong + 1, mid - wrong - 1), (8, 0, mid)]]
         and st.fig['subset_tries'][0] == 2 * N and any('does not pass in Python' in x for x in logs), f'{got} {err}')
    st, got, err, spy = one_round([dict(lines=[f'HIT r={N + 5} j=0 e=1'])], [dict()])
    test('a report outside the ranks of its job: an error', got is None and isinstance(err, RuntimeError), str(err))
    lines = ['JOB 0', 'JOB 1'] + [f'HIT r={x} j={h[0]} e={h[1]}' for x, h in sorted(passing(comp(lb)).items(), reverse=True) if x < mid]
    st, got, err, spy = one_round([dict(lines=lines)], [dict()], all_hits=True)
    test('a run that reports every hit: the lowest rank that passes is taken, whatever the order', got == ({1: (r, j)}, {}) and not st.fig['stopped'], f'{got} {err}')

    print('what is left after a search is cut short')
    for kind, exc in (('an exception', RuntimeError('injected')), ('an interrupt', KeyboardInterrupt())):
        with patch.object(f4.Component, 'hit', side_effect=exc):
            st, got, err, spy = one_round([dict(lines=first, hang=True)], [dict(hang=True)])
        test(f'{kind} while both solvers run: it reaches the caller, both solvers are gone and no job file is left',
             err is exc and len(spy.calls) == 2 and spy.all_gone() and not job_files(), repr(err))
    with patch.object(hybrid, 'STOP_WAIT', 0.3):
        st, got, err, spy = one_round([dict(sleep=0.6, lines=first)], [dict(hang=True, deaf=True)])
    slow = of(spy, c)[0]['run']
    test('a solver that does not stop when asked is killed after the wait', got is not None and got[0] == {1: (r, j)} and spy.all_gone()
         and slow.p.returncode == -signal.SIGKILL and not job_files(), f'exit {slow.p.returncode}')
    driver = ('import sys; sys.path.insert(0, sys.argv[1])\n'
              'from qsb2 import hybrid, p2wsh, solver\n'
              'from qsb2.tx import Tx, Input\n'
              'lock = p2wsh.Lock.generate(p2wsh.TEST_LIMITS)\n'
              'tx = Tx(2, 0); tx.inputs.append(Input("bb" * 32, 1)); tx.outputs.append((90_000, bytes(22)))\n'
              'with solver.signing_jobs(sys.argv[2]):\n'
              '    hybrid.search_p2wsh(lock, tx, 100_000, sys.argv[3], sys.argv[4])\n')
    for name, want in (('SIGTERM', (143,)), ('SIGHUP', (143,)), ('SIGINT', (-2, 1, 130))):
        if name == 'SIGINT' and signal.getsignal(signal.SIGINT) is not signal.default_int_handler:
            skip('SIGINT to the process', 'interrupts are ignored here'); continue
        g.play(dict(hang=True)); c.play(dict(hang=True))
        vault = os.path.join(tempfile.mkdtemp(dir=TMP), 'LOCK.json')
        p = subprocess.Popen([sys.executable, '-c', driver, ROOT, vault, g.path, c.path], env=ENV, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        end = time.time() + 30
        while time.time() < end and not (g.calls() and c.calls() and len(job_files(vault + '.jobs')) == 2): time.sleep(0.02)
        ran = bool(g.calls() and c.calls()) and not g.all_gone() and not c.all_gone() and len(job_files(vault + '.jobs')) == 2
        time.sleep(0.2)
        p.send_signal(getattr(signal, name))
        try: p.communicate(timeout=30)
        except subprocess.TimeoutExpired: p.kill(); p.communicate()
        end = time.time() + 5
        while time.time() < end and not (g.all_gone() and c.all_gone()): time.sleep(0.02)
        test(f'{name} to the process while both solvers run: it ends, both solvers are gone, the job files and their folder too',
             ran and p.returncode in want and g.all_gone() and c.all_gone() and not os.path.exists(vault + '.jobs'),
             f'ran {ran}, exit {p.returncode}, left {job_files(vault + ".jobs")}')


def cut_short(gpu, cpu):
    print('the real solvers, cut short')
    lock = fixed_p2wsh(1, (58, 58) + (59,) * 8)
    for kind, exc in (('an exception', RuntimeError('injected')), ('an interrupt', KeyboardInterrupt())):
        tx = Tx(2, 0); tx.inputs.append(Input('bb' * 32, 1)); tx.outputs.append((90_000, b'\x00\x14' + bytes(20)))
        err = None
        with Spy() as spy, patch.object(lock, 'try_tx', side_effect=exc):
            try: hybrid.search_p2wsh(lock, tx, 100_000, gpu, cpu)
            except BaseException as x: err = x
        test(f'SegWit, {kind} at the first report: it reaches the caller, both solvers are gone and no job file is left',
             err is exc and len(spy.calls) >= 2 and spy.all_gone() and not job_files(), f'{len(spy.calls)} starts, {err!r}')
    lock = fixed_legacy(4, (57,) * 4)
    for stage, name in ((f4, 'nonce_hit'), (f4.Component, 'hit')):
        err = None
        with Spy() as spy, patch.object(stage, name, side_effect=RuntimeError('injected')):
            try: hybrid.search_legacy(lock, funding(lock), OUTPUTS, gpu, cpu, log=None, cpu_share=0.5)
            except BaseException as x: err = x
        test(f'Legacy, an exception at the first report of {"component 0" if name == "nonce_hit" else "a subset component"}: both '
             'solvers are gone and no job file is left', str(err) == 'injected' and len(spy.calls) >= 2 and spy.all_gone() and not job_files(),
             f'{len(spy.calls)} starts, {err!r}')


# ---------------------------------------------------------------- 6
def single_unchanged():
    """The searches without --hybrid, on three fixed locks and transactions: the sequence number, locktime, solution
    and figures that the code before hybrid.py gave, with the CPU builds (their hits and their launches are the same
    for every CPU build). Nothing of hybrid.py may run in them."""
    print('without --hybrid: as before')
    found = [p for p in (os.path.join(solver.SOLVER_DIR, n) for n in hybrid.CPU_BUILDS) if os.path.exists(p)]
    locks = dict(p2wsh=fixed_p2wsh(1, (58, 58) + (59,) * 8), pins=fixed_pins(2, 64), legacy=fixed_legacy(3, (58,) * 4))
    prints = dict(p2wsh='ecdcb236918f0a22', pins='b2ded1827c3666aa', legacy='43b905aa28b07de3')
    if any(hashlib.sha256(locks[k].script).hexdigest()[:16] != v for k, v in prints.items()):
        return skip('the fixed locks', 'this Python draws other numbers from the same seed')
    want = dict(p2wsh=(2147483649, 505865631, [(75, 1), (61, -1), (27, 1), (15, -1), (4, -1), (78, -1), (34, -1), (31, 1), (17, 1), (64, 1)], 6029312),
                pins=(2147483649, 500000091, [(45, 1), (74, 1), (21, 1), (61, 1), (15, 1), (53, 1), (47, -1), (20, -1), (38, -1)], 2048),
                legacy=(0, 500000140, {'pick': [15, 35, 10, 27], 'subs': [[114, 191, 205, 206], [161, 202, 203, 204], [128, 198, 200, 201]]},
                        141, [2638, 40, 263], 1, 4, 1))
    with patch.object(hybrid, '_Run', side_effect=AssertionError('hybrid.py ran in a single search')):
        for path in found:
            name, got = os.path.basename(path), {}
            for k, v in (('p2wsh', 1), ('pins', 0)):
                tx = Tx(2, 0); tx.inputs.append(Input('bb' * 32 if v else 'bc' * 32, v)); tx.outputs.append((90_000, b'\x00\x14' + bytes(20)))
                sol, tries, _ = solver.search(locks[k], tx, 100_000, path)
                got[k] = (tx.inputs[0].sequence, tx.locktime, sol, tries)
            fund = Tx(2, 0); fund.inputs.append(Input('5e' * 32, 7)); fund.outputs = [(50_000, locks['legacy'].script)]
            seq, lt, sol, fig = f4.search(locks['legacy'], (fund.txid(), 0), OUTPUTS, path, log=None)
            got['legacy'] = (seq, lt, sol, fig['nonce_tries'], fig['subset_tries'], fig['nonces'], fig['runs'], fig['batch'])
            test(f'{name}: SegWit, two positions at 58 bytes: the sequence number, locktime, solution and tries of before', got['p2wsh'] == want['p2wsh'], str(got['p2wsh'][:2]))
            test(f'{name}: SegWit, the lock with pins: the same', got['pins'] == want['pins'], str(got['pins'][:2]))
            test(f'{name}: Legacy at D = 58: the nonce, the scalars, the subsets, the tries and the runs of before', got['legacy'] == want['legacy'], str(got['legacy'][:2]))
    lines = solver._command('x/search_cpu', ['a.qsbjob'], ['--max-hits', 1], 4096), solver._command('x/search', ['a.qsbjob'], ['--max-hits', 1, '--batch', 8], 4096)
    test('the command lines of a single search: a CPU build on every core, a GPU build with no thread count',
         lines == (['x/search_cpu', 'a.qsbjob', '--max-hits', '1', '--threads', str(os.cpu_count() or 1), '--batch', '4096'],
                   ['x/search', 'a.qsbjob', '--max-hits', '1', '--batch', '8']), str(lines))
    with hybrid._threads(3):
        inside = solver._command('x/search_cpu', [], [], 64)
    test('--cpu-threads holds for the hybrid search only', inside == ['x/search_cpu', '--threads', '3', '--batch', '64']
         and solver._command('x/search_cpu', [], [], 64)[2] == str(os.cpu_count() or 1))


# ---------------------------------------------------------------- 7
def measurements(gpu, cpu):
    print('both at once, measured')
    lock = fixed_legacy(4, (57,) * 4)
    make = hybrid._p2wsh_runs(fixed_pins(2, 64))
    if os.name == 'posix':
        g = Fake('fakegpu'); g.play(dict(sleep=1.5, done=1_000_000, seconds=1.5))
        with Spy() as spy:
            m = hybrid._both(g.path, cpu, make, 1_000_000, cpu_first=1 << 18, target=0.2)
        inside = [x['run'] for x in spy.calls[1:] if x['run'].done and x['run'].done_at <= spy.calls[0]['run'].done_at]
        test('a GPU build that runs 1.5 s: the CPU build\'s runs follow one another inside it, and only those that ended inside are counted',
             m['gpu'] == (1_000_000, 1.5) and m['cpu_runs'] == len(inside) >= 2 and m['cpu'][0] == sum(x.done[0] for x in inside)
             and len(spy.calls) == sum(m['starts'].values()) and 0 < m['covered'] <= 1.05, f'{m}')
        test('the run in flight at the end is stopped; no solver process and no job file is left', spy.all_gone() and not job_files()
             and (spy.calls[-1]['run'].stopped or spy.calls[-1]['run'].done_at > spy.calls[0]['run'].done_at))
        g.play(dict(done=1000, seconds=0.0))
        m = hybrid._both(g.path, cpu, make, 1000, cpu_first=1 << 18, target=0.2)
        test('a GPU build that ends at once: the CPU build is reported as not measured, not at a rate of its own', m['cpu'] is None and m['cpu_runs'] == 0, f'{m}')
    logs = []
    with patch.object(hybrid, 'CAL_TRIES', 1 << 20), patch.object(hybrid, 'CAL_SECONDS', 0.4):
        op = funding(lock, 9)
        seq, lt, sol, fig = hybrid.search_legacy(lock, op, OUTPUTS, gpu, cpu, log=logs.append)
    cal = fig['calibration']
    test('Legacy with no share given: both solvers are measured at once first, the share is their rates\', and it is logged as measured',
         accepted(lock, op, seq, lt, sol)[0] and fig['share_from'] == 'calibration' and cal and 0 <= cal['cpu_share'] <= 1
         and (not cal['cpu'] or abs(cal['cpu_share'] - hybrid._per_second(cal['cpu']) / (hybrid._per_second(cal['cpu']) + hybrid._per_second(cal['gpu']))) < 1e-9)
         and any('[measured]' in x and 'both at once on component 1' in x for x in logs) and cal['starts'][solver.build_name(gpu)] <= 2,
         next((x.strip() for x in logs if 'both at once' in x), str(cal))[:150])
    r = hybrid.rates_legacy(lock, gpu, cpu, tries={'nonce': 1 << 21, 'subset': 1 << 19})
    test('the legacy rates: each solver alone and both at once, for the nonce and each subset component',
         list(r) == ['nonce', 'subset 1', 'subset 2', 'subset 3'] and all(set(x['alone']) == {gpu, cpu} and x['both']['gpu'][0] >= 1 << 19 for x in r.values())
         and not job_files(), ', '.join(f'{k}: {v["both"]["cpu_runs"]} CPU run(s) inside' for k, v in r.items()))
    p = subprocess.run([sys.executable, '-m', 'qsb2', 'p2wsh', 'rate', '--hybrid', '--solver', gpu, '--cpu-solver', cpu, '--seconds', '1', '--cpu-threads', '2'],
                       cwd=ROOT, env=ENV, capture_output=True, text=True)
    out = p.stdout
    test('p2wsh rate --hybrid: each solver alone, each while the other runs, and their sum', p.returncode == 0 and '(2 threads)' in out
         and all(x in out for x in ('each alone', 'both at once', 'sum', 'times search_standin alone', 'of its rate alone', '[measured]', '[estimate')),
         (p.stderr.strip().splitlines() or out.splitlines() or [''])[-1][:120])
    p = subprocess.run([sys.executable, '-m', 'qsb2', 'legacy', 'rate', '--hybrid', '--cpu-solver', cpu], cwd=ROOT, env=ENV, capture_output=True, text=True)
    if not real_pair():
        test('rate --hybrid with no GPU build: an error that says what is missing', p.returncode != 0 and 'no GPU build' in p.stderr, p.stderr.strip()[-100:])


def command_line(gpu, cpu):
    print('spends through the command line')
    q = lambda *a: subprocess.run([sys.executable, '-m', 'qsb2'] + [str(x) for x in a], cwd=ROOT, env=ENV, capture_output=True, text=True)
    to = segwit_address('regtest', 0, bytes([1]) * 20)
    d = tempfile.mkdtemp(dir=TMP); L = os.path.join(d, 'LOCK.json')
    addr = q('p2wsh', 'new', L, '--network', 'regtest', '--test-limits', '--level', '64').stdout.split('fund once:')[1].strip()
    f = Tx(2, 0); f.inputs.append(Input('11' * 32, 0)); f.outputs.append((100_000, cli.script_of_address(addr, 'regtest')))
    F = os.path.join(d, 'FUND.hex'); open(F, 'w').write(f.serialize().hex() + '\n')
    r = q('p2wsh', 'spend', L, '--outpoint', f'{f.txid()}:0', '--amount', 100000, '--to', to, '--fee', 2000, '--funding', F,
          '--hybrid', '--solver', gpu, '--cpu-solver', cpu, '--cpu-threads', 2)
    test('p2wsh spend --hybrid: found, accepted by the model, written, recorded in the lock file, with no job file left',
         r.returncode == 0 and 'model: accepted' in r.stdout and 'at once' in r.stdout and 'tries counted' in r.stdout
         and json.load(open(L)).get('spent_by') and sorted(os.listdir(d)) == ['FUND.hex', 'LOCK.json', 'LOCK.json.signing.lock', 'LOCK.spend.hex'],
         (r.stderr.strip().splitlines() or [''])[-1][:120] or ' '.join(sorted(os.listdir(d))))
    d = tempfile.mkdtemp(dir=TMP); L = os.path.join(d, 'LOCK.json')
    q('legacy', 'new', L, '--network', 'regtest', '--level', '124', '--D', '57')
    lock = legacy_four.from_json(json.load(open(L)))
    f = Tx(2, 0); f.inputs.append(Input('22' * 32, 0)); f.outputs.append((2_000_000, lock.script))
    F = os.path.join(d, 'FUND.hex'); open(F, 'w').write(f.serialize().hex() + '\n')
    r = q('legacy', 'spend', L, '--funding', F, '--to', to, '--fee', 20000, '--cpu-share', 0.5)
    test('--cpu-share without --hybrid: refused before anything is searched, and the lock is not spent',
         r.returncode != 0 and 'only with --hybrid' in r.stderr and not json.load(open(L)).get('spent_by'), r.stderr.strip()[-80:])
    r = q('legacy', 'spend', L, '--funding', F, '--to', to, '--fee', 20000, '--hybrid', '--solver', gpu, '--cpu-solver', cpu, '--cpu-share', 0.5)
    test('legacy spend --hybrid --cpu-share 0.5: found, accepted by the model, written, with the counted and the uncounted tries told apart',
         r.returncode == 0 and 'model: accepted' in r.stdout and 'subset tries counted' in r.stdout and ('not counted:' in r.stdout or 'no run was stopped' in r.stdout)
         and sorted(os.listdir(d)) == ['FUND.hex', 'LOCK.json', 'LOCK.json.signing.lock', 'LOCK.spend.hex'],
         (r.stderr.strip().splitlines() or [''])[-1][:120] or ' '.join(sorted(os.listdir(d))))


def main():
    try:
        the_pair()
        got = builds()
        if not got:
            skip('the hybrid searches', 'no CPU build of the solver: run solver/build.sh')
        else:
            gpu, cpu = got
            stand = f'a copy of {os.path.basename(cpu)} in the GPU build\'s place'
            segwit(gpu, cpu, stand); legacy_real(gpu, cpu, stand)
            scripted(); cut_short(gpu, cpu); single_unchanged(); measurements(gpu, cpu); command_line(gpu, cpu)
            real = real_pair()
            if real:
                names = ' and '.join(os.path.basename(p) for p in real)
                segwit(*real, names); legacy_real(*real, names)
            else: skip('the searches on a real GPU build with a CPU build', 'no GPU build here')
        test('at the end: no job file is left in the folder all of them were written to', not job_files(), ' '.join(job_files()))
    finally:
        shutil.rmtree(TMP, ignore_errors=True)
    print(f'\n{len(failed)} failed, {len(skipped)} skipped')
    return 1 if failed else 0


if __name__ == '__main__':
    sys.exit(main())
