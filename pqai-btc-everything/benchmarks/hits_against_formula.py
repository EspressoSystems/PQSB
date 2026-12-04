"""The signer's expected tries, PinLock.owner_tries, against counted solutions, with the nonces a spend really uses
(locktime and sequence number).

    python3 hits_against_formula.py APP LEVEL LOCKS SEQUENCES [--locktimes 29] [--batch 20] [--solver PATH] [--out FILE.json]

For each of LOCKS new locks of LEVEL at its real lengths: SEQUENCES sequence numbers of 2^LOCKTIMES locktimes each
are searched whole, one run of the solver each (--max-hits 2^30, so the search does not stop at a hit; the
solver keeps at most MAX_HITS = 256 reports of one launch (solver/shared.h), so the launch, 2^BATCH tries, has to be
small enough for the level: the run stops if a job reports more than 64 a launch on average), and every report of the solver is checked in
Python as `p2wsh spend` checks it: Lock.try_tx with the level's cutoff (a solution the signer would publish), and once
more with no cutoff (a solution whose pins can be met, whatever it leaves a forger). Calls the repository's code
unchanged.
"""
import argparse, json, math, os, sys, time
ap = argparse.ArgumentParser()
ap.add_argument('app'); ap.add_argument('level', type=int); ap.add_argument('locks', type=int); ap.add_argument('sequences', type=int)
ap.add_argument('--solver'); ap.add_argument('--out'); ap.add_argument('--locktimes', type=int, default=29); ap.add_argument('--batch', type=int, default=20)
ap.add_argument('--test', action='store_true', help='every position at 59 bytes: the layout, its pins and cutoff, at lengths a search meets often')
a = ap.parse_args()
sys.path.insert(0, a.app)
from qsb2 import p2wsh_pins, solver
from qsb2.tx import Tx, Input, SEQ_NO_RELATIVE

path = a.solver or solver.default_solver()
args = ['--max-hits', 1 << 30] + ([] if solver.is_cpu(path) else ['--batch', 1 << a.batch])
rows = []
for n in range(a.locks):
    lock = p2wsh_pins.PinLock.level(a.level, test=a.test)
    tx = Tx(2, 0); tx.inputs.append(Input(os.urandom(32).hex(), 0)); tx.outputs.append((45_000, b'\x00\x14' + os.urandom(20)))
    tries = secs = 0; reports = kept = any_ = 0; t = time.time()
    for seq in range(1, a.sequences + 1):
        tx.inputs[0].sequence = SEQ_NO_RELATIVE | seq
        lines = solver._run(path, [solver.job(lock, tx, 50_000, count=1 << a.locktimes)], args, cpu_batch=1 << a.batch)
        hits = [int(dict(w.split('=') for w in l[1:])['b']) for l in lines if l and l[0] == 'HIT']
        if len(hits) > 64 * max(1, (1 << a.locktimes) >> a.batch): raise SystemExit('more than 64 reports a launch: take a smaller --batch')
        for l in lines:
            if l and l[0] == 'DONE':
                d = dict(w.split('=') for w in l[1:]); tries += int(d['searched']); secs += float(d['seconds'])
        for lt in hits:
            reports += 1; tx.locktime = lt
            cutoff = lock.cutoff
            if lock.try_tx(tx, 50_000): kept += 1; any_ += 1
            else:
                lock.cutoff = 1 << 62
                if lock.try_tx(tx, 50_000): any_ += 1
                lock.cutoff = cutoff
    rows.append(dict(tries=tries, solver_seconds=round(secs, 2), reports=reports, pins_met=any_, kept=kept))
    print(f'lock {n + 1}: {tries:,} tries in {secs:.1f} s; {reports:,} reports, {any_:,} with the pins met, {kept:,} within the cutoff'
          f'  (Python {time.time() - t:.0f} s)', flush=True)
lock = p2wsh_pins.PinLock.level(a.level, test=a.test)
T = sum(r['tries'] for r in rows); K = sum(r['kept'] for r in rows); A = sum(r['pins_met'] for r in rows)
exp_kept = T / lock.owner_tries(); exp_any = T / lock.owner_tries(kept=1.0)
out = dict(level=a.level, test_lengths=a.test, solver=os.path.basename(path), when=time.strftime('%Y-%m-%d %H:%M:%S %z'), locks=rows, tries=T,
           kept=K, pins_met=A, expected_kept=exp_kept, expected_pins_met=exp_any,
           KEPT=p2wsh_pins.KEPT[(lock.n, lock.h, lock.k)])
print(f'level {a.level}{" at test lengths" if a.test else ""}: {lock.n} commitments, {lock.h} positions, {lock.k} pins, cutoff {lock.cutoff}; {a.locks} locks, {T:,} tries (2^{math.log2(T):.2f}) with {os.path.basename(path)}')
print(f'  solutions with the pins met:   {A:,} counted, {exp_any:,.1f} expected (owner_tries(kept=1)): ratio {A / exp_any:.4f}')
print(f'  solutions within the cutoff:   {K:,} counted, {exp_kept:,.1f} expected (owner_tries()):       ratio {K / exp_kept:.4f}')
if A: print(f'  kept: {K / A:.4f} counted, {out["KEPT"]} in KEPT; one standard deviation of the count {1 / math.sqrt(max(K, 1)):.4f} of it')
if K: print(f'  tries a solution: 2^{math.log2(T / K):.2f} counted, 2^{math.log2(lock.owner_tries()):.2f} expected')
if a.out: json.dump(out, open(a.out, 'w'), indent=1)
