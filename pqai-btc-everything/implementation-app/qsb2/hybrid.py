"""Hybrid search: a GPU build and a CPU build of the solver at the same time, each on its own part of a search. Opt-in
(--hybrid, or a call of the functions below): without it nothing here runs, and solver.py and legacy_four_solver.py
search as they always did. docs/hybrid.md has the reasons and what is measured.

The two builds run as two processes of the solver in solver/, unchanged, on job files of the usual kinds. Python
reads their records as they are printed, checks every report with the checks the single search uses (Lock.try_tx and
items_ok; legacy_four_solver.nonce_hit and Component.hit), and stops the other solver when one report passes.

    P2WSH, mode 4    the GPU build takes the odd sequence numbers and the CPU build the even ones, each over all 2^29
                     locktimes; the first report that passes ends the search.
    legacy, mode 7   each build has its own sequence numbers (the GPU build 0, 2, 4, ..., the CPU build 1, 3, 5, ...)
                     and its own locktime cursor over 2^29 locktimes. A build stopped in the middle of a sequence number
                     goes on at its next one: where it was is not known, and nonces are not scarce.
    legacy, mode 8   the ranks of every job are cut in two: the GPU build takes the first 1 - cpu_share of them, the
                     CPU build the rest. A component at a nonce is out of subsets only when both parts ran to the end
                     with no report that passes; ranks not known to be searched stay with their nonce.

What a solver did is known exactly only from what it printed: a hit's place, and the DONE of a run that ended by
itself. A solver that is stopped prints no DONE. Its tries are then not counted: the figures hold them apart, as a
lower bound (the last progress line it wrote) and an estimate (a rate times the time it ran).

While the two solvers run, a stop asked of this process ends it as an exit does (solver._stop_as_exit), and on every
way out both solvers are stopped and the job files, which hold secrets, are removed. As in solver.py, those signal
handlers must never be set while the Python search forks its worker processes; nothing here starts that search.
"""
import math
import os
import queue
import re
import subprocess
import tempfile
import threading
import time
from contextlib import contextmanager

from . import check, legacy, legacy_four_solver as f4, solver as sv
from .legacy import LOCKTIME_COUNT, LOCKTIME_START
from .tx import SEQ_NO_RELATIVE, Input, Tx

GPU_BUILDS = ('search_metal', 'search')                              # the first that is built is taken
CPU_BUILDS = ('search_armsha_cpu', 'search_shani_cpu', 'search_cpu')
STOP_WAIT = 5.0                      # seconds a solver that was asked to stop is waited for before it is killed
POLL = 0.2                           # seconds between two looks at the solvers while none of them prints
ALL_HITS = 1 << 30                   # --max-hits of a run that reports every hit
SWEEP_BELOW = 0.5                    # component 1 reports every hit of a run over several nonces when fewer nonces
                                     # than this, in proportion, have a subset for it (level 140; docs/hybrid.md)
SWEEP_HITS = 1024                    # and never for a lock with more hits than this a nonce: every one is a record
ROUND_JOBS = 256                     # the job files the solver takes at once
MOST_JOBS = 200                      # the job files of one run of a measurement, as solver.rate takes
CAL_TRIES = 1 << 23                  # ranks of the GPU build's run in the calibration, at least
CAL_SECONDS = 1.0                    # about how long that run is to last; a run of under a quarter of it is made again
REFINE_SECONDS = 0.5                 # a round whose two parts both took this long in the solver sets the share again
_PROGRESS = re.compile(r'searched ([0-9.]+) M at ([0-9.]+) M/s')


def pair(gpu=None, cpu=None):
    """(the GPU build, the CPU build) of a hybrid search: those named, else search_metal or search, and
    search_armsha_cpu, search_shani_cpu or search_cpu, as built in solver/. Each must be there; the GPU build is
    whatever build's name does not end in _cpu, since that is how the two kinds of command line are told apart."""
    def built(names):
        for name in names:
            path = check.binary_in(sv.SOLVER_DIR, name)
            if path: return path
    g, c = gpu or built(GPU_BUILDS), cpu or built(CPU_BUILDS)
    if not g:
        raise SystemExit('hybrid: no GPU build of the solver in solver/ (search_metal, or search with CUDA): build it with '
                         'solver/build.sh, or name one with --solver')
    if not c:
        raise SystemExit('hybrid: no CPU build of the solver in solver/ (search_armsha_cpu, search_shani_cpu or search_cpu): '
                         'build it with solver/build.sh, or name one with --cpu-solver')
    for path in (g, c):
        if not os.path.exists(path): raise SystemExit(f'hybrid: no solver at {path}')
    if sv.is_cpu(g): raise SystemExit(f'hybrid: {g} is a CPU build: --solver names the GPU build, --cpu-solver the CPU build')
    if not sv.is_cpu(c): raise SystemExit(f'hybrid: {c} is not a CPU build (its name does not end in _cpu)')
    return g, c


@contextmanager
def _threads(n):
    """The threads of the CPU build for the time of a call: n, or one a core."""
    token = sv._cpu_threads.set(n)
    try: yield
    finally: sv._cpu_threads.reset(token)


# ---------------------------------------------------------------- two solvers at once
class _Run:
    """One start of a solver: its job files, its process, and two threads that read what it prints. The records on
    stdout go to `events` as (run, words, time read), then (run, None, time) once the process has ended and all of
    its stderr is read. `done`: (tries, seconds) of its DONE record, None while it has printed none; `progress`:
    (a lower bound of its tries, its rate) from its last progress line on stderr; `loop_at`: when it wrote that its
    search starts."""

    def __init__(self, solver, jobs, args, cpu_batch, events):
        self.solver, self.name = solver, sv.build_name(solver)
        self.files, self.threads, self.p = [], [], None
        self.job, self.done, self.done_at, self.reports = 0, None, None, 0
        self.err, self.loop_at, self.progress = [], None, None
        self.stopped, self.stop_at, self.ended = False, None, False
        try:
            for b in jobs:
                with tempfile.NamedTemporaryFile(dir=sv._job_dir.get(), suffix='.qsbjob', delete=False) as f:
                    self.files.append(f.name)
                    f.write(b)
            self.t0 = time.monotonic()
            self.p = subprocess.Popen(sv._command(solver, self.files, args, cpu_batch), stdout=subprocess.PIPE,
                                      stderr=subprocess.PIPE, text=True)
            for target, a in ((self._read_err, ()), (self._read_out, (events,))):
                t = threading.Thread(target=target, args=a, daemon=True)
                t.start(); self.threads.append(t)
        except BaseException:
            self.stop()
            raise

    def _read_err(self):
        for line in self.p.stderr:
            line = line.rstrip('\n')
            if self.loop_at is None and line.startswith('search,'): self.loop_at = time.monotonic()
            m = _PROGRESS.search(line)
            if m:           # written with one decimal, so the count is cut by more than its rounding: never above the truth
                self.progress = (max(0, int(float(m[1]) * 1e6) - 60_000), float(m[2]) * 1e6)
            self.err.append(line); del self.err[:-40]

    def _read_out(self, events):
        try:
            for line in self.p.stdout:
                w = line.split()
                if not w: continue
                at = time.monotonic()
                if w[0] == 'DONE':
                    d = dict(x.split('=') for x in w[1:])
                    self.done, self.done_at = (int(d['searched']), float(d['seconds'])), at
                elif w[0] == 'HIT': self.reports += 1
                events.put((self, w, at))
        finally:
            self.p.wait()
            self.threads[0].join()
            events.put((self, None, time.monotonic()))

    def stop(self, grace=0.0):
        """Ends the solver if it still runs, after `grace` seconds in which it may end by itself: terminate, wait, then
        kill. Joins the readers and removes the job files, whatever happened before. May be called again."""
        p = self.p
        try:
            if p is not None:
                if grace and p.poll() is None:
                    try: p.wait(grace)
                    except subprocess.TimeoutExpired: pass
                if p.poll() is None:
                    self.stopped, self.stop_at = True, time.monotonic()
                    p.terminate()
                    try: p.wait(STOP_WAIT)
                    except subprocess.TimeoutExpired:
                        p.kill(); p.wait()
                for t in self.threads: t.join()             # they end with the pipes, which end with the process
                p.stdout.close(); p.stderr.close()
        finally:
            failed = None
            while self.files:
                try: os.unlink(self.files[-1])
                except FileNotFoundError: pass
                except OSError as e: failed = failed or e
                self.files.pop()
            if failed: raise failed


class _Runs:
    """The solver runs of one step of a hybrid search, and the one queue their records arrive in."""

    def __init__(self):
        self.events, self.live = queue.Queue(), []

    def start(self, solver, jobs, args, cpu_batch):
        run = _Run(solver, jobs, args, cpu_batch, self.events)
        self.live.append(run)
        return run

    def next(self, wait=True):
        """(run, the fields of its next HIT record, time read), or (run, None, time) when a run has ended; the records
        of each run in the order it printed them. The JOB records are kept on the run (run.job), and DONE by its
        reader (run.done). Without `wait`, None when nothing has arrived."""
        while True:
            try:
                run, rec, at = self.events.get(timeout=POLL) if wait else self.events.get_nowait()
            except queue.Empty:
                if not wait: return None
                if all(r.ended for r in self.live): raise RuntimeError('hybrid: no solver is running, and none reported an end')
                continue
            if run not in self.live: continue                # a record of a run that was stopped since
            if rec is None:
                run.ended = True
                return run, None, at
            if rec[0] == 'JOB': run.job = int(rec[1])
            elif rec[0] == 'HIT': return run, dict(w.split('=') for w in rec[1:]), at

    def retire(self, run, grace=0.0):
        """Ends a run (_Run.stop) and takes it off the list. A solver that ended by itself with an error is an error
        here, as in solver._run_jobs; one that was stopped is not."""
        run.stop(grace)
        self.live.remove(run)
        if not run.stopped and run.p.returncode != 0:
            raise RuntimeError(f'solver failed ({run.p.returncode}): {" | ".join(run.err[-3:]).strip()}')
        return run

    def close(self):
        """Stops every run still listed and removes its job files, the others too when one of them fails."""
        first = None
        while self.live:
            run = self.live.pop()
            try: run.stop()
            except BaseException as e:
                first = first or e
                try: run.stop()                              # a stop asked of this process while it was stopping
                except BaseException: pass
        if first: raise first


@contextmanager
def _solvers():
    """The runs of one step. On every way out, also an exception, a stop asked of this process (SIGTERM, SIGHUP) or an
    interrupt, no solver is left running and no job file is left."""
    runs = _Runs()
    with sv._stop_as_exit():
        try: yield runs
        finally: runs.close()


def _unreported(run, stage, counted=0, rate=None):
    """What is known of the tries of a run that was stopped before its DONE: `at_least`, from its last progress line
    (the solver writes one every 5 s), and `estimate`, the rate of that line, or else `rate`, times the seconds
    between the start of its search and its stop. `counted`: those of its tries the exact figures already hold, up to
    its last hit. None for an estimate when no rate is known."""
    loop = max(0.0, (run.stop_at or time.monotonic()) - run.loop_at) if run.loop_at else 0.0
    at_least, r = run.progress or (0, None)
    if run.done: at_least, r, loop = run.done[0], run.done[0] / max(run.done[1], 5e-3), run.done[1]    # it had ended
    r = r or rate
    return dict(stage=stage, solver=run.name, seconds=round(loop, 2), counted=counted, at_least=at_least,
                estimate=max(at_least, int(r * loop)) if r else None)


def not_counted(fig):
    """(runs, at least, estimate) over the runs of a search that were stopped before their DONE: the tries they made
    beyond those the exact figures hold, as a lower bound and as an estimate. The estimate is None when a run has
    none."""
    rows = fig['stopped']
    est = None if any(x['estimate'] is None for x in rows) else sum(max(0, x['estimate'] - x['counted']) for x in rows)
    return len(rows), sum(max(0, x['at_least'] - x['counted']) for x in rows), est


# ---------------------------------------------------------------- the P2WSH lock, mode 4
class _Side:
    """One of the two solvers of a search: 0 the GPU build, 1 the CPU build."""

    def __init__(self, solver, stream):
        self.solver, self.name, self.stream, self.cpu = solver, sv.build_name(solver), stream, sv.is_cpu(solver)
        self.run = None


def search_p2wsh(lock, tx, amount, gpu, cpu, log=None, cpu_threads=None, trace=None):
    """The signer's search of solver.search on two solvers at once: the GPU build over the sequence numbers 1, 3, 5,
    ..., the CPU build over 2, 4, 6, ..., a job each over 2^29 locktimes, in runs sized as solver.search sizes them
    for each build. Every hit is checked in Python, as it comes; the first that passes ends the search and both
    solvers are stopped. A report that does not pass ends nothing: its solver goes on to the locktimes after it, in
    the same run. With --max-hits 1 that solver ended at each such report and was started again on its next sequence
    numbers, a start of the GPU build for every report refused. Sets the sequence number and locktime on tx; returns
    (solution, figures).

    figures: `tries`, exact, by solver in `tries_by`: the tries of the runs that printed DONE, and of the run with
    the solution every launch up to the one that holds it, as its solver would have counted had it stopped there;
    `stopped`, the runs cut short, with what is known of their tries beyond those (_unreported); `winner`; `seconds`,
    of the whole search."""
    expected = lock.owner_tries()
    t0 = time.time()
    sides = [_Side(gpu, 0), _Side(cpu, 1)]
    for s in sides:
        s.group = 1 if s.cpu else max(1, min(sv.JOBS_A_RUN, math.ceil(4 * expected / sv.LOCKTIME_COUNT)))
        s.batch = sv.launch_tries(expected, s.solver, sv.CPU_FULL_BATCH if s.cpu else sv.FULL_LOAD_BATCH)
        s.args = ['--max-hits', ALL_HITS] + ([] if s.cpu else ['--batch', s.batch])
        s.k = s.tries = s.runs = 0; s.seconds = 0.0
    stopped = []

    def start(runs, s):
        s.seqs = [1 + s.stream + 2 * (s.k + i) for i in range(s.group)]; s.k += s.group
        jobs = []
        for seq in s.seqs:
            tx.inputs[0].sequence = SEQ_NO_RELATIVE | seq
            jobs.append(sv.job(lock, tx, amount))
        if trace is not None: trace.append(dict(stage='p2wsh', solver=s.name, sequences=list(s.seqs)))
        s.run = runs.start(s.solver, jobs, s.args, s.batch); s.runs += 1

    def end(runs, s, counted=0, at=None):
        """Ends the run of s. counted: the tries of it that are known without its DONE, up to the launch with the
        solution read at time `at`."""
        run = runs.retire(s.run); s.run = None
        if run.done: s.tries += run.done[0]; s.seconds += run.done[1]
        else:
            stopped.append(_unreported(run, 'p2wsh', counted, rate=s.tries / s.seconds if s.seconds > 0.05 else None))
            s.tries += counted
            if counted and run.loop_at is not None: s.seconds += max(0.0, at - run.loop_at)

    with _threads(cpu_threads), _solvers() as runs:
        for s in sides: start(runs, s)
        while True:
            run, hit, at = runs.next()
            s = next(x for x in sides if x.run is run)
            if hit is None:                                  # the run ended with no hit that passes: the next one
                end(runs, s); start(runs, s)
                continue
            seq, lt = s.seqs[run.job], int(hit['b'])
            tx.inputs[0].sequence = SEQ_NO_RELATIVE | seq; tx.locktime = lt
            sol = lock.try_tx(tx, amount)
            if sol and lock.items_ok(tx, amount, sol): break
            if log: log(f'  {s.name}: a report at sequence {seq}, locktime {lt} that does not pass in Python: skipped')
        won = run.job * sv.LOCKTIME_COUNT + min(sv.LOCKTIME_COUNT, -(-(lt - sv.LOCKTIME_START + 1) // s.batch) * s.batch)
        for x in sides:                                      # both at once: the jobs before the solution's whole, and its
            if x is not s: end(runs, x)                      # own launches up to the one that holds it
        end(runs, s, won, at)
    fig = dict(hybrid=True, solvers=[gpu, cpu], winner=s.name, sequence=seq, tries=sum(x.tries for x in sides),
               tries_by={x.name: x.tries for x in sides}, solver_seconds={x.name: x.seconds for x in sides},
               runs={x.name: x.runs for x in sides}, seconds=time.time() - t0, stopped=stopped)
    return sol, fig


# ---------------------------------------------------------------- the legacy lock, modes 7 and 8
def _sweep_launch(solver, p):
    """The tries of a launch of a run that reports every hit: this build's most, but few enough that a launch stays
    far under the 256 hits the solver keeps of one (16 expected, at a chance p a try)."""
    most = f4.CPU_BATCH if sv.is_cpu(solver) else f4.GPU_BATCH
    return max(sv.MIN_LAUNCH, min(most, 1 << int(math.log2(max(1.0, 16 / p)))))


class _Legacy:
    """The state of one hybrid search of the legacy lock (search_legacy)."""

    def __init__(self, lock, outpoint, outputs, gpu, cpu, log, locktime, batch, cpu_share, sweep, trace):
        self.lock, self.log, self.trace = lock, log, trace
        self.pre = legacy._Pre(outpoint, outputs)
        self.sides = [_Side(gpu, 0), _Side(cpu, 1)]
        self.batch = batch or f4.nonce_batch(lock)
        self.share, self.auto = cpu_share, cpu_share is None
        f = lock.figures()
        many = max(p * m for p, m in zip(lock.chances()[1:3], f['subsets']))     # hits a nonce, components 1 and 2
        if sweep and many > SWEEP_HITS:
            raise ValueError(f'sweep reports every hit of a component, and this lock has about {many:,.0f} a nonce')
        self.sweep = f['theta'][0] < SWEEP_BELOW and many <= SWEEP_HITS if sweep is None else bool(sweep)
        self.lt_start, self.lt_end = locktime, locktime + LOCKTIME_COUNT
        for s in self.sides: s.seq, s.lt0 = s.stream, locktime
        names = [s.name for s in self.sides]
        self.fig = dict(hybrid=True, solvers=[gpu, cpu], solver=' + '.join(names), batch=self.batch, cpu_share=cpu_share,
                        share_from='given' if cpu_share is not None else 'calibration', calibration=None, sweep=self.sweep,
                        nonce_tries=0, subset_tries=[0, 0, 0], tries_by={n: [0, 0, 0, 0] for n in names}, nonces=0, runs=0,
                        starts={n: 0 for n in names}, seconds=0.0, stage_seconds=[0.0, 0.0, 0.0, 0.0], stopped=[])
        self.known = {}                                      # (solver, component): [tries, seconds] of its runs that printed DONE

    # ---- figures
    def _count(self, s, i, n):
        if i: self.fig['subset_tries'][i - 1] += n
        else: self.fig['nonce_tries'] += n
        self.fig['tries_by'][s.name][i] += n

    def _start(self, runs, s, jobs, args, batch):
        s.run = runs.start(s.solver, jobs, args, batch)
        self.fig['runs'] += 1; self.fig['starts'][s.name] += 1

    def _end(self, runs, s, i, grace=0.0, counted=0, read=None):
        """Ends the run of s at component i (0: the nonce) and returns it. A run that printed no DONE goes to the
        figures' `stopped`, with `counted`, those of its tries the exact figures hold, and for its estimate the rate
        of this solver's earlier runs at this component. So does a run that printed DONE when `read` says of it that
        not all of its records were read here: its tries are then not counted either."""
        run = runs.retire(s.run, grace); s.run = None
        seen = self.known.setdefault((s.name, i), [0, 0.0])
        if not run.done or read and not read(run):
            self.fig['stopped'].append(_unreported(run, f'subset {i}' if i else 'nonce', counted,
                                                   seen[0] / seen[1] if seen[1] > 0.05 else None))
        if run.done: seen[0] += run.done[0]; seen[1] += run.done[1]
        return run

    def _note(self, **entry):
        if self.trace is not None: self.trace.append(entry)

    # ---- component 0
    def nonces(self, want):
        """At least `want` nonces (sequence, locktime, scalar) that pass component 0, checked in Python: each solver at
        its own sequence number from its own locktime cursor, until the two have reported that many together. A run that
        ends by itself, at its hits or at the end of the locktimes, is counted as legacy_four_solver.search counts it.
        A run that is stopped is counted up to its last hit, which is exact, and its solver goes on at its next
        sequence number."""
        lock, pre, found, t0 = self.lock, self.pre, [], time.time()
        p0 = lock.chances()[0]

        def start(runs, s):
            b = f4._launch(s.solver, want / p0)
            s.last, s.reports = None, 0
            self._note(stage='nonce', solver=s.name, sequence=s.seq, start=s.lt0, count=self.lt_end - s.lt0)
            self._start(runs, s, [f4.nonce_job(lock, pre, s.seq, s.lt0, self.lt_end - s.lt0)], f4._args(s.solver, want, b), b)

        def end(runs, s):
            upto = s.last + 1 - s.lt0 if s.last is not None else 0
            run = self._end(runs, s, 0, counted=upto, read=lambda run: run.reports == s.reports)
            whole = bool(run.done) and run.reports == s.reports              # it ended by itself, and every hit was read here
            if whole and s.reports >= want:                  # at its hits: on from the last of them
                self._count(s, 0, upto); s.lt0 = s.last + 1
            elif whole and run.done[0] == self.lt_end - s.lt0:  # at the end of this sequence number's locktimes
                self._count(s, 0, run.done[0]); s.lt0 = self.lt_end
            else:                                            # where it was is not known: this sequence number is left
                self._count(s, 0, upto); s.lt0 = self.lt_end
            if s.lt0 >= self.lt_end: s.seq, s.lt0 = s.seq + 2, self.lt_start

        with _solvers() as runs:
            for s in self.sides: start(runs, s)
            while True:
                got = runs.next(wait=len(found) < want)      # then what has arrived by now, without waiting
                if got is None: break
                run, hit, _ = got
                s = next(x for x in self.sides if x.run is run)
                if hit is None:
                    end(runs, s)
                    if len(found) < want: start(runs, s)
                    continue
                lt, j, e = int(hit['b']), int(hit['j']), int(hit['e'])
                s.last = lt; s.reports += 1
                if f4.nonce_hit(lock, pre, s.seq, lt) == (j, e): found.append((s.seq, lt, j))
                elif self.log: self.log(f'  {s.name}: a report at locktime {lt} that does not pass in Python: skipped')
            for s in self.sides:
                if s.run: end(runs, s)
        self.fig['stage_seconds'][0] += time.time() - t0
        return found

    # ---- components 1, 2 and 3
    def round(self, i, comps, ranges, ids, all_hits):
        """Component i over comps[k] at the ranks ranges[k] = (lo, hi), k in order: the GPU build takes the first
        1 - cpu_share of each range, the CPU build the rest, each in one run over all of its parts. Returns (hits,
        todo). hits: {k: (rank, scalar)}, checked in Python. todo: {k: (lo, hi)}, the ranks of comps[k] that are not
        known to be searched; a k in neither is out of subsets: both of its parts ran to their end with no report that
        passes.

        Without all_hits a run stops at its first hit (--max-hits 1), as legacy_four_solver._first_subset has it,
        and the first hit that passes ends the round: the other solver is stopped, and since it prints nothing of
        where it was, all of its parts stay in todo. hits then has one entry or none. With all_hits both runs report
        every hit and run to their end, so nothing is stopped and todo is empty; hits has the lowest rank that passes
        of every k that has one.

        A part counts as searched to its end only when its solver's run ended by itself and its DONE names every try
        of the run; otherwise that is an error. The tries counted are exact: each part up to its hit or its end."""
        lock, t0 = self.lock, time.time()
        p = lock.chances()[i]
        hits, winner = {}, None
        for s in self.sides: s.todo = []
        for k, (lo, hi) in enumerate(ranges):
            mid = min(hi, max(lo, lo + round((hi - lo) * (1 - self.share))))
            if mid > lo: self.sides[0].todo.append((k, lo, mid))
            if hi > mid: self.sides[1].todo.append((k, mid, hi))

        def start(runs, s):
            s.plan, s.hit_at = list(s.todo), None
            if not s.plan: return
            b = _sweep_launch(s.solver, p) if all_hits else f4._launch(s.solver, 1 / p)
            self._note(stage='subset', component=i, all_hits=all_hits, solver=s.name, parts=[(ids[k], a, z) for k, a, z in s.plan])
            self._start(runs, s, [f4.subset_job(comps[k], a, z - a) for k, a, z in s.plan], f4._args(s.solver, ALL_HITS if all_hits else 1, b), b)

        def whole(s, run):
            """Whether this run of s went through every rank of its plan and reported nothing: its DONE says so."""
            return bool(run.done) and not run.reports and run.done[0] == sum(z - a for _, a, z in s.plan)

        def end(runs, s):                                    # the run of s ended by itself, and all it printed was read
            run = self._end(runs, s, i)
            if s.hit_at is not None: return                  # counted at its hit, where its plan was cut
            if not (whole(s, run) or all_hits and run.done and run.done[0] == sum(z - a for _, a, z in s.plan)):
                raise RuntimeError(f'{s.name} ended a run over {sum(z - a for _, a, z in s.plan):,} ranks of component {i} '
                                   f'{"with DONE after " + format(run.done[0], ",") if run.done else "with no DONE"}'
                                   f'{" and a report outside its ranks" if run.reports and not all_hits else ""}: '
                                   'nothing of it is taken as searched')
            self._count(s, i, run.done[0]); s.todo, s.ran = [], run.done

        with _solvers() as runs:
            for s in self.sides: s.ran = None; start(runs, s)
            while any(s.run for s in self.sides):
                run, hit, _ = runs.next()
                s = next(x for x in self.sides if x.run is run)
                if hit is None:
                    end(runs, s)
                    if s.todo: start(runs, s)                # after a report that did not pass: the rest of its parts
                    continue
                k, a, z = s.plan[run.job]
                r, j, e = int(hit['r']), int(hit['j']), int(hit['e'])
                good = a <= r < z and comps[k].hit(comps[k].unrank(r)) == (j, e)
                if good and (k not in hits or r < hits[k][0]): hits[k] = (r, j)
                if not good and self.log: self.log(f'  {s.name}, component {i}: a report at rank {r} that does not pass in Python: skipped')
                if all_hits or s.hit_at is not None or not a <= r < z: continue
                s.hit_at = (k, r)                            # exact: its parts before this one, and this one up to the hit
                s.counted = sum(y - x for _, x, y in s.plan[:run.job]) + r - a + 1
                self._count(s, i, s.counted)
                s.todo = ([(k, r + 1, z)] if r + 1 < z else []) + s.plan[run.job + 1:]
                if good:
                    winner = s
                    break
            for s in self.sides:                             # a hit passed: the other solver is stopped at once
                if not s.run or s is winner: continue
                if s.hit_at is not None: self._end(runs, s, i, counted=s.counted)       # ending after a report that did not pass
                elif whole(s, self._end(runs, s, i, read=lambda run: whole(s, run))):   # it had just run to its end
                    self._count(s, i, sum(z - a for _, a, z in s.plan)); s.todo = []
            if winner and winner.run: self._end(runs, winner, i, grace=STOP_WAIT, counted=winner.counted)    # it ends by itself
        todo = {}
        for s in self.sides:
            for k, a, z in s.todo:
                if k in hits: continue                       # the nonce of the hit: used now, whatever of it is left
                todo[k] = (min(a, todo[k][0]), max(z, todo[k][1])) if k in todo else (a, z)
        self.fig['stage_seconds'][i] += time.time() - t0
        self._note(stage='result', component=i, all_hits=all_hits, hits={ids[k]: v[0] for k, v in hits.items()},
                   todo={ids[k]: v for k, v in todo.items()},
                   exhausted=[ids[k] for k in range(len(comps)) if k not in hits and k not in todo],
                   ranges=dict(zip(ids, ranges)), comps=dict(zip(ids, comps)), winner=winner and winner.name)
        g, c = self.sides
        if self.auto and not winner and g.ran and c.ran and min(g.ran[1], c.ran[1]) >= REFINE_SECONDS:
            rg, rc = g.ran[0] / g.ran[1], c.ran[0] / c.ran[1]
            self.share = rc / (rg + rc)
            self.fig['cpu_share'] = self.share
            if self.log: self.log(f'  hybrid: both parts of component {i} ran to their end, {g.name} at {rg:,.0f} and {c.name} at '
                                  f'{rc:,.0f} ranks a second [measured]: the CPU build now takes {self.share:.3f} of the ranks')
        return hits, todo

    def later(self, cands):
        """Components 2 and 3 for the nonces that have a subset of component 1, each among the entries left: the first
        nonce with all three, or None. A round over one nonce stops at its first hit; component 2 over several nonces
        reports every hit, so that each of them is known to have a subset or none; component 3 ends the search at its
        first hit."""
        lock, pre = self.lock, self.pre
        for i in (2, 3):
            comps = [f4.Component(lock, i, pre, c['tail'], c['taken']) for c in cands]
            hits, _ = self.round(i, comps, [(0, x.subsets) for x in comps], [c['id'] for c in cands],
                                 all_hits=i == 2 and len(cands) > 1)
            if self.log and len(hits) < len(cands) and (i == 2 or not hits):
                none = 'this nonce' if len(cands) == 1 else f'{len(cands) - len(hits)} of {len(cands)} nonces'
                self.log(f'  component {i} has no passing subset at {none}: the next one')
            left = []
            for k in sorted(hits):
                c, sub = cands[k], comps[k].subset(comps[k].unrank(hits[k][0]))
                c['pick'].append(hits[k][1]); c['subs'].append(sub); c['taken'] = c['taken'] | set(sub)
                left.append(c)
            cands = left
            if not cands: return None
        return cands[0]

    def search(self):
        lock, pre, fig, log = self.lock, self.pre, self.fig, self.log
        t0, pending = time.time(), []                        # a nonce: [sequence, locktime, scalar, lo, hi], the ranks of
        while True:                                          # component 1 still to search, hi None for all of them
            if not pending: pending = [list(n) + [0, None] for n in self.nonces(self.batch)]
            group = pending[:ROUND_JOBS]
            comps = [f4.Component(lock, 1, pre, pre.tail(sq, lt)) for sq, lt, _, _, _ in group]
            ids = [(sq, lt) for sq, lt, _, _, _ in group]
            ranges = [(lo, comp.subsets if hi is None else hi) for (_, _, _, lo, hi), comp in zip(group, comps)]
            hits, todo = self.round(1, comps, ranges, ids, all_hits=self.sweep and len(group) > 1)
            for k, (lo, hi) in todo.items(): group[k][3:] = [lo, hi]
            pending = [n for k, n in enumerate(group) if k in todo] + pending[len(group):]       # not out of subsets: kept
            fig['nonces'] += len(group) - len(todo)
            if not hits: continue
            cands = []
            for k in sorted(hits):
                sq, lt, j0 = group[k][:3]
                sub = comps[k].subset(comps[k].unrank(hits[k][0]))
                cands.append(dict(id=ids[k], nonce=(sq, lt), tail=comps[k].tail, pick=[j0, hits[k][1]], subs=[sub], taken=set(sub)))
            c = self.later(cands)
            if c:
                fig['seconds'] = time.time() - t0
                return c['nonce'][0], c['nonce'][1], dict(pick=c['pick'], subs=c['subs']), fig


def search_legacy(lock, outpoint, outputs, gpu, cpu, log=print, locktime=500_000_000, batch=None, cpu_share=None,
                  cpu_threads=None, sweep=None, trace=None):
    """The search of legacy_four_solver.search on two solvers at once. Component 0: each solver at locktimes of its
    own, until the two have found `batch` nonces together (legacy_four_solver.nonce_batch). Components 1, 2 and 3:
    the ranks of each job cut between the two at `cpu_share`, the part of them the CPU build takes (_Legacy.round);
    when a component is out of subsets at a nonce, the next nonce. Every report is checked in Python. Returns
    (sequence, locktime, sol, figures), sol as Lock.script_sig takes it.

    cpu_share: from 0 to 1; None measures both solvers at once on component 1 first (calibrate), logs what it found,
    and sets the share again from every later round whose two parts both ran to their end (the DONE records of both:
    exact rates, with the other solver running).

    sweep: whether component 1, over several nonces, reports every hit of every nonce and runs to the end, where the
    single search stops at the first hit and starts the solver again after it. None: only when fewer than half of the
    nonces have a subset for component 1, as at level 140. Without it a hit stops the other solver, whose parts of
    the nonces before the hit then stay to be searched: they are not out of subsets.

    figures: nonce_tries and subset_tries count exactly, each part up to its hit or its end, by solver in tries_by.
    The tries of runs that were stopped before their DONE are not in them: `stopped` lists those runs with a lower
    bound and an estimate each (not_counted adds them up). nonces: those used up, with a subset of component 1 or
    with none; starts: how often each solver was started."""
    for path in (gpu, cpu):
        if not os.path.exists(path): raise SystemExit(f'hybrid: no solver at {path}')
    if cpu_share is not None and not 0 <= cpu_share <= 1: raise ValueError('cpu_share is a part of the ranks: from 0 to 1')
    with _threads(cpu_threads):
        st = _Legacy(lock, outpoint, outputs, gpu, cpu, log, locktime, batch, cpu_share, sweep, trace)
        if st.auto:
            cal = calibrate(lock, st.pre, gpu, cpu, locktime, log)
            st.share = st.fig['cpu_share'] = cal['cpu_share']
            st.fig['calibration'] = cal
            for s, done in zip(st.sides, (cal['gpu'], cal['cpu'])):
                st.fig['starts'][s.name] += cal['starts'][s.name]
                for i in (1, 2, 3): st.known[(s.name, i)] = list(done or (0, 0.0))       # a rate for the estimates
            st.fig['runs'] += sum(cal['starts'].values())
        return st.search()


# ---------------------------------------------------------------- both at once, measured
def _both(gpu, cpu, make, n_gpu, cpu_first, target):
    """One run of the GPU build over n_gpu tries, and runs of the CPU build one after another for as long as it lasts:
    the first starts when the GPU build writes that its search starts, each next one when the one before ends, and the
    one in flight when the GPU build ends is stopped and left out. make(solver, n): (jobs, arguments, tries of a CPU
    launch) of a run of n tries. A CPU run starts at cpu_first tries and grows until it lasts about `target` seconds.

    Every figure is from a DONE record: `gpu`, (tries, seconds) of the GPU build's run, during which a run of the CPU
    build was in flight but for the moments between two of them; `cpu`, the sum over the CPU build's runs that ended
    before the GPU build's did, each of which ran whole beside it, or None if none did; `cpu_runs`, how many;
    `covered`, their seconds as a part of the GPU build's; `gpu_start`, the seconds from the GPU build's start to the
    start of its search."""
    inside, n, starts = [], cpu_first, {sv.build_name(gpu): 1, sv.build_name(cpu): 0}
    with _solvers() as runs:
        g = runs.start(gpu, *make(gpu, n_gpu))
        while g.loop_at is None and g.p.poll() is None: time.sleep(0.002)
        c = runs.start(cpu, *make(cpu, n)); starts[c.name] += 1
        while True:
            run, hit, _ = runs.next()
            if hit is not None: continue                     # a measurement: the hits are not used
            if run is g: break
            runs.retire(c)
            inside.append(c)
            if c.done[1] < target / 2: n = int(n * min(16, max(2, target / max(c.done[1], 1e-3))))
            c = runs.start(cpu, *make(cpu, n)); starts[c.name] += 1
        runs.retire(g)
        if not g.done: raise RuntimeError(f'{g.name} ended its run with no DONE')
        runs.retire(c)
    inside = [x.done for x in inside if x.done_at <= g.done_at] + ([c.done] if c.done and c.done_at <= g.done_at else [])
    secs = sum(s for _, s in inside)
    return dict(gpu=g.done, cpu=(sum(t for t, _ in inside), secs) if secs > 0 else None, cpu_runs=len(inside),
                covered=secs / g.done[1] if g.done[1] > 0 else 0.0, gpu_start=g.loop_at - g.t0 if g.loop_at else None,
                starts=starts)


def _per_second(done):
    return done[0] / max(done[1], 5e-3) if done else 0.0     # the solver writes its seconds with two decimals


def _subset_runs(comp, gpu_batch, cpu_batch):
    """make of _both for mode 8: all of a component's ranks, as often as n takes."""
    def make(solver, n):
        reps = min(-(-n // comp.subsets), MOST_JOBS)
        b = cpu_batch if sv.is_cpu(solver) else gpu_batch
        return [f4.subset_job(comp, 0, comp.subsets)] * reps, f4._args(solver, ALL_HITS, b) + ['--limit', min(n, reps * comp.subsets)], b
    return make


def _nonce_runs(lock, pre, locktime=LOCKTIME_START):
    """make of _both for mode 7: every locktime of a sequence number, and of as many more sequence numbers as n takes."""
    def make(solver, n):
        k = min(-(-n // LOCKTIME_COUNT), MOST_JOBS)
        return ([f4.nonce_job(lock, pre, i, locktime, LOCKTIME_COUNT) for i in range(k)],
                f4._args(solver, ALL_HITS) + ['--limit', min(n, k * LOCKTIME_COUNT)], f4.CPU_BATCH)
    return make


def _p2wsh_runs(lock):
    """make of _both for mode 4, at the transaction, the launch sizes and the hit limit of solver.rate."""
    tx = Tx(2, 0); tx.inputs.append(Input('ab' * 32, 0)); tx.outputs.append((45_000, b'\x00\x14' + bytes(20)))

    def make(solver, n):
        k, jobs = min(-(-n // sv.LOCKTIME_COUNT), MOST_JOBS), []
        for i in range(k):
            tx.inputs[0].sequence = SEQ_NO_RELATIVE | (i + 1)
            jobs.append(sv.job(lock, tx, 50_000))
        args = ['--max-hits', ALL_HITS, '--limit', min(n, k * sv.LOCKTIME_COUNT)]
        return jobs, args + ([] if sv.is_cpu(solver) else ['--batch', sv.FULL_LOAD_BATCH]), 1 << 20
    return make


def calibrate(lock, pre, gpu, cpu, locktime=500_000_000, log=None):
    """The share of a subset component's ranks for the CPU build, from both solvers measured at once (_both) on
    component 1 of this lock, at the launch sizes of the search: its rate over the sum of the two. The GPU build
    runs once, over CAL_TRIES ranks or four launches; a run of under a quarter of CAL_SECONDS in the solver, or one
    in which no run of the CPU build ended, is made once more, sized for CAL_SECONDS. So the GPU build starts once
    or twice. Returns the figures of _both, with `cpu_share`."""
    comp = f4.Component(lock, 1, pre, pre.tail(0, locktime))
    p = lock.chances()[1]
    bg, bc = f4._launch(gpu, 1 / p), f4._launch(cpu, 1 / p)
    make, most = _subset_runs(comp, bg, bc), MOST_JOBS * comp.subsets
    n, starts = min(most, max(CAL_TRIES, 4 * bg)), {}
    for again in (True, False):
        m = _both(gpu, cpu, make, n, cpu_first=max(1 << 17, 2 * bc), target=CAL_SECONDS / 4)
        for name, k in m['starts'].items(): starts[name] = starts.get(name, 0) + k
        if not again or n >= most or (m['cpu'] and m['gpu'][1] >= CAL_SECONDS / 4): break
        n = min(most, int(n * min(64, max(2, CAL_SECONDS / max(m['gpu'][1], 1e-3)))))
    rg, rc = _per_second(m['gpu']), _per_second(m['cpu'])
    m.update(cpu_share=rc / (rg + rc) if rg + rc else 0.0, starts=starts)
    if log:
        g, c = sv.build_name(gpu), sv.build_name(cpu)
        if m['cpu']:
            log(f'  hybrid, both at once on component 1 [measured]: {g} {rg:,.0f} ranks a second ({m["gpu"][0]:,} in '
                f'{m["gpu"][1]:.2f} s), {c} {rc:,.0f} ({m["cpu"][0]:,} in {m["cpu"][1]:.2f} s over {m["cpu_runs"]} run(s) '
                f'inside it); the CPU build takes {m["cpu_share"]:.3f} of each component\'s ranks')
        else:
            log(f'  hybrid: no run of {c} ended inside the run of {g} ({m["gpu"][0]:,} ranks in {m["gpu"][1]:.2f} s): '
                'the CPU build takes no ranks, only nonces. --cpu-share sets its part')
    return m


def rate_p2wsh(lock, gpu, cpu, seconds=4.0, cpu_threads=None):
    """The P2WSH search's rates on this machine, each solver alone (solver.rate) and then both at once (_both, the GPU
    build over the tries its rate alone makes in `seconds`). {'p2wsh': dict(alone={path: (tries, seconds)},
    both=...)}."""
    with _threads(cpu_threads):
        alone = {s: sv.rate(lock, s, seconds) for s in (gpu, cpu)}
        n = max(1 << 20, int(_per_second(alone[gpu]) * seconds))
        both = _both(gpu, cpu, _p2wsh_runs(lock), n, cpu_first=1 << 20, target=min(0.5, seconds / 8))
    return {'p2wsh': dict(alone=alone, both=both)}


def rates_legacy(lock, gpu, cpu, tries=None, seconds=None, cpu_threads=None):
    """The legacy search's rates on this machine, for the nonce and for each subset component: each solver alone
    (legacy_four_solver.rates, with its `tries` and `seconds`) and then both at once (_both), the GPU build over the
    tries of its run alone, at the transaction and the components of legacy_four_solver.rates. {'nonce': dict(alone=
    {path: (tries, seconds)}, both=...), 'subset 1': ..., ...}."""
    with _threads(cpu_threads):
        alone = {s: f4.rates(lock, s, tries, seconds) for s in (gpu, cpu)}
        fund = Tx(2, 0); fund.inputs.append(Input('ab' * 32, 0)); fund.outputs = [(50_000, lock.script)]
        pre = legacy._Pre((fund.txid(), 0), [(45_000, b'\x00\x14' + bytes(20))])
        tl = pre.tail(7, 500_000_000)
        out = {}
        for i, name in enumerate(('nonce', 'subset 1', 'subset 2', 'subset 3')):
            if i: make = _subset_runs(f4.Component(lock, i, pre, tl, set(range(1, 1 + sum(lock.t[:i - 1])))), f4.GPU_BATCH, f4.CPU_BATCH)
            else: make = _nonce_runs(lock, pre)
            window = max(alone[gpu][name][1], 0.05)
            out[name] = dict(alone={s: alone[s][name] for s in (gpu, cpu)},
                             both=_both(gpu, cpu, make, max(1 << 16, alone[gpu][name][0]), cpu_first=f4.CPU_BATCH * 4,
                                        target=min(0.5, window / 8)))
    return out
