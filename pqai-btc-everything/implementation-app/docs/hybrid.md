# Hybrid search: a GPU build and a CPU build at once

`--hybrid` runs two builds of the solver of `solver/` at the same time, a GPU build and a CPU build, each on its own
part of a search, and takes the first report that passes the Python checks. It is opt-in: without the flag every
command searches as before, in the same order, with the same output and figures. The driver is `qsb2/hybrid.py`;
nothing in `solver/` is changed, and the two builds read the usual job files of modes 4, 7 and 8. Marks:
**[measured]** ran on the machine named; **[estimate]** is computed from measured rates.

The code was written and tested on a Linux machine with 4 x86 cores and no GPU, where a copy of a CPU build under
another name stood in for the GPU build. That shows that the search is right and that the bookkeeping holds. Whether
hybrid is faster was then measured on a MacBook M3, `search_metal` with `search_armsha_cpu`, in
[`benchmarks/macbook-m3-hybrid.md`](../../benchmarks/macbook-m3-hybrid.md) **[measured there]**:

* **SegWit: faster.** On the lock with tags at level 80, 141 million tries a second with both at once, 2.48 times
  `search_metal` alone (57.1 million) and 1.66 times `search_armsha_cpu` alone (85.0 million); each build keeps 98 to
  101% of its rate alone. On the lock with pins 120 million, 2.2 times the GPU build alone, the same over 180 s. The
  default 8 CPU threads did better than 7 or 4.
* **Legacy: the rates say faster, the spends at level 124 do not show it.** Both at once make 1.8 to 2.0 times the
  GPU build's rate on the nonce and the subsets. Five spends at level 124 with `--hybrid` took a median of 14.1 s
  against 14.4 s without it, with the GPU build started 5 to 16 times a search: the short rounds named in "What may go
  wrong on a Mac" below. Level 132 and up, where the rounds are long, were not run.

No other machine and no CUDA build has been measured with `--hybrid`.

## Why

On Apple silicon the GPU build is not far ahead of the CPU build. On the M3 of
[`bench-macbook-metal.md`](bench-macbook-metal.md) `search_metal` is about 3.5 times `search_armsha_cpu` on the nonce
and 2.7 times on the subsets **[measured there]**; on other machines the two are reported closer still. While
`search_metal` waits for a launch, its host thread sleeps and the CPU cores are idle. If the two builds did not slow
each other, both at once would do the sum of their rates: 1 + 1/x times the GPU build alone when the GPU build is x
times the CPU build, so 1.29 times at x = 3.5, 1.37 times at 2.7, 1.63 times at 1.6 **[estimate: an upper bound]**.
They do share one machine (memory, power, heat, and the cores the Metal host thread needs), so the true figure is
lower, and it has to be measured: `rate --hybrid` does that. Since `sha256_armv8.h` was written out, the CPU build on
that M3 is ahead of `search_metal` on SegWit (85.0 against 57.1 million on the lock with tags) and level with it on
the nonce, so the sum is about twice either one **[measured: the benchmark above]**.

## The commands

| command | flags |
|---|---|
| `p2wsh spend`, `p2wsh demo`, `p2wsh rate` | `--hybrid [--solver GPU] [--cpu-solver CPU] [--cpu-threads N]` |
| `legacy spend`, `legacy demo` | the same, and `--cpu-share X` |
| `legacy rate` | `--hybrid [--solver GPU] [--cpu-solver CPU] [--cpu-threads N] [--quick \| --seconds S]` |

* `--hybrid` pairs the GPU build in `solver/` (`search_metal`, else `search`) with the best CPU build there
  (`search_armsha_cpu`, else `search_shani_cpu`, else `search_cpu`). With it `--solver` names the GPU build and
  `--cpu-solver` the CPU build. A missing build, a CPU build named as the GPU build, or the reverse, ends the command
  with a message that says which. A build is a CPU build when its name ends in `_cpu`: that is how `qsb2/solver.py`
  tells the two kinds of command line apart.
* `--cpu-threads N`: the threads of the CPU build. By default one a core (`os.cpu_count()`), as without `--hybrid`.
* `--cpu-share X`, from 0 to 1: the part of each subset component's ranks the CPU build takes. By default it is
  measured at the start of the search and logged.
* `--cpu-solver`, `--cpu-threads` and `--cpu-share` without `--hybrid` are refused, as is `--hybrid` with `--python`.
* `p2wsh demo` now takes `--solver`, as the other commands do.

In Python: `hybrid.pair(gpu=None, cpu=None)` gives the two paths; `hybrid.search_p2wsh(lock, tx, amount, gpu, cpu)`
returns `(solution, figures)`; `hybrid.search_legacy(lock, outpoint, outputs, gpu, cpu, cpu_share=None)` returns
`(sequence, locktime, solution, figures)`; `hybrid.rate_p2wsh`, `hybrid.rates_legacy` and `hybrid.calibrate` measure;
`hybrid.not_counted(figures)` adds up what the exact figures leave out.

## How the work is split

Each solver is a process of its own. Python reads the records of both as they are printed, and checks every report
with the checks of the single search: `Lock.try_tx` and `Lock.items_ok` for the P2WSH lock,
`legacy_four_solver.nonce_hit` and `Component.hit` for the legacy lock. A report that does not pass is logged and
skipped. The spend is built from the solution as before, and `spend` and `demo` check it as before.

**SegWit PQSB, mode 4.** A job is one sequence number over all 2^29 locktimes. The GPU build takes the sequence numbers
1, 3, 5, ..., the CPU build 2, 4, 6, ..., each in runs sized as `solver.search` sizes them for that build. The first
report that passes ends the search. A report that does not pass ends nothing: each solver reports every hit
(`--max-hits 2^30`) and goes on to the locktimes after it in the same run. Stopped at its first report, as the single
search of this branch still is, a solver was started again for every report the lock refused: about 0.9 times a
spend of the lock with pins **[measured: 20 spends at level 72 with `search_shani_cpu`, 1.85 starts a spend]**, and
each start of `search_metal` without Xcode compiles its kernels. No two jobs share a try, and nothing is ever said
to be exhausted.

**Legacy PQSB, the nonce, mode 7.** A job is a range of sequence numbers at one locktime. Each solver has its own
locktimes, the GPU build the start (500,000,000) and every second one after it, the CPU build those between, and its
own sequence cursor. The two report nonces until they have the batch between them. A run that ends by itself moves its
cursor as the single search does. A run that is stopped moves its solver to its next locktime.

Why locktimes and not two halves of one locktime's sequence numbers: a stopped solver prints nothing of where it was,
so a cursor inside a shared range could only be guessed, and a guess either searches tries twice or passes some over.
With a stream each, the two can never meet, each cursor is exact, and what is given up at a stop is the rest of one
locktime, of which there are as many as anyone needs: a nonce at one locktime is as good as at another. The cost is
that the spend's locktime may be the start plus one or more where the single search would still be at the start.

**Legacy PQSB, the subsets, mode 8.** A job is a range of ranks of one component at one nonce. Every range is cut in
two: the GPU build takes the first 1 - `cpu_share` of its ranks, the CPU build the rest. Each solver gets all of its
parts of a round in one run, so the GPU build starts once a round, as it does in the single search; Metal without
Xcode compiles its kernels at each start. A round is one of two kinds.

* *First hit* (`--max-hits 1`, as the single search). The first report that passes ends the round and the other
  solver is stopped. The winner's parts before its hit are searched to their end. Everything else of the round that
  is not known to be searched stays with its nonce as a range of ranks, and the search comes back to it if the nonce
  of the hit has no subset for a later component. The stopped solver's parts are searched again from their start then:
  where it was is not known.
* *Every hit* (`--max-hits` at 2^30). Both solvers report every hit and run to their end, so no solver is stopped and
  nothing is left over; the lowest rank that passes is taken for each nonce. Used for component 1 over several nonces
  when fewer than half of the nonces have a subset for it, and for component 2 over several nonces. That is level 140,
  where 2.7% of the nonces have a subset of component 1 and a batch has 256 of them **[estimate: `Lock.figures()`]**:
  a first hit there would come every few seconds **[estimate]**, sooner than the solver's progress lines, and each
  would stop the other solver with nothing known of its work. It is not used for a lock with more than 1,024 expected hits a nonce,
  since every hit is a record to read.

A component at a nonce is *out of subsets* only when both of its parts ran to their end with no report that passes,
and "ran to its end" is taken only from a run that ended by itself with a `DONE` whose count is every rank of the run.
A `DONE` that is short, a run that ends without one, or a report outside the ranks of its job is an error; nothing is
taken as searched from it. The stderr lines of a solver are never used for this.

**The share.** With no `--cpu-share`, the search first runs both solvers at once on component 1 of the lock (see
"Both at once" below) and takes the CPU build's rate over the sum. That costs one start of the GPU build, or two when
the first run was too short to measure, and about a second in the solver. The share is set again from every later
round in which both parts ran to their end for at least 0.5 s each: their `DONE` records are exact rates with the
other solver running. A given `--cpu-share` is never changed. A share that is off costs time only: the part that ends
first leaves its solver idle until the other part ends.

## Stopping and what is left behind

A solver that is stopped is sent SIGTERM, waited for up to 5 s, then killed. For the P2WSH lock both are stopped at
the solution. In a first-hit round of the legacy lock the winner has stopped at its hit and ends by itself; it gets
the same 5 s before the same treatment. The job files hold the lock's secrets and are removed when their run
ends, on every path: a normal end, an exception, KeyboardInterrupt, and SIGTERM or SIGHUP sent to the Python process,
which `solver._stop_as_exit` turns into an exit as in the single search. No solver is left running on any of them.
The warning of `qsb2/solver.py` holds here too: those signal handlers must not be set while the Python search forks
its workers, and nothing in `hybrid.py` starts that search. SIGKILL of the Python process leaves both solvers and
their files behind, as it leaves the one of the single search.

## The figures

A solver says what it did in two places only: the place of a hit, and the `DONE` of a run that ended by itself. A
solver that is stopped prints no `DONE`.

* **Counted, exact.** `tries` (P2WSH) and `nonce_tries`, `subset_tries` (legacy), by solver in `tries_by`. For the
  P2WSH lock: the runs that printed `DONE`, and of the run with the solution every launch up to the one that holds it,
  which is what its solver would have counted had it stopped there. For the legacy lock: each part up to its hit or
  its end, as the single search counts.
* **Not counted.** The tries of a run that was stopped before its `DONE`, beyond its last hit. They are in no counted
  figure. `stopped` lists each such run with `at_least`, a lower bound from its last progress line (the solver writes
  one every 5 s, so often 0), and `estimate`, a rate times the time its search ran, or None when no rate is known.
  The command prints them on a line of their own, marked `[lower bound]` and `[estimate]`.

So the counted tries of a hybrid search are fewer than the tries made, and by how much is only estimated. Compare two
hybrid runs, or a hybrid run with a single one, by the clock (`seconds`), not by counted tries. The legacy figures'
`seconds` and `stage_seconds` are by the clock in Python and include the solvers' starts; the single search's
`solver_seconds` are from the solver's own `DONE` records and do not.

`starts` has how often each solver was started, the calibration included; `cpu_share` and `share_from` the share in
use at the end and whether it was given or measured; `calibration` the measurement itself.

## Both at once: how `rate --hybrid` measures

`p2wsh rate --hybrid` and `legacy rate --hybrid` print, for each search (mode 4; the nonce and the three subset
components):

1. each solver alone, as `rate --solver` measures it;
2. each solver while the other runs;
3. the sum of 2, as a multiple of the GPU build alone and of the faster of the two alone;
4. the seconds the GPU build took from its start to the start of its search.

For 2 the GPU build makes one run of a fixed number of tries (`--limit`). When it writes that its search starts, the
CPU build starts on the same kind of job, and runs again and again until the GPU build's run ends. The GPU build's
rate is its `DONE`. The CPU build's rate is the sum of the `DONE` records of its runs that ended before the GPU
build's did; the run in flight at the end is stopped and left out. Every figure is from a `DONE`: none is estimated.

Two things to know when reading them. The GPU build is alone for the moments between two runs of the CPU build; the
line gives the CPU runs' seconds as a part of the GPU run's, and a part well under 100% means the GPU build's rate
"at once" is flattered. And a build's first launch can be slower than the rest (Metal builds its pipeline at the
first launch, after the line that the search starts), which a short window weighs heavily: use `--seconds`.

Then the expected time to sign at every level at the sums of the rates **[estimate]**; the solvers' starts are not in
it. `legacy rate --hybrid` also prints the share of the ranks each subset component's rates imply.

## What is checked, and where

`python3 tests/hybrid.py`, 0 failed on the Linux machine above with `search_cpu` and `search_shani_cpu` and the
stand-in **[measured]**. It needs no GPU; on a machine with a real pair it also runs the searches on that pair.

* A hybrid P2WSH search, with and without pins: the solution passes `try_tx` and `items_ok`; the two solvers' sequence
  numbers are disjoint.
* A hybrid legacy search at small sizes, in both kinds of round: the model accepts the scriptSig; the parts of every
  job are disjoint and cover its range; every nonce said to be out of subsets has none (brute force in Python).
* With scripted solvers: a hit for a later nonce while the other solver is still on an earlier one leaves that nonce's
  ranks to be searched, and they are searched later, exactly once; a short `DONE`, a failing solver and a run with no
  `DONE` are errors; nothing is made up for a stopped run.
* After a normal end, an injected exception, KeyboardInterrupt, SIGTERM, SIGHUP and SIGINT: no solver process and no
  job file is left. A solver that ignores SIGTERM is killed.
* Without `--hybrid`: the solutions of three fixed locks and transactions are those of the code before this change,
  try for try.

Not checked here: any rate; `search_metal` and `search` (CUDA) under this driver; the demos with `--hybrid`, which
need a node. `legacy rate --hybrid` and `p2wsh rate --hybrid` ran here by hand on the stand-in; their numbers on a
shared 4-core machine with one CPU build against another mean nothing and are not given.

## Measuring it on a Mac

From `implementation-app/`, on mains, low power mode off, nothing else running. Nothing below sends anything to a
network; the demos use a local regtest node.

```sh
sh solver/build.sh                     # search_metal, search_armsha_cpu, search_cpu
python3 tests/run.py                   # as before: 0 failed
python3 tests/hybrid.py                # there also on search_metal with search_armsha_cpu; 0 failed, 0 skipped is the aim
```

The rates, which decide whether hybrid is worth using. Three rounds each, since the rates scatter:

```sh
python3 -m qsb2 p2wsh rate --hybrid --seconds 20
python3 -m qsb2 legacy rate --hybrid --seconds 10
```

Read the "sum" lines: above 1.00 times the GPU build alone, hybrid gains on that search; at or under it, it does not,
and the lines above say which solver lost its rate to the other. Then the threads, since the Metal host thread needs
a core and the efficiency cores may add less than they cost (an M3 has 4 performance and 4 efficiency cores):

```sh
python3 -m qsb2 legacy rate --hybrid --seconds 10 --cpu-threads 7
python3 -m qsb2 legacy rate --hybrid --seconds 10 --cpu-threads 4
python3 -m qsb2 p2wsh rate --hybrid --seconds 20 --cpu-threads 4
```

Whole spends, by the clock, each several times with and without the flag, since one search's length is luck:

```sh
python3 -m qsb2 legacy demo --level 124 --D 56
python3 -m qsb2 legacy demo --level 124 --D 56 --hybrid
python3 -m qsb2 legacy demo --level 124 --D 56 --hybrid --cpu-threads 4
python3 -m qsb2 legacy demo --level 124 --D 56 --hybrid --cpu-share 0.25
python3 -m qsb2 p2wsh demo --level 72 --real
python3 -m qsb2 p2wsh demo --level 72 --real --hybrid
```

Record for each: the wall time of the search, the counted tries, the "not counted" line, the starts of each solver,
and for the legacy lock the share the calibration logged. A hybrid spend of a real lock is
`legacy spend ... --hybrid` or `p2wsh spend ... --hybrid`, the other flags as without it.

## What may go wrong on a Mac

* **The two slow each other.** The CPU build on every core leaves none for the thread of `search_metal` that feeds the
  GPU, and both draw on one power and heat budget. If the sum is under the GPU build alone, try fewer threads; if it
  stays there, do not use hybrid on that machine.
* **Heat.** A laptop that throttles after minutes will show a gain in a 10 s window and lose it in a long search.
  Measure with `--seconds` of a minute or more, and compare whole demos.
* **Starts.** `search_metal` without Xcode compiles its kernels at each start. Hybrid starts it once a round, as the
  single search does, plus once or twice for the calibration; `--cpu-share` leaves the calibration out. But a search
  can have more rounds: after a first-hit round the ranks kept for the other nonces are a round of their own if the
  nonce of the hit has no subset of component 2 or 3, which at level 124 is about one time in two
  **[estimate: 1 - 0.71 x 0.71, `Lock.figures()`]**, and the stopped solver's parts are then searched from their
  start, some of them for the second time. The starts of each solver are in the figures and in the command's output.
* **A share that is off.** The calibration lasts about a second on one component at one nonce, and the first launch of
  a Metal run may be slow. A wrong share leaves one solver idle at the end of each round. The later rounds correct it
  only when both parts ran to their end; `legacy rate --hybrid` over a longer window gives a share to pass in.
* **Short rounds.** At level 124 a first-hit round ends after about 58 million ranks, a few seconds at the M3's rates
  **[estimate: 72.9 million subsets a nonce, a subset at 71% of the nonces]**, and many end sooner. The loser's work
  in a round is uncounted and, unless its ranks are searched again, was for nothing, and the start of each solver
  weighs as much as the search. The gain on such rounds may be nothing even when `rate --hybrid` shows one. Whole
  demos by the clock are what settles it.
* **Every-hit rounds run to their end.** At level 140 component 1 walks all ranks of all 256 nonces of a batch before
  the search goes on, where the single search stops at each first hit. This is cheaper only because so few nonces
  have a subset there; it is not measured at all.
* **`search` (CUDA) as the GPU build.** Supported by the same code and not run. On a machine with a large GPU the CPU
  build adds little, and its threads may slow the GPU build's host thread.
