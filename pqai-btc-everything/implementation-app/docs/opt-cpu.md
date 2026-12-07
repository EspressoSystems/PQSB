# The CPU builds of the solver, made faster

What was changed in the CPU builds of `solver/` (`search_cpu`, `search_shani_cpu`, `search_armsha_cpu`) for modes 4,
7 and 8, and what each change gained. The hits are unchanged: `tests/run.py` checks every build and every width
against the Python search. The job files and the output records are unchanged. How the code works:
[`../solver/README.md`](../solver/README.md), "The CPU builds".

## The machine

4 vCPUs of a shared cloud VM: an Intel Xeon at 2.1 GHz with AVX-512, AVX2 and the SHA extensions, 15 GB of memory,
Linux 6.18, g++ 13.3. No ARM core and no CUDA compiler were at hand.

The runs differ by 10 to 20% from one to the next with four threads, and by about 2% with one thread. Every figure
below is a median over interleaved rounds, the old and the new binary in turn, one run at a time on the machine.

## How the rates were measured

A run is a fixed number of tries of one job, `--threads 4`, at the launch size Python passes (`--batch 65536` for
modes 7 and 8, 2^20 for mode 4), and its rate is the tries over the seconds of the solver's `DONE` record.

* Mode 7: the nonce job of one transaction of a lock of level 124, as `legacy_four_solver.rates` builds it. 24 million
  tries before, 120 million after.
* Mode 8: components 1, 2 and 3 of the same lock, from rank 0. 6 million ranks before, 30 million after. A run over
  the first 30 million ranks with the old binary gave 1.70 million a second, and all 72.9 million ranks of component
  1 with the new one 7.73 million. [measured]
* Mode 4: one transaction of a P2WSH lock of level 64 at its real lengths. 24 million tries before, 120 million after.
* Level 140: its nonce job, and component 3 (t = 5).

## Before and after [measured]

Tries a second, in millions. "Before" is the build before these changes, "after" the build in `solver/`. In brackets: the rounds.

`search_shani_cpu`, five rounds. After: 16 lanes with AVX-512, its choice on this machine.

| search | before | after | gain |
|---|---|---|---|
| mode 7, level 124 | 5.84 (5.61, 5.80, 5.84, 6.06, 6.65) | 33.4 (33.4, 34.9, 29.3, 34.9, 32.9) | 5.7 times |
| mode 8, component 1 | 1.60 (1.58, 1.52, 1.60, 1.62, 1.60) | 7.19 (7.11, 7.25, 7.19, 6.74, 7.77) | 4.5 times |
| mode 8, component 2 | 1.54 (1.65, 1.52, 1.51, 1.60, 1.54) | 6.61 (6.54, 7.37, 6.61, 6.58, 6.62) | 4.3 times |
| mode 8, component 3 | 1.55 (1.63, 1.53, 1.51, 1.57, 1.55) | 6.59 (6.26, 6.64, 6.47, 7.13, 6.59) | 4.2 times |
| mode 4, level 64 | 6.25 (6.28, 6.25, 6.20, 6.56, 6.19) | 42.1 (38.1, 42.1, 42.0, 42.3, 43.0) | 6.7 times |
| mode 7, level 140 | 6.84 (7.06, 6.84, 6.98, 6.82, 6.54) | 39.9 (39.1, 43.3, 39.0, 41.7, 39.9) | 5.8 times |
| mode 8, level 140, component 3 | 1.46 (1.46, 1.58, 1.46, 1.41, 1.41) | 6.12 (5.83, 6.33, 6.00, 6.49, 6.12) | 4.2 times |

`search_cpu`, three rounds. After: 16 lanes with AVX-512, its choice on this machine.

| search | before | after | gain |
|---|---|---|---|
| mode 7, level 124 | 2.07 (2.07, 2.25, 1.69) | 33.1 (30.5, 33.2, 35.2) | 16 times |
| mode 8, component 1 | 0.463 (0.48, 0.46, 0.45) | 5.92 (5.92, 6.12, 5.60) | 13 times |
| mode 8, component 2 | 0.439 (0.44, 0.43, 0.47) | 5.69 (5.74, 5.45, 5.69) | 13 times |
| mode 8, component 3 | 0.475 (0.44, 0.48, 0.47) | 5.68 (6.13, 5.54, 5.68) | 12 times |
| mode 4, level 64 | 2.41 (2.37, 2.41, 2.48) | 37.3 (37.3, 34.3, 37.9) | 15 times |

The other widths of the final builds on the same machine, three rounds, medians: what a CPU without AVX-512 would
run, here forced with `--lanes`. Mode 8 is component 1.

| search | mode 7 | mode 8 | mode 4 |
|---|---|---|---|
| `search_shani_cpu --lanes 1`: the SHA extensions, one try a lane | 10.2 | 3.05 | 12.1 |
| `search_shani_cpu --lanes 0`: the kernels as before | 6.84 | 1.75 | 6.61 |
| `search_cpu --lanes 8`: AVX2 | 11.4 | 2.60 | 13.6 |
| `search_cpu --lanes 4`: SSE2 | 4.53 | 1.38 | 5.42 |
| `search_cpu --lanes 1`: C, one try a lane | 3.23 | 0.61 | 3.98 |

With one thread, `search_shani_cpu` makes 1.9 million subset tries and 9.4 million nonce tries a second. [measured]
About 78% of a subset try's time is then in the blocks that every try shares [measured: a sampling profile of one
thread]: about 33 blocks a try at 12 ns each [estimate: from the job's sizes and that share].

A spend at level 124 at its real lengths, searched with `search_shani_cpu` and accepted by the model: 2^29.0 tries,
54 s in the solver (one draw). `legacy rate --solver solver/search_shani_cpu` expects 43 to 45 s at level 124
[estimate: the expected tries at its measured rates]; it expected 4 min before. A P2WSH spend at level 68 at its real
lengths: 2^26.2 tries, 1.8 s in the solver. [measured]

## Changes kept

Each is one commit. Rates in millions a second, medians of three interleaved rounds, the binary before the change
against the one after. [measured]

1. **Several tries at a time (`cpu_wide.h`).** The hashing of modes 4, 7 and 8 on L tries in the lanes of a vector,
   as a filter in front of the kernels; mode 8 with one state a block for subsets that share their first deletions
   and a bucket of tries a block. `search_shani_cpu`: mode 7 from 5.91 to 14.6, mode 8 from 1.63 to 4.89, mode 4 from
   6.15 to 17.3. `search_cpu`: from 1.82, 0.42 and 2.22 to 13.4, 4.00 and 18.3.
2. **The top words first.** The test in front of the lookup from the top 32 bits of the two digests, and the exact
   test on four limbs only for the few tries it lets through. Mode 7 from 15.7 to 18.7, mode 4 from 17.1 to 26.3,
   mode 8 the same (4.64 and 4.62).
3. **The second block of a digest from its schedule (modes 4 and 7).** Mode 7 from 20.2 to 22.2, mode 4 from 22.1
   to 29.0, mode 7 at level 140 from 23.5 to 26.1; with `--lanes 1` from 7.1, 9.0 and 8.3 to 8.3, 9.9 and 9.0.
4. **A launch in pieces.** The workers take pieces of 2,048 tries or 1,024 ranks from a shared counter. One process
   with four threads had made 5.93 million subset tries a second where four single-thread processes together made
   7.65. Mode 7 from 28.7 to 34.5, mode 8 from 5.56 to 6.98, mode 4 from 31.0 to 39.0.
5. **Four states at once with the SHA-256 instructions (`--lanes 1`, mode 8).** `search_shani_cpu --lanes 1`: mode 8
   from 2.31 to 3.04. The default on this machine, 16 lanes, does not run this code. `sha256_armv8.h` has the mirror
   of the function: it compiles and was not run.

## Tried and dropped

* **The message with t - 1 deletions from schedules made once a job (mode 8).** The states in front of each try's
  last block were hashed from a table instead of from gathered words. One thread: 1.92 before, 1.84 after; with
  `--lanes 1` 0.63 and 0.66. [measured] The table is 38 kB more for the cache.
* **Worker threads kept for the run.** A pool in `host_shim.h` in place of new threads for every launch. Four
  threads, five rounds: mode 7 32.7 before and 30.8 after, mode 8 6.84 and 6.57. [measured] With one or two threads
  it gained 2 to 16% in single runs. [measured]
* **The digests of modes 4 and 7 on four states at once with the SHA-256 instructions (`--lanes 1`).** Mode 7 10.1
  before and 10.0 after, mode 4 12.4 and 11.9. [measured]
* **Two, six or eight states at once in place of four.** The same rate on this core, 0.80 to 0.86 million subset
  tries a second for a thread. [measured]
* **A broadcast written as a vector expression** (a vector of zeros plus a word, or a shuffle of it): g++ 13 sets
  the 16 lanes one by one. The code has a loop over the lanes, which compiles to one instruction. Single runs of mode
  7 in the first version: 12.9 with the lane-by-lane code, 13.7 with the loop. [measured]
* **Not tried:** a round with one instruction fewer (the majority function as one `vpternlogd`, which needs
  intrinsics; g++ emits two). It would save one operation in 17 of a round. [estimate: 4% in mode 8]

## Not measured, not verified

* No ARM core. `search_armsha_cpu` takes the path of `--lanes 1`, which ran here with x86's instructions.
  `sha256_compress_kw_x4` in `sha256_armv8.h` compiles for aarch64 with a compiler's front end and was never run.
  `search_cpu` on ARM takes 4 lanes of NEON through the same vector code as SSE2 here; its speed there is unknown.
  `--lanes 0` gives the search as it was. Since run and measured on an Apple M2, by an outside reader:
  [`../../benchmarks/macbook-m2.md`](../../benchmarks/macbook-m2.md).
* The CUDA and Metal builds were not compiled. In `search.cu` every changed line of code is inside
  `#ifdef QSB_CPU_WIDE`, which only `host_shim.h` defines; one comment at the top of the file changed too.
* A CPU with AVX2 or SSE2 only: measured here by forcing the width on a CPU that has more, not on such a CPU.
* No node was at hand: the spends were checked by the model, not mined on regtest.

## Left for the Python side

* `legacy_four_solver.rates` gives a CPU build 2^22 nonce tries and 2^20 subset tries. They now take 0.12 to 0.2 s,
  too short for a steady rate. [measured]
* `legacy_four_solver.default_legacy_solver` leaves `search_cpu` out on a CPU with the SHA-256 instructions, since
  Python was faster there. With 4 lanes or more `search_cpu` is now faster than the Python search's 0.70 to 0.97
  million subset tries a second. [measured: 1.38 with SSE2, 2.60 with AVX2, 5.92 with AVX-512]
* Launches of 2^20 tries in place of 65,536 (`CPU_BATCH`): mode 7 from 34.9 to 37.1, mode 8 from 7.48 to 7.55, four
  rounds. [measured] Within the spread for mode 8.
* At level 124 the subset components are now about nine tenths of the solver's time. [estimate: in the spend above,
  209 million nonce tries at 34 million a second are 6 of the 54 s]
