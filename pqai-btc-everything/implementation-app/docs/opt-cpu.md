# The CPU builds of the solver, made faster

What was changed in the CPU builds of `solver/` (`search_cpu`, `search_shani_cpu`, `search_armsha_cpu`) for modes 4,
7 and 8, and what each change gained. The hits are unchanged: `tests/run.py` checks every build and every width
against the Python search. The job files and the output records are unchanged. How the code works:
[`../solver/README.md`](../solver/README.md), "The CPU builds".

## The machine

4 vCPUs of a shared cloud VM: an Intel Xeon at 2.1 GHz with AVX-512, AVX2 and the SHA extensions, 15 GB of memory,
Linux 6.18, g++ 13.3. No ARM core and no CUDA compiler were at hand. The last section, on `-O2` and `-O3`, is a later
pass on another machine, which it names; its figures are not to be set beside the ones before it.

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
  `--lanes 0` gives the search as it was.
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

## `-O2` against `-O3`, and the loops that were left to the compiler

A later pass, on another machine: 4 vCPUs of a shared cloud VM, an Intel Xeon that reports 2.30 GHz, with AVX-512,
AVX2 and the SHA extensions, 15 GB of memory, Linux 6.18, g++ 13.3. Two other jobs ran builds and tests on the VM
during the measurements. No AMD core and no ARM core were at hand.

The question was whether `build.sh` should compile the CPU builds with `-O3`. On the source as it was, `-O3` made
mode 4 1.19 times as fast in `search_shani_cpu --lanes 1` and 1.10 times in `search_cpu --lanes 8`, and it made mode 8
with 16 lanes slower, 0.91 in `search_cpu` and 0.87 in `search_shani_cpu`. [measured: the second table below] The
two gains came from loops that `-O3` unrolls and `-O2` does not; the source now unrolls them itself. The loss in
`search_shani_cpu` came from a `vzeroupper` the compiler does not emit; it is now in the source. The loss in
`search_cpu` is the vectorizer's at `-O3` and is still there. So `-O3` gains nothing on this machine now and loses in
one row, and `build.sh` keeps `-O2` on every architecture.

**How it was measured.** Mode 4: one transaction of the P2WSH lock of level 80 at its real lengths, the job of
`p2wsh rate`. Modes 7 and 8: the jobs of `legacy_four_solver.rates` at level 124, mode 8 component 1 from rank 0. A
run is `--limit N` tries with `--threads 4` at the launch sizes Python passes; N is set once for each mode and width,
to about 2 s of the first build, and is then the same for the four builds. Seven rounds, the four builds in turn
within a round, in reverse order every other round. A run gives two figures: the tries over the seconds of the
solver's `DONE` record, and the tries over the CPU seconds of the process (user and system, all threads, the start
included). A neighbour that takes a core away lowers the first and not the second, so the builds are compared by the
second. Both are given with their lowest and highest round, and a difference is claimed only where the two ranges
lie apart.

### What was changed

In `sha256_x86.h` and `cpu_wide.h`. The figures of this list are from runs of 1.5 s on one thread, five or seven
rounds, the builds in turn: tries a CPU second in millions, medians. [measured]

1. **The rounds of `sha256_compress` and `sha256_compress_from` written out.** `qsb_sha_rounds` was a loop over the
   16 quads of rounds with the schedule's four groups in an array. g++ `-O2` kept the loop, the array in memory and
   the test for the first quad in every turn: all of `search_shani_cpu` held 10 `sha256rnds2` instructions at `-O2`
   and 2,114 at `-O3`. [measured: objdump] The 16 quads are now written out, the groups in four variables.
   `sha256_compress` alone, at `-O2`: 35.5 ns a block before and 26.2 after; before, at `-O3`: 27.7. `--lanes 1`: mode
   4 from 3.91 to 4.61, mode 7 from 3.47 to 3.95.
2. **ABEF and CDGH of `sha256_compress_from` made from the registers.** The eight working variables after the rounds
   done in C were stored to an array as words and loaded back as two vectors, and a load of 16 bytes from four
   stores of 4 bytes waits until the stores have left the store buffer. `--lanes 1`: mode 4 from 4.61 to 4.82, mode
   7 from 3.95 to 4.21.
3. **`wide_gate_words` as a copy.** With one try a lane, the block of a digest was built by a loop over its 32
   words that tested each against the place of the locktime. The words are now copied and one or two of them
   changed. `--lanes 1`: mode 4 from 4.84 to 5.49, mode 7 from 4.19 to 4.57. `-O3` on the code before this change:
   5.22 and 4.24.
4. **The small loops of the vector code marked `QSB_UNROLL`:** the broadcast (`dup`), and the loops of 6 or 8 turns
   over the arrays of vectors in `finish_v`, `finish` and `digest`. g++ `-O2` kept some of them as loops, and an
   array that a loop indexes stays in memory; `-O3` unrolled them. `search_cpu --lanes 8`: mode 4 from 4.35 to 4.73,
   mode 7 from 3.79 to 4.16. `-O3` without the marks: 4.79 and 4.15.
5. **`vzeroupper` in front of `sha256_compress` in the code for 8 and 16 lanes.** Mode 8 hashes the blocks in front
   of a try's last deletion one state at a time, through `sha256_compress`, called from the vector code. g++ 13
   emits no `vzeroupper` at those calls [measured: the disassembly of `wide_sub_16`], so in `search_shani_cpu` the
   SHA-256 instructions ran with the upper halves of the vector registers set. The rounds written out lose more to
   that than the loop did: mode 8 with 16 lanes, 2.38 before change 1 and 2.09 after changes 1 to 4. That is also
   what the old code gave at `-O3`, which unrolls it: 2.08. With `vzeroupper` in front of the call
   (`WideVec::scalar`): 2.42, and 2.36 at `-O3`.

`search_cpu` reads `cpu_wide.h` and not `sha256_x86.h`: changes 3 and 4 reach it, and change 3 only with `--lanes 1`.
The hits are the same: `tests/run.py` reports 0 failed for the builds at `-O2` and at `-O3` and for builds made with
clang 18, and over ranges with many hits (mode 4 at test limits over 2^16 locktimes; modes 7 and 8 at D = 59 with
the sizes of levels 124 and 140, 2^16 sequence numbers and 2^14 ranks of each component from three starts; 1,080 to
15,438 hits a range) the `HIT` lines of the changed builds at every width, at `-O2` and `-O3`, are those of the
build before: 357 runs, none different. [measured]

### Before and after, at `-O2` and at `-O3` [measured]

Four threads, seven rounds, medians, with the lowest and the highest round in brackets. "Before" is the source
before the five changes, "after" the source in `solver/`. Mode 8 is component 1.

Tries a second, in millions:

| build and width | search | before, `-O2` | before, `-O3` | after, `-O2` | after, `-O3` |
|---|---|---|---|---|---|
| `search_shani_cpu --lanes 1` (SHA extensions) | mode 4 | 15.1 (14.2 to 15.3) | 18.1 (15.5 to 18.6) | 21.6 (20.4 to 22.1) | 21.5 (19.7 to 21.9) |
| | mode 7 | 13.4 (12.6 to 13.6) | 14.8 (14.3 to 15.2) | 16.9 (15.0 to 17.8) | 16.2 (14.4 to 17.0) |
| | mode 8 | 3.97 (3.86 to 4.04) | 4.14 (3.66 to 4.19) | 3.99 (3.68 to 4.24) | 4.16 (3.30 to 4.21) |
| `search_shani_cpu` (16 lanes) | mode 4 | 54.0 (51.3 to 57.4) | 54.3 (52.8 to 58.3) | 58.0 (55.6 to 60.1) | 57.1 (55.1 to 58.6) |
| | mode 7 | 43.3 (41.3 to 44.6) | 47.5 (43.5 to 49.1) | 47.0 (44.8 to 49.1) | 47.5 (44.4 to 49.3) |
| | mode 8 | 9.19 (7.26 to 9.59) | 7.97 (6.70 to 8.49) | 9.19 (7.77 to 9.83) | 9.03 (8.68 to 9.36) |
| `search_cpu` (16 lanes) | mode 4 | 53.5 (50.1 to 55.6) | 54.1 (53.2 to 55.6) | 55.6 (53.5 to 57.8) | 55.9 (51.9 to 57.1) |
| | mode 7 | 44.1 (42.6 to 45.6) | 46.4 (41.1 to 47.6) | 46.2 (39.4 to 48.2) | 44.3 (40.6 to 46.7) |
| | mode 8 | 7.17 (6.67 to 7.41) | 6.48 (5.97 to 6.63) | 7.51 (6.75 to 7.82) | 6.63 (6.33 to 6.87) |
| `search_cpu --lanes 8` (AVX2) | mode 4 | 16.6 (16.4 to 17.3) | 18.5 (17.3 to 18.7) | 18.0 (17.0 to 18.9) | 18.5 (17.7 to 19.0) |
| | mode 7 | 14.1 (13.3 to 14.9) | 15.5 (14.8 to 15.9) | 15.2 (14.8 to 16.4) | 14.9 (14.3 to 16.5) |
| | mode 8 | 2.97 (2.79 to 3.09) | 2.99 (2.88 to 3.07) | 3.06 (3.00 to 3.24) | 3.02 (2.94 to 3.14) |
| `search_cpu --lanes 4` (SSE2) | mode 4 | 6.36 (5.85 to 6.55) | 6.46 (6.15 to 6.65) | 6.49 (6.30 to 6.72) | 6.43 (6.01 to 6.69) |
| | mode 7 | 5.47 (5.04 to 5.80) | 5.55 (5.30 to 5.71) | 5.55 (5.42 to 5.74) | 5.60 (5.22 to 5.77) |
| | mode 8 | 1.61 (1.36 to 1.62) | 1.60 (1.45 to 1.63) | 1.60 (1.33 to 1.64) | 1.61 (1.47 to 1.66) |

Tries a CPU second, in millions, of the same runs:

| build and width | search | before, `-O2` | before, `-O3` | after, `-O2` | after, `-O3` |
|---|---|---|---|---|---|
| `search_shani_cpu --lanes 1` (SHA extensions) | mode 4 | 3.88 (3.66 to 3.90) | 4.62 (4.19 to 4.74) | 5.51 (5.27 to 5.56) | 5.45 (5.07 to 5.53) |
| | mode 7 | 3.48 (3.40 to 3.50) | 3.93 (3.79 to 3.99) | 4.56 (4.07 to 4.64) | 4.43 (3.93 to 4.49) |
| | mode 8 | 1.04 (1.02 to 1.06) | 1.08 (0.97 to 1.09) | 1.06 (0.98 to 1.10) | 1.08 (0.88 to 1.11) |
| `search_shani_cpu` (16 lanes) | mode 4 | 14.13 (13.39 to 14.53) | 14.23 (13.79 to 14.81) | 14.92 (14.36 to 15.13) | 14.60 (14.15 to 14.82) |
| | mode 7 | 11.49 (11.23 to 11.78) | 12.64 (12.24 to 12.82) | 12.55 (12.03 to 12.93) | 12.58 (12.10 to 12.90) |
| | mode 8 | 2.42 (1.93 to 2.48) | 2.12 (1.78 to 2.20) | 2.47 (2.13 to 2.56) | 2.37 (2.35 to 2.47) |
| `search_cpu` (16 lanes) | mode 4 | 13.72 (12.94 to 14.08) | 14.18 (13.79 to 14.47) | 14.32 (13.94 to 14.65) | 14.33 (13.48 to 14.56) |
| | mode 7 | 11.79 (11.52 to 11.90) | 12.40 (11.38 to 12.54) | 12.52 (11.57 to 12.76) | 12.16 (11.06 to 12.57) |
| | mode 8 | 1.89 (1.75 to 1.96) | 1.72 (1.60 to 1.75) | 1.96 (1.81 to 2.02) | 1.72 (1.68 to 1.79) |
| `search_cpu --lanes 8` (AVX2) | mode 4 | 4.31 (4.19 to 4.39) | 4.76 (4.54 to 4.80) | 4.66 (4.44 to 4.78) | 4.77 (4.51 to 4.83) |
| | mode 7 | 3.77 (3.62 to 3.83) | 4.13 (4.00 to 4.16) | 4.06 (3.96 to 4.21) | 4.08 (3.92 to 4.26) |
| | mode 8 | 0.80 (0.75 to 0.83) | 0.79 (0.76 to 0.80) | 0.80 (0.79 to 0.83) | 0.80 (0.77 to 0.82) |
| `search_cpu --lanes 4` (SSE2) | mode 4 | 1.62 (1.58 to 1.66) | 1.66 (1.61 to 1.68) | 1.66 (1.63 to 1.70) | 1.66 (1.58 to 1.69) |
| | mode 7 | 1.43 (1.40 to 1.48) | 1.47 (1.44 to 1.47) | 1.46 (1.44 to 1.48) | 1.46 (1.43 to 1.48) |
| | mode 8 | 0.42 (0.36 to 0.42) | 0.42 (0.39 to 0.43) | 0.42 (0.35 to 0.43) | 0.42 (0.39 to 0.43) |

* **After against before, at `-O2`.** `--lanes 1`: mode 4 1.42 times as fast and mode 7 1.31 times, the ranges apart.
  8 lanes: modes 4 and 7 1.08 times, the ranges apart. 16 lanes: mode 7 in `search_shani_cpu` 1.09 times, the ranges
  apart; the other three rows of modes 4 and 7 1.04 to 1.06 times by the medians with ranges that overlap, so no
  gain is claimed for them. Mode 8 at every width, and all of 4 lanes: within the spread.
* **`-O3` against `-O2`, after.** No row gains outside the spread; the largest is mode 4 with 8 lanes, 1.02 by the
  medians. Mode 8 with 16 lanes in `search_cpu` loses: 1.72 against 1.96, the ranges apart, as before the changes.
  The loss is the vectorizer's under the cost model of `-O3`: on the source before the changes and one thread, `-O2`
  1.96, `-O3` 1.74, and `-O3 -fvect-cost-model=very-cheap`, the model of `-O2`, 1.94 (three rounds). [measured]
* **So `build.sh` keeps `-O2`.** What `-O3` gained on this machine it gained by unrolling loops, which the source
  now does itself; what is left of `-O3` is that loss in `search_cpu`, in the search that takes most of a legacy
  spend's time.

### Tried, and left as it was

[measured], each against the code without it, in the units of the list above.

* **`sha256_compress_kw` written out, or its loop marked for unrolling.** The function alone, one state block after
  block: 32.9 to 35.2 ns a block in every variant at either level. A state waits for its own rounds.
* **`sha256_compress_kw_x4` with its eight state vectors in named variables.** g++ `-O2` keeps them in arrays on
  the stack, with a load and a store of each in every quad. [measured: objdump] Written out, with the quads as a
  loop or without one, or with the loops over the four states marked for unrolling: 23.3 to 24.9 ns a block a state
  in every variant at either level, and mode 8 with `--lanes 1` on one thread at 0.96 to 1.03 million a second, the
  ranges overlapping.
* **The block of `sha256_compress_from` loaded word by word**, against the wait of change 2 for the block's own
  words: mode 4 4.82 with and without, mode 7 4.21.
* **The small loops of the code for one try a lane marked** (`WideOne`: `finish`, `set`, `get`): mode 4 4.78 and
  4.82 against 4.79, mode 7 4.17 and 4.14 against 4.14.
* **The loop over the lanes of a piece in `wide_nonce_worker`, and the loop that numbers the lanes, marked:** with 8
  lanes mode 4 4.54 against 4.52, mode 7 3.99 against 4.00.

### Not measured, not verified

* No AMD core. Nothing here says what `-O3` does on one.
* The arm64 builds read `cpu_wide.h`: change 3 is on the path of `search_armsha_cpu`, change 4 on the path of
  `search_cpu` with 4 lanes of NEON. Neither was compiled for ARM or run here. On an Apple M3 afterwards, the changes
  to `cpu_wide.h` alone made `search_armsha_cpu` 1.43 times as fast on mode 4 and 1.42 times on the nonce, and with
  `sha256_armv8.h` written out too 2.11 and 1.98 times; `-O3` over `-O2` gives 2.5 to 5% there **[measured:**
  [`benchmarks/macbook-m3-hybrid.md`](../../benchmarks/macbook-m3-hybrid.md)**]**. `search_cpu` with NEON was not timed.
* clang: the two x86-64 builds compile with clang 18 and pass `tests/run.py`; their rates were not measured.
* A CPU with AVX2 or SSE2 only, or with the SHA extensions and no AVX-512: the widths were forced with `--lanes` on
  a CPU that has more.
* Mode 8's components 2 and 3, and level 140, were not in the rate rounds.
* The CUDA and Metal builds do not read the two files and were not compiled.
