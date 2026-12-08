# The arm64 rewrite, hybrid search and Metal `--run` on a MacBook M3

Three changes on branch `claude/determined-planck-xfmzvd`, none measured on a Mac before, measured here on an Apple
M3: the arm64 SHA-256 rounds written out (`6ac87af`, now `86f305b`, `solver/sha256_armv8.h`), the hybrid search
(`28a38c3`, now `e2cdb07`, `--hybrid`, `implementation-app/docs/hybrid.md`), and the x86-64 change on top of it
(`39949ac`, now `e864f0e`, which also touches
`cpu_wide.h`, a file the arm64 build reads). Then a sweep of `search_metal --run`. No solver or `qsb2` code was
changed for this. Marks: **[measured]** ran on this machine; **[estimate]** is computed from measured rates. Every
run made is reported. Every spend ran on a local regtest node; nothing went to mainnet and no real lock file was
used.

## The machine

| | |
|---|---|
| model | MacBook Pro 14-inch, Nov 2023 (`Mac15,3`) |
| chip | Apple M3: 8 CPU cores, 4 performance and 4 efficiency; a 10-core GPU, Metal 3 |
| memory | 8 GB |
| system | macOS 15.6.1 (24G90) |
| compiler | Apple clang 14.0.3 (clang-1403.0.22.14.1), Command Line Tools. `g++` on this machine is the same Apple clang. |
| Xcode | not installed: `xcrun -f metal` finds nothing, so `search_metal` compiles its kernels when it starts |
| Python | 3.9.13 |
| node | Bitcoin Core 32.1 (Homebrew bottle, installed for these runs), regtest only, never started as a service |
| consensus library | `verifier/` not built: its checks are skipped below |
| power | on mains for every timed run; low power mode off. Step 1's build and first two test files and step 2a (assembly only) ran on battery. |
| other load | before: Chrome, Brave, Telegram and the Claude app, load average 5.7. All closed but the Claude app (and the window server) before any timing; during the timed runs `mobileassetd`, `mds` and `siriknowledged` ran for a while at the start. `pmset -g therm` after the hybrid runs: no thermal or performance warning recorded. |

The code is the branch at `39949ac`.

**The branch was rewritten while these runs went on.** At `39949ac` the branch was `6ac87af`, `28a38c3` and
`39949ac` on `d021ad9`. While these runs went on it was force-pushed: the same three changes now sit on a newer base
(PR #1, the SegWit lock with tags over groups) as `86f305b`, `e2cdb07` and `e864f0e`, with `d826438` and `bd3ca3d`
on top. The three old commits are no longer in the branch; `d021ad9` still is. What this means for the figures:

* `solver/` is the same at `bd3ca3d` as at `39949ac`, file for file, and the three rebuilt commits make the same
  changes to `solver/` and the ARM tests as the old ones. Sections 1 (as far as the solver goes), 2 and 5 hold for the
  branch as it is.
* `qsb2/` is not the same. `d826438` changes the SegWit hybrid search (a report the lock refuses no longer ends the
  solver's run, so the GPU build is not started again for it), `bd3ca3d` changes how a run that reads reports as
  they arrive builds its command line, and `p2wsh rate` and `p2wsh demo` now use the lock with tags at level 80, not
  the lock with pins. The SegWit halves of sections 3 and 4 were measured on the code of `39949ac` and the lock with
  pins; section 6 has a short pass of them on the branch as it is.
  The single SegWit search changed too (`b93fb7c`, from the new base: a report the lock refuses no longer ends the
  run), so the SegWit demos alone are of the old code as well.
* The legacy searches, single and hybrid, are the same code at `bd3ca3d` (`legacy_four_solver.py` unchanged, and the
  changes to `hybrid.py` are all inside `search_p2wsh`), so the legacy halves of sections 3 and 4 still hold.

## 1. Build and tests [measured]

`sh solver/build.sh`: `search_cpu`, `search_armsha_cpu` and `search_metal` built; no Xcode, no `nvcc`.

| command | last line |
|---|---|
| `python3 tests/run.py` | `0 failed, 4 skipped` (the four skips: `verifier/` not built) |
| `python3 tests/hybrid.py` | `0 failed, 0 skipped` (the real pair, `search_metal` with `search_armsha_cpu`, ran: 12 min 17 s) |
| `python3 tests/armsha_emulated.py --against /tmp/sha256_armv8_old.h` | `0 failed` (the on-ARM step ran: the emulated instructions as this machine's on 4,000,000 operand sets; the header on the real instructions against hashlib) |

`/tmp/sha256_armv8_old.h` is `sha256_armv8.h` at `d021ad9`. In `tests/hybrid.py`, on a machine with a real pair, the
last `legacy rate --hybrid` runs at its full default length (most of the 12 minutes), and its output is not checked
there: it is only checked where there is no GPU build.

## 2. The arm64 SHA-256 rounds

The rewrite was made after a report from an Apple M5 with Apple clang 21: `search_armsha_cpu` 5.5 times slower at
`-O3` than at `-O2`, put down to the old header's round loop. This machine has Apple clang 14, not 21.

### a. Code shape [measured: `tests/armsha_asm.py`]

`python3 tests/armsha_asm.py --header /tmp/sha256_armv8_old.h --levels O2 O3 --keep /tmp/asm_old`: **7 failed.** With
Apple clang 14 the old header is a loop at **both** levels: `sha256_compress` and `sha256_compress_from` have 1
SHA256H, 1 SHA256H2, 1 SHA256SU0 and 1 SHA256SU1, 3 loops, 5 or 6 indexed vector loads and stores on the stack and
a group of the schedule stored, at `-O2` and at `-O3` alike; `sha256_compress_kw_x4` is a loop of 4 SHA256H at `-O2`
and 64 written out at `-O3`. In `search.cu` the old header fails at both levels (21 whole compressions in all at
`-O2`, 59 at `-O3`).

`python3 tests/armsha_asm.py --levels O2 O3 --keep /tmp/asm_new`: **0 failed.** Every function is whole
compressions (16 SHA256H and SHA256H2, 12 SHA256SU0 and SHA256SU1, or 64 for `_kw_x4`), nothing indexed, no group of
the schedule stored, at both levels; in `search.cu` 82 whole compressions at `-O2`, 116 at `-O3`.

So with this compiler the old header is not "unrolled at one level and a loop at the other": it is the slow shape at
both, and the code shape gives no reason for `-O3` to differ from `-O2`.

### b. Timing [measured]

Three source trees: `base` = `solver/` at `d021ad9`; `oldhdr` = `solver/` at `39949ac` with the old
`sha256_armv8.h` (so it differs from `base` in `cpu_wide.h` and the x86 files); `new` = `solver/` at `39949ac` (it
differs from `oldhdr` in `sha256_armv8.h` only). Each built at `-O2` and `-O3` with
`g++ -O<n> -std=gnu++17 -x c++ -DQSB_HOST_BUILD -DQSB_ARM_SHA -pthread` (Apple clang), named `<tree>_<O>_cpu`.

Six rounds, the six builds in turn within a round, in reverse order every other round. For each: `p2wsh rate --solver
B --seconds 10` (mode 4, level 80); `legacy rate --solver B` as asked; and `legacy rate --solver B --seconds 8`, which
was added because the default for a CPU build is 2^22 nonce tries and 2^20 subset tries, 0.08 to 0.12 s in the
solver, which the solver reports to 0.01 s: those rates come out on a few fixed values (8.74 and 9.53 million are
2^20 tries in 0.12 and 0.11 s), about ±10%. All rates are the solver's own `DONE` records, 8 threads.

Millions of tries a second, median of six rounds (lowest to highest):

| search | `base_O2` | `oldhdr_O2` | `new_O2` | `base_O3` | `oldhdr_O3` | `new_O3` |
|---|---|---|---|---|---|---|
| SegWit, mode 4 (`p2wsh rate --seconds 10`) | 32.70 (31.48 to 33.13) | 46.81 (44.98 to 47.12) | 69.14 (67.19 to 69.41) | 33.83 (32.58 to 33.89) | 48.76 (48.73 to 48.89) | 70.87 (69.54 to 71.20) |
| nonce, `legacy rate` (default) | 26.21 (26.21 to 26.21) | 38.13 (38.13 to 38.13) | 52.43 (52.43 to 52.43) | 27.96 (26.21 to 27.96) | 38.13 (38.13 to 38.13) | 59.92 (52.43 to 59.92) |
| subset 1, `legacy rate` (default) | 8.74 (8.07 to 9.53) | 8.74 (8.74 to 9.53) | 9.53 (9.53 to 9.53) | 8.74 (8.74 to 8.74) | 8.74 (8.74 to 8.74) | 9.53 (8.74 to 9.53) |
| subset 2, `legacy rate` (default) | 8.74 (8.74 to 8.74) | 8.74 (8.74 to 8.74) | 9.14 (8.74 to 9.53) | 8.74 (8.74 to 8.74) | 8.74 (8.74 to 8.74) | 9.14 (8.74 to 9.53) |
| subset 3, `legacy rate` (default) | 8.74 (8.74 to 8.74) | 8.74 (8.74 to 8.74) | 8.74 (8.74 to 8.74) | 8.74 (8.74 to 8.74) | 8.74 (8.74 to 8.74) | 8.74 (8.74 to 8.74) |
| nonce, `legacy rate --seconds 8` | 26.61 (25.57 to 26.75) | 37.85 (36.14 to 37.94) | 52.69 (51.91 to 53.23) | 27.75 (26.63 to 27.82) | 39.21 (38.71 to 39.51) | 55.48 (53.23 to 55.48) |
| subset 1, `legacy rate --seconds 8` | 9.87 (9.50 to 10.03) | 9.96 (9.82 to 10.03) | 10.31 (10.25 to 10.36) | 9.93 (9.82 to 9.98) | 9.87 (9.60 to 9.93) | 10.31 (9.53 to 10.31) |
| subset 2, `legacy rate --seconds 8` | 9.58 (9.35 to 9.66) | 9.60 (9.40 to 9.66) | 9.88 (9.73 to 10.03) | 9.60 (9.50 to 9.60) | 9.52 (9.01 to 9.60) | 9.88 (9.87 to 9.93) |
| subset 3, `legacy rate --seconds 8` | 9.22 (8.96 to 9.30) | 9.25 (9.11 to 9.30) | 9.50 (8.96 to 9.60) | 9.25 (9.06 to 9.25) | 9.25 (8.54 to 9.25) | 9.50 (9.40 to 9.55) |

Every round:

| search | build | round 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|---|
| SegWit, mode 4 (`p2wsh rate --seconds 10`) | `base_O2` | 31.48 | 32.93 | 32.29 | 32.53 | 32.87 | 33.13 |
| SegWit, mode 4 (`p2wsh rate --seconds 10`) | `oldhdr_O2` | 44.98 | 46.74 | 45.20 | 46.93 | 46.87 | 47.12 |
| SegWit, mode 4 (`p2wsh rate --seconds 10`) | `new_O2` | 67.19 | 69.10 | 69.01 | 69.23 | 69.18 | 69.41 |
| SegWit, mode 4 (`p2wsh rate --seconds 10`) | `base_O3` | 33.76 | 33.79 | 33.86 | 33.89 | 32.58 | 33.89 |
| SegWit, mode 4 (`p2wsh rate --seconds 10`) | `oldhdr_O3` | 48.73 | 48.74 | 48.89 | 48.89 | 48.78 | 48.74 |
| SegWit, mode 4 (`p2wsh rate --seconds 10`) | `new_O3` | 69.54 | 71.20 | 71.11 | 70.83 | 70.92 | 69.59 |
| nonce, `legacy rate` (default) | `base_O2` | 26.21 | 26.21 | 26.21 | 26.21 | 26.21 | 26.21 |
| nonce, `legacy rate` (default) | `oldhdr_O2` | 38.13 | 38.13 | 38.13 | 38.13 | 38.13 | 38.13 |
| nonce, `legacy rate` (default) | `new_O2` | 52.43 | 52.43 | 52.43 | 52.43 | 52.43 | 52.43 |
| nonce, `legacy rate` (default) | `base_O3` | 27.96 | 27.96 | 27.96 | 27.96 | 26.21 | 27.96 |
| nonce, `legacy rate` (default) | `oldhdr_O3` | 38.13 | 38.13 | 38.13 | 38.13 | 38.13 | 38.13 |
| nonce, `legacy rate` (default) | `new_O3` | 59.92 | 59.92 | 59.92 | 59.92 | 52.43 | 52.43 |
| subset 1, `legacy rate` (default) | `base_O2` | 8.07 | 8.74 | 8.74 | 8.74 | 8.74 | 9.53 |
| subset 1, `legacy rate` (default) | `oldhdr_O2` | 8.74 | 9.53 | 8.74 | 8.74 | 8.74 | 9.53 |
| subset 1, `legacy rate` (default) | `new_O2` | 9.53 | 9.53 | 9.53 | 9.53 | 9.53 | 9.53 |
| subset 1, `legacy rate` (default) | `base_O3` | 8.74 | 8.74 | 8.74 | 8.74 | 8.74 | 8.74 |
| subset 1, `legacy rate` (default) | `oldhdr_O3` | 8.74 | 8.74 | 8.74 | 8.74 | 8.74 | 8.74 |
| subset 1, `legacy rate` (default) | `new_O3` | 9.53 | 9.53 | 9.53 | 9.53 | 9.53 | 8.74 |
| subset 2, `legacy rate` (default) | `base_O2` | 8.74 | 8.74 | 8.74 | 8.74 | 8.74 | 8.74 |
| subset 2, `legacy rate` (default) | `oldhdr_O2` | 8.74 | 8.74 | 8.74 | 8.74 | 8.74 | 8.74 |
| subset 2, `legacy rate` (default) | `new_O2` | 8.74 | 9.53 | 9.53 | 8.74 | 8.74 | 9.53 |
| subset 2, `legacy rate` (default) | `base_O3` | 8.74 | 8.74 | 8.74 | 8.74 | 8.74 | 8.74 |
| subset 2, `legacy rate` (default) | `oldhdr_O3` | 8.74 | 8.74 | 8.74 | 8.74 | 8.74 | 8.74 |
| subset 2, `legacy rate` (default) | `new_O3` | 9.53 | 8.74 | 8.74 | 9.53 | 9.53 | 8.74 |
| subset 3, `legacy rate` (default) | `base_O2` | 8.74 | 8.74 | 8.74 | 8.74 | 8.74 | 8.74 |
| subset 3, `legacy rate` (default) | `oldhdr_O2` | 8.74 | 8.74 | 8.74 | 8.74 | 8.74 | 8.74 |
| subset 3, `legacy rate` (default) | `new_O2` | 8.74 | 8.74 | 8.74 | 8.74 | 8.74 | 8.74 |
| subset 3, `legacy rate` (default) | `base_O3` | 8.74 | 8.74 | 8.74 | 8.74 | 8.74 | 8.74 |
| subset 3, `legacy rate` (default) | `oldhdr_O3` | 8.74 | 8.74 | 8.74 | 8.74 | 8.74 | 8.74 |
| subset 3, `legacy rate` (default) | `new_O3` | 8.74 | 8.74 | 8.74 | 8.74 | 8.74 | 8.74 |
| nonce, `legacy rate --seconds 8` | `base_O2` | 25.57 | 26.61 | 26.61 | 26.61 | 26.48 | 26.75 |
| nonce, `legacy rate --seconds 8` | `oldhdr_O2` | 36.14 | 37.75 | 37.94 | 37.94 | 37.75 | 37.94 |
| nonce, `legacy rate --seconds 8` | `new_O2` | 52.69 | 51.91 | 52.69 | 52.43 | 52.69 | 53.23 |
| nonce, `legacy rate --seconds 8` | `base_O3` | 27.82 | 27.69 | 27.82 | 27.69 | 26.63 | 27.82 |
| nonce, `legacy rate --seconds 8` | `oldhdr_O3` | 39.31 | 39.11 | 39.51 | 39.51 | 38.71 | 38.91 |
| nonce, `legacy rate --seconds 8` | `new_O3` | 55.48 | 54.97 | 55.48 | 55.48 | 55.48 | 53.23 |
| subset 1, `legacy rate --seconds 8` | `base_O2` | 9.50 | 9.87 | 9.87 | 9.87 | 9.87 | 10.03 |
| subset 1, `legacy rate --seconds 8` | `oldhdr_O2` | 9.82 | 9.93 | 9.98 | 9.98 | 9.93 | 10.03 |
| subset 1, `legacy rate --seconds 8` | `new_O2` | 10.31 | 10.31 | 10.31 | 10.25 | 10.25 | 10.36 |
| subset 1, `legacy rate --seconds 8` | `base_O3` | 9.93 | 9.98 | 9.93 | 9.87 | 9.82 | 9.93 |
| subset 1, `legacy rate --seconds 8` | `oldhdr_O3` | 9.87 | 9.60 | 9.93 | 9.93 | 9.87 | 9.87 |
| subset 1, `legacy rate --seconds 8` | `new_O3` | 10.31 | 10.25 | 10.31 | 10.31 | 10.31 | 9.53 |
| subset 2, `legacy rate --seconds 8` | `base_O2` | 9.35 | 9.55 | 9.55 | 9.60 | 9.60 | 9.66 |
| subset 2, `legacy rate --seconds 8` | `oldhdr_O2` | 9.40 | 9.60 | 9.55 | 9.60 | 9.60 | 9.66 |
| subset 2, `legacy rate --seconds 8` | `new_O2` | 9.87 | 9.82 | 9.93 | 9.88 | 9.73 | 10.03 |
| subset 2, `legacy rate --seconds 8` | `base_O3` | 9.60 | 9.60 | 9.60 | 9.60 | 9.50 | 9.60 |
| subset 2, `legacy rate --seconds 8` | `oldhdr_O3` | 9.60 | 9.50 | 9.55 | 9.60 | 9.01 | 9.50 |
| subset 2, `legacy rate --seconds 8` | `new_O3` | 9.87 | 9.87 | 9.88 | 9.93 | 9.93 | 9.87 |
| subset 3, `legacy rate --seconds 8` | `base_O2` | 8.96 | 9.25 | 9.20 | 9.25 | 9.20 | 9.30 |
| subset 3, `legacy rate --seconds 8` | `oldhdr_O2` | 9.11 | 9.20 | 9.25 | 9.25 | 9.25 | 9.30 |
| subset 3, `legacy rate --seconds 8` | `new_O2` | 9.50 | 9.50 | 9.55 | 9.45 | 8.96 | 9.60 |
| subset 3, `legacy rate --seconds 8` | `base_O3` | 9.25 | 9.25 | 9.25 | 9.25 | 9.06 | 9.20 |
| subset 3, `legacy rate --seconds 8` | `oldhdr_O3` | 9.25 | 9.25 | 9.25 | 9.25 | 8.54 | 9.25 |
| subset 3, `legacy rate --seconds 8` | `new_O3` | 9.45 | 9.50 | 9.55 | 9.55 | 9.40 | 9.50 |

* **The hypothesis cannot be tested here: the `-O3` regression does not occur with Apple clang 14.** `oldhdr_O3` is
  not several times slower than `oldhdr_O2`: it is 1.04 times as fast on mode 4 (48.76 against 46.81, the ranges
  apart) and on the nonce (39.21 against 37.85, apart), and the same on the subsets. `new_O3` is not slower either.
  By the test as set, neither confirmed nor refuted; what the M5 report saw needs Apple clang 21 (or that machine).
* **`-O3` against `-O2` on the new header:** mode 4 1.025 times (70.87 against 69.14, the ranges apart), nonce 1.05
  times (55.48 against 52.69, the ranges touching at 53.23), subsets the same (medians equal, ranges overlap). About
  the gain `-O3` gives the other two trees (1.03 to 1.04; on `base` the ranges overlap).
* **`new_O2` against `base_O2`: above, not a regression.** Mode 4 2.11 times (69.14 against 32.70), the nonce 1.98
  times (52.69 against 26.61), subset 1 1.045, subset 2 1.03 (both with the ranges apart), subset 3 1.03 (ranges
  overlap). Of that, `cpu_wide.h` (`base` to `oldhdr`, from `39949ac`) gives 1.43 on mode 4 and 1.42 on the nonce;
  the header (`oldhdr` to `new`) gives 1.48 and 1.39. The subsets gain 3 to 4%.
* For scale: `new_O2` on mode 4, 69.1 million a second on the 8 CPU cores, is above `search_metal` on this machine's
  GPU, 54.4 million (section 3). The earlier `macbook-m3-metal-main.md` had the ARM CPU build at 16 to 18 million on
  the lock without pins.

### c. The hits of `new_O3` [measured]

`new_O3` was as fast as `new_O2` or faster everywhere, so it was copied to a temporary directory as
`search_armsha_cpu` and `tests/run.py` was run in a Python that had `qsb2.solver.SOLVER_DIR` set to that directory:
`0 failed, 4 skipped` (165 ok, the four skips `verifier/`). That covers the tests run in that process: every
`search_armsha_cpu` hit check of modes 4, 7 and 8 at every `--lanes`, against Python. The tests that start
`python3 -m qsb2` as a new process use `solver/` and so the `-O2` build.

## 3. Hybrid: both builds at once [measured]

`search_metal` (GPU) and `search_armsha_cpu` (`-O2`, from `build.sh`). Three rounds, each of `p2wsh rate --hybrid
--seconds 20` and `legacy rate --hybrid --seconds 10` with the default 8 CPU threads, `--cpu-threads 7` (all cores but
one) and `--cpu-threads 4` (the performance cores), the three thread counts in a rotated order each round; then one
`p2wsh rate --hybrid --seconds 180`. Millions of tries a second, rounds 1 / 2 / 3. "Alone" is each build by itself
(the CPU build at the thread count of the row); "at once" is each while the other runs; the sum is of the two at once.

| search | CPU threads | GPU alone | CPU alone | GPU at once | CPU at once | sum | sum / GPU alone | sum / faster alone |
|---|---|---|---|---|---|---|---|---|
| SegWit | 8 (default) | 53.8 / 54.4 / 54.4 | 69.5 / 69.7 / 68.3 | 50.5 / 50.4 / 50.0 | 69.8 / 69.9 / 69.8 | 120.3 / 120.3 / 119.8 | 2.23 / 2.21 / 2.20 | 1.73 / 1.73 / 1.75 |
| SegWit | 7 | 53.8 / 54.3 / 54.5 | 62.5 / 63.3 / 63.6 | 53.8 / 54.2 / 54.5 | 63.7 / 64.4 / 64.5 | 117.6 / 118.6 / 119.0 | 2.19 / 2.19 / 2.18 | 1.88 / 1.88 / 1.87 |
| SegWit | 4 | 53.9 / 54.4 / 54.5 | 44.4 / 44.8 / 44.8 | 54.2 / 54.5 / 54.4 | 44.2 / 44.8 / 44.8 | 98.3 / 99.3 / 99.2 | 1.83 / 1.82 / 1.82 | 1.83 / 1.82 / 1.82 |
| SegWit | 8, 180 s | 53.9 | 69.7 | 51.0 | 68.7 | 119.7 | 2.22 | 1.72 |
| nonce | 8 (default) | 53.4 / 54.0 / 53.9 | 51.4 / 53.5 / 53.3 | 53.4 / 53.8 / 53.8 | 53.3 / 53.5 / 53.5 | 106.8 / 107.3 / 107.3 | 2.00 / 1.99 / 1.99 | 2.00 / 1.99 / 1.99 |
| nonce | 7 | 53.5 / 53.8 / 54.0 | 47.0 / 47.0 / 47.2 | 53.9 / 53.8 / 54.1 | 47.5 / 47.4 / 47.5 | 101.4 / 101.3 / 101.6 | 1.90 / 1.88 / 1.88 | 1.90 / 1.88 / 1.88 |
| nonce | 4 | 53.6 / 53.8 / 53.7 | 35.2 / 35.4 / 33.1 | 53.8 / 54.1 / 54.1 | 35.3 / 35.5 / 35.5 | 89.2 / 89.6 / 89.6 | 1.66 / 1.67 / 1.67 | 1.66 / 1.67 / 1.67 |
| subset 1 | 8 (default) | 11.88 / 11.92 / 11.94 | 10.18 / 10.45 / 10.41 | 11.49 / 11.88 / 11.88 | 9.78 / 10.22 / 10.22 | 21.3 / 22.1 / 22.1 | 1.79 / 1.85 / 1.85 | 1.79 / 1.85 / 1.85 |
| subset 1 | 7 | 11.84 / 11.81 / 11.55 | 9.38 / 9.38 / 9.42 | 11.61 / 11.81 / 11.94 | 9.13 / 9.15 / 9.32 | 20.7 / 21.0 / 21.3 | 1.75 / 1.77 / 1.84 | 1.75 / 1.77 / 1.84 |
| subset 1 | 4 | 11.81 / 11.69 / 11.88 | 6.16 / 6.22 / 6.22 | 11.84 / 11.96 / 11.92 | 5.95 / 5.97 / 5.98 | 17.79 / 17.94 / 17.90 | 1.51 / 1.53 / 1.51 | 1.51 / 1.53 / 1.51 |
| subset 2 | 8 (default) | 11.73 / 11.86 / 11.88 | 9.88 / 10.06 / 10.02 | 11.86 / 11.86 / 11.98 | 9.71 / 9.75 / 9.69 | 21.6 / 21.6 / 21.7 | 1.84 / 1.82 / 1.82 | 1.84 / 1.82 / 1.82 |
| subset 2 | 7 | 11.84 / 11.79 / 11.98 | 9.00 / 9.04 / 9.08 | 11.96 / 11.84 / 11.90 | 8.61 / 8.61 / 8.61 | 20.6 / 20.4 / 20.5 | 1.74 / 1.73 / 1.71 | 1.74 / 1.73 / 1.71 |
| subset 2 | 4 | 11.84 / 12.03 / 11.90 | 5.95 / 5.97 / 5.97 | 11.84 / 11.88 / 11.88 | 5.82 / 5.82 / 5.82 | 17.66 / 17.70 / 17.70 | 1.49 / 1.47 / 1.49 | 1.49 / 1.47 / 1.49 |
| subset 3 | 8 (default) | 11.13 / 11.36 / 11.36 | 9.62 / 9.67 / 9.50 | 11.06 / 11.34 / 11.36 | 9.30 / 9.13 / 9.32 | 20.4 / 20.5 / 20.7 | 1.83 / 1.80 / 1.82 | 1.83 / 1.80 / 1.82 |
| subset 3 | 7 | 11.11 / 11.13 / 11.39 | 8.69 / 8.69 / 8.73 | 11.18 / 11.13 / 11.43 | 8.39 / 8.38 / 8.39 | 19.57 / 19.50 / 19.82 | 1.76 / 1.75 / 1.74 | 1.76 / 1.75 / 1.74 |
| subset 3 | 4 | 11.15 / 11.34 / 11.37 | 5.70 / 5.75 / 5.75 | 11.07 / 11.30 / 11.37 | 5.52 / 5.63 / 5.62 | 16.59 / 16.93 / 17.00 | 1.49 / 1.49 / 1.49 | 1.49 / 1.49 / 1.49 |

Medians and what they mean:

| search | GPU alone | CPU alone, 8 threads | sum, 8 threads | 7 threads | 4 threads | sum / GPU alone, 8 threads |
|---|---|---|---|---|---|---|
| SegWit (mode 4) | 54.4 | 69.5 | **120.3** | 118.6 | 99.2 | **2.21** |
| nonce | 53.9 | 53.3 | **107.3** | 101.4 | 89.6 | **1.99** |
| subset 1 | 11.9 | 10.4 | **22.1** | 21.0 | 17.9 | **1.85** |
| subset 2 | 11.9 | 10.0 | **21.6** | 20.5 | 17.7 | **1.82** |
| subset 3 | 11.4 | 9.6 | **20.5** | 19.6 | 16.9 | **1.82** |

* **The two builds barely slow each other here.** With 8 CPU threads the GPU build keeps 92 to 95% of its rate on
  mode 4 and 97 to 101% on the legacy searches; the CPU build keeps 99 to 102% on mode 4 and 94 to 104% on legacy.
  The CPU runs covered 92 to 99% of the GPU run's time; the GPU build took 0.03 to 0.05 s from its start to its
  search.
* **8 threads is best on every search**, then 7, then 4. On mode 4, 7 threads give the GPU build back its full rate
  (100%) but the CPU build loses more than that (63.3 against 69.5 alone at 8): 118.6 against 120.3.
* **Heat:** the 180 s window gave 119.7 million (GPU 51.0 at once, 95%; CPU 68.7, 99%), 2.22 times the GPU build
  alone: no loss against the 20 s windows. No thermal warning was recorded.
* The share of the subset ranks for the CPU build that these rates imply (`--cpu-share`): 0.45 to 0.46 at 8 threads,
  0.42 to 0.44 at 7, 0.33 at 4.

Expected time to sign at these rates **[estimate: the expected tries of `Lock.figures()` and `owner_tries()` at the
medians above; no solver starts]**:

| | GPU alone | CPU alone, 8 threads | hybrid, 8 threads | hybrid, 7 | hybrid, 4 |
|---|---|---|---|---|---|
| SegWit level 80, 2^31.79 | 68 s | 53 s | 31 s | 31 s | 37 s |
| SegWit level 87, 2^37.79 | 73 min | 57 min | 33 min | 33 min | 40 min |
| legacy level 124, 2^28.71 | 24.1 s | 27.6 s | 13.0 s | 13.7 s | 15.9 s |
| legacy level 132, 2^35.15 | 12.2 min | 12.5 min | 6.2 min | 6.5 min | 7.4 min |
| legacy level 140, 2^41.27 | 16.9 h | 17.8 h | 8.7 h | 9.2 h | 10.5 h |

Level 140 uses every-hit rounds in a hybrid search, which none of these runs exercised.

## 4. Whole spends on regtest [measured]

`BITCOIN_BIN=/opt/homebrew/opt/bitcoin/bin`, five rounds, the four commands in turn, in reverse order every other
round; every run made, each with a new lock. "Search" is the command's own figure (the solver's clock without
`--hybrid`, Python's clock with it; the SegWit demo prints it in whole seconds); "wall" is `/usr/bin/time` of the
whole command, node start included.

Every spend was accepted by the model and mined; the same scriptSig or witness paying one satoshi less was refused by
the model; the consensus library was not built, so its check was skipped. The SegWit spends (51 witness items, 1,060
vB) were accepted by the mempool under the default relay rules. The legacy spends were refused by the mempool
(`scriptsig-size`), and so was the legacy funding transaction (`scriptpubkey`), as every legacy lock and spend is
nonstandard; both were mined with `generateblock`.

### Legacy, level 124, D = 56

`legacy demo --level 124 --D 56` (`search_metal` alone):

| round | search | stages: nonce; subsets 1, 2, 3 (s, in the solver) | wall | tries | nonces that passed component 0 | txid (regtest) |
|---|---|---|---|---|---|---|
| 1 | 10.6 s | 4.0; 1.2, 4.0, 1.3 | 12.90 s | 276,819,739 | 1 | `e8fa0f14bfae0fe74c3032c6efa16171b2d78e82896b9b2b18e568b01633962f` |
| 2 | 11.3 s | 3.1; 5.0, 1.3, 1.7 | 12.83 s | 251,196,634 | 1 | `75e4d94a5c0bc8d7137e0727908887c06c44ceddbfa9cfec26ea6ce5c94591e4` |
| 3 | 14.4 s | 6.3; 5.8, 1.4, 0.7 | 15.85 s | 427,159,146 | 1 | `487c31f8e7d65c9fb6d92da723a55c5cc282b28b195f775c17230ad61d0f6bbe` |
| 4 | 30.4 s | 4.5; 8.9, 5.0, 11.5 | 32.51 s | 522,988,204 | 3 | `3254a5cdeeaf1963c7eb0f1da0b94c61cdbec41705bdcc48d072db369fb3b412` |
| 5 | 28.5 s | 3.6; 12.0, 9.2, 3.3 | 30.15 s | 474,731,200 | 3 | `cdf68baa4f1478defa44b99e319fad1f27e64edf115a7abf0d9ed734390a0c49` |

Mean 19.0 s, median 14.4 s; wall mean 20.8 s, median 15.9 s. Not counted: nothing (a single search counts every try).

`legacy demo --level 124 --D 56 --hybrid` (8 CPU threads, the share calibrated):

| round | search | stages (s, by the clock) | wall | tries counted | not counted | nonces used up | share (calibration) | starts, GPU / CPU | txid (regtest) |
|---|---|---|---|---|---|---|---|---|---|
| 1 | 33.8 s | 5.3; 15.5, 3.1, 9.8 | 36.20 s | 812,041,373 | 13 runs, at least 53,340,000, no estimate | 5 | 0.555 | 16 / 21 | `948b2a7a63b012deb7a8ef2560b5f8f2f924007af0157f641cb18e151b1b4241` |
| 2 | 14.1 s | 2.6; 7.3, 0.9, 3.3 | 16.54 s | 284,459,810 | 6 runs, at least 0, no estimate | 2 | 0.560 | 8 / 13 | `582625c3fc3461dad17aea806e2984c10fad133ef67e36e79e92f7f078630157` |
| 3 | 26.5 s | 3.5; 12.3, 7.0, 3.8 | 28.89 s | 593,756,319 | 8 runs, at least 61,840,000, no estimate | 4 | 0.534 | 12 / 17 | `619e6208198d87cf2bfce11b7c07a6a828cdd9f7a1a9646576a289c299c4b133` |
| 4 | 5.2 s | 1.4; 2.0, 0.4, 1.3 | 7.99 s | 104,899,592 | 4 runs, at least 0, no estimate | 1 | 0.477 | 5 / 10 | `47591bb1d2aa6ebc5176b4423a27136dedc48f435e51a11f05bbebbf747f5903` |
| 5 | 5.2 s | 1.1; 2.4, 1.6, 0.2 | 7.76 s | 115,788,829 | 5 runs, at least 0, no estimate | 1 | 0.473 | 5 / 10 | `299c1d11d04053328e2db3c5ff85bf827e7799408ea3a40e28aef42e761a8631` |

Mean 17.0 s, median 14.1 s; wall mean 19.5 s, median 16.5 s.

**No gain shown.** By the clock the five hybrid spends took a mean of 17.0 s against 19.0 s, medians 14.1 against
14.4 s, with ranges of 5.2 to 33.8 s and 10.6 to 30.4 s: one search's length is mostly luck, and five each cannot
tell a difference of this size. The rates promise 13.0 s against 24.1 s **[estimate, above]**. What the hybrid runs
show is what `docs/hybrid.md` warns of: the GPU build was started 5 to 16 times and the CPU build 10 to 21 times in
a search of 5 to 34 s, 4 to 13 runs were stopped and their tries are not counted (and have no estimate, since the
calibration run's rate is not kept), and the calibration gave the CPU build 0.47 to 0.56 of the ranks where its rate
is 0.45 of the sum. The "nonces used up" of a hybrid search and the "nonces that passed component 0" of a single
one are not the same count, so they are given but not compared.

### SegWit, level 80

`p2wsh demo --level 80 --real` (`search_metal` alone, the default solver) and `--hybrid` (8 CPU threads). The demo
prints no txid.

| round | alone: search | wall | tries | hybrid: search | wall | found by | tries counted (GPU + CPU) | not counted | starts, GPU / CPU |
|---|---|---|---|---|---|---|---|---|---|
| 1 | 31 s | 33.10 s | 1,686,110,208 | 98 s | 99.94 s | `search_metal` | 11,757,682,688 (4,936,695,808 + 6,820,986,880) | 1 run, at least 0, about 5,644,455 | 1 / 14 |
| 2 | 53 s | 54.81 s | 2,906,652,672 | 65 s | 65.91 s | `search_armsha_cpu` | 4,469,030,912 (0 + 4,469,030,912) | 1 run, at least 3,057,540,000, about 3,243,149,167 | 1 / 9 |
| 3 | 9 s | 10.32 s | 478,150,656 | 51 s | 52.29 s | `search_metal` | 5,783,945,216 (2,562,719,744 + 3,221,225,472) | 1 run, at least 0, about 228,599,488 | 1 / 7 |
| 4 | 29 s | 30.42 s | 1,564,475,392 | 10 s | 11.27 s | `search_metal` | 648,019,968 (473,956,352 + 174,063,616) | 1 run, at least 347,040,000, about 481,213,083 | 1 / 2 |
| 5 | 82 s | 83.96 s | 4,458,545,152 | 28 s | 29.47 s | `search_armsha_cpu` | 1,900,019,712 (0 + 1,900,019,712) | 1 run, at least 1,262,440,000, about 1,373,081,637 | 1 / 4 |

Alone: mean 40.8 s, median 31 s. Hybrid: mean 50.4 s, median 51 s.

**By the clock these five do not show a gain; the tries show why.** The hybrid searches drew long: 2^32.48 tries a
spend on average (counted plus the estimate for the stopped run), against 2^31.05 for the searches alone and
2^31.79 expected. Over the five, the searches alone made 54.4 million tries a second and the hybrid ones 118.6
million **[the hybrid figure includes the estimated tries of the stopped runs: 5.33 billion of 29.89 billion]**,
2.18 times, as the rates say. A SegWit hybrid search starts the GPU build once and has no rounds to lose, so nothing
of the legacy search's trouble applies; five spends are too few to see a factor of two through the luck of the draw.

## 5. Metal `--run` for the legacy subsets [measured]

`search.cu` reads its options left to right and a later `--run` sets the value again; `search_metal.cpp` adds
`--run 64` only when no `--run` is given. So wrappers named `metal_run16` to `metal_run128` (names not ending in
`_cpu`, so `qsb2` takes them as GPU builds), each `exec solver/search_metal "$@" --run N`, set N. `search_metal` caps
a subset launch at 2^21 tries whatever `--batch` asks, so `--batch` was not swept.

First `python3 -m qsb2 legacy rate --solver <wrapper>` as asked, once for each setting from 16 up: 2^32 nonce tries
and 2^30 tries of each subset component, 80 to 107 s each. Then two rounds of `--seconds 20` (2^26 tries a
component), from 128 down and from 16 up. Millions of tries a second:

| `--run` | nonce, full | subset 1: full / 20 s round 1 / round 2 | subset 2: full / 1 / 2 | subset 3: full / 1 / 2 |
|---|---|---|---|---|
| 16 | 53.87 | 10.17 / 9.93 / 9.87 | 10.11 / 10.00 / 10.06 | 10.04 / 9.60 / 9.59 |
| 32 | 54.17 | 11.72 / 11.34 / 11.28 | 11.60 / 11.59 / 11.61 | 11.46 / 10.93 / 10.95 |
| 64 (the default) | 54.19 | 12.22 / 11.71 / 11.86 | 12.05 / 12.03 / 11.90 | 11.88 / 11.34 / 11.32 |
| 128 | 54.14 | **12.38** / **12.09** / **12.14** | **12.23** / **12.20** / **12.20** | **12.03** / **11.43** / **11.45** |

The nonce search (mode 7) does not use `--run`: 53.87 to 54.19 in the full runs, 53.85 to 54.12 in the 20 s runs.
On the subsets, 128 is ahead of 64 in all nine pairs, by 0.8 to 3.2%: full runs 1.3, 1.4 and 1.3%, the 20 s rounds
0.8 to 3.2%. 32 is 2 to 5% under 64, and 16 15 to 17% under. The earlier sweep on this machine
(`macbook-m3-metal.md`, an older build, one round, 2^25 tries) had 64 ahead of 128 by 3%, within its spread; 256 was
not tried here.

## 6. SegWit again, on the branch at `bd3ca3d` [measured]

A short pass on the branch as it is after the rewrite (`bd3ca3d` and this report; `solver/` unchanged, so the same
binaries), with the lock with tags that `p2wsh rate` and `p2wsh demo` now use, and the SegWit searches of
`b93fb7c` and `d826438`. About five minutes in all, 17:18 to 17:22, on mains.

`p2wsh rate --hybrid --seconds 20`, two rounds, 8 CPU threads, millions of tries a second (round 1 / round 2):

| | GPU alone | CPU alone | GPU at once | CPU at once | sum | sum / GPU alone | sum / faster alone |
|---|---|---|---|---|---|---|---|
| lock with tags, level 80 | 57.1 / 57.1 | 85.0 / 84.7 | 55.9 / 55.9 | 85.5 / 85.5 | **141.4 / 141.4** | **2.48 / 2.48** | 1.66 / 1.67 |

The GPU build keeps 98% of its rate at once and the CPU build 101%; the CPU runs covered 97% of the GPU run. The
GPU figures of the two rounds are the same to the last digit: a fixed number of tries timed to 0.01 s, as in
section 5. Each try of this lock is cheaper than one of the lock with pins: 57.1 against 54.4 million alone on the
GPU, 85.0 against 69.5 on the CPU.

The lock with tags at level 80 expects 2^27.46 tries, against 2^31.79 for the lock with pins
(`p2wsh_tags.TagLock.level(80)`): 3.2 s on the GPU build alone, 2.2 s on the CPU build alone, 1.3 s both at once
**[estimate]**. Level 85, 2^32.90: 140 s, 94 s and 57 s; level 88, 2^35.46: 14 min, 9.3 min and 5.6 min
**[estimate]**.

`p2wsh demo --level 80 --real --hybrid` three times, then `p2wsh demo --level 80 --real` (`search_metal` alone)
three times. The lock: 113 commitments, 8 positions in 3 groups with a tag each, a 2,686-byte script. Every spend
(45 witness items, 1,179 or 1,180 vB) was accepted by the model and by the mempool under the default relay rules and
mined; the same witness paying one satoshi less was refused by the model; no consensus library.

| run | hybrid: search | wall | found by | tries counted | not counted | starts, GPU / CPU | alone: search | wall | tries |
|---|---|---|---|---|---|---|---|---|---|
| 1 | 2 s | 3.89 s | `search_armsha_cpu` | 90,177,536 | 2 runs, at least 0, no estimate | 1 / 1 | 1 s | 3.63 s | 62,914,560 |
| 2 | 1 s | 3.52 s | `search_armsha_cpu` | 69,206,016 | 2 runs, at least 0, no estimate | 1 / 1 | 2 s | 4.12 s | 100,663,296 |
| 3 | 1 s | 3.25 s | `search_armsha_cpu` | 54,525,952 | 2 runs, at least 0, no estimate | 1 / 1 | 3 s | 5.10 s | 150,994,944 |

At level 80 a search now lasts a second or two and the wall time is mostly the node and Python; these six say
that the new hybrid SegWit search works end to end with one start of each build, and nothing about speed. A level
whose search lasts a minute or more (85 and up) would; none was run.

## Not done

* The M5 and Apple clang 21 of the original `-O3` report: not at hand. Whether `-O3` is safe for arm64 there is not
  shown by anything here.
* `verifier/` was not built (it needs crates from the network), so no check by Bitcoin Core's consensus library, in
  the tests or in the demos.
* `build.sh` with `-O3` for arm64 was not tried as a change; `new_O3` was timed and its hits checked in process only
  (section 2c); the tests that run `python3 -m qsb2` in a new process used the `-O2` build.
* Hybrid demos with `--cpu-threads 4`, with `--cpu-share 0.45` (which leaves the calibration out), or at level 132 or
  140: not run. Level 140's every-hit rounds were not exercised at all.
* More than five demos of each kind: the SegWit and legacy demos above cannot separate a factor of two from luck.
  Twenty or more of each, or a fixed lock and transaction searched to the same hit, would.
* `p2wsh demo` and `p2wsh spend` without `--hybrid` take `search_metal` (`solver.default_solver`), which is the slower
  of the two builds on this machine for SegWit (54.4 against 69.5 million). Not changed: no code was to change here.
* Xcode's ahead-of-time `search.metallib`: no Xcode.
* The x86-64 side of `39949ac` and the CUDA build: nothing x86 or CUDA here.
* On the branch as it now is (`bd3ca3d`), only the short pass of section 6: two rate rounds, no 4- or 7-thread
  rows, no long window, and demos at level 80 only, which are too short to time. Hybrid SegWit demos at level 85 or
  higher, against the single search, were not run.

## Verdicts

* **arm64 rewrite: keep.** At `-O2` it makes `search_armsha_cpu` 1.48 times as fast on mode 4 and 1.39 times on the
  nonce on top of `cpu_wide.h`, and 2.11 and 1.98 times `d021ad9` with both, with the same hits (tests 1 and 2c). It
  also makes the code shape the same at every level. **Can arm64 use `-O3`?** On this M3 with Apple clang 14, yes:
  `-O3` is 1.025 times on mode 4 and 1.05 times on the nonce, the subsets the same, and its hits pass. But the
  regression it was written for did not reproduce here at all, even with the old header, so this says nothing about
  Apple clang 21. Keeping `-O2` in `build.sh` until an M5 or clang 21 run costs 2.5 to 5% here.
* **Hybrid, SegWit: worth using on this machine**, with the default 8 CPU threads. On the branch as it is (section 6,
  the lock with tags): 141 million tries a second, 2.48 times the GPU build alone and 1.66 times the CPU build alone,
  each build at 98 to 101% of its rate alone. Measured at `39949ac` on the lock with pins: 120 million, 2.2
  times the GPU build alone and 1.7 times the CPU build alone, steady over 180 s, and 118.6 million over the demos'
  own tries. The five demos by the clock do not show it, for the luck of the draw given above.
* **Hybrid, legacy: not shown, so not as the default at level 124.** The rates say 1.8 to 2.0 times; the five
  demos show no gain by the clock (median 14.1 against 14.4 s) with 5 to 16 GPU starts a search. At level 132 and
  up, where a search lasts minutes and its rounds are long, the rates suggest about twice as fast **[estimate]**:
  that needs its own demos.
* **`--run`:** **128 is the best of 16, 32, 64 and 128 on this M3, by about 1 to 3% over the default 64**, ahead in all nine
  pairs measured. The gain is small; 256 and above were not tried, and the default in `search_metal.cpp` was not
  changed. 16 and 32 are worse (15 to 17% and 2 to 5% under 64).
