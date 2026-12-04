# A MacBook M2: the CPU builds on ARM cores, and its GPU

The search of SegWit PQSB with pins (mode 4) and of the legacy lock with four components (modes 7 and 8) on an Apple
M2, with the three builds `solver/build.sh` makes there: `search_armsha_cpu`, `search_cpu` and `search_metal`, all
from `implementation-app/` at commit `944bc93`, unchanged. `docs/opt-cpu.md` and `solver/README.md` say no ARM core
was measured and that `sha256_compress_kw_x4` of `sha256_armv8.h` was never run; this is that measurement. Marks:
**[measured]** ran on this machine; **[estimate]** is computed from measured rates. Every spend ran on a local regtest
node; nothing went to mainnet. The measurement was made by an outside reader of the repository, not by its authors.

## The machine

| | |
|---|---|
| model | MacBook Pro 13-inch (`Mac14,7`) |
| chip | Apple M2: 8 CPU cores, 4 performance and 4 efficiency; a 10-core GPU, Metal 4 |
| memory | 8 GB |
| system | macOS 26.4 (25E246) |
| compiler | Apple clang 16.0.0, Command Line Tools; no Xcode |
| Python | 3.14.8 |
| power | on mains, low power mode off |
| other load | **not a quiet machine**: other programs took between one and three CPU cores throughout. The CPU rates below are therefore low rather than high; the spread between rounds shows it. Nothing else was on the GPU |
| node | Bitcoin Core 30.0, regtest |
| consensus library | `verifier/` built with Rust 1.93.1 (`bitcoinconsensus` 0.106.0+26.0) |

## Checks [measured]

* `solver/build.sh` builds the three programs with no change and no warning that stops it. Without Xcode the Metal
  kernels are compiled when `search_metal` starts, as on the M3.
* `python3 tests/run.py`: 321 ok, 0 failed, 0 skipped. `python3 tests/pins.py`: 0 failed. `python3 tests/scan.py` with
  `BITCOIN_BIN` set: 67 ok, 0 failed, 0 skipped. `python3 tests/run.py --regtest`: 0 failed, 0 skipped.
* Among them, the hits of `search_armsha_cpu` and of `search_cpu` are exactly Python's at every width (`--lanes 0`,
  1, 4, 8, 16 and the default), for mode 4 and for modes 7 and 8. So `sha256_compress_kw_x4` of `sha256_armv8.h`,
  which `--lanes 4` and wider run in `search_armsha_cpu`, has now run on an ARM core and agrees with Python.

## Rates, fixed tries [measured]

The way of `docs/opt-cpu.md`: a fixed number of tries of one job at the launch sizes Python passes (2^20 for mode 4,
65,536 for modes 7 and 8), 8 threads, five rounds with every build once a round, the solver's own clock. Mode 4: one
transaction of the lock with pins of level 64 at its real lengths. Modes 7 and 8: the jobs of
`legacy_four_solver.rates` for a lock of level 124, mode 8 on component 1. 120 million tries a run in modes 4 and 7
and 30 million in mode 8; a quarter of that for `--lanes 0` and `--lanes 1`, an eighth for `search_cpu --lanes 1`.
Million tries a second, the median and the rounds:

| build | mode 4, SegWit | mode 7, legacy nonce | mode 8, legacy subsets |
|---|---|---|---|
| `search_armsha_cpu` (its default, the path of `--lanes 1`) | 22.02 (20.44 to 22.47) | 16.39 (14.78 to 18.66) | 6.21 (5.67 to 7.43) |
| `search_armsha_cpu --lanes 1` | 24.39 (23.81 to 24.79) | 17.75 (16.39 to 18.07) | 7.08 (3.79 to 7.21) |
| `search_armsha_cpu --lanes 4` | 11.73 (11.19 to 12.59) | 9.02 (8.74 to 9.29) | 1.71 (1.37 to 2.09) |
| `search_armsha_cpu --lanes 0` | 13.27 (12.82 to 13.89) | 10.99 (9.90 to 11.41) | 3.36 (2.65 to 3.75) |
| `search_cpu` (its default, 4 lanes of NEON) | 12.16 (11.92 to 12.45) | 8.04 (7.70 to 9.37) | 1.78 (1.72 to 1.98) |
| `search_cpu --lanes 1` | 5.64 (5.34 to 5.79) | 4.36 (4.09 to 4.50) | 0.84 (0.74 to 0.94) |
| `search_cpu --lanes 0` | 4.47 (4.34 to 4.67) | 3.06 (2.72 to 3.16) | 0.72 (0.61 to 0.79) |
| `search_metal` (launches of 2^24) | 33.43 (33.43 to 33.52) | 41.96 (41.67 to 41.96) | 5.55 (5.42 to 5.91) |

What this says about the ARM code:

* The default of `search_armsha_cpu` is the right one on this core. The first two rows are the same code path; the
  second ran a quarter of the tries, so the difference between them is the length of the run, not the width.
* `--lanes 4` in `search_armsha_cpu` is correct and about half as fast as `--lanes 1`: 11.7 against 24.4 million in
  mode 4, 1.7 against 7.1 in mode 8.
* `search_cpu`, the build with no SHA instructions, runs its 4 lanes of NEON at 12.2 million in mode 4: 2.7 times its
  own `--lanes 0`, and half of `search_armsha_cpu`.
* The runs of `search_metal` here are short (120 million tries is 7 launches); the longer runs below give its rate.

## Rates, as the commands print them [measured]

`python3 -m qsb2 p2wsh rate --solver solver/NAME --seconds 30`, on the lock of level 80, one round each:

| build | tries a second | level 80 | level 87 | level 88 | level 95 |
|---|---|---|---|---|---|
| `search_metal` | 41,758,173 (1,610,612,736 tries in 38.57 s) | 89 s | 95 min | 6.3 h | 17 days |
| `search_armsha_cpu` | 20,861,508 (1,073,741,824 tries in 51.47 s) | 3 min | 3.2 h | 12.6 h | 34 days |
| `search_cpu` | 9,972,735 (343,560,737 tries in 34.45 s) | 6 min | 6.6 h | 26.4 h | 70 days |

The times are the command's own **[estimate]**: the expected tries at this rate. Levels 64 and 72: under a second with
each build. An earlier round of `search_metal` gave 41,798,053.

`python3 -m qsb2 legacy rate --solver solver/NAME --seconds 60`, on the lock of level 124, one round each:

| build | nonce | subsets 1, 2, 3 | level 124 | level 132 | level 140 |
|---|---|---|---|---|---|
| `search_metal` | 41,714,912 | 6,618,231, 6,724,335, 6,231,092 | 41 s | 16 min | 23.9 h |
| `search_armsha_cpu` | 14,153,688 | 5,968,670, 5,928,345, 6,117,490 | 54 s | 46 min | 56.9 h |

On this M2 the 8 cores search the subset components about as fast as the GPU (6.0 against 6.5 million a second),
and the GPU is ahead only on the nonce. The M3 of `macbook-m3-metal-main.md` gave about 12 million subset tries a
second on its GPU; the settings of `search_metal` (64 ranks a thread, launches of 2^24) are those found best on that
M3 and were not swept here.

## The signer's expected tries against counted solutions [measured]

`PinLock.owner_tries` is **[counted]** in `docs/pins.md`, and the paper's argument takes a nonce of 32 bytes in an
`OP_RETURN` where a spend really uses its locktime and sequence number. This counts solutions with the real nonces.
`benchmarks/hits_against_formula.py`: for 8 new locks of a level, whole ranges of locktimes at several sequence
numbers are searched with `--max-hits 2^30`, so the search does not stop at a hit, and every report of the solver is
checked as `p2wsh spend` checks it (`PinLock.try_tx`): once with the level's cutoff, a solution the signer would
publish, and once with none, a solution whose pins can be met whatever it leaves a forger. Levels 64 and 72 at their
real lengths, with `search_metal`; the layouts of levels 80 and 87 with every position at 59 bytes (`test=True`),
where solutions are frequent, with `search_armsha_cpu`.

| lock | tries | reports of the solver | pins met: counted, expected | within the cutoff: counted, expected | ratio | kept: counted, `KEPT` |
|---|---|---|---|---|---|---|
| level 64, real lengths | 2^32 | 130,734 | 79,693, 79,736.8 | 75,686, 75,909.4 | 0.997 | 0.9497, 0.952 |
| level 72, real lengths | 2^34 | 1,966 | 1,189, 1,245.9 | 1,118, 1,186.1 | 0.943 | 0.9403, 0.952 |
| 79 commitments, 9 positions, 4 pins, all 59 bytes | 2^22 | 32,705 | 19,893, 19,934.2 | 18,933, 18,977.4 | 0.998 | 0.9517, 0.952 |
| 88 commitments, 8 positions, 6 pins, all 59 bytes | 2^20 | 36,653 | 20,167, 20,043.3 | 18,994, 18,981.0 | 1.001 | 0.9418, 0.947 |

* The expected counts are the tries over `owner_tries(kept=1)` and over `owner_tries()`. One standard deviation of a
  count of 75,686 is 0.4% of it, of 18,933 0.7%, of 1,118 3.0%: the three large counts agree with the formula within
  one, and level 72 is 1.9 below it, on 1,118 solutions.
* The layout with 6 pins, which `docs/pins.md` lists as not reviewed, meets its formula too on the signer's side:
  18,994 solutions that leave a forger 2 arrangements, against 18,981 expected. This says nothing about the forger's
  bound.
* `sample(79, 9, 4, 60000)` and `sample(88, 8, 6, 60000)` with seed 7 give 0.9514 and 0.9447 for `KEPT`.
* About 6 in 10 reports of the solver are solutions: the others pass every position's test, and no choice of distinct
  entries meets the pins. `p2wsh spend` skips them the same way.
* The solver keeps at most `MAX_HITS` = 256 reports of one launch (`solver/shared.h`). A search stops at its first
  hit and never meets that limit; a count like this one has to take launches small enough (`--batch`), and the script
  stops if a job reports more than 64 a launch on average. A first attempt with launches of 65,536 tries at the test
  lengths lost most of its reports that way and is not in the table.

## SegWit spends, the lock with pins [measured]

`python3 -m qsb2 p2wsh demo --level L --real --solver solver/NAME`, each with a new lock: **five runs for each level and
build, every run made, none left out.** Every one of the 30 spends has 51 witness items and 1,060 vB, was accepted by
the model, by the consensus library and by the mempool under the default relay rules, and was mined; the same witness
paying one satoshi less was refused by both. Tries count whole launches. The expected tries are 2^15.79, 2^23.79 and
2^31.79.

Level 80, `search_metal`:

| time in the solver | tries | sequence numbers tried | txid (regtest) |
|---|---|---|---|
| 93.08 s | 3,867,148,288 (2^31.85) | 31 | `2f34afc972382c296d7e4931a8a8c1cf4756370a068d02d9c7d59ff96ae626db` |
| 19.14 s | 788,529,152 (2^29.55) | 2 | `7e29bc4987d34251271171dfcca58a2d99b041bad9212700ae6725ab94b12fa5` |
| 21.35 s | 884,998,144 (2^29.72) | 2 | `3279d2cfa14449352eaaf345be18ae6111d4796ef6fca577b698157c41fddd36` |
| 26.92 s | 1,111,490,560 (2^30.05) | 3 | `4d7d3ed535aefbf996690b34db696b5c5d93f1e3368dbdae5ccbe8d43bf4491f` |
| 147.46 s | 6,115,295,232 (2^32.51) | 34 | `238af1522399045f1b52afb4cd5ef4f8a880a22f25af46260bf43905252d03a6` |

12,767,461,376 tries in 307.95 s: 41.5 million a second. Mean 61.6 s in the solver, median 26.9 s.

Level 80, `search_armsha_cpu`, 8 threads:

| time in the solver | tries | sequence numbers tried | txid (regtest) |
|---|---|---|---|
| 152.42 s | 2,920,284,160 (2^31.44) | 6 | `e1307637546b07609392ad4a7d21e59e2f56cb82bb6b971da9f5a644d7d52028` |
| 226.68 s | 4,044,357,632 (2^31.91) | 8 | `73bd1bd677846e5cb3d00f64c1e72433a09c7d0059aeedc149c5f194a75bc922` |
| 12.78 s | 197,132,288 (2^27.55) | 1 | `a979d051eb94f38713493fd1e94869625583b807a8eb0d6f70e0732685555507` |
| 358.45 s | 6,706,692,096 (2^32.64) | 14 | `7f9228bd6ff714c3597d8cb097f2451db4093e594d7e231d9e5850c488683ed6` |
| 33.62 s | 558,891,008 (2^29.06) | 2 | `1a71af3ae578dea08265d2d978c865aa09aed5a9dc71d8ce0588c3c604f16259` |

14,427,357,184 tries in 783.95 s: 18.4 million a second. Mean 156.8 s in the solver, median 152.4 s. Over these 13
minutes the cores gave 18.4 million where the runs of a few seconds above gave 21 to 24; the other load and the
efficiency cores are in that figure.

`docs/pins.md` lists level 72 as not yet spent at its real lengths: these are ten such spends. Level 72:
`search_metal` 0.14 to 1.01 s in the solver (104,857,600 tries in 2.65 s over the five);
`search_armsha_cpu` 0.08 to 0.97 s (67,633,152 tries in 3.03 s). Level 64: every spend in 0.03 s or less, 32,768 to
196,608 tries. Their transactions:

| level, build | txids (regtest) |
|---|---|
| 72, `search_metal` | `6e41762103838575131f4b8a6a77cdc687b1f8842253f8d4aed466ead50f0c5c`, `fd39b801509e2bfe824c6f6f78a1fdc20da71f90ab9e0618841fdde3545c47f4`, `fe52020a9118af8189a3a5b46a50ed074508b57e4f5a3726fe55692842f79169`, `4ab2c7c70e7db8aa8b39da6f54a33230e96fa6e9094cff9e89cd7692e28ef3eb`, `769408aa2cc36ff84f4166353d023ab6d9317bdb8cccecc2c5b25580b721953a` |
| 72, `search_armsha_cpu` | `55818c63fe23e6c5925b89cfd7887d51c2ab4624d905e4f1de9fb3762b70946c`, `216a80c9fb64264fe1ac1b1dca38c4d4b5c3b750355ddf78d426c808855f9ffd`, `805afc5de953f0340422ddf34e15cffb571b8acd4ad5fef708bd45e49a488ad6`, `692c1111b6ba3543a68dcbe152e4dac453874ae5cf75830029c6a1f86610e6ec`, `932db816f6971124d4dd17a544dd0cb835fa7890a130240e98f01f942c44f261` |
| 64, `search_metal` | `5a93b4ba76b4f429b1ed9359955f8c069092e7b21957bb6521b9069556302d17`, `1c5077b51422a68a1637a065d830b5490c577835494694428b2bfc4b323e11b1`, `c7c4c659a00c25848f2a0d3d3d7ddad83554bde39f551ab459a4f3ea582c1d31`, `ab1fed6886d6442f1c28d9ddbbb08adcb1e6d3491d13c55ec4c6de9878adc5aa`, `df96b9eaccf1bbfffc6638477821af45d76e009feab564f3d1e457daa70440c2` |
| 64, `search_armsha_cpu` | `7ccd1ef9db72018ecd3b345a118093384e0ea62bf0dc68b7bedda7ce3b06b92d`, `dd2fd47f5d7508494e339f1c8ae0ef72fee6a821a331c1aac69c30c78cd85ee3`, `8bc81eb61b5696380cabb7d02119e02133bb132268072bf6f95db78309fad09c`, `c51f8fc3b0cc0e86c5a7cc3b8382eefa90b0e03b81f432b8c25be1f4b2aab246`, `fe25daaf5d2b4aa037cc6a1b210b66735e77bab3848c26ef022d0bbbbc3fb321` |

A regtest chain is the machine's own: the txids record the runs, they are not on any public chain.

## Legacy spends at level 124 [measured]

`python3 -m qsb2 legacy demo --level 124 --D 56 --solver solver/NAME`, the level's own lengths, each with a new lock:
three runs for each build, every run made. The expected tries are 2^28.71. Each spend was accepted by the model and by
the consensus library, the same scriptSig paying one satoshi less was refused by both, and the spend was mined with
`generateblock`; the mempool refuses it (`scriptsig-size`), as every legacy spend.

`search_metal`:

| search | nonce | subsets 1, 2, 3 | tries | txid (regtest) |
|---|---|---|---|---|
| 8.9 s | 2.1 s | 0.7, 0.8, 4.7 s | 118,390,891 (2^26.82) | `9fb12fe733aa79231195b328219085741c8205df4cee349a5107eb444c71c50b` |
| 35.8 s | 4.9 s | 15.1, 6.2, 8.1 s | 398,322,389 (2^28.57) | `bd883adadabacb02ec60a4991f94e98699528765650ced1bc3219e9452c405cc` |
| 47.4 s | 5.0 s | 26.0, 12.2, 3.2 s | 491,496,829 (2^28.87) | `9418fa242deb15affdac5a0aea04fba8c8612198453a035f4a5c8aef440eff1c` |

`search_armsha_cpu`, 8 threads:

| search | nonce | subsets 1, 2, 3 | tries | txid (regtest) |
|---|---|---|---|---|
| 72.2 s | 37.8 s | 17.3, 7.7, 9.2 s | 762,085,226 (2^29.51) | `122299ee8f1d0bdaa8d682eb07877754cbc149f8bd26fa7a46c3369f0cac1516` |
| 22.4 s | 11.3 s | 4.8, 3.7, 2.6 s | 228,844,399 (2^27.77) | `3e55ea969f93f4445075af12351d54f439dd3e3a606d5d9cfa5f3bf89c6bf6db` |
| 26.1 s | 20.8 s | 0.6, 0.5, 4.1 s | 353,417,567 (2^28.40) | `6d1c045df4ca2bc1d878f0c65497070af60b7009949aafcf106f3068ffc8cb98` |

Three runs each say little about a mean; the estimates above (41 s and 54 s) are the figures to use.

## Beside the M3 [measured on each machine]

| search | M3 GPU, `macbook-m3-metal-main.md` | M2 GPU, here | M2, 8 cores, `search_armsha_cpu` |
|---|---|---|---|
| SegWit with pins, spends at level 80 | 51.6 million | 41.5 million | 18.4 million |
| legacy nonce, level 124 | 53.3 million | 41.7 million | 14.2 million |
| legacy subsets 1, 2, 3 | 12.1, 12.0, 11.8 million | 6.6, 6.7, 6.2 million | 6.0, 5.9, 6.1 million |

## Not done

* No quiet machine: see "other load". A run on an idle M2 should give higher CPU rates than these.
* One machine, one round of each `rate` command. No sweep of `--threads`, of `--batch`, or of the settings of
  `search_metal`; a short try at 4 and 6 threads ran while another program took most of the cores and is not reported.
* No spend above SegWit 80 or Legacy 124: the times of the higher levels are estimates.
* `search_metal` and a CPU build were not run at the same time on one search.
* The Python search was not measured.
* The ahead-of-time Metal build (`xcrun metal`): no Xcode on this machine.
