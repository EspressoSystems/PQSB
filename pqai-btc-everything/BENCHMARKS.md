# Benchmarks of the legacy lock with four components, against the paper's figures

2 December 2026. Marks: **[measured]** ran on the named machine; **[estimate]** is the expected tries at measured
rates; **[paper]** is the paper's own figure.

Updated 7 December 2026: "Against the paper's figures" and the SegWit sections compare with the paper as it now is
(`Paper/introspection-pqsb.tex`). That paper takes its rates and its measured spends from this archive, and its
SegWit lock is the lock with tags. The version of 2 December projected RTX 4090 times from assumed rates.

## What is in this archive

| folder | what it is |
|---|---|
| `implementation-cuda/` | an earlier snapshot: the legacy lock with four components, its Python search, and the solver's modes 7 and 8 in `solver/search.cu`, for NVIDIA GPUs and the CPU build |
| `implementation-metal/` | an earlier snapshot: the same lock with a Metal build of the solver for Apple silicon (`search_metal`), with its own modes 7 and 8 |
| `benchmarks/rtx5090.md` | the RTX 5090 rates and 36 spends, from `implementation-cuda/docs/legacy.md` |
| `benchmarks/macbook-m3-metal.md` | the M3 Python rates, and the M3 GPU rates and 8 spends of the earlier Metal build (`implementation-metal/`), as the MacBook session wrote it |
| `benchmarks/macbook-m3-metal-main.md` | the M3 GPU figures of the Metal builds in `implementation-app/`: legacy rates, 5 spends at level 124 and 1 at 132, 10 SegWit spends at levels 64 and 68 of the lock without pins, and 7 at level 80 of the lock with pins; the earlier spends rescaled to the faster build. These are the M3 GPU figures used below and in the paper |
| `benchmarks/rtx5090-segwit-tags.md` | the RTX 5090 on the SegWit lock with tags: seven runs of `p2wsh rate` at level 80, rates only |
| `benchmarks/macbook-m3-hybrid.md` | the M3 with the ARM build's SHA-256 rounds written out, the GPU and CPU builds at once (`--hybrid`), and the SegWit lock with tags: rates, and 6 spends of that lock at level 80 on regtest |
| `benchmarks/extrapolation.txt` | every setting of the paper built here, with its time at each machine's measured rates |

Both snapshots start from `implementation-main/`. They were written at the same time and each adds its own
`qsb2/legacy_four_solver.py` and its own modes 7 and 8, with different job formats. `implementation-app/` has both on
one job format. **Checked here [run]**, on Linux with Python 3.13 and Bitcoin Core 28.1 on regtest, neither GPU
build being possible here: the CUDA snapshot's full suite passes, its modes 7 and 8 checked against Python with the CPU
build of the same code (one regtest demo failed to start its node while both suites ran at once, and passed when run
alone); the Metal snapshot's suite passes with its Metal checks skipped, as `search_metal` builds on Apple silicon only.

## What has been measured

| machine | search | rates | spends at real lengths on regtest |
|---|---|---|---|
| RTX 5090 | CUDA modes 7 and 8 | at level 124's sizes: 3.77 billion nonce tries a second, 516, 505 and 502 million subset tries a second; at level 140's: 4.30 billion, 385, 471 and 437 million | level 124: 33, all accepted by the consensus library and mined; 30 of them took 0.76 s on average in the solver (median 0.60 s, 0.4 to 2.2 s), 2.36 s in all, and 3 more 0.4, 0.6 and 2.5 s; level 132: 3, 7.6, 10.7 and 19.5 s in the solver |
| RTX 5090 | CUDA mode 4, SegWit with pins | at level 80's lengths: 3.83 billion tries a second over a fixed 2^35 | level 80: 10, 0.09 to 2.21 s in the solver; level 88: 1, 168.0 s; on mainnet, level 88: 1, block 978,542, 147 s in the solver |
| MacBook M3, 10-core GPU | Metal, the build in `implementation-app/` before the optimisations | legacy, at level 124: 33.4 million nonce tries a second, 12.0, 12.2 and 11.7 million subset tries a second; SegWit: 39.2 million tries a second over short spends | legacy level 124: 5 on regtest, every run made, 10.1 to 23.0 s in the solver, 16.7 s on average (17.1 s whole search); legacy level 132: 1, 43.6 s, a lucky draw; SegWit levels 64 and 68, without pins: 5 each, every run made, 0.43 to 2.50 s in the solver; SegWit level 80 with pins: 5, 0.44 to 119.8 s at 40.0 million tries a second |
| MacBook M3, 10-core GPU | Metal, the faster build now in `implementation-app/` | legacy and SegWit: below, "After the solver optimisations" | SegWit level 80 with pins: 2, 77.9 and 75.4 s in the solver, 51.6 million tries a second |
| MacBook M3, 10-core GPU | Metal, the earlier build in `implementation-metal/`; not used below | at level 124: 33.7 million nonce tries a second, 11.4, 11.4 and 11.5 million subset tries a second | level 124: 8; the report gives the fastest 4 (14.9 to 29.3 s), so their 22.9 s mean is biased low |
| MacBook M3, 8 CPU cores | Python | at level 124: 2.18 million nonce tries a second, 1.95, 1.80 and 1.70 million subset tries a second | none |
| Linux, 4 cores | Python | 1.02 million nonce tries a second, 0.71 to 0.87 million subset tries a second | level 124: 1, in 97 s (a lucky search, 2^26.5 tries against 2^28.71 expected) |

On mainnet, a level 124 lock was funded in block 978,535 and spent in block 978,560, both mined by MARA Pool
(`implementation-app/docs/mainnet.md`, which has the transactions; the search's machine and time are not recorded).
Level 140 has not been spent anywhere; a search was started on the RTX 5090 and stopped. SegWit with pins has been
spent on the M3 at level 80 only.

## After the solver optimisations

The solvers in `implementation-app/` were made faster after the spends above ran: the CUDA build
(`docs/opt-cuda.md`), the Metal build (`docs/bench-macbook-metal.md`, "A faster search_metal"), the CPU builds
(`docs/opt-cpu.md`), and the Python around them (`docs/opt-host.md`). The hits are the same; each doc measures the
build before and the build after side by side. Tries a second **[measured]**:

| machine, search | before | after |
|---|---|---|
| RTX 5090, SegWit (2^35 tries at level 80) | 3.36 billion | 4.05 billion |
| RTX 5090, legacy nonce (level 124) | 3.67 billion | 4.34 billion |
| RTX 5090, legacy subsets 1, 2, 3 (launches of 2^21, as the search asks at level 124) | 421, 421, 416 million | 624, 580, 582 million |
| M3 GPU, SegWit (2^30 tries at level 72, without pins) | 38.9 million | 51.2 million |
| M3 GPU, SegWit with pins (spends at level 80) | 40.0 million | 51.6 million |
| M3 GPU, legacy nonce (level 124) | 34.1 million | 53.3 million |
| M3 GPU, legacy subsets 1, 2, 3 | 12.2, 12.0, 11.8 million | 12.1, 12.0, 11.8 million |
| 4 x86 cores with SHA extensions, SegWit (level 64) | 6.25 million | 42.1 million |
| 4 x86 cores, legacy nonce (level 124) | 5.84 million | 33.4 million |
| 4 x86 cores, legacy subsets 1, 2, 3 | 1.60, 1.54, 1.55 million | 7.19, 6.61, 6.59 million |

The M3's subset rate is unchanged, but a subset search now stops sooner after its hit (at level 92, 0.39 s against
1.6 s). Outside the solver, a Legacy spend at level 92 now takes 0.16 s of host work where it took 0.84 s.

**Since then, on the SegWit lock the tools now make** (the lock with tags over groups,
`implementation-app/docs/tags.md`), at level 80. Tries a second **[measured]**:

| machine, build | lock with pins | lock with tags |
|---|---|---|
| RTX 5090, CUDA (`search`) | 3.83 billion, on the build before the optimisations | 5.40 billion: the average of five runs of about 20 s in a row, 5.31 to 5.49 billion (`benchmarks/rtx5090-segwit-tags.md`) |
| M3 GPU, Metal (`search_metal`) | 54.4 million | 57.1 million |
| M3, 8 CPU cores, the ARM build with the SHA-256 instructions (`search_armsha_cpu`) | 69.5 million | 85.0 million |
| M3, both builds at once (`--hybrid`) | 120.3 million | 141.4 million |

The M3 rows are from `benchmarks/macbook-m3-hybrid.md` (sections 3 and 6). The RTX 5090 runs were rates only, in
WSL 2: no spend of the lock with tags has run on that card. The ARM build did 16 to 18 million on the
lock without pins before the CPU builds were optimised and its rounds written out. The four x86 cores have not been
measured on the lock with tags.

Expected time to sign **[estimate]**, as the builder (`qsb2/estimates.py`) and the README give them: SegWit at the
rates of the lock with tags above, Legacy at the rates of the first table.

| setting | RTX 5090 | M3 GPU | M3 CPU build | 4 x86 cores |
|---|---|---|---|---|
| SegWit 72 | under a second | under a second | under a second | under a second |
| SegWit 80 | under a second | 3 s | 2 s | 4 s |
| SegWit 87 | 6 s | 10 min | 7 min | 14 min |
| SegWit 88 | 9 s | 14 min | 9 min | 19 min |
| SegWit 95 | 27 min | 43 hours | 29 hours | 58 hours |
| Legacy 124 | under a second | 24 s | not taken | 41 s |
| Legacy 132 | 9 s | 12 min | not taken | 20 min |
| Legacy 140 | 14 min | 17 hours | not taken | 28 hours |

SegWit is the lock with tags; the x86 column takes 42.1 million, measured on an earlier lock. The builder takes the
same rates for a vault of the earlier lock with pins (`implementation-app/docs/pins.md`), whose level 80 expects
2^31.79 tries: 65 s on the M3's GPU at 57.1 million, and 68 s at the 54.4 million that lock measured. For Legacy on
the M3's CPU the builder still takes the Python search's rates (4 min at level 124); `search_armsha_cpu` has since
done 52.7 million nonce tries a second and about 10 million subset tries (`macbook-m3-hybrid.md`, section 2b). On the
optimised builds, two spends of the lock with pins at level 80 ran on the M3's GPU, 77.9 and 75.4 s in the solver;
six spends of the lock with tags at level 80 ran on the M3, a second or two each; and the lowest levels ran on four
x86 cores here (SegWit 64, Legacy 92, regtest).

**The earlier M3 spends at the faster build [estimate].** Each component's time in the solver divided by its ratio of
the two rates (`benchmarks/macbook-m3-metal-main.md` has each run):

| spends | measured, in the solver | at the faster build |
|---|---|---|
| Legacy 124, 5 runs | mean 16.7 s, median 16.5 s, 10.1 to 23.0 s; whole search mean 17.1 s | mean 14.4 s, median 12.9 s, 8.8 to 21.4 s; whole search mean 14.8 s |
| Legacy 132, 1 run | 43.6 s | 33.5 s |
| SegWit 80 with pins, 5 runs | 0.44 to 119.8 s, mean 51.9 s | 0.34 to 92.9 s, mean 40.2 s |
| SegWit 64 and 68 without pins, 10 runs | 0.43 to 2.50 s | 0.33 to 1.90 s |

The tables below keep the rates of the builds before, which the measured spends used.

## Against the paper's figures

**The counts.** Every setting the paper lists was built here from the model of the stack. Bytes, operations, expected
signing trials and forgery work equal the paper's in every row below, in its Table 2 and in the table of its
Appendix E; the SegWit points too, those of the lock with tags (64.00, 72.00, 80.00, 88.00 and 96.00 bits; next
section).

**The times.** The paper's times are the expected tries over rates measured here on the RTX 5090, and where a
setting was spent, the mean of those spends. Its rates are those of the optimised build: 4.34 billion nonce tries a
second, and 624, 580 and 582 million subset tries ("After the solver optimisations" above). The RTX 5090 estimates of this
table are at the rates of the build before, 3.77 billion and about 0.5 billion, which is why they are 15 to 18%
above the paper's. The M3 GPU column is at the rates of the Metal build in `implementation-app/` before its
optimisation; the paper gives no M3 time but the mean of the five spends at level 124 and, for level 132, about 12
minutes expected at the faster build's rates.

| setting | script | expected trials | paper, RTX 5090 [paper] | RTX 5090 | M3 GPU, Metal | M3 CPU, Python |
|---|---|---|---|---|---|---|
| 92 | 9,987 bytes | 2^19.80 | figure point, 1.1 ms | under a second [estimate] | under a second [estimate] | under a second [estimate] |
| 100 | 9,987 bytes | 2^26.11 | figure point, 18 ms | under a second [estimate] | 2 s [estimate] | 33 s [estimate] |
| 108 | 9,987 bytes | 2^27.25 | figure point, 0.12 s | under a second [estimate] | 8 s [estimate] | 76 s [estimate] |
| 116 | 9,987 bytes | 2^28.05 | figure point, 0.26 s | under a second [estimate] | 15 s [estimate] | 2 min [estimate] |
| **124**, K = 206 | 9,987 bytes | 2^28.71 | 0.76 s, the mean of the 30 spends here; 0.45 s expected | **0.76 s mean of 30, and 3 more [measured]**; 0.53 s [estimate] | **16.7 s mean of 5 [measured]**; 26 s [estimate] | 4 min [estimate] |
| 124, K = 157 | 6,998 bytes | 2^34.32 | 10.4 s expected | 12 s [estimate] | 14 min [estimate] | 2.8 hours [estimate] |
| 124, K = 110 | 4,992 bytes | 2^42.40 | 27 min expected | 31 min [estimate] | 51 hours [estimate] | 31 days [estimate] |
| **132** | 10,000 bytes | 2^35.15 | 12.6 s, the mean of the 3 spends here; 9.4 s expected | **7.6, 10.7, 19.5 s [measured]**; 11 s [estimate] | **43.6 s, 1 spend, a lucky draw [measured]**; 19 min [estimate] | 4.9 hours [estimate] |
| 132, alternative (3, 4, 5) | 10,000 bytes | 2^34.87 | 27.5 s expected | 32 s [estimate] | 27 min [estimate] | 4.4 hours [estimate] |
| 140 (3, 4, 5) | 9,995 bytes | 2^41.27 | 14.1 min expected | 16 min [estimate] | 24.7 hours [estimate] | 14 days [estimate] |

The measured spends agree with the estimates: at level 124 thirty spends took 2^28.78 tries on average against 2^28.71
expected, and the three at level 132 took 2^34.80 to 2^36.16 against 2^35.15. On the M3 GPU the five spends took 2^28.05
on average: all five under the expected 2^28.71, about a one-in-ten chance, so their 16.7 s mean is a fast sample of
the expected 26 s. A few spends say little about a mean,
and a single search scatters widely.

**The paper's version of 2 December** projected RTX 4090 times from assumed rates (1.04 billion transaction
candidates a second, about 0.52 billion nonce tries): 0.7 to 1.7 s at level 124, 73 to 75 s at 132 and 84 to 95 min
at 140. The RTX 5090 beat those by 5 to 7 times, mostly in the nonce search, where a try hashes only the last block
of each of its two preimages. `benchmarks/extrapolation.txt` keeps that comparison as it was written.

## SegWit, the lock with tags

The lock the tools now make and the paper's PQSB-segwit (its Table 1): 113 commitments, 8 positions, 3 tags, one
2,686-byte script of 201 operations at every level below, a spend of about 1,180 vB (1,222 with the paper's nonce
output).

| forgery bits | lengths | cap | trials | paper [paper] | RTX 5090 at 5.40 billion a second | M3, both builds at once, 141.4 million a second | M3 GPU, Metal, 57.1 million a second |
|---|---|---|---|---|---|---|---|
| 64.00 | 58, 7 × 59 | 1 | 2^11.46 | figure point | under a second [estimate] | under a second [estimate] | under a second [estimate] |
| 72.00 | 57, 7 × 59 | 1 | 2^19.46 | figure point | under a second [estimate] | under a second [estimate] | under a second [estimate] |
| **80.00** | 56, 7 × 59 | 1 | 2^27.46 | 0.03 s and 1.3 s | 0.03 s [estimate] | 1.3 s [estimate]; **regtest: 3 spends, 1 to 2 s of search [measured]** | 3.2 s [estimate]; **regtest: 3 spends, 1 to 3 s [measured]** |
| 88.00 | 55, 7 × 59 | 1 | 2^35.46 | 8.8 s and 5.6 min | 8.8 s [estimate] | 5.6 min [estimate] | 14 min [estimate] |
| 95.00 | 54, 7 × 59 | 2 | 2^42.99 | 27 min and 17 h | 27 min [estimate] | 17 hours [estimate] | 43 hours [estimate] |
| 96.00 | 54, 7 × 59 | 1 | 2^43.46 | 37 min and 24 h | 37 min [estimate] | 24 hours [estimate] | 59 hours [estimate] |

The paper's two times are its RTX 5090 and its M3 laptop column, and they are these estimates: it takes the rates
measured here. The RTX 5090 rate is the mean of five runs of about 20 s at level 80's lengths, rates only
(`benchmarks/rtx5090-segwit-tags.md`); the M3 rates and the six spends are in `benchmarks/macbook-m3-hybrid.md`,
section 6. No spend has run on the RTX 5090, and none at the real lengths of 88 bits or more. The paper's row at 95
bits is the same script with a cap of 2; the tools' level 95 is a sibling schedule (`AlBllCllllf 224`) with the same
tries. 96 bits is a row of the paper and not a level of the tools. Levels 77, 79, 85, 87 and 93 of the tools are not in the paper
(`implementation-app/docs/tags.md`).

## SegWit, the P2WSH lock with pins

| forgery bits | lengths | trials | paper [paper] | RTX 5090 at 3.83 billion a second | M3 GPU, Metal, the faster build, 51.6 million a second |
|---|---|---|---|---|---|
| 64.09 | 58, 8 × 59 | 2^15.79 | no longer in the paper | under a second [estimate]; **regtest, 4 x86 cores: in the tests [measured]** | under a second [estimate] |
| 72.09 | 57, 8 × 59 | 2^23.79 | no longer in the paper | under a second [estimate] | under a second [estimate] |
| **80.09** | 56, 8 × 59 | 2^31.79 | no longer in the paper | 1.0 s [estimate]; **regtest: 10 spends, 0.09 to 2.21 s [measured]** | 72 s [estimate]; **regtest: 77.9 and 75.4 s, and 5 on the build before [measured]** |
| 87.00 | 55, 7 × 59; 8 positions, 88 commitments, 6 pins | 2^37.79 | not in the paper | 62 s [estimate]; **regtest at test lengths: in the tests [measured]** | 77 min [estimate] |
| 88.09 | 55, 8 × 59 | 2^39.79 | no longer in the paper | 4.1 min [estimate]; **regtest: 168.0 s; mainnet: block 978,542, 147 s [measured]** | 5.1 hours [estimate] |
| 95.00 | 55, 58, 6 × 59; 8 positions, 88 commitments, 6 pins | 2^45.79 | not in the paper | 4.4 hours [estimate] | 14 days [estimate] |
| 96.09 | 55, 58, 7 × 59 | 2^47.79 | no longer in the paper | 17.7 hours [estimate] | 55 days [estimate] |

Every level but 87 and 95: 79 commitments, 9 positions, 4 pinned, a 1,985-byte script of 201 operations, a spend of
1,060 vB; 87 and 95 have a 2,176-byte script and a spend of about 1,076 vB. Level 96 was a figure point of the paper's
version of 2 December and is no longer a level of the tools. The
3.83 billion is measured over a fixed 2^35 tries at level 80's lengths, on the CUDA build from before the
optimisations (the optimised build did 4.05 billion on the lock without pins). The level 88 mainnet spend is
`fa160ab0659890d7d6945f63fd84448b074f1592d476b4fed931254778cd57b4`; its two transactions are in
`implementation-app/mainnet/` and `implementation-app/tests/pins.py` checks it from them. Every spend is recorded in
`implementation-app/docs/pins.md`.

**The lock without pins**, the first SegWit PQSB, is no longer built. Its records stay: 90 commitments, a 2,205-byte
script, 2^37.89 trials at 80.195 bits; on the RTX 5090 at 3.62 billion a second, regtest spends of 30, 46 and 68 s,
and 291 s with an older solver (`implementation-main/docs/p2wsh.md`); on mainnet at level 80,
`aa73b4816285c47069c989753a756c0afe24924a7140fd4456d8c1459e3bc8b7` in block 978,456
(`implementation-main/docs/mainnet.md`), and its first version, with 88 commitments and a clamp, in blocks 978,245 and
978,324; on the M3, five spends each at levels 64 and 68, under 3 s each at 39.2 million tries a second
(`macbook-m3-metal-main.md`).

## How to fill in the rest

The expected time is sum over the four components of Q_i / R_i:

* **Q_i, the expected tries,** follow exactly from the setting (`Lock.figures()`, the restarts included). They need no
  measurement.
* **R_i, the rates,** are what a machine must measure. The nonce rate does not depend on the setting: a try hashes
  the last block of each preimage. A subset rate depends on t_i and on how much script follows the first deleted
  push. It was measured at t = 4 with K = 206, and at t = 3, 4, 5 with K = 230 (RTX 5090 only).
* **Rows not measured** use the nearest measured rates: K = 157 and K = 110 the rates of K = 206, which should be
  conservative, since a shorter list leaves less to hash after a deletion. The (3, 4, 5) rows on Metal use the t = 4
  rate, a guess, since Metal was measured at level 124 only.
* **Fixed costs** add to each spend and matter only at the low levels. On the RTX 5090, starting the CUDA solver takes
  about 0.25 s a run, four to seven runs a spend at level 124, and Python adds 0.13 s; that is why 0.76 s in the
  solver became 2.36 s in all. On Metal, the earlier build stopped at the end of a launch, about 3 s a spend; with the build in `implementation-app/` the whole
  search took 0.3 to 0.5 s more than the solver.
* **To measure a new machine:** `python3 -m qsb2 legacy rate` for the Python search, and
  `python3 -m qsb2 legacy rate --solver solver/search_metal` in `implementation-app/`, print the rates and the time to sign
  every level from them.

## Caveats

* Few runs: 33 spends at level 124 on the RTX 5090 (the averages are of 30), 5 on the M3 GPU, 3 at level 132 on the
  RTX 5090 and 1 on the M3 GPU, none at 140; SegWit on the M3: 7 spends at level 80 with pins, 2 of them on the
  faster build, and 10 short spends of the lock without pins.
* The M3 GPU figures are from the Metal build in `implementation-app/`. The earlier build's report (`implementation-metal/`) lists its fastest four of
  eight spends; those figures used their own job format and are kept apart.
* The lock with tags: six spends at level 80 on the M3, a second or two each, which show that it works and not how
  fast; on the RTX 5090, rates only.
* Estimates of this kind have been within a factor of two of runs so far; treat the unmeasured rows that way.
* The CUDA and Metal snapshots were never merged as they are. In `implementation-app/` both GPU builds take their jobs
  from one writer, `qsb2/legacy_four_solver.py`.
