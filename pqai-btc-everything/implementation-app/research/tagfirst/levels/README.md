# Which levels of tags over groups can be implemented

The candidate of [`../README.md`](../README.md) (tags over groups, checked first, groups interleaved), taken from the
branch `pqai-btc-tagfirst` at 33dbd7b of `post-quantum-bitcoin-multisig` onto this repository's builder (branch
`tagfirst-import`), searched for the levels of SegWit PQSB. Branch `tagfirst-levels`. When this was written it was not a lock of `qsb2/`.

**Since then:** the ten locks of "Near each shipped level" are SegWit PQSB's lock, `qsb2/p2wsh_tags.py`
([`docs/tags.md`](../../../docs/tags.md)), and the lock with pins is no longer made. "Shipped" below means the lock
with pins, as it did when this was written. The exact ratio of tries at 79, 87 and 95 is 6.9, which the tables below
print as 7.0 from rounded tries.

Marks: **[proved]** Lean's kernel checked it (`lake build` in `gate-proof/lean`); **[computed]** a formula or a count
of this repository; **[simulated]** `count.cc`'s random draws; **[measured]** ran here, on 4 cores of a cloud machine
with the SHA extensions (`search_shani_cpu`), no GPU and no node; **[estimated]** from a measured rate of the same
solver mode on other hardware; **[extrapolated]** expected tries at the level's lengths over a rate measured at other
lengths; **[assumed]** an assumption of the proofs.

## The answer

| target | schedule, joins | positions | commitments | lengths of T | cap | script | witness items | vB | bound, proved form (first; second) | share kept | signer's tries | RTX 5090 | beats | fewer tries |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 64 | `AllBlClllllf 424` | 9 | 82 | 58, 8 × 59 | 6 | 2,036 bytes, 201 ops | 49 | 1,065 | 2^-68.42 (2^-68.42; 2^-86.94) | 25.1% of 8,000 | 2^16.49 | under a second | 64 (2^-64.09, 2^15.79) | no: 1.6× more |
| 72 | `AllBlClllllf 424` | 9 | 82 | 57, 8 × 59 | 6 | 2,036 bytes, 201 ops | 49 | 1,065 | 2^-76.42 (2^-76.42; 2^-94.85) | 25.1% of 8,000 | 2^24.49 | under a second | 72 (2^-72.09, 2^23.79) | no: 1.6× more |
| 77 | `AllBlClllllf 424` | 9 | 82 | 57, 8 × 59 | 2 | 2,036 bytes, 201 ops | 49 | 1,065 | 2^-78.00 (2^-78.00; 2^-94.85) | 9.0% of 8,000 | 2^25.96 | under a second | 77 (2^-77.42, 2^28.11) | 4.4× |
| 79 | `AllBlCllllf 422` | 8 | 113 | 56, 7 × 59 | 1 | 2,686 bytes, 201 ops | 44 | 1,180 | 2^-80.00 (2^-80.00; 2^-102.94) | 32.7% of 60,000 | 2^27.46 | under a second | 79 (2^-79.00, 2^29.79) | 5.0× |
| 80 | `AllBlClllllf 424` | 9 | 82 | 56, 8 × 59 | 6 | 2,036 bytes, 201 ops | 49 | 1,065 | 2^-84.42 (2^-84.42; 2^-102.76) | 25.1% of 8,000 | 2^32.49 | 1.5 s | 80 (2^-80.09, 2^31.79) | no: 1.6× more |
| 85 | `AllBlClllllf 424` | 9 | 82 | 56, 8 × 59 | 2 | 2,036 bytes, 201 ops | 49 | 1,065 | 2^-86.00 (2^-86.00; 2^-102.76) | 9.0% of 8,000 | 2^33.96 | 4.3 s | 85 (2^-85.42, 2^36.11) | 4.4× |
| 87 | `AllBlCllllf 422` | 8 | 113 | 55, 7 × 59 | 1 | 2,686 bytes, 201 ops | 44 | 1,180 | 2^-88.00 (2^-88.00; 2^-110.63) | 32.7% of 60,000 | 2^35.46 | 11 s | 87 (2^-87.00, 2^37.79) | 5.0× |
| 88 | `AllBlClllllf 424` | 9 | 82 | 55, 8 × 59 | 6 | 2,036 bytes, 201 ops | 49 | 1,065 | 2^-92.42 (2^-92.42; 2^-110.45) | 25.1% of 8,000 | 2^40.49 | 6.5 min | 88 (2^-88.09, 2^39.79) | no: 1.6× more |
| 93 | `AllBlClllllf 424` | 9 | 82 | 55, 8 × 59 | 2 | 2,036 bytes, 201 ops | 49 | 1,065 | 2^-94.00 (2^-94.00; 2^-110.45) | 9.0% of 8,000 | 2^41.96 | 18 min | 93 (2^-93.42, 2^44.11) | 4.4× |
| 95 | `AlBllCllllf 224` | 8 | 113 | 54, 7 × 59 | 2 | 2,686 bytes, 201 ops | 44 | 1,179 | 2^-95.00 (2^-95.00; 2^-118.37) | 45.3% of 60,000 | 2^42.99 | 32 min | 95 (2^-95.00, 2^45.79) | 7.0× |
| 96 | `AllBlCllllf 422` | 8 | 113 | 54, 7 × 59 | 1 | 2,686 bytes, 201 ops | 44 | 1,180 | 2^-96.00 (2^-96.00; 2^-118.37) | 32.7% of 60,000 | 2^43.46 | 45 min | - | - |
| 100 | `AllBlClllllf 424` | 9 | 82 | 54, 8 × 59 | 6 | 2,036 bytes, 201 ops | 49 | 1,065 | 2^-100.42 (2^-100.42; 2^-118.20) | 25.1% of 8,000 | 2^48.49 | 28 hours | - | - |
| 104 | `AllBlCllllf 422` | 8 | 113 | 53, 7 × 59 | 1 | 2,686 bytes, 201 ops | 44 | 1,180 | 2^-104.00 (2^-104.00; 2^-126.16) | 32.7% of 60,000 | 2^51.46 | 8.0 days | - | - |

How to read it:

* **Target and "beats".** A row is the candidate with the fewest signer's tries whose whole bound, first and second
  part, is at least as strong as the shipped level's exact bound (`PinLock.forgery_bound` at its cutoff); for 96,
  100 and 104, a bound that rounds to at least that many bits. "Fewer tries" is the shipped level's signer's tries
  over the row's.
* **Bound.** `chain_party_tag_first` for a spend that leaves `A` arrangements, `A` at the cap:
  `A prod p_i + sum_{l<h} (h)_(l+1) (prod_{j<l} p_j) b_l`. The form is **[proved]** for every lock of the table (claim
  4 with claims 1 and 3, through each lock's Lean file); the numbers are **[computed]** as `gate-proof/check/tagfirst_bound.py`
  computes them. The second part is 16.8 bits or more below the first at every row.
* **Share kept.** The draws of `count.cc` that leave 1 to `cap` arrangements, out of all draws (draws with no tags
  for every group count as lost). **[simulated]** 60,000 draws for eight positions, 8,000 for nine.
* **Signer's tries.** `1 / ((N)_h prod p_exact(D_i) share)`, as `p2wsh.Lock.owner_tries` counts tries, over the
  share. **[computed]** from the share.
* **vB.** A spend to a P2WPKH output at the level's lengths, from the spends of condition 4 at their lengths less
  the bytes of T saved, in witness weight. **[computed]** from **[measured]** spends.
* **RTX 5090.** The signer's tries over an estimated rate **[estimated]**: see condition 5.

Where it stands against the lock with pins:

* **Fewer tries at 77, 79, 85, 87, 93 and 95**, by 4.4 to 7.0 times, at a bound at least as strong (most rows a
  little stronger: 2^-78.00 for 77, 2^-80.00 for 79).
* **More tries at 64, 72, 80 and 88**, 1.6 times. Those bounds end in .09: nine positions, 79 commitments and 4 pins
  leave 120 arrangements, `S - log2 120` with `S = 7h + 8m` the bits of the lengths. With a cap of at most 6, the
  candidate overshoots by about 4 bits (2^-68.42 for 64) or must take the next byte. A cap of about 120 for the
  nine-position layout would land near .09; the prompt asked for caps 1 to 6 and `count.cc` counts to 62, so that was
  not counted.
* **Whole bits.** `p2wsh_pins.LEVELS` names a level by the whole bits of its bound. By that rule the 8-position lock at
  2^-80.00 and 2^-88.00 (rows 79 and 87) is a level 80 and a level 88, with 20 times fewer tries than the shipped 80
  (2^-80.09, 2^31.79) and 88 (2^-88.09, 2^39.79). The table keeps the prompt's rule: 2^-80.00 is weaker than 2^-80.09
  by 0.09 bit.
* **New levels.** 96 and 104 come from the same 8-position lock (cap 1) and 100 from the 9-position lock (cap 6).
  The lock with pins does not reach them.

## Near each shipped level

The table above holds each row to a bound at least as strong as the shipped one, and the bounds come in steps (8 bits
a byte of `T`, up to 2.6 bits from the cap), so at 64, 72, 80 and 88 the first lock that clears the shipped bound is
4.3 bits stronger and needs more tries. `levels_near.py` asks the other question: within half a bit of each shipped
bound, either side, which lock needs the fewest tries? The answer is in [`near.md`](near.md); in short:

| shipped (pins) | lock, lengths, cap | bound (vs pins) | tries (pins) | fewer | at equal strength | RTX 5090 / M3 [estimated] |
|---|---|---|---|---|---|---|
| 2^-64.09 | `AllBlCllllf 422`, 58, cap 1 | 2^-64.000 (−0.09) | 2^11.46 (2^15.79) | 20× | 19× | under a second / under a second |
| 2^-72.09 | `AllBlCllllf 422`, 57, cap 1 | 2^-72.000 (−0.09) | 2^19.46 (2^23.79) | 20× | 19× | under a second / under a second |
| 2^-77.42 | `AllBlClllllf 424`, 57, cap 4 | 2^-77.000 (−0.42) | 2^24.90 (2^28.11) | 9.2× | 6.9× | under a second / under a second |
| 2^-79.00 | `AlBllCllllf 224`, 56, cap 2 | 2^-79.000 (±0.00) | 2^26.99 (2^29.79) | 7.0× | 7.0× | under a second / 2.3 s |
| 2^-80.09 | `AllBlCllllf 422`, 56, cap 1 (row 79) | 2^-80.000 (−0.09) | 2^27.46 (2^31.79) | 20× | 19× | under a second / 3.1 s |
| 2^-85.42 | `AllBlClllllf 424`, 56, cap 4 | 2^-85.000 (−0.42) | 2^32.90 (2^36.11) | 9.2× | 6.9× | 2.0 s / 2.5 min |
| 2^-87.00 | `AlBllCllllf 224`, 55, cap 2 | 2^-87.000 (±0.00) | 2^34.99 (2^37.79) | 7.0× | 7.0× | 7.7 s / 9.5 min |
| 2^-88.09 | `AllBlCllllf 422`, 55, cap 1 (row 87) | 2^-88.000 (−0.09) | 2^35.46 (2^39.79) | 20× | 19× | 11 s / 13 min |
| 2^-93.42 | `AllBlClllllf 424`, 55, cap 4 | 2^-93.000 (−0.42) | 2^40.90 (2^44.11) | 9.2× | 6.9× | 8.7 min / 11 hours |
| 2^-95.00 | `AlBllCllllf 224`, 54, cap 2 (row 95) | 2^-95.000 (±0.00) | 2^42.99 (2^45.79) | 7.0× | 7.0× | 32 min / 40 hours |

Lengths: the first position; the others are at 59. "At equal strength" credits each bit of difference as a factor 2
of tries. Near every shipped level, within half a bit, the candidate needs 6.9 to 20 times fewer tries [computed].

The seven locks that are not rows of the table above have their own Lean files, `TagFirstNear{64,72,77,79,85,87,93}.lean`
(`tagfirst_instance.py --near`), with the same theorems as the others; `lake build` passes with them **[proved]**,
and their bytes, real and every gate at 59, pass `check/TagEmitCheck.lean` (`tagfirst_check.py --bytes --near`).
Each had 10 spends (`levels_run.py run NAME --near`, `runs/near*.md`), at the shortest lengths of at most 30 s a
spend here, as for the table above: all 70 accepted by the consensus library, refused with one satoshi less, at most
the cap of arrangements left, relay limits held **[measured]**. Near 64 and 72 the searches are too short for the
solver's clock and its batches: the tries counted are a launch's (2^13.96 mean against 2^11.46 expected near 64)
and the rate is of wall time with Python; nothing is extrapolated from them, and the times there are under a second.

## The search

**[simulated]** `screen.py`: every schedule with 2 to 4 groups over 7 to 10 positions, joins `2`, `3` and `4`, 118,139
of them, each with the most commitments that keep 201 operations and 3,600 bytes, up to 127 (`count.cc` keeps the pool
in 128 bits). `fit.py`'s rule `60 + 2 (201 - operations at 60)` is one short when the pool left is odd: it gives 112 for
`AlBllCllllf 232`, where the README builds 113 at 201 operations. The screen steps up from it. Then `count.cc` in three
stages: 300 draws for every schedule; 3,000 for the best 400 and the best 40 of each number of positions; 60,000
(seven and eight positions) or 8,000 (nine and ten) for the best 40 and the best 4 of each, and the README's two
layouts. Head start as `rank.py` has it: `log2 (N)_h + log2 share - log2 cap`. Every histogram is in `screen.tsv.gz`;
`levels.md` and `levels.json` are what `levels.py` makes of it.

| layouts | head start, best cap |
|---|---|
| the best dozen: all 8 positions, 3 groups, 113 commitments | 2^52.52 to 2^52.58, cap 1 |
| 9 positions, 82 commitments: `AllBlClllllf 424`, `AlBlCllllllf 423` | 2^52.17, 2^52.16, cap 3 |
| 7 positions, 127 commitments (the limit of `count.cc`): `AlBlCllllf 222` | 2^47.99, cap 1 |
| 10 positions, 51 commitments: nearly every draw leaves more than six orders | 2^42.40, cap 5 or 6 |
| rescreened, `AlBllCllllf 232` (README: 2^52.58, 32.5%) | 2^52.56, cap 1, 32.3% kept |
| rescreened, `AllBllClflll 324` (README: 2^52.16 at cap 3, 14.2%) | 2^52.06, cap 3, 13.3% kept |

The best dozen lie within 0.06 bit, less than the error of 60,000 draws (about 0.01 bit a share) and the pick of the
best of many. Which of them is chosen matters little; `AllBlCllllf 422` is first. In stage 1 (300 draws) the best
two-group schedule had 2^51.6 and the best four-group one 2^51.8. Seven positions would take about 143 commitments at 201 operations, 1.2 bits
more than the 127 counted, which still leaves them 3 bits behind.

Lengths: the first position at 53 to 58 bytes and the others at 59, and two positions below 59. With
`p(L) = 2^-(8 (63 - L) - 1)`, a byte less anywhere is 8 bits, so two shorter positions give the same first part as one
shorter by the same total, and never land nearer a target; none was chosen. The caps that do the work are 1, 2 and 6:
`log2 2 = 1` and `log2 6 = 2.58` move a bound off the multiples of 8.

## The five conditions

Every row holds conditions 1 to 4; condition 5 holds with the filter in Python.

| target | 1 limits | 2 proofs | 3 signer | 4 runs: lengths, spends, mean tries, rate | extrapolated to the level's lengths: CPU here, RTX 5090, M3 GPU | 5 solver |
|---|---|---|---|---|---|---|
| 64 | holds | proved | 25.1% | 58, 8 × 59: 10 spends, all as expected; mean 2^16.79 (2^16.49 expected) | under a second, all three | mode 4 |
| 72 | holds | proved | 25.1% | 57, 8 × 59: 10, all as expected; 2^24.22 (2^24.49); 46.4 M/s | under a second, all three | mode 4 |
| 77 | holds | proved | 9.0% | 57, 8 × 59: 10, all as expected; 2^26.16 (2^25.96); 48.6 M/s | 1.3 s; under a second; 1.2 s | mode 4 |
| 79 | holds | proved | 32.7% | 56, 7 × 59: 10, all as expected; 2^27.60 (2^27.46); 62.1 M/s | 3.0 s; under a second; 3.1 s | mode 4 |
| 80 | holds | proved | 25.1% | 57, 8 × 59: 10, all as expected; 2^23.69 (2^24.49); 49.3 M/s | 2.0 min; 1.5 s; 114 s | mode 4 |
| 85 | holds | proved | 9.0% | 57, 8 × 59: 10, all as expected; 2^25.89 (2^25.96); 51.1 M/s | 5.5 min; 4.3 s; 5.3 min | mode 4 |
| 87 | holds | proved | 32.7% | 56, 7 × 59: 10, all as expected; 2^27.24 (2^27.46); 64.6 M/s | 12 min; 11 s; 13 min | mode 4 |
| 88 | holds | proved | 25.1% | 57, 8 × 59: 10, all as expected; 2^25.47 (2^24.49); 53.2 M/s | 8.0 hours; 6.5 min; 8.1 hours | mode 4 |
| 93 | holds | proved | 9.0% | 57, 8 × 59: 10, all as expected; 2^25.48 (2^25.96); 50.9 M/s | 23 hours; 18 min; 23 hours | mode 4 |
| 95 | holds | proved | 45.3% | 56, 7 × 59: 10, all as expected; 2^26.54 (2^26.99); 65.1 M/s | 37 hours; 32 min; 40 hours | mode 4 |
| 96 | holds | proved | 32.7% | 56, 7 × 59: 10, all as expected; 2^27.77 (2^27.46); 64.2 M/s | 52 hours; 45 min; 55 hours | mode 4 |
| 100 | holds | proved | 25.1% | 57, 8 × 59: 10, all as expected; 2^24.91 (2^24.49); 51.6 M/s | 89 days; 28 hours; 86 days | mode 4 |
| 104 | holds | proved | 32.7% | 56, 7 × 59: 10, all as expected; 2^27.59 (2^27.46); 62.3 M/s | 575 days; 8.0 days; 592 days | mode 4 |

`report.md` is this table as `levels_report.py` writes it from the files; each run is in `../runs/level-*.md` and
`.json`, with every spend's tries and seconds.

**1. Script limits. Holds for every row.** Every script has 201 counted operations (`ilock.script_of`): 2,036 bytes
with nine positions and 82 commitments, 2,686 with eight and 113, under 3,600. Witness items `5h + G + 1`: 49 for nine
positions and three groups, 44 for eight; at most 100. Every one of the 130 spends: the largest item before the
script has 72 bytes (the last signature); the openings have 60, T at most 59, the keys A and B 33, the tags 32 and the indexes 1 or 2, all under 80; `model.p2wsh_relay_rules`
holds. Size to a P2WPKH output: 1,065 vB with nine positions at 57, 1,179 to 1,180 vB with eight at 56
**[measured]**; at the levels' lengths, a quarter of a vB less for each byte of T saved **[computed]**. The lock with
pins is 1,060 vB with nine positions.

**2. The proofs apply. Holds for every row: [proved].** `gate-proof/lean/GateProof/TagFirstLevel64.lean` to
`TagFirstLevel104.lean`, written by `gate-proof/check/tagfirst_instance.py --levels` from `ilock.script_of`'s bytes
(test locks from the public label `'tagfirst check'`). In each, by `decide +kernel`: `bytes_eq`, `parse_eq`, `nodup`,
`len20`, `chain` and `shape` with no axiom; `ok` (`TLock.ok`) on `propext` and `Quot.sound`; `cover` (`TLock.cover`)
and `sound` (`tag_bytes_chain`) on `propext`, `Classical.choice` and `Quot.sound`. `lake build` passes (7,440 jobs).
So claims 1 to 4 cover each lock, and the bound in the table is `chain_party_tag_first` at the cap. The same 26
scripts (real lengths and every gate at 59) ran through `check/TagEmitCheck.lean` (`tagfirst_check.py --bytes
--levels`): the same bytes, `ok` and `cover`, the parser. No `ok` failed. The arrangements of the three new schedules
against `isolve.count_forge`: see "Also checked".

Assumed, as for the two README layouts: A1 for the `h + 1` digests, A2, A5, A6, A7, contracts 1 to 3 and 5 to 8.
Contracts 7 and 8 were checked here on the consensus library (`tagfirst_contracts_check.py`, 34 cases as expected),
not on a node.

**3. The signer. Computed for every row.** The share from `count.cc` (60,000 draws for eight positions, 8,000 for
nine), the tries from it. The draws model the signer's openings as uniform over the pool and the tags as the first
that `solve_tags` finds, as `irun.ILock` signs. Not proved.

**4. It runs. Holds for every row: [measured], then [extrapolated].** 10 spends for each row with the CPU solver, by
`levels_run.py run TARGET` (as `irun.py real`, with locks from the public labels `'tagfirst-levels run TARGET K'` and
any lengths), at the shortest lengths where a spend's expected time here is at most 30 s: the first position at 57
for nine positions (58 for level 64, its own) and 56 for eight; the other positions at 59. A first position a byte
shorter would have cost 2 to 12 minutes a spend. All 130 spends: accepted by Bitcoin Core's consensus library, refused with
one satoshi less, at most the cap of arrangements left, relay limits held. The longest took 15 s in the solver. The
rates, 46 to 65 million tries a second, are the solver's own count over its own seconds. The extrapolation is the
level's expected tries over the rate of the row's runs (CPU), and over the estimated GPU rates below.

**5. A solver exists. Holds: mode 4 searches this layout as it is; the filter is in Python.**

* The candidate's job is mode 4's (`qsb2/solver.job`): the `h + 1` digest preimages cut at the locktime, the
  commitments' second numbers with their signs, each position's two digests and bounds. The kernel reports a
  locktime at which every position has an opening, each used once. `irun.ILock.try_tx` then asks `solve_tags` for the
  tags and `count_forge` for the arrangements, and keeps the hit only at the cap or under. So every hit the kernel
  reports is a candidate, and about 9% to 45% of them (the share) pass.
* `implementation-cuda/solver/search.cu`, `implementation-metal/solver/` (and the solver of `implementation-app/`)
  read the same job format (`QSBJOB3`), up to 160 commitments (`POOL_MAX`), and run mode 4 on the GPU and through
  Metal. `qsb2/solver.job` is the same in all four snapshots. Nothing is missing to search; no kernel was written.
* What they lack: the tags, the joins and the cap are not in the kernel. A hit that fails in Python costs a new launch
  from the next sequence number (`search` with `--max-hits 1`), which is little against the 2^35 or more tries of a
  GPU level. `search` sizes its runs by `p2wsh.Lock.owner_tries`, which leaves out the share; a lock class would give
  its own.
* **[estimated]** The rates: the lock with pins on mode 4, measured at level 80's lengths (`docs/pins.md`): 3.83
  billion tries a second on an RTX 5090 and 51.6 million on a MacBook M3's GPU. Measured here on the CPU solver, over
  about 20 s each (`levels_run.py rate`, `cpu_ratio.json`): the lock with pins at level 80, 55.2 million tries a
  second; the nine-position candidate 1.02 times that, the eight-position one 1.17 times (one digest less a try). The
  table's GPU times take the measured GPU rates times these ratios: 3.9 billion (nine positions) and 4.5 billion
  (eight) on an RTX 5090, 52.8 and 60.5 million on an M3. If the eight-position gain does not carry over to the GPU,
  its times are 17% longer.

## Also checked

* **Every forger order, on the consensus library. [tested]** `levels_picks.py`, `irun.picks_test` as `irun.py check`
  runs it, for the three schedules without their free lookup, on a pool of 16 (`../runs/picks.md`): every order of one
  spend's openings with every aim of its tags. `AllBlClllll 424`, 241,920 witnesses; `AllBlCllll 422` and
  `AlBllCllll 224`, 30,240 each with seeds 3 and 4. The library and the model agree on all 363,840; the accepted ones
  are `count_forge`'s count every time (113; 5 and 20; 23 and 18); no order wanted an entry already gone from the pool.
* **Lean's count of arrangements against `isolve.count_forge`. [computed]** `gate-proof/check/tagfirst_check.py
  --levels` (`../runs/arrangements.md`): the first 400 draws of `count.cc` (seed 7, a pool of 16) for the README's two
  schedules and the three new ones. Lean's `tarrangements` and `count_forge` agree on every spend with tags (11, 12,
  17, 16 and 27 of them), and the histograms are `count.cc`'s. Run by Lean's interpreter, not proved.
* **The README's layouts** still pass: `tagfirst_check.py --bytes`, `tagfirst_instance.py --check`,
  `tagfirst_bound.py`; `irun.py check AlBllCllllf 232 113 1` on `tagfirst-import`.

## Not run here

* No GPU: every GPU time is an estimate. No node: nothing was relayed or mined, and contracts 7 and 8 were not asked
  of a node. `tagfirst_contracts_check.py` asks one when `bitcoind` is found.
* No spend at a level's own lengths above 2^-80: rows 64, 72, 77 and 79 ran at their own lengths, the others with the
  first position longer.
* Nothing on mainnet; every lock here is a test lock from a public label, never funded.

## What to ship first

1. **`AllBlCllllf 422`, 8 positions, 113 commitments, cap 1 at 56 and 55 bytes: 2^-80.00 and 2^-88.00.** Five times
   fewer tries than the shipped 79 and 87, at a stronger bound; twenty times fewer than the shipped 80 and 88 at a
   bound 0.09 bit weaker, if levels are named by whole bits. Spends here at 56 bytes take seconds on a CPU; at 55,
   12 minutes on this CPU, 11 s on an RTX 5090 **[extrapolated, estimated]**.
2. **The same lock at 54 bytes, cap 2 (2^-95.00, 2^42.99, 7.0 times fewer than the shipped 95) and cap 1 (2^-96.00,
   2^43.46).** `AllBlCllllf 422` at cap 2 needs the same tries as the table's `AlBllCllllf 224` (45.2% kept), so one
   schedule serves 80, 88, 95, 96 and 104. Its script at 54 bytes has the same shape as `TagFirstLevel96.lean`: the Lean
   lock does not depend on the cap, only the bound's `A` does.
3. **`AllBlClllllf 424`, 9 positions, 82 commitments, cap 2: 77, 85 and 93**, 4.4 times fewer tries. A second
   schedule and a second lock class; its share has 8,000 draws.
4. **104** (8 days on an RTX 5090) and **100** (28 hours) last.

What each still needs:

* **A lock class in `qsb2`**, beside `p2wsh_pins.py`: the script of `ilock.script_of` for one schedule; the witness
  (the tags, then each gate's T, A, opening, B and index, as `irun.ILock.witness` lays them out); the signer's cutoff
  (`solve_tags`, `count_forge` at most the cap) in `try_tx`; `owner_tries` with the share (a `KEPT` table) and
  `forgery_bound` with `A` and the second part; lock files, the builder's page and CLI, and tests as `tests/pins.py`
  has them. Today it lives only in `research/tagfirst/`.
* **The solver mode.** None new: mode 4, with the filter in Python. Optionally the tag-and-join test in the kernel,
  and the share in the sizing of runs.
* **A regtest spend at real lengths** on a node: 56 and 55 bytes for the first, 54 on a GPU, and `testmempoolaccept`
  under the default relay rules.
* **Review.** The proofs cover the script and the bound for each lock; the share and the tries are simulations; the
  assumptions above stay assumptions. No person has reviewed the definitions of `TagFirst*.lean`, the candidate, or
  this search.
