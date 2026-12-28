# SegWit PQSB: the earlier P2WSH lock, with pins

**This lock is no longer made.** SegWit PQSB's lock is now the lock with tags over groups ([`tags.md`](tags.md)),
which needs 6.9 to 20 times fewer signer's tries at the level of the same name. A lock with pins that is already
funded is spent as before: `p2wsh spend` and the PQSB builder load its `LOCK.json` as the lock it is, with the figures
below, and `p2wsh demo --pins` runs it on regtest ([`tags.md`](tags.md), "Locks made before"). The rest of this page
describes the lock with pins as it was shipped.

It is the P2WSH lock of [`p2wsh.md`](p2wsh.md), the first SegWit PQSB, with pins: the same gates, digests, search and
solver jobs, fewer commitments, and four pinned positions. The lock without pins was dropped before it; its mainnet
spends are still checked by `check-mainnet`. One lock with pins of level 88 was funded and spent on mainnet (below).

Marks: **[tested]** ran through the model of the script and Bitcoin Core's consensus library; **[counted]** comes from a
formula or from counting simulated spends; **[measured]** ran on the machine named, with a node; **[estimated]** comes
from measured rates; **[open]** is not established.

## The idea

A spend shows one opening for each position. A forger who saw it may place those openings at the positions in any
order: 9! orders for nine positions, 18.5 bits of its chance. A pin takes most of that away.

A commitment is `HASH160(opening)`, which is `RIPEMD160(SHA256(opening))`. Call `SHA256(opening)` the tag of an entry.

1. A pinned position takes its commitment out of the pool by an index, as every position does, and tests its opening.
2. The script uses the same index once more. The commitment that is now `j` places below is taken out too: `j = 0` at
   the first pinned position, 1 at the second, and so on.
3. That second commitment has to be opened by its tag, tested with `OP_RIPEMD160`.

The signer knows every opening, so it knows every tag. The opening behind a tag stays secret, so a tag gives nobody an
opening for a gate. A forger that moves another opening to a pinned position needs the tag of that opening's
neighbour. It has the tags of one spend. It also knows the tag of every opening it has, but each of those openings is
needed at a gate, and a commitment is taken out of the pool once.

The first pin costs 5 counted operations and each later one 6: the index copied and taken again, `OP_ADD` for `j`,
the pick, the tag fetched, `OP_RIPEMD160`, `OP_EQUALVERIFY`. They are taken from the pool: a commitment costs half an
operation.

## The levels

| level | positions | commitments | pins | lengths of T | script | forger's bound a try | signer's tries |
|---|---|---|---|---|---|---|---|
| 64 | 9 | 79 | 4 | 58, then eight of 59 | 1,985 bytes, 201 operations | 2^-64.09 | 2^15.79 |
| 72 | 9 | 79 | 4 | 57, then eight of 59 | 1,985 bytes, 201 operations | 2^-72.09 | 2^23.79 |
| 77 | 8 | 99 | 5 | 56, then seven of 59 | 2,402 bytes, 201 operations | 2^-77.42 | 2^28.11 |
| 79 | 8 | 88 | 6 | 56, then seven of 59 | 2,176 bytes, 201 operations | 2^-79.00 | 2^29.79 |
| 80 | 9 | 79 | 4 | 56, then eight of 59 | 1,985 bytes, 201 operations | 2^-80.09 | 2^31.79 |
| 85 | 8 | 99 | 5 | 55, then seven of 59 | 2,402 bytes, 201 operations | 2^-85.42 | 2^36.11 |
| 87 | 8 | 88 | 6 | 55, then seven of 59 | 2,176 bytes, 201 operations | 2^-87.00 | 2^37.79 |
| 88 | 9 | 79 | 4 | 55, then eight of 59 | 1,985 bytes, 201 operations | 2^-88.09 | 2^39.79 |
| 93 | 8 | 99 | 5 | 54, then seven of 59 | 2,402 bytes, 201 operations | 2^-93.42 | 2^44.11 |
| 95 | 8 | 88 | 6 | 55, 58, then six of 59 | 2,176 bytes, 201 operations | 2^-95.00 | 2^45.79 |

The table is a subset of the possible settings: the search below finds many layouts within P2WSH's limits, and these
are some of those that need the fewest tries for their level.

**[counted]** The layout of levels 80 and 88 was found by a colleague's search over 7 to 10 positions, 1 to 6 pins and
up to 127 commitments, and recomputed here with this repository's formulas. Levels 64 and 72 keep that layout and
change only the lengths: a byte less at a position is 8 bits more for the forger and 8 more for the signer. Levels 87
and 95 come from the same search, rerun here over every length of 55 to 59 bytes: 8 positions, 88 commitments and 6
pins leave a forger 2 arrangements, (8 - 6)!, and give about a bit less than 88 and 96 for a quarter of the tries.
95% of the signer's solutions stay within that cutoff (`sample(88, 8, 6)`: 0.947; 0.952 for 79, 9, 4). Level 79
has the layout of 87 and 95 at 56 bytes. Levels 77, 85 and 93 come from a search over 5 to 12 positions and 0 to 8
pins, each with the most commitments that 201 operations and 3,600 bytes allow: 8 positions, 99 commitments and 5
pins leave 6 arrangements, (8 - 5)!, and 97% of the solutions stay within them (`sample(99, 8, 5)`: 0.967 over
20,000). The forger's work over the signer's is 2^49.3 for this layout and 2^49.2 for 88 and 6 pins, against 2^48.3
for 79 and 4. At 95 two layouts tie: 55, 58, then six of 59, and 54, then seven of 59, have the same bound, the same
tries and the same script size; the first is kept, as earlier releases built it. A spend of
this layout at test lengths, 59 bytes at every position, had 48 witness items and 1,077 vB; at the real lengths it is
4 or 5 witness bytes shorter. Level 96 (9 positions, 55, 58, then seven of 59; 2^47.79 tries) is no longer built. For
comparison, the lock without pins asked the signer for 2^37.89 tries at level 80 and 2^45.89 at level 88. Its levels
68, 76, 84 and 92 have no counterpart here: this layout moves in steps of 8 bits.

* **The bound.** `PinLock.forgery_bound`: the first term of the bound of `p2wsh.md` with the arrangements a spend
  leaves in the place of h!, and the second term unchanged. A spend of these levels is published only if it leaves
  the fewest arrangements there can be: 5! = 120 with 4 pins, 3! = 6 with 5, 2! = 2 with 6.
* **The signer.** `PinLock.owner_tries`: each position chooses among the commitments left, less those that a pin
  below it needs. About 95% of the solutions leave 120 arrangements; the others leave 240 or more and are dropped. The
  figures above include that (`KEPT`). The signer's expected number of tries assumes the cell layout described in [Key generation](p2wsh.md#key-generation), which keeps the scalar windows disjoint.

## What was tested

`python3 tests/pins.py`, about a minute, no node. **[tested]**

* The picks and pins of the script take exactly the orders that the model of the picks takes
  (`p2wsh_pins.accepts`): every order of a spend's openings with every tag a forger could show, 17,640 tries on pools
  of 14.
* 6,000 damaged witnesses (indexes changed; items put in, taken out and exchanged, from what a forger has): none taken.
* The count of arrangements (`p2wsh_pins.arrangements`) equals the number of orders the model takes, on 60 small
  spends.
* A whole lock at test lengths: found, accepted, within the relay limits; refused with one satoshi less, with two
  tags exchanged, with the tag of a gate's own opening, with the tag of another entry, and with a pinned index moved.
* The spend on mainnet, from its two transactions alone (see "On mainnet" below).

`tests/run.py` checks every level's figures, `tests/tags.py` that its lock files are still loaded and spent, and
`tests/run.py --regtest` runs `p2wsh demo --pins` at test lengths, in Python at the layout of level 87, and at level
64's real lengths. **[tested]** before the lock with tags; the `--pins` runs on regtest were not rerun since.

Spends at level 80's real lengths, found by the solver's CPU build on 4 cores of a cloud machine, each accepted by the
model and the consensus library and refused with one satoshi less: see the table below. **[tested]**

| tries | in the solver | arrangements left | vsize |
|---|---|---|---|
| 2,771,386,368, 2^31.37 | 58 s | 120 | 1,060 |
| 2,334,130,176, 2^31.12 | 51 s | 120 | 1,060 |
| 1,154,482,176, 2^30.10 | 27 s | 120 | 1,060 |

Not run here: a node (this machine has none), so nothing was relayed or mined; and a GPU. The next two sections have both.

## On regtest, on an RTX 5090

**[measured]** On 2 December 2026 (UTC), with the code of that day, before the solver optimisations.

| | |
|---|---|
| card | NVIDIA GeForce RTX 5090, driver 610.88 |
| solver | the GPU build of `solver/build.sh`, nvcc 12.9 (V12.9.86); it compiled with no change |
| node | Bitcoin Core 28.1.0, regtest |
| tests | `tests/run.py` and `tests/run.py --regtest`: 0 failed, 0 skipped; `tests/pins.py`: 0 failed, the consensus library run; `verifier/` built |

Each spend is one run of `p2wsh demo --level L --real` (with `--pins`, which it needed then), each with a new lock. A script outside the repository
called the command unchanged and printed the txid and the solver's seconds to the millisecond. The tries are counted to
the end of the solver's last launch. The command's seconds include starting the node, funding, the checks and mining.

| level | tries | expected | in the solver | command | txid (regtest) | mempool | mined | arrangements left | one satoshi less |
|---|---|---|---|---|---|---|---|---|---|
| 80 | 1,811,939,328, 2^30.75 | 2^31.79 | 0.53 s | 3.7 s | `bf62db8e49cbd6bf66e078c9f012d326b7b7c77145cc90313e76a5b71624cb0e` | accepted | yes | 120 | refused |
| 80 | 167,772,160, 2^27.32 | 2^31.79 | 0.09 s | 3.0 s | `e2dbe87f0cc2d29f80406f202cef629e4008bc850c80851da65cd5953b25a2a3` | accepted | yes | 120 | refused |
| 80 | 1,996,488,704, 2^30.89 | 2^31.79 | 0.55 s | 3.4 s | `9a4c82e4716a1dbafa72d1e7f40772e68ea599468613dd57b92180f1133fd376` | accepted | yes | 120 | refused |
| 80 | 234,881,024, 2^27.81 | 2^31.79 | 0.10 s | 3.0 s | `376110e57f59d4e39b443ec64c38c011ef9e1eb198564f94430e6c6538c04758` | accepted | yes | 120 | refused |
| 80 | 654,311,424, 2^29.29 | 2^31.79 | 0.21 s | 3.1 s | `3791c281eb09ccff438c9c0bfb8f46ceb572063a2ccdfbcc78749b0d62fc3b83` | accepted | yes | 120 | refused |
| 88 | 628,038,303,744, 2^39.19 | 2^39.79 | 168.0 s | 183.4 s | `a7375bf0e14f3d14434d714c36c52b18ecfefbdd18eebd4d91bf8b31edf9eb5b` | accepted | yes | 120 | refused |

* Every spend: 51 witness items, vsize 1,060. The model and the consensus library accepted it; the mempool accepted it
  under the default relay rules; it was mined in the next block. The same witness paying one satoshi less was refused
  by the model (`OP_CHECKSIGVERIFY` at byte 1818) and by the consensus library.
* The mempool column is `testmempoolaccept`. The bound the demo printed for a spend that leaves 120 arrangements:
  2^-80.09 at level 80, 2^-88.09 at level 88.
* Five spends at level 80 ran before these, with the same results and no txid kept: 8,153,726,976 (2^32.92),
  5,033,164,800 (2^32.23), 3,657,433,088 (2^31.77), 218,103,808 (2^27.70) and 1,895,825,408 (2^30.82) tries, 0.11 to
  2.21 s in the solver, 3.1 to 5.4 s for the command. Over all ten the mean is 2^31.15 tries.
* In four of the eleven searches the solver reported a locktime that the check in Python dropped: no choice of
  entries met the pins and left 120 arrangements. The search went on to the next sequence numbers. The tries above
  include those runs.

**The rate of mode 4 at these lengths.** At level 80's lengths, a fixed 2^35 tries (64 sequence numbers of 2^29
locktimes, one run, every hit kept), three times: 8.98, 8.99 and 8.95 s, **3.83 billion tries a second**. The level 88
spend: 628,038,303,744 tries in 168.0 s in the solver, 3.74 billion a second over 37 runs of up to 32 sequence numbers.
At 3.83 billion a second the expected tries take 1.0 s at level 80 and 4.1 min at level 88. **[estimated]** The
optimised CUDA build did 4.05 billion a second on the lengths of the lock without pins ([`opt-cuda.md`](opt-cuda.md));
at that rate, 0.9 s and 3.9 min. **[estimated]**

## On regtest, on a MacBook M3's GPU

**[measured]** On 3 December 2026, with the code of that day, before the faster `search_metal`.

| | |
|---|---|
| machine | MacBook Pro 14-inch, Nov 2023 (`Mac15,3`): Apple M3, a 10-core GPU, Metal 3; 8 GB; macOS 15.6.1; on mains |
| solver | `search_metal` from `solver/build.sh`, Apple clang 14.0.3, no Xcode (the kernels compiled when it starts) |
| node | Bitcoin Core 28.1.0, regtest |
| tests | `tests/pins.py`: 0 failed, the consensus library run; `verifier/` built |

Five runs of `p2wsh demo --level 80 --real` (with `--pins`, which it needed then), each with a new lock, called the same way as on the RTX
5090. Every run is in the table. The tries are counted to the end of the solver's last launch. Level 88 was not run
here. The last column is the time in the solver scaled to the faster `search_metal` below, by the ratio of the two
rates, 51.6 / 40.0 = 1.29. **[estimated]**

| level | tries | expected | in the solver | command | txid (regtest) | mempool | mined | arrangements left | one satoshi less | at the faster build |
|---|---|---|---|---|---|---|---|---|---|---|
| 80 | 16,777,216, 2^24.00 | 2^31.79 | 0.44 s | 6.1 s | `d77a4fc9c735016617405b9318538859d28b30d260dfa049133d41b7855be264` | accepted | yes | 120 | refused | 0.34 s |
| 80 | 4,647,288,832, 2^32.11 | 2^31.79 | 116.54 s | 122.1 s | `a74caddce2bb09e0c5b81e0e41c8e854c8fd8eb948186e2e787d0bd7187f2c60` | accepted | yes | 120 | refused | 90.34 s |
| 80 | 218,103,808, 2^27.70 | 2^31.79 | 5.41 s | 10.5 s | `2690c4940bf55c85794749f1fbb6a20bf5d082bd3200aa7a6ff4c3f08377f25c` | accepted | yes | 120 | refused | 4.19 s |
| 80 | 687,865,856, 2^29.36 | 2^31.79 | 17.20 s | 22.4 s | `874016bc5e0a8aa7fe9ac6b6bc89ac4f04a499c06ba1c873b93b3ae2b3daf8ba` | accepted | yes | 120 | refused | 13.33 s |
| 80 | 4,798,283,776, 2^32.16 | 2^31.79 | 119.82 s | 125.2 s | `f11b36f0fa831a026a3f0a17f42d0b04281f098295600fcee4536bf5e6da78fa` | accepted | yes | 120 | refused | 92.88 s |

* Every spend: 51 witness items, vsize 1,060, accepted by the model, the consensus library and the mempool under the
  default relay rules, and mined in the next block; the same witness paying one satoshi less refused by the model
  (`OP_CHECKSIGVERIFY` at byte 1818) and by the consensus library. The demo printed the bound 2^-80.09 for each.
* In two of the five searches the solver reported locktimes that the check in Python dropped, three in all: no choice
  of entries met the pins and left 120 arrangements. The tries above include those runs.
* Mean tries: 2^30.95, against 2^31.79 expected; five runs scatter widely. Mean time in the solver 51.9 s, about
  40.2 s at the faster build. **[estimated]**

**The rate.** 10,368,319,488 tries in 259.41 s in the solver over the five: **40.0 million tries a second**, the rate
of the unpinned P2WSH lock on this GPU (39 million, [`bench-macbook-metal.md`](bench-macbook-metal.md)). At that rate
the expected tries take about 93 s at level 80 and 6.6 hours at level 88. **[estimated]** The RTX 5090 is about 96
times as fast.

**With the faster `search_metal`. [measured]** The five spends above ran on the Metal build from before the changes of
[`bench-macbook-metal.md`](bench-macbook-metal.md), "A faster search_metal". With them, `tests/run.py` and `tests/pins.py` ended with 0 failed, 0 skipped, and two more runs of
`p2wsh demo --level 80 --real` (with `--pins`, which it needed then) on the same machine, called the same way:

| level | tries | expected | in the solver | rate | command | txid (regtest) | mempool | mined | arrangements left | one satoshi less |
|---|---|---|---|---|---|---|---|---|---|---|
| 80 | 4,005,560,320, 2^31.90 | 2^31.79 | 77.92 s | 51.4 million a second | 83.3 s | `345d41ba5a4452841e66598c9a2dc8f60fd2d95fa31a16fbd816f835d8857126` | accepted | yes | 120 | refused |
| 80 | 3,909,091,328, 2^31.86 | 2^31.79 | 75.37 s | 51.9 million a second | 80.5 s | `51f6464dcc2468cbd4642d44c076b6fdcc802ea905c9d7e2b8396d47f729e1b7` | accepted | yes | 120 | refused |

Each as above: 51 witness items, vsize 1,060, accepted by the model, the consensus library and the mempool, mined,
and refused by both with one satoshi less. The first search had one locktime report that the check in Python dropped.
Over the two, 7,914,651,648 tries in 153.29 s: **51.6 million tries a second**, 1.29 times the rate above, as the
faster build measured for the unpinned lock (51.2 million at level 72). At that rate the expected tries take about
72 s at level 80 and 5.1 hours at level 88. **[estimated]** Two runs give the rate; they say little about the mean
tries.

## On mainnet, 3 December 2026

**[measured]** One lock of level 88, funded and spent on Bitcoin's main network as a test.

| | |
|---|---|
| lock | level 88: 79 commitments, 9 positions, 4 pinned, 1,985 bytes, 201 operations |
| funding | `0f48e4ae9a71dc1848fe33c69057a09d33b640bb22e38e91bcf74565cc14266a`, output 11, 31,614 sats, block 978,540 |
| spend | `fa160ab0659890d7d6945f63fd84448b074f1592d476b4fed931254778cd57b4`, block 978,542, mined by F2Pool |
| size and fee | 1,060 vB, weight 4,238; 2,120 sats, 2.00 sat/vB; 29,494 sats paid out |
| T at positions 0 to 8 | 55, then eight of 59 bytes |
| nonce | locktime 873,553,473 and sequence number 1,118, with bit 31 set |
| search | 575,072,632,832 tries, 2^39.07, in 147 s in the solver and 159 s in all on one RTX 5090 |
| arrangements left to a forger | 120 |

* The lock file was made by a short script outside this repository. It calls this repository's code unchanged:
  `PinLock.level(88)` for the lock, and the search and witness of `p2wsh spend` for the spend. The same script was
  run on regtest first, at levels 80 and 88; both spends were relayed and mined.
* Before it was sent it was checked offline: the model, Bitcoin Core's consensus library against the funding, the
  relay limits, the 120 arrangements, and the same witness paying one satoshi less (refused).
* No node of ours was used. The funding was read from a block explorer. The spend was sent through a public
  broadcast page and relayed by ordinary nodes. Two block explorers gave both transactions byte for byte the same.
* Both transactions are in `mainnet/` as hex, `pins-88-1-funding.hex` and `pins-88-1-spend.hex`. `tests/pins.py`
  checks the spend from them alone, with no secret: the witness script hashes to the funded output; it is level 88's
  script, rebuilt from its 79 commitments and its key; the model and the consensus library accept it; the relay rules
  hold; each position opens the commitment its index picks, with T of its exact length; the picks leave 120
  arrangements; and one satoshi less is refused.

## What is open

* **[open] Review.** Two sessions built and counted this and agree. Nobody else has looked at it.
* **[open] Levels 64 and 72** keep the layout of 80 and 88 with other lengths. Their figures are counted and
  tested; level 64 was spent on regtest at its real lengths (`tests/run.py --regtest`), 72 was not.
* **[open] Levels 87 and 95**, 8 positions and 6 pins. Their figures are counted and tested, and the layout was spent
  on regtest at test lengths (`p2wsh demo --pins --level 87` in `tests/run.py --regtest`); neither was spent at its real
  lengths. Nobody has reviewed the bound with 6 pins.
* **[open] Levels 77, 79, 85 and 93.** Their figures are counted and tested here (`tests/pins.py`, `tests/run.py`); none
  was spent at its real lengths in this repository.

## Run

```sh
python3 tests/pins.py                                    # the tests, a minute
python3 -m qsb2 p2wsh demo --pins                        # regtest, test lengths
python3 -m qsb2 p2wsh demo --pins --level 64 --real      # regtest, level 64's lengths: a second on a CPU
python3 -m qsb2 p2wsh demo --pins --level 80 --real      # level 80's lengths, found by the solver
python3 -m qsb2 p2wsh demo --pins --level 88 --real      # level 88's: minutes on a GPU, hours on a CPU
python3 -m qsb2 p2wsh spend lock.json ...                # a lock with pins made before, spent as in the README
```

`p2wsh new` no longer makes this lock: it makes the lock with tags ([`tags.md`](tags.md)).
