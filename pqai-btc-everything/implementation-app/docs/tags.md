# SegWit PQSB: the P2WSH lock with tags over groups

SegWit PQSB's lock (`qsb2/p2wsh_tags.py`). It is the P2WSH lock of [`p2wsh.md`](p2wsh.md) with tags over groups of
positions: the same gates, digests, search and solver jobs. `p2wsh new`, `p2wsh spend`, `p2wsh demo` and the PQSB
builder make this lock. The lock with pins ([`pins.md`](pins.md)) came before it. It is no longer made, and a lock of
it that is already funded is still spent: see "Locks made before".

No lock with tags has been funded on mainnet, and none has been spent on a node from this branch: see "What has not
run".

Marks: **[proved]** Lean's kernel checked it (`lake build` in `pqsb-lean`); **[tested]** ran through the model of
the script and Bitcoin Core's consensus library; **[computed]** a formula or a count of this repository;
**[simulated]** random draws of `research/tagfirst/count.cc`; **[measured]** ran on the machine named; **[estimated]**
from a rate measured on another lock or other hardware; **[extrapolated]** expected tries at the level's lengths over a
rate measured at other lengths; **[assumed]** an assumption of the proofs; **[open]** not established.

## The idea

A spend shows one opening for each position. A forger who saw it may place those openings at the positions in any
order. The lock with pins takes most of that away with one tag for each pinned position. Here one tag covers a group
of two or three positions.

A commitment is `HASH160(opening)`, which is `RIPEMD160(SHA256(opening))`. `SHA256(opening)` is the tag of an entry.

1. Each position takes its commitment out of the pool by a number in the witness, and tests its opening.
2. The numbers of a group's positions are joined into one number: `|w0 - w1|` for a group of two, `w0 + w1 - w2` or
   `w0 - w1 + w2` for a group of three.
3. The joined number takes a further commitment out of the pool, which has to be opened by its tag, tested with
   `OP_RIPEMD160`.

The opening behind a tag stays secret, so a tag gives nobody an opening for a gate. A forger that moves the openings
of a group changes the group's numbers, and needs the tag of the entry the joined number then points at. It has the
tags of one spend.

The tags are checked first: a group's tag is checked before the group's lookups, and the lookups of another group may
come between them. A schedule is the order of those events: `A`, `B`, `C` check a group's tag, `l` is a lookup of the
group on top, `f` a lookup in no group. A digit for each group gives its join: 2, 3 and 4 for the three joins above.

Not every solution of the search has tags that fit, and a spend with tags may still leave a forger more than one
arrangement of its openings and tags. Each level has a cap: the signer publishes a spend only if it leaves at most
that many arrangements, and the bound of the level is for such a spend. `TagLock.witness` refuses any other.

## The levels

| level | schedule, joins | positions | commitments | cap | lengths of T | script | spend, to P2WPKH | forger's bound a try | part kept | signer's tries |
|---|---|---|---|---|---|---|---|---|---|---|
| 64 | `AllBlCllllf 422` | 8 | 113 | 1 | 58, then seven of 59 | 2,686 bytes | 1,180 vB | 2^-64.00 | 32.7% | 2^11.46 |
| 72 | `AllBlCllllf 422` | 8 | 113 | 1 | 57, then seven of 59 | 2,686 bytes | 1,180 vB | 2^-72.00 | 32.7% | 2^19.46 |
| 77 | `AllBlClllllf 424` | 9 | 82 | 4 | 57, then eight of 59 | 2,036 bytes | 1,065 vB | 2^-77.00 | 18.8% | 2^24.90 |
| 79 | `AlBllCllllf 224` | 8 | 113 | 2 | 56, then seven of 59 | 2,686 bytes | 1,180 vB | 2^-79.00 | 45.3% | 2^26.99 |
| 80 | `AllBlCllllf 422` | 8 | 113 | 1 | 56, then seven of 59 | 2,686 bytes | 1,180 vB | 2^-80.00 | 32.7% | 2^27.46 |
| 85 | `AllBlClllllf 424` | 9 | 82 | 4 | 56, then eight of 59 | 2,036 bytes | 1,065 vB | 2^-85.00 | 18.8% | 2^32.90 |
| 87 | `AlBllCllllf 224` | 8 | 113 | 2 | 55, then seven of 59 | 2,686 bytes | 1,180 vB | 2^-87.00 | 45.3% | 2^34.99 |
| 88 | `AllBlCllllf 422` | 8 | 113 | 1 | 55, then seven of 59 | 2,686 bytes | 1,180 vB | 2^-88.00 | 32.7% | 2^35.46 |
| 93 | `AllBlClllllf 424` | 9 | 82 | 4 | 55, then eight of 59 | 2,036 bytes | 1,065 vB | 2^-93.00 | 18.8% | 2^40.90 |
| 95 | `AlBllCllllf 224` | 8 | 113 | 2 | 54, then seven of 59 | 2,686 bytes | 1,179 vB | 2^-95.00 | 45.3% | 2^42.99 |

Every script has 201 operations and three groups. A witness has 44 items with 8 positions and 49 with 9, none over 73
bytes: within the standard P2WSH relay limits.

* **The levels have the names of the lock with pins'.** For each level of that lock, this is the layout with the
  fewest signer's tries whose bound is within half a bit of that level's, from a search over 2 to 4 groups, 7 to 10
  positions and caps 1 to 6 (`research/tagfirst/levels/near.md`).
* **Forger's bound.** `A prod p_i + sum_l (h)_l (prod_{j<l} p_j) delta_l` for a spend that leaves `A` arrangements,
  `A` at the cap (`TagLock.forgery_bound`). The first part is `relaxed_alpha_tagged` **[proved]** for the layout of
  levels 64 to 88; the numbers are **[computed]**. The second part is 17 bits or more under the first. See "What is proved".
* **Part kept.** The part of the signer's solutions that have tags and leave at most the cap. **[simulated]**: 60,000
  draws of `count.cc` for 8 positions, 8,000 for 9 (`p2wsh_tags.DRAWS`). Not proved.
* **Signer's tries.** `1 / ((N)_h prod p_exact(D_i) kept)`. **[computed]** from the part kept.

Against the lock with pins at the level of the same name (`tests/tags.py` checks the ratios):

| levels | bound, tags | bound, pins | signer's tries, tags over pins | spend, tags | spend, pins |
|---|---|---|---|---|---|
| 64, 72, 80, 88 | 2^-level.00 | 2^-level.09 | 20 times fewer | 1,180 vB | 1,061 vB |
| 77, 85, 93 | 2^-level.00 | 2^-level.42 | 9.2 times fewer | 1,065 vB | 1,125 vB |
| 79, 87, 95 | 2^-level.00 | 2^-level.00 | 6.9 times fewer | 1,179 or 1,180 vB | 1,077 vB |

So the tries are 6.9 to 20 times fewer. The bound is the same at 79, 87 and 95, a tenth of a bit weaker at 64, 72, 80
and 88, and four tenths weaker at 77, 85 and 93. A spend with 8 positions is about 100 to 120 vB larger than the
earlier lock's, and one with 9 positions is 60 vB smaller.

## Times

**[estimated]** The signer's tries over the rates of `qsb2/estimates.py`, **[measured]** on this lock at level 80:
5.40 billion tries a second on an RTX 5090 (the average of five runs in a row of `p2wsh rate --solver solver/search
--seconds 20`, 5.31 to 5.49 billion;
[`../../benchmarks/rtx5090-segwit-tags.md`](../../benchmarks/rtx5090-segwit-tags.md)), and on a MacBook M3 57.1
million on the GPU
(`search_metal`) and 85.0 million on the 8 CPU cores (`search_armsha_cpu`), two rounds of 20 s each
([`../../benchmarks/macbook-m3-hybrid.md`](../../benchmarks/macbook-m3-hybrid.md), section 6). `python3 -m qsb2 count`
prints the first two columns.

| level | RTX 5090 | MacBook M3, GPU | MacBook M3, CPU build |
|---|---|---|---|
| 64, 72, 77 | under a second | under a second | under a second |
| 79 | under a second | 2 s | 2 s |
| 80 | under a second | 3 s | 2 s |
| 85 | 1 s | 2 min | 95 s |
| 87 | 6 s | 10 min | 7 min |
| 88 | 9 s | 14 min | 9 min |
| 93 | 6 min | 10 hours | 6.7 hours |
| 95 | 27 min | 43 hours | 29 hours |

On the M3 the two builds at once (`--hybrid`) did 141.4 million tries a second: 1.3 s at level 80 and 5.6 min at
level 88 **[estimated]**. A try of this lock is cheaper than one of the lock with pins: on the M3, 57.1 against 54.4
million a second on the GPU and 85.0 against 69.5 million on the CPU build.

The solver runs the same mode as for the lock with pins (every position with an opening of its own); the tags and the
cap are then tested in Python on its hits. **[measured]** On the CPU build here (4 cores with the SHA extensions), the
search ran at 0.96 to 1.18 times the rate of the lock with pins at level 80 (`research/tagfirst/levels/
cpu_ratio.json`).

## What is proved

* **[tested]** `tests/tags.py` checks that `script_of` gives the bytes of `research/tagfirst/ilock.py`'s builder on
  every layout.
* **[proved]** In the paper's Lean project, `pqsb-lean/PQSB/MultiPins113.lean`, for the layout of levels 64, 72, 80
  and 88 (`AllBlCllllf 422`, 113 commitments) with entries as indices: the picks as a check on openings and tags and
  as a function of the eight witness numbers, and that the two agree; the arrangements as pairs of an order and an
  aim, and that the orders are no more than the pairs; one spend with a single arrangement; the bound with the pairs
  in the place of h!; the bounds 2^-64.00 to 2^-96.00 on secp256k1; operations, bytes, sizes and fees; and a run of
  the 19 fixed depths on named items. Hashes, tags and the Script interpreter are not modelled there, and a variable
  `OP_ROLL` that points outside the pool is argued in the paper's Appendix D, not proved. **[tested]** Its model gives what `run`,
  `solve_tags` and `arrangements` give on 21 draws (`pqsb-lean/scripts/tag113_vectors.py`).
* **Not proved:** the script itself, from any witness (what an accepting run forces, and that no witness reaches
  outside the pool) **[tested]**; the layouts of levels 77, 79, 85, 87, 93 and 95; the part of the signer's solutions
  kept **[simulated]**; the signer's tries **[computed]**; the numbers of the bound **[computed]**; and the Python
  that makes and spends a lock **[tested]**.

## What was tested

`python3 tests/tags.py` **[tested]**, with `verifier/` built:

* The figures of every level against the table above, and against the lock with pins.
* The count of arrangements against trying every order of the openings and every aim of the tags, on a pool of 12.
* The tag checks and lookups of the script against the model of the picks, on every order a forger could try (a
  pool of 14); 6,000 damaged witnesses, where every one the script takes is an arrangement the model allows.
* A whole lock of each of the three layouts at test lengths (59 bytes at every position): found by Python, accepted
  by the model and by Bitcoin Core's consensus library, within the relay limits, at most the cap left; refused with
  one satoshi less, with two tags exchanged, with the tag of a gate's own opening or of another entry, and with any
  one number moved by one. A solution with no tags, and one over the cap, are refused by `witness`.
* Lock files: written, loaded, a changed script refused; the files of the lock with pins at levels 64 and 87 loaded
  and spent through `p2wsh spend`.

`python3 tests/run.py` runs the solver against this lock: its hits are exactly the locktimes Python accepts before
the tags are tested. `python3 tests/scan.py` classifies every level and checks a spend of each layout.

**[measured]** `research/tagfirst/runs/`: ten spends of each level's layout with the CPU solver, from test locks of a
public label, each accepted by the consensus library, refused with one satoshi less, within the relay limits and
within the cap. Levels 64, 72, 77, 79 and 80 ran at their own lengths. Levels 85, 87, 88, 93 and 95 ran with the
first position at 56 or 57 bytes, where a spend takes about 30 seconds on 4 cores; their own lengths are
**[extrapolated]**.

## What has not run

* **[measured]** since this was written: six spends at level 80 at its real lengths on regtest on a MacBook M3,
  each accepted by the mempool under the default relay rules and mined
  ([`../../benchmarks/macbook-m3-hybrid.md`](../../benchmarks/macbook-m3-hybrid.md), section 6). The consensus library
  was not built on that machine.
* **[open]** On the GPU builds, rates only at level 80: seven runs of about 20 s on an RTX 5090
  ([`../../benchmarks/rtx5090-segwit-tags.md`](../../benchmarks/rtx5090-segwit-tags.md)) and two rounds of 20 s on
  the M3. No whole spend has run on the CUDA build.
* **[open]** No spend at the real lengths of levels 85 to 95.
* Nothing has been funded on mainnet.

## Locks made before

A lock is told by its file. `LOCK.json` of this lock says `"lock": "p2wsh-tags"`, with its schedule, joins and cap.
A file of the lock with pins says `"lock": "p2wsh-pins"`, and a file of the first lock has no pins at all.
`p2wsh_tags.from_json` loads all three as the lock they are, each checked by its script.

* **The coins of an earlier lock are not affected.** Its script, its address and its secrets are what they were; the
  new lock changes nothing on the chain.
* **`p2wsh spend` spends an earlier lock as before**, with a line that says which lock it is. Its level, tries and
  times are the earlier lock's ([`pins.md`](pins.md)).
* **The PQSB builder opens an earlier vault as before.** The vault is listed with "earlier lock", shows the earlier
  lock's figures, sizes and times at its level, and is funded and spent as before. Its record `LOCK.kind.txt` is
  unchanged: the kind of lock is read from `LOCK.json`. A new vault always gets the lock with tags.
* **`p2wsh demo --pins`** runs the earlier lock on regtest, to check that it is still spent.
* **An older copy of this software** refuses a file of the lock with tags ("the secrets do not give the script of
  this file"): it cannot spend one, and loses nothing.
* **The explorer** lists both: layouts `p2wsh-tags-422`, `p2wsh-tags-224` and `p2wsh-tags-424`, beside `p2wsh-pins`
  and the others ([`explorer.md`](explorer.md)).

Level names are shared: a vault "SegWit 80" made before holds the lock with pins at 2^-80.09 and 2^31.79 tries, and
one made now holds the lock with tags at 2^-80.00 and 2^27.46.
