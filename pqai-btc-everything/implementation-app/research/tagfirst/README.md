# A candidate: tags checked first, groups interleaved

**Since then:** `gate-proof/`, the Lean development and checks this research cites, was removed from this repository
on 7 December 2026 (it came from `post-quantum-bitcoin-multisig`, branch `gate-proof-pins` at `c1dc050`), and with it
the four scripts that needed its `check/` folder: `levels.py`, `levels_run.py`, `levels_near.py` and
`levels_report.py`. What they wrote stays in `levels/` and `runs/`; the records there and below are as they were
written and still name those scripts and gate-proof's files.

A candidate layout for SegWit PQSB. It is not one of the locks of `qsb2/`, and it has no proof. Its figures come
from a count and from spends checked by Bitcoin Core's consensus library.

## The idea

The pinned lock of [`docs/pins.md`](../../docs/pins.md) ties each opening to one tag. Here one tag covers a group of
two or three openings.

* A tag is `SHA256(opening)` of another pool entry. The script checks it with `OP_RIPEMD160` against that entry's
  commitment.
* The script fetches a group's indexes once and joins them into the tag's rank: `|w0 - w1|` for a pair,
  `w0 + w1 - w2` or `w0 - w1 + w2` for a triple.
* The tag is checked first. The lookups of the group follow, each with its index already on the stack.
* Groups are interleaved: a group's tag may be checked while an earlier group still has lookups to come.

A party that has seen a spend holds its openings and its tags. It may order the openings as it likes, but the script
accepts an order only when every join lands on a tag the spend showed. The signer publishes a spend only when at
most `cap` such orders remain.

A pair costs 17 operations, a triple 22, a lookup with its own index 5. The pinned lock pays 10 for each pinned
opening.

## Figures

The head start is the forger's bits minus the signer's bits: `log2 (N)_h + log2(share of draws kept) - log2(cap)`.

| layout | schedule | commitments | script | cap | share kept | head start |
|---|---|---|---|---|---|---|
| 8 positions | `AlBllCllllf 232` | 113 | 2,686 bytes, 201 operations | 1 | 32.5% | 2^52.58 |
| 9 positions | `AllBllClflll 324` | 82 | 2,036 bytes, 201 operations | 3 | 14.2% | 2^52.16 |
| 9 positions | `AllBllClflll 324` | 82 | 2,036 bytes, 201 operations | 5 | 22.4% | 2^52.08 |

For comparison, by the same count: the pinned lock of `docs/pins.md` with nine positions and 79 commitments has
2^48.3, and groups with the tag checked last have 2^51.05.

The bound below is the first term alone, `cap` times the product of the chances for `T` of at most each length.
The times assume the pinned lock's measured 3.83 billion tries a second on one RTX 5090. This layout has not run on a
GPU.

| layout | lengths of `T` | cap | first term | signer's tries | one RTX 5090 |
|---|---|---|---|---|---|
| 8 positions, 113 | 56, 7 × 59 | 1 | 2^-80.00 | 2^27.47 | under a second |
| 8 positions, 113 | 55, 7 × 59 | 1 | 2^-88.00 | 2^35.47 | 12 s |
| 8 positions, 113 | 54, 7 × 59 | 1 | 2^-96.00 | 2^43.47 | 53 min |
| 8 positions, 113 | 53, 7 × 59 | 1 | 2^-104.00 | 2^51.47 | 9.4 days |
| 9 positions, 82 | 55, 8 × 59 | 3 | 2^-93.42 | 2^41.30 | 12 min |
| 9 positions, 82 | 54, 8 × 59 | 5 | 2^-100.68 | 2^48.65 | 32 hours |
| 9 positions, 82 | 54, 8 × 59 | 3 | 2^-101.42 | 2^49.30 | 2.1 days |

## What was run

* **The count.** `count.cc` draws the signer's openings and counts the orders left to a forger. 60,000 draws for
  eight positions, 8,000 for nine. It agrees with the Python reference `isolve.py` on five schedules.
* **The search over schedules.** Every schedule with three groups was screened for eight positions, and 3,800 of
  nine. The best dozen of each lie within 0.1 bit of one another.
* **The script.** `ilock.py` builds it for any schedule. Both layouts above have exactly 201 operations.
* **The consensus library.** A whole lock at test lengths is accepted, and refused with one satoshi less. Both
  spends pass the relay rules, at 1,180 vB and 1,065 vB.
* **Every order a forger could try.** On a pool of 16, every order of a spend's openings with every aim of its
  tags: 60,480 witnesses for the eight-position schedule without its free lookup, and 241,920 for the
  nine-position one. The library and the model agree on all of them.
* **Real lengths.** Two runs of 30 spends of the eight-position lock with the first position at 56 bytes: means
  of 2^27.37 and 2^27.78 tries, against 2^27.47 by the count. 20 spends of the nine-position lock at 57 bytes:
  mean 2^25.52 against 2^25.30.

## What was not

* No proof covers a tag over several openings, the tag checked first, or interleaved groups. The proofs on the
  branch `gate-proof-pins` cover single pins only.
* The count models picks inside the pool. That no accepted witness reaches outside the pool is tried by the tests,
  not proved.
* Nothing ran above 2^-80, on a node, or on a GPU. The solver has no kernel for this layout: `irun.py` filters the
  CPU solver's hits in Python.

## Three ideas that did not help

Each was measured on the eight-position lock.

* **A second digest for the first gate, chosen by a witness flag and bound to the tags.** Five operations. 21.0% of
  spends kept with 103 commitments, against 31.5% with 113: 2^51.84 against 2^52.53. Counted, not built.
* **One stack program for two neighbouring gates.** A search over every witness order found none with seven stack
  operations or fewer. Today's pair uses eight. The alt stack and stacks deeper than 14 items were not searched.
* **One check shared by two neighbouring gates.** An honest signer can share only the check of the opening at the
  middle digest, and that forces one opening for both gates. The consensus library accepts the pair. It costs the
  signer 7.8 bits with 113 commitments and saves at most six operations.

## Run

```sh
sh solver/build.sh && (cd verifier && cargo build --release)
cd research/tagfirst && g++ -O2 -o count count.cc
./count AlBllCllllf 232 113 60000 77 6             # the histogram of arrangements left
python3 irun.py check AlBllCllllf 232 113 1        # the script, the library, every forger order on a small pool
python3 irun.py real AlBllCllllf 232 113 1 56 30   # 30 spends at 2^-80, about 5 s each on a CPU
python3 irun.py real AllBllClflll 324 82 3 57 20   # the nine-position lock
python3 schedules.py 9 3 | python3 fit.py          # every schedule, with the commitments that fit
```

## Levels

Which levels of SegWit PQSB this candidate reaches, against the lock with pins, with the proofs, the counts and spends
of each: [`levels/README.md`](levels/README.md) (branch `tagfirst-levels` of the test copy of PQSB).
