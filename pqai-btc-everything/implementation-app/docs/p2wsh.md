# The P2WSH lock without pins: the first SegWit PQSB

> **No longer built.** SegWit PQSB is now the P2WSH lock with pins, [`pins.md`](pins.md). It keeps everything below
> but the levels: the predicate, the gates, the digests, the search and the solver's jobs, and the argument for no
> clamp on the last index. The levels and spends below are a record of this lock. `p2wsh spend` still spends a lock
> file of it that was already funded.

This was the P2WSH lock: the short-distance predicate with h > 1, for a SegWit output. It was built at eight levels,
from 2^-64 to 2^-92 for a forger's try. Its first version, with 88 commitments and a clamp on the last index, was spent
on mainnet ([`mainnet.md`](mainnet.md)). Code: `qsb2/p2wsh.py`.

## The levels

A level sets the number of positions h and the length of T at each one. No level has a clamp on the last index
(see "No clamp on the last index" below), so h = 10 takes 90 commitments and h = 9 takes 121. A level is named for
the forger's bound on one try, in bits.

| level | positions | commitments | lengths | script | signer's tries | forger's bound a try | RTX 5090 | MacBook M3, GPU |
|---|---|---|---|---|---|---|---|---|
| 64 | 10 | 90 | 2 × 58, 8 × 59 | 2,205 bytes | 2^21.89 | 2^-64.21 | under a second | under a second |
| 68 | 9 | 121 | 3 × 58, 6 × 59 | 2,861 bytes | 2^25.22 | 2^-68.53 | under a second | 1 s |
| 72 | 10 | 90 | 3 × 58, 7 × 59 | 2,205 bytes | 2^29.89 | 2^-72.21 | under a second | 25 s |
| 76 | 9 | 121 | 4 × 58, 5 × 59 | 2,861 bytes | 2^33.22 | 2^-76.53 | 3 s | 4 min |
| 80 | 10 | 90 | 4 × 58, 6 × 59 | 2,205 bytes | 2^37.89 | 2^-80.19 | 71 s | 1.8 hours |
| 84 | 9 | 121 | 57, 3 × 58, 5 × 59 | 2,861 bytes | 2^41.22 | 2^-84.53 | 12 min | 18 hours |
| 88 | 10 | 90 | 57, 3 × 58, 6 × 59 | 2,205 bytes | 2^45.89 | 2^-88.19 | 5.0 hours | 19 days |
| 92 | 9 | 121 | 56, 3 × 58, 5 × 59 | 2,861 bytes | 2^49.22 | 2^-92.53 | 51 hours | 195 days |

Every script has 201 operations, and every spend is standard: under 3,600 bytes, 47 or 52 witness items of at most 80
bytes. `python3 -m qsb2 count` prints the table, and `python3 -m qsb2 p2wsh new lock.json --level 84` builds a lock.
The default level is 80.

The strictest length comes first. The bound for neighbouring positions has a term h Δ_1 for the first position,
where Δ_1 is the correction for other signatures at that position's length ([`security.md`](security.md)). That term alone is about 2^-79 at 59 bytes
and 2^-87 at 58, so the levels from 84 put 57 or 56 bytes first.

**The times are estimates.** They are the signer's expected tries at rates measured before; `qsb2/estimates.py` names
each one. The RTX 5090 runs at 3.6 billion tries a second over whole spends. The M3 column takes 39 million tries a
second on the 10-core GPU of a MacBook Pro M3, with the solver's Metal build (`search_metal`): ten spends at levels 64
and 68 ran at 39.2 million a second in the solver, over the eight whose times were kept ([`bench-macbook-metal.md`](bench-macbook-metal.md)). Those runs
are short, under 3 s each, so the times from level 72 up are extrapolated from them. The ARM build with the SHA-256
instructions did 16 to 18 million a second on the M3's 8 cores.

**Spends at the real lengths on regtest. [run]** Each funded, found by the solver, accepted by the model, by Bitcoin
Core's consensus library and by the mempool under the default relay rules, and mined on Bitcoin Core 28.1. The same
witness paying one satoshi less is refused.

* Level 68, with the CPU build here: 27,262,976 tries in 19 s; 47 witness items, 1,246 vB.
* Level 72, with the CPU build here: 355,424,256 tries in 304 s; 52 witness items, 1,130 vB.
* Level 80: three spends on one RTX 5090, in the table of "No clamp on the last index" below.
* Levels 64 and 68: five spends each on a MacBook M3's GPU, with the Metal build, under 3 s each in the solver
  ([`bench-macbook-metal.md`](bench-macbook-metal.md)).
* The first version, with the clamp: twice on mainnet, `docs/mainnet.md`.

`python3 -m qsb2 p2wsh demo --level 68 --real` repeats the first. The levels above 80 were not spent at their real
lengths.

## The idea

Key generation draws N secret scalars s_1 .. s_N and commits to each opening Σ_j = (r, s_j), a signature with the
public first number r of R = kG, k = (q + 1) / 2, and type ALL. The commitments C_j = HASH160(Σ_j) go in the script.

A spending transaction gives h + 1 digests D_0 .. D_h, one from each OP_CODESEPARATOR. Position i takes the pair
z1 = D_i, z0 = D_(i+1), so neighbouring positions share a digest. Put d = (z0 - z1) / k. An opening passes position
i when t = d ± s_j is short enough that T = (r, t) has exactly D_i bytes. The signer tries transactions until every
position has an opening, each opening used once. It opens those h and keeps the others secret.

Script cannot read a digest, so four ECDSA checks stand in for the distance test:

| signature | key | digest |
|---|---|---|
| Σ = (r, s) | A | z1 |
| T | B | z1 |
| Σ = (r, s) | B | z0 |
| T | A | z0 |

The signer sets A = (e s R − z1 G) / r and B = (−e s R − z0 G) / r. An accepted witness implies the distance test
for T with first number r; a T with another first number is covered by the correction Δ ([`security.md`](security.md)).

## The script

Level 80's script. The other levels differ only in their number of commitments and positions, and their lengths.

```
<C_90> ... <C_1>                                  the commitments, C_1 on top
for i = 0 .. 9:
    <90 + 3i> OP_ROLL                             fetch the index
    OP_ROLL                                       move the chosen commitment out
    <91 + 3i> OP_PICK OP_HASH160 OP_EQUALVERIFY   check the opening against it
40 OP_2DROP                                       drop the 80 not chosen
for i = 0 .. 9, D = 58 at the first four positions and 59 at the last six:
    OP_OVER 3 OP_PICK OP_CHECKSIGVERIFY
    3 OP_PICK OP_SIZE <D> OP_EQUALVERIFY
    OP_OVER OP_CHECKSIGVERIFY
    OP_CODESEPARATOR
    OP_CHECKSIGVERIFY
    OP_CHECKSIGVERIFY
<ordinary key> OP_CHECKSIG
```

2,205 bytes and 201 operations, the limit. The witness, bottom first: the ordinary signature, then for positions
9 down to 0 the group (T, A, Σ, B, index), the first position's index on top: 51 items and the script. An index is
the depth of the chosen commitment among those left, C_1 nearest the top. Every item is at most 80 bytes and the
script below 3,600, so the spend is standard and any node relays it.

## Key generation

The 2N windows around ±s_j must be pairwise apart, so that a position has at most one passing opening. `Lock.generate` cuts the range L < s ≤ (q − 1) / 2 into N cells, gives each scalar a cell in a
secret order, and draws it within its cell: neighbours stay more than 2L apart, and each scalar has more than 2^200
values of its own. `check_setup` tests the rule on every lock. The ordinary key is drawn fresh for each lock.

## Signing

* **The figure, at level 80.** θ = (90)_10 · p_58^4 · p_59^6 with p_D the chance of exactly D bytes: 1 / θ = 2^37.89 tries.
* **The nonce.** The locktime, from 500,000,000 over 2^29 values, all times in the past; past that, the sequence
  number, with bit 31 set so that it adds no relative time lock. No extra output is needed for the nonce; a spend at
  level 80 is about 1,130 vB.
* **Python** (`Lock.search`) tests the strict positions first and looks each digest pair up in the sorted scalars.
  It is for test limits, every position at 59 bytes: about a hundred tries.
* **The solver** (`qsb2/solver.py`, `solver/`) does the same on a GPU or on the CPU build. A job covers one
  sequence number and 2^29 locktimes; every hit is checked again in Python. On an RTX 5090 it runs at 3.6 billion
  tries a second over whole spends (`solver/README.md`): about 71 s on average at level 80 [estimate from the
  measured rate]. The CPU build finds a spend with two positions at 58 bytes, 2^22 tries, in seconds.

## No clamp on the last index

The first version put `<N - h> OP_MIN` on the last selection's index. The argument for the selections does not need
it: an index cannot be a 20-byte commitment, which is no script number, so each selection takes at most one commitment
off the stack, and the drops take a fixed number. If any selection, the last included, takes an item that is not a
commitment, a commitment is left on top after the drops, and the first position fails: the items it checks are
shifted by one, and the commitment, 20 bytes, is no key. Without the clamp, its operation goes to one more `OP_2DROP`,
which clears two more commitments: 90 with ten positions and 121 with nine, at 201 operations. The forger's bound does
not depend on the number of commitments; the signer gets two more candidates at every position.

**Checked. [run]** `tests/run.py`: a spend with 90 commitments at test limits, accepted by the model and by Bitcoin
Core's consensus library; with the honest witness, of the values 0 to 199 for the last index only the honest one is
accepted; a forger's item planted under the witness, the HASH160 of each witness item in turn, with the last index on
it: no spend accepted, and the one that passes the selections is refused in the first position's block; the solver,
CPU build, finds a spend with two positions at 58 bytes. On regtest, `p2wsh demo`: relayed under the default
rules and mined. Nine positions with 121 commitments: two spends at test limits, one with every position at 59 bytes
and one with the first at 58, each accepted by the model and the consensus library; of the values 0 to 249 for the
last index only the honest one is accepted.

**Spends of level 80 on regtest. [run]** Three locks of 90 commitments at level 80's lengths (4 × 58, then
6 × 59), each funded, found by the solver on one RTX 5090, accepted by the model and by Bitcoin Core's consensus
library with every relay limit holding, accepted by the mempool under the default relay rules and mined on Bitcoin
Core 28.1; the same witness paying one satoshi less refused by both. The run is `p2wsh demo --level 80 --real`. Each spend: 52 witness items, 1,129 or 1,130 vB.

| solver | tries | in the solver | in all | tries a second | locktime, sequence | spend txid |
|---|---|---|---|---|---|---|
| an earlier build of the solver | 905,533,456,384 (2^39.72) | 291 s | 311 s | 3.11 billion | 867567797, 1687 | `ec89303a30253f1b01f3fb692bb39073426ea32bf4cada8a59690531a5938bf4` |
| the solver of the time | 106,384,326,656 (2^36.63) | 30 s | 33 s | 3.55 billion | 567824595, 199 | `d7378271cee4feda1928995c863ab69d5220a0a2b1586ab44546a6193446db57` |
| the same | 166,614,532,096 (2^37.28) | 46 s | 51 s | 3.62 billion | 669807978, 311 | `515fe1d96d60d66f8250674be0f543fc5f5e8c7582c9725d365adf189e7bf306` |

The expected tries are 2^37.89, about 253 billion; the three took 393 billion on average, 2^38.5, and three searches
say little about a mean. That solver adds faster SHA-256 rounds that the earlier one does not have: at its
3.6 billion tries a second, the expected search is about 70 s **[estimate]**.

**Not done.** No spend of a level on mainnet; the two mainnet spends are of the first version. The argument above is
checked by these tests; it is not machine-checked for this script.

## Spending on mainnet

```sh
python3 -m qsb2 p2wsh new lock.json --level 80         # prints the address to fund; fund it once
python3 -m qsb2 p2wsh spend lock.json --outpoint TXID:VOUT --amount SATS --to ADDRESS --satvb RATE --funding fund.hex
```

`--satvb` takes the fee as a rate in sat/vB, and `--fee` as sats; one of them is required. A rate is multiplied by the
most the spend can take, which the lock's sizes give before the search begins, and rounded up, so the fee it writes
never comes out under that rate. The command prints the fee and the rate the finished spend comes to.

`--funding` takes the funding transaction as hex and runs Bitcoin Core's consensus library on the spend before it is
written. The spend goes to `lock.spend.hex`; broadcast it from your own node. `lock.json` is marked as spent, and a
second spend is refused: it would show more openings. `docs/mainnet.md` records the spend made so far.
