# Security: the figures and what they assume

## The figures

| | signer | forger, classical |
|---|---|---|
| SegWit PQSB, the P2WSH lock with tags over groups, levels 64 to 95 | 2^11.46 to 2^42.99 | at most 2^-64.00 to 2^-95.00 a try with the openings and tags of one spend that leaves at most the level's cap of arrangements: 1 at levels 64, 72, 80 and 88; 2 at 79, 87 and 95; 4 at 77, 85 and 93 |
| SegWit PQSB's earlier lock, with pins, levels 64 to 95: no longer made, still spent | 2^15.79 to 2^45.79 | at most 2^-64.09 to 2^-95.00 a try with the openings and tags of one spend that leaves 120 arrangements (6 at levels 77, 85 and 93; 2 at levels 79, 87 and 95) |
| Legacy PQSB, levels 92 to 140 | 2^19.80 to 2^41.27 | at most 2^-92.00 to 2^-140.00 a try |

The levels are in [`tags.md`](tags.md), [`pins.md`](pins.md) and [`legacy.md`](legacy.md). The P2WSH bound of [`p2wsh.md`](p2wsh.md) is for
positions that share digests:

```
alpha <= h! prod p_i + sum_i (h)_i (prod_{j<i} p_j) Delta_i
```

with p_i the chance of T within D_i bytes and Δ_i the correction for other signatures: a T with another first
number, or another hash type. Δ is 2^-90.197 at 58 bytes and 2^-82.304 at 59. With tags over groups, the
arrangements a spend leaves a forger, at most the level's cap, take the place of h! ([`tags.md`](tags.md)): at level
80, with a cap of 1, the bound is 2^-80.00. At levels 64 to 88 that bound is machine-checked on a model with entries
as indices (`pqsb-lean/PQSB/MultiPins113.lean`), not on the script; the part of the signer's solutions within the cap
is simulated. With the pins of the earlier lock the
arrangements are 120 ([`pins.md`](pins.md)): 2^-80.09 at level 80. Each level applies the same bound to its own
lengths.

Legacy PQSB has four pairs of digests, one for each component, and the eight digests are distinct, so in the
random-oracle model the pairs are independent. Each component has its own vector of scalars, and after a spend each has
one subset of the list (the selections and the openings of different depths, in [`legacy.md`](legacy.md)). The bound
for independent pairs then gives alpha <= prod (p_D + Delta_D), with no factor for assignments. That the selections
are bound this way is an argument, tried by the tests; this script has no machine-checked proof.

Q tries succeed with chance at most Q · α. All the figures are recomputed by `python3 -m qsb2 count` and checked by
`tests/run.py`.

## What they assume

* **Digests.** The digests of different transactions behave as independent uniform numbers, as random oracles
  would. Script hashes the transaction; the signer and the forger can only try transactions.
* **Commitments.** HASH160 cannot be inverted, and no second preimage is found. Every opening has more than 2^200
  values of its own, so guessing one is no easier than inverting the hash.
* **Bitcoin's rules.** The script runs as Bitcoin Core runs it. `verifier/` checks spends against Bitcoin Core's
  consensus library; the tests check spends on a regtest node.
* **One use.** A lock is spent once. A second, different spend shows more openings, and the bound is for one.
* **Fresh secrets.** Every lock draws its own. Openings used in two locks would weaken both.

Not assumed: that elliptic-curve discrete logarithms are hard. ECDSA is used for its algebra only.

## One use, in practice

The figures assume one use. Two ways that is lost in practice:

* **A second payment to the address.** Bitcoin accepts a payment to an address that has already been spent from,
    and nothing warns the sender. The coins are then held by a used lock, and there is no supported way to spend
    them: they stay locked. While the payment is unconfirmed, its sender can replace it with one that pays a fresh
    address, if their wallet allows replacement; once it is mined, it cannot be called back.
* **An old backup.** A copy of `lock.json` is the same lock, not a new one. Restoring a copy made before the
      spend and spending from it is a second spend of the same secrets: it shows more openings, and the bound above
      is for one spend.

So a fresh lock for every receipt, each address given out once, and a payment to a spent lock's address treated
as locked for good.
  
  ## The ordinary signature

SegWit PQSB ends with an ordinary ECDSA signature, from a key drawn for that lock. Against a classical attacker
it holds as any Bitcoin key does, so the lock is at least as strong as an ordinary address. A quantum computer can
recover the key, but only once the spend shows it: the script sits behind the address's hash until then. It must
then also forge the positions, at the level's bound a try (2^-80.195 at level 80), before the spend is mined.

Legacy PQSB checks an ordinary co-signature first, also from a key drawn for that lock. Its script is the bare
output, so the key is public from the funding on: against a quantum computer the co-signature adds nothing, and the
lock rests on its four components.

## What is not covered

* **Machine-checked proofs.** Not in this repository yet; they will be added.
* **A quantum search.** Grover's algorithm speeds a search quadratically but runs its steps one after another; the
  figures above are classical.
* **The time a forger has.** A forgery has to be found between the spend's broadcast and its block, unless miners
  delay or reorganise. The figures are per try and do not depend on that time.
