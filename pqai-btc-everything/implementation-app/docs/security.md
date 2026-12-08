# Security: the figures and what they assume

## The figures

| | signer | forger, classical |
|---|---|---|
| SegWit PQSB, the P2WSH lock with pins, levels 64 to 95 | 2^15.79 to 2^45.79 | at most 2^-64.09 to 2^-95.00 a try with the openings and tags of one spend that leaves 120 arrangements (2 at levels 87 and 95) |
| Legacy PQSB, levels 92 to 140 | 2^19.80 to 2^41.27 | at most 2^-92.00 to 2^-140.00 a try |

The levels are in [`pins.md`](pins.md) and [`legacy.md`](legacy.md). The P2WSH bound of [`p2wsh.md`](p2wsh.md) is for
positions that share digests:

```
alpha <= h! prod p_i + sum_i (h)_i (prod_{j<i} p_j) Delta_i
```

with p_i the chance of T within D_i bytes and Δ_i the correction for other signatures: a T with another first
number, or another hash type. Δ is 2^-90.197 at 58 bytes and 2^-82.304 at 59. With pins, the arrangements a spend
leaves a forger, 120, take the place of h! ([`pins.md`](pins.md)): at level 80 the bound is 2^-80.09. Each level applies
the same bound to its own lengths.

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

## The ordinary signature

SegWit PQSB ends with an ordinary ECDSA signature, from a key drawn for that lock. Against a classical attacker
it holds as any Bitcoin key does, so the lock is at least as strong as an ordinary address. A quantum computer can
recover the key, but only once the spend shows it: the script sits behind the address's hash until then. It must
then also forge the positions, at the level's bound a try (2^-80.09 at level 80), before the spend is mined.

Legacy PQSB checks an ordinary co-signature first, also from a key drawn for that lock. Its script is the bare
output, so the key is public from the funding on: against a quantum computer the co-signature adds nothing, and the
lock rests on its four components.

## What is not covered

* **Machine-checked proofs, in part.** [`pqsb-lean`](../../../pqsb-lean) checks the figures above in Lean: the bounds
  of both locks at their levels (`segwit_target_80`, 2^-80.093, and `legacy_curve_targets`, for example), the
  arrangement counts, Lemma 1 and the search simulators of Proposition 3;
  [`Paper/introspection-lean`](../../../Paper/introspection-lean) checks the paper's Theorem 5 and Proposition 1 for
  plain commitments (hash chains are not covered). Their READMEs list what is left out. Two of those gaps touch the
  levels here: that the legacy selections are bound as above (an argument, tried by the tests), and Proposition 3 for
  subsets of equal sizes, which the paper leaves open. Legacy levels 92 to 132 select subsets of equal sizes,
  t = (4, 4, 4); level 140 uses (3, 4, 5), the case that is proved. In the paper the loss of Proposition 3 multiplies only the
  term for the hashes, of order 2^-159 a query, so even a large loss leaves a level's bound where it is; for equal
  sizes that loss is an estimate, not a proof.
* **A quantum search.** Grover's algorithm speeds a search quadratically but runs its steps one after another; the
  figures above are classical.
* **The time a forger has.** A forgery has to be found between the spend's broadcast and its block, unless miners
  delay or reorganise. The figures are per try and do not depend on that time.
