# Introspection signatures in Lean 4

`Introspection.theorem_five` proves the following concrete bound for a bounded signer and a classical adversary that makes at most one signing request and at most $q$ puzzle queries.

$$
\Pr[\mathsf{Win}_{\rm real}]
\le \frac{q+1}{D^k}
+ k^2D\,\mathrm{Adv}^{1\text{-}\mathrm{suf}}_{\Sigma}(\mathcal B^*)
+ \frac{kD}{2^\ell}.
$$

The theorem constructs three base adversaries and takes the one with the greatest advantage. The one-query strong-unforgeability experiment runs each adversary against actual randomized key generation and signing. Claims 2, 3, and 4 bound events in the same reference experiment. All three bounds are discharged before the public theorem is stated.

## Build and inspect

The Lean toolchain is 4.36.0. The Lake manifest pins VCVio to commit `341b29d92a73002b3593a9ef34f0ad1cbd6126d1` and records all transitive revisions. From the extracted project, with Lean installed through elan, run

```sh
lake build
lake env lean Audit.lean
```

The first command fetches dependencies on a fresh checkout. The second prints the full type of the theorem and its axiom dependencies. The main theorem uses Lean's standard `propext`, `Classical.choice`, and `Quot.sound`. The source contains no proof placeholders. The public entry point is [TheoremFive.lean](Introspection/TheoremFive.lean).

## From the paper to the formal game

- **Base scheme.** `Collision.Scheme` has randomized key generation and signing, deterministic public verification and perfect correctness for every supported signing result. The base signer is stateless and receives no puzzle oracle. Each attempt signs a fresh uniform nonce, sampled with replacement from a space of size $2^\ell$.
- **Signing cap.** Each of the $k$ slots tries at most $B\ge1$ times. A slot that exhausts its budget aborts the entire signature. The client receives a public failure and retains its unused puzzle-query budget. Security averages over these runs, including clients that make no signing request. A minimum signing-success probability is unnecessary.
- **Random oracle.** A digit in $\mathrm{Fin}(D)$ passes when it equals zero. The input is the pair (message, base signature), shared across all keys. The real game uses a lazy implementation. The background table answers public reads. At signing time a cache preserves previously read values and reuses them at repeated inputs. A fresh signing input consumes a private uniform digit. Subsequent reads of that input use the cache, including verification.
- **Domains and clients.** The concrete theorem uses finite secret-key, message, nonce, and base-signature types. In particular it covers bitstrings up to any fixed maximum length. A client may randomize after receiving the public keys. Fixing its private coins gives a decision tree whose puzzle queries, signing message, final output, and stopping time can depend on previous answers. The budget quantifies over each supported tree and each possible signing reply.
- **Scope.** The theorem concerns the security probability in this operational model. The separate lazy-row lemma works even for infinite message labels. Extending the whole-game theorem to an unbounded bitstring domain, deriving the paper's optional real-signer completeness estimate, and proving equivalence to a separately specified eager-table signer are outside the checked statement.

## Proof map

| Paper step | Lean declaration | What Lean checks |
| --- | --- | --- |
| Claim 1 | `Protocol.real_eq_sim_on_good`, `Sampled.sampled_decomposition` | A coupling through adaptive pre-signing queries, the complete reply or timeout, post-signing queries, and fresh-message verification. |
| Claim 2 | `ClaimTwo.sampled_bound` | Only collisions touching a marked signature are charged. The retained prefix gives $k(D-1)$ within-key comparisons and $k(k-1)D$ across-key comparisons in the probability bound. |
| Claim 3 | `ClaimThree.sampled_bound` | A uniform challenge slot gives the factor $k$. An early matching query may win before any signature is issued. The sole released pair enters the register on a successful signing request. The reduction simulates the remaining slots using local keys. |
| Claim 4 | `ClaimFour.sampled_bound` | A winning output with no fresh final pair and no collision reuses the whole released vector, including on paths that had earlier puzzle-query hits. Its $k$ marked signatures are distinct. Reading the output row accounts for the additional $1$ in $(q+1)/D^k$. |
| Theorem 5 | `Introspection.theorem_five` | Combines these statements and simplifies the coefficients to the bound above. |

For Claim 3, [PublicSampling.lean](Introspection/PublicSampling.lean) proves that hidden signatures can be deferred. [Challenge.lean](Introspection/Challenge.lean) relates the public-key-only simulation to the selected slot. For Claim 4, [Table.lean](Introspection/Table.lean) proves the adaptive row bound on a complete random table, and [ClaimFour.lean](Introspection/ClaimFour.lean) averages it over the client's coins and the signer's tapes.

[Cost.lean](Introspection/Cost.lean) instruments the strong-forgery search. It proves the worst-case $qB+1$ verification bound for a projected transcript and the expected bound $qD+1$ for its cost envelope. [Tapes.lean](Introspection/Tapes.lean) proves the exact private-slot timeout probability $(1-1/D)^B$. The top-level theorem uses probabilities and gives no wall-clock cost bound.

## Retries (Corollary 1)

[Introspection/Retry](Introspection/Retry) extends the one-round theorem to the signer that retries with fresh nonces. The single-round message type becomes $M_0\times R$, a message and a nonce. The signer is capped at $T\ge1$ rounds and returns $\bot$ after $T$ failed rounds, and the client may continue after $\bot$. All rounds and the client share one lazily read puzzle table. `Retry.corollary_one` proves, for a client with one signing request and at most $q$ puzzle queries,

$$
\Pr[\mathsf{Win}_{\rm retry}]
\le \frac1\theta\Bigl(\frac{q+1}{D^k}
+ k^2D\,\mathrm{Adv}^{1\text{-}\mathrm{suf}}_{\Sigma}(\mathcal B^*)
+ \frac{kD}{2^\ell}\Bigr)
+ \frac{qT+T(T-1)/2}{|R|}.
$$

Here $\theta$ is any lower bound, over all key tuples that key generation can output, on `Retry.roundSuccess`: the probability that one real round succeeds on a row of the puzzle table of which nothing has been read. This is the paper's $\theta$.

| Step | Lean declaration | What Lean checks |
| --- | --- | --- |
| Games | `Retry.game`, `Retry.experiment`, `Retry.reduction` | The retry game on the lazy table, its sampler, and the explicit single-round adversary $\mathcal A'$, which answers the request with one round at a uniform nonce and passes a failure on as $\bot$. |
| Coupling | `Retry.game_le_round`, `Retry.Execution.win_cover` | Outside the nonce events, a win in the retry game is a win of $\mathcal A'$ in the single-round game of the round at which the signer stops, and all earlier rounds fail on a fresh message. |
| Conditioning | `Retry.round_term`, `Retry.main_term`, `Retry.win_le_single_add_bad` | Under fixed keys the rounds are independent, so $j$ failed rounds cost a factor $(1-\theta)^j$, and the geometric sum gives $1/\theta$. |
| Nonces | `Retry.hit_bound`, `Retry.coll_bound`, `Retry.bad_bound` | A queried nonce and a repeated nonce, by a union bound over the queries and the rounds. |
| Corollary 1 | `Retry.retry_bound`, `Retry.corollary_one` | The reduction to the single-round game, and its combination with `theorem_five`. |
| Expectation form | `Retry.retry_bound_expected`, `Retry.corollary_one_expected` | The nonce term $(q\,\mathbb E[T_\rho]+\mathbb E[T_\rho(T_\rho-1)]/2)/|R|$, with $T_\rho$ the number of rounds of the ideal execution of the capped signer (`Retry.idealStop`, `Retry.roundsMean`). |
| Remark after Corollary 1 | `Retry.roundsMean_id_le`, `Retry.roundsMean_sq_le`, `Retry.retry_bound_uniform`, `Retry.corollary_one_uniform` | $\mathbb E[T_\rho]\le1/\theta$ and $\mathbb E[T_\rho(T_\rho-1)]\le2/\theta^2$, so the nonce term is at most $(q/\theta+1/\theta^2)/|R|$ for every cap $T\ge1$. |
| $\theta$ | `Retry.virtual_success`, `Retry.roundSuccess_ge`, `Retry.corollary_one_simulated` | With independent coins a round succeeds with probability $(1-(1-1/D)^B)^k$. A real round on a fresh message succeeds with at least this probability minus the probability of a collision on its trace. |

The paper's signer has no cap. The Lean statements hold for every cap $T\ge1$, and `Retry.corollary_one_uniform` has a right side that does not depend on $T$. The limit $T\to\infty$ itself is not formalized. The reduction $\mathcal A'$ passes a failed round on as $\bot$ where the paper's gives up, which is what covers the capped signer's reply $\bot$ after $T$ failures. [Sanity.lean](Introspection/Retry/Sanity.lean) evaluates the retry game on a tiny instance.

## Malleable multi-time signatures, commit-and-reveal signatures and the Script theorem

These files follow Section 4 of the paper.

| Paper | Lean declaration | What Lean checks |
| --- | --- | --- |
| Definition 4 (malleable multi-time signature, game `mUF`) | `Malleable.Scheme`, `Malleable.run`, `Malleable.wins`, `Malleable.advantage` in [Malleable/Basic.lean](Introspection/Malleable/Basic.lean) | The scheme may read a random oracle. The adversary requests components adaptively, at most once each, and wins with a valid pair outside `Mall(pk, τ)` for the set `τ` of its answered requests. |
| Proposition 1 (commit-and-reveal signatures, plain commitments) | `Malleable.CommitReveal.advantage_le_of_injective`, `advantage_le_add_collision`, `advantage_le`, `advantage_le_paper` in [Malleable/CommitReveal.lean](Introspection/Malleable/CommitReveal.lean) | For plain commitments `C e = H (x e)` and secrets with guessing probability `ε` given the others: advantage at most `(Q+1)·E·(1/|V| + ε)` when the secrets are always distinct, and the same plus the probability of a coincidence in general. |
| Proposition 1 (commit-and-reveal signatures, hash chains) | `Malleable.HashChain.advantage_distinct_le`, `advantage_le_of_injective`, `advantage_le_add_collision`, `advantage_le_tight` in [Malleable/HashChain.lean](Introspection/Malleable/HashChain.lean) | For `N` hash chains of arbitrary length `L = d + 1` (`E = N·(d+1)` links) with level-separated random oracles `In X V d → V`, forward-hash malleability `Mall(pk, τ)`, and secrets with guessing probability `ε` given the others: `Pr[wins ∧ Injective x ∧ ChainDistinct H x] ≤ (Q+1)·E·(2/|V| + ε)`, and unconditionally `advantage ≤ (Q+1)·E·(2/|V| + ε) + (E choose 2)/|V| + Pr[¬ Injective x]` (plus tighter coefficients in `advantage_le_tight`). |
| Theorem 2 (one-time unforgeability in Script) | `Script.Construction.unforgeable`, with `step1`, `step2`, `step3` | For a signer that searches at a random-oracle challenge and retries up to `T` times: `Adv ≤ Γ·Adv_base(B₁) + Adv_base(B₂) + (Qc·T + T(T-1)/2)/|R| + (Qc+1)·α`. `B₁` answers with the search simulator, `B₂` answers ⊥. |
| Theorem 2 (refined finite-retry composition) | `Script.AbstractRetryModel.compose_total`/`compose` (event-union composition helpers), `Script.Construction.step2_decay`, `step1_stopped`, `unforgeable_expected`, `unforgeable_uniform`, `retry_compose_assumed`, `retry_compose_budgeted` in [Script/RetryComposition.lean](Introspection/Script/RetryComposition.lean) | Refines the existing capped-`T` Theorem 2 (`Script/Main.lean`) with exponential timeout decay `(1-θ)^T` (`step2_decay`), stopping-time nonce coupling (`step1_stopped`, `badUpto_expected_exp`), cap-independent nonce bound `(Qc/θ + 1/θ²)/|R|` for every finite cap `T ≥ 1`, and query-budgeted composition (`Qh + Qs`, `Qh`). Meaningful finite uniform bounds require `0 < θ` (in `ℝ≥0∞`, `θ = 0` yields `⊤`). Classical finite-domain probability inequalities only; no computational hardness or quantum security claim. |
| Definition 5 (simulatable search) | `Script.Construction.Simulatable` | The simulator requests exactly the base signature that it outputs, and a successful real round is dominated by `Γ` times the simulator. |

How these statements differ from the paper's:

- **A cap on rounds.** The signer of Theorem 2 stops after a finite cap `T` rounds. `Script.Construction.unforgeable` (upstream `Script/Main.lean`) uses the worst-case cap nonce bound `(Qc·T + T(T-1)/2)/|R|` and un-decayed `Adv_base(B₂)`. `Script/RetryComposition.lean` refines this for every finite cap `T ≥ 1` to `(1 - θ)^T · Adv_base(B₂)` and either the stopping-time expectation `(Qc·E[T_ρ] + E[T_ρ(T_ρ-1)]/2)/|R|` (`unforgeable_expected`) or the cap-independent bound `(Qc/θ + 1/θ²)/|R|` (`unforgeable_uniform`, `retry_compose_budgeted`, which require `0 < θ` for a finite non-vacuous bound in `ℝ≥0∞`). Both the unbounded limit `T → ∞` and concrete PQSB protocol instantiation remain separate gaps.
- **No hidden inputs.** Theorem 2 is proved for predicates whose oracle inputs do not depend on unopened secrets (`ε_hid = 0` in the paper). This covers QSB and both PQSB constructions, and not PQB.
- **Whole-label queries.** One query to the challenge oracle returns the whole challenge of a label, which makes the adversary stronger.
- **Hash-chain oracle model.** `Malleable/HashChain.lean` models all `L = d + 1` chain steps as level-separated independent random oracles with a shared output space `V` of size `2^b` (the minimum digest size across steps). This covers two-link PQSB-segwit pin tags (`d = 1`, `RIPEMD160 ∘ SHA256`) directly and three-link chains such as PQSB-legacy's auxiliary chain (`d = 2`) with the two inner `SHA256` steps treated as domain-separated oracles.
- **Not composed.** Theorem 2 is not yet instantiated with Proposition 1 and with the counting results of `pqsb-lean` in one statement.

`Script/Toy.lean`, `Script/RetrySanity.lean`, `Malleable/CommitRevealExample.lean`, and `Malleable/HashChainExample.lean` give finite sanity instances in which the hypotheses hold (including cap `T = 1`, timeout continuation, and a finite uniform bound at `θ = 1/2 > 0`).
