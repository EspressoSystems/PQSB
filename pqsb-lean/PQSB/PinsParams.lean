/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

PQSB-segwit, general arrangement-based secp256k1 forgery bounds (`arranged_secp`, `arrNum`,
used by both `PinsLevel91.lean` and `MultiPins.lean`) together with numerical targets for the
earlier single-position-pin layout (`N = 79`, `h = 9`, `p = 4`, `μ = 120`; see Section 8.1 and
Appendix G). The current paper's 105-commitment multi-position pin lock is in `MultiPins.lean`.

As in `Params.lean`, all evaluations are exact integer computations checked by the Lean kernel.
A statement such as `α ≈ 2^(-88.093)` is certified as `2^(-88.094) < α < 2^(-88.093)`, written
without fractions as `X^1000 · 2^88093 < (q^10)^1000 < X^1000 · 2^88094` with `α = X / q^10`.
The theorems `segwit_bound_*` restate the brackets for the rational bound
`A ∏ p_i + ∑_i (h)_{i+1} (∏_{j<i} p_j) Δ_i` itself.
-/
module

public import PQSB.Params
public import PQSB.PinsAlpha

@[expose] public section

set_option exponentiation.threshold 600

-- Primality of the secp256k1 group order is a hypothesis of the model, as in `Params.lean`.
set_option linter.concreteInstances false

namespace PQSB

open Finset

/-! ### The bound with arrangements for secp256k1, as a count out of `q^(h+1)` -/

/-- The first term `A ∏ p_i`, times `q^(h+1)`: `A` arrangements in place of `h!`. -/
def arrMain (A : ℕ) {h : ℕ} (D : Fin h → ℕ) : ℕ :=
  A * (∏ i, 4 * Lmax (D i - 28)) * secpQ

/-- The second term `∑_i (h)_{i+1} (∏_{j<i} p_j) Δ_i`, times `q^(h+1)`. It does not depend on
the number of arrangements. -/
def arrExc {h : ℕ} (D : Fin h → ℕ) : ℕ :=
  ∑ i : Fin h, h.descFactorial (i + 1) * (∏ j : Fin h, if j < i then 4 * Lmax (D j - 28) else 1)
    * excNum (D i) * secpQ ^ (h - 1 - i)

/-- The bound `α · q^(h+1)` for `A` arrangements. -/
def arrNum (A : ℕ) {h : ℕ} (D : Fin h → ℕ) : ℕ := arrMain A D + arrExc D

section Model

variable [Fact secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod secpQ) E]

open scoped Classical in
/-- **The bound with arrangements for secp256k1 parameters, for a set of allowed orders.** For
a model of the curve with the stated `r` and `c`, and byte limits `D i ≤ 59`, the digest vectors
accepted under some order of the set `S` number at most `arrNum |S| D`, out of `q^(h+1)`. -/
theorem arranged_secp (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) {h : ℕ} (D : Fin h → ℕ) (hD : ∀ i, D i ≤ 59)
    (s : Fin h → ZMod secpQ) (y0 y1 : Fin h → Fin 256 → ZMod secpQ)
    (S : Finset (Fin h ↪ Fin h)) :
    (univ.filter fun z : Fin (h + 1) → ZMod secpQ =>
        ∃ σ ∈ S,
          ∀ i, RelaxedAccepts C (D i) (s (σ i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)).card
      ≤ arrNum S.card D := by
  have he : ∀ d : ℕ, d - 7 - 21 = d - 28 := fun d => by omega
  have hL : ∀ i, 2 * Lmax (D i - 7 - derLen C.r.val) < secpQ := by
    intro i
    rw [hr, derLen_secpR, he]; exact two_Lmax_lt_secpQ (hD i)
  have hfr := C.fiber_r secpQ_ne_two (by rw [hc, hr]; exact secpR_ge.1)
  have hneg : C.c ≤ (-C.r).val := by rw [hc, neg_r_val C hr]; exact secpR_ge.2
  have h := relaxed_alpha_arranged C secpQ_ne_two hfr hneg D hL s y0 y1 S
  simp only [hr, derLen_secpR, he, excCount_secp C hr hc] at h
  exact h

open scoped Classical in
/-- **The forgery bound of the pinned lock for secp256k1 parameters.** For a model of the curve
with the stated `r` and `c`, byte limits `D i ≤ 59`, a pool of `N` commitments with secrets
`s j`, and a disclosure `(G, Tg)`: the digest vectors accepted under some arrangement of the
disclosure number at most `arrNum A D`, out of `q^(h+1)`, with `A` the number of
arrangements. -/
theorem pinned_secp (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) {N p h : ℕ} (D : Fin h → ℕ) (hD : ∀ i, D i ≤ 59)
    (s : Fin N → ZMod secpQ) (y0 y1 : Fin h → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin N)) :
    (univ.filter fun z : Fin (h + 1) → ZMod secpQ =>
        ∃ f : Fin h → Fin N, IsArrangement N p G Tg f ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)).card
      ≤ arrNum (arrangementCount N p h G Tg) D := by
  have he : ∀ d : ℕ, d - 7 - 21 = d - 28 := fun d => by omega
  have hL : ∀ i, 2 * Lmax (D i - 7 - derLen C.r.val) < secpQ := by
    intro i
    rw [hr, derLen_secpR, he]; exact two_Lmax_lt_secpQ (hD i)
  have hfr := C.fiber_r secpQ_ne_two (by rw [hc, hr]; exact secpR_ge.1)
  have hneg : C.c ≤ (-C.r).val := by rw [hc, neg_r_val C hr]; exact secpR_ge.2
  have h := relaxed_alpha_pinned (p := p) C secpQ_ne_two hfr hneg D hL s y0 y1 G Tg
  simp only [hr, derLen_secpR, he, excCount_secp C hr hc] at h
  exact h

/-- `arrNum A D / q^(h+1)` is the bound `A ∏ p_i + ∑_i (h)_{i+1} (∏_{j<i} p_j) Δ_i` of
`relaxed_alpha_arranged_prob`, with `p_i = pD C (D i)` and `Δ_i = DeltaD C (D i)`. -/
theorem arrNum_div (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) (A : ℕ) {h : ℕ} (D : Fin h → ℕ) :
    (arrNum A D : ℚ) / (secpQ : ℚ) ^ (h + 1)
      = A * ∏ i, pD C (D i)
        + ∑ i : Fin h, (h.descFactorial (i + 1) : ℚ)
            * (∏ j : Fin h, if j < i then pD C (D j) else 1) * DeltaD C (D i) := by
  have he : ∀ d : ℕ, d - 7 - 21 = d - 28 := fun d => by omega
  have h := arranged_count_div C A D
  simp only [hr, derLen_secpR, he, excCount_secp C hr hc] at h
  exact h

end Model

/-! ### PQSB-segwit forgery targets (Section `sec:segwit-params`, Appendix `app:shared`)

The lock has `h = 9` positions and its released signatures have `A = 120` arrangements. The
levels differ in the exact lengths of the short signatures. -/

/-- The 88-bit level: length 55 at the first position and 59 at the other eight. -/
def segwitD88 : Fin 9 → ℕ := ![55, 59, 59, 59, 59, 59, 59, 59, 59]

/-- The 80-bit level: first length 56. -/
def segwitD80 : Fin 9 → ℕ := ![56, 59, 59, 59, 59, 59, 59, 59, 59]

/-- The 72-bit level: first length 57. -/
def segwitD72 : Fin 9 → ℕ := ![57, 59, 59, 59, 59, 59, 59, 59, 59]

/-- The 64-bit level: first length 58. -/
def segwitD64 : Fin 9 → ℕ := ![58, 59, 59, 59, 59, 59, 59, 59, 59]

/-- The 96-bit level: lengths 55 and 58 at the first two positions. -/
def segwitD96 : Fin 9 → ℕ := ![55, 58, 59, 59, 59, 59, 59, 59, 59]

set_option maxRecDepth 100000 in
/-- **The 88.093-bit forgery target** (Section `sec:segwit-params`; Appendix `app:shared`: "their
sum gives the 88.093-bit bound"). For 120 arrangements at the 88-bit lengths,
`2^(-88.094) < α-bound < 2^(-88.093)`. -/
theorem segwit_target_88 :
    arrNum 120 segwitD88 ^ 1000 * 2 ^ 88093 < (secpQ ^ 10) ^ 1000
    ∧ (secpQ ^ 10) ^ 1000 < arrNum 120 segwitD88 ^ 1000 * 2 ^ 88094 := by decide +kernel

set_option maxRecDepth 100000 in
/-- "At the 88-bit lengths the two terms are approximately `2^(-88.093)` and `2^(-110.449)`."
To four decimals: `2^(-88.0932) < 120 ∏ p_i < 2^(-88.0931)` and
`2^(-110.4494) < ∑_i (9)_i (∏_{j<i} p_j) Δ_i < 2^(-110.4493)`. -/
theorem segwit_terms_88 :
    (arrMain 120 segwitD88 ^ 10000 * 2 ^ 880931 < (secpQ ^ 10) ^ 10000
      ∧ (secpQ ^ 10) ^ 10000 < arrMain 120 segwitD88 ^ 10000 * 2 ^ 880932)
    ∧ (arrExc segwitD88 ^ 10000 * 2 ^ 1104493 < (secpQ ^ 10) ^ 10000
      ∧ (secpQ ^ 10) ^ 10000 < arrExc segwitD88 ^ 10000 * 2 ^ 1104494) := by decide +kernel

set_option maxRecDepth 100000 in
/-- **The 80.093-bit forgery target** (Section `sec:segwit-params`, "Other levels"). For 120
arrangements at the 80-bit lengths, `2^(-80.094) < α-bound < 2^(-80.093)`. -/
theorem segwit_target_80 :
    arrNum 120 segwitD80 ^ 1000 * 2 ^ 80093 < (secpQ ^ 10) ^ 1000
    ∧ (secpQ ^ 10) ^ 1000 < arrNum 120 segwitD80 ^ 1000 * 2 ^ 80094 := by decide +kernel

set_option maxRecDepth 100000 in
/-- "At the 80-bit lengths they are approximately `2^(-80.093)` and `2^(-102.756)`." To four
decimals: `2^(-80.0932) < 120 ∏ p_i < 2^(-80.0931)` and
`2^(-102.7557) < ∑_i (9)_i (∏_{j<i} p_j) Δ_i < 2^(-102.7556)`. -/
theorem segwit_terms_80 :
    (arrMain 120 segwitD80 ^ 10000 * 2 ^ 800931 < (secpQ ^ 10) ^ 10000
      ∧ (secpQ ^ 10) ^ 10000 < arrMain 120 segwitD80 ^ 10000 * 2 ^ 800932)
    ∧ (arrExc segwitD80 ^ 10000 * 2 ^ 1027556 < (secpQ ^ 10) ^ 10000
      ∧ (secpQ ^ 10) ^ 10000 < arrExc segwitD80 ^ 10000 * 2 ^ 1027557) := by decide +kernel

set_option maxRecDepth 100000 in
/-- **The other levels**: forgery targets of 64.093, 72.093 and 96.093 bits. Each bound lies
strictly between `2^(-b - 0.094)` and `2^(-b - 0.093)` for `b = 64, 72, 96`. -/
theorem segwit_targets_other :
    (arrNum 120 segwitD64 ^ 1000 * 2 ^ 64093 < (secpQ ^ 10) ^ 1000
      ∧ (secpQ ^ 10) ^ 1000 < arrNum 120 segwitD64 ^ 1000 * 2 ^ 64094)
    ∧ (arrNum 120 segwitD72 ^ 1000 * 2 ^ 72093 < (secpQ ^ 10) ^ 1000
      ∧ (secpQ ^ 10) ^ 1000 < arrNum 120 segwitD72 ^ 1000 * 2 ^ 72094)
    ∧ (arrNum 120 segwitD96 ^ 1000 * 2 ^ 96093 < (secpQ ^ 10) ^ 1000
      ∧ (secpQ ^ 10) ^ 1000 < arrNum 120 segwitD96 ^ 1000 * 2 ^ 96094) := by decide +kernel

/-! ### The same brackets for the rational bound and for the count of accepted digest vectors -/

theorem ratio_pow_lt_one {a b k e : ℕ} (hb : 0 < b) (h : a ^ k * 2 ^ e < b ^ k) :
    ((a : ℚ) / b) ^ k * 2 ^ e < 1 := by
  have hb' : (0 : ℚ) < (b : ℚ) ^ k := pow_pos (by exact_mod_cast hb) k
  rw [div_pow, div_mul_eq_mul_div, div_lt_one hb']
  exact_mod_cast h

theorem one_lt_ratio_pow {a b k e : ℕ} (hb : 0 < b) (h : b ^ k < a ^ k * 2 ^ e) :
    1 < ((a : ℚ) / b) ^ k * 2 ^ e := by
  have hb' : (0 : ℚ) < (b : ℚ) ^ k := pow_pos (by exact_mod_cast hb) k
  rw [div_pow, div_mul_eq_mul_div, one_lt_div hb']
  exact_mod_cast h

theorem secpQ_pos : 0 < secpQ := by decide +kernel

section Model

variable [Fact secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod secpQ) E]

/-- An integer bracket `X^k · 2^e₁ < (q^(h+1))^k < X^k · 2^e₂` for `X = arrNum A D` is the
bracket `2^(-e₂/k) < α < 2^(-e₁/k)` for the rational bound
`α = A ∏ p_i + ∑_i (h)_{i+1} (∏_{j<i} p_j) Δ_i`. (The argument `m` stands for `h + 1`.) -/
theorem arranged_bound_bracket (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) (A : ℕ) {h : ℕ} (D : Fin h → ℕ) (m : ℕ) (hm : m = h + 1)
    (k e₁ e₂ : ℕ)
    (hnum : arrNum A D ^ k * 2 ^ e₁ < (secpQ ^ m) ^ k
      ∧ (secpQ ^ m) ^ k < arrNum A D ^ k * 2 ^ e₂) :
    (A * ∏ i, pD C (D i)
        + ∑ i : Fin h, (h.descFactorial (i + 1) : ℚ)
            * (∏ j : Fin h, if j < i then pD C (D j) else 1) * DeltaD C (D i)) ^ k * 2 ^ e₁ < 1
    ∧ 1 < (A * ∏ i, pD C (D i)
        + ∑ i : Fin h, (h.descFactorial (i + 1) : ℚ)
            * (∏ j : Fin h, if j < i then pD C (D j) else 1) * DeltaD C (D i)) ^ k * 2 ^ e₂ := by
  subst hm
  have hb : 0 < secpQ ^ (h + 1) := pow_pos secpQ_pos _
  have e : ((secpQ ^ (h + 1) : ℕ) : ℚ) = (secpQ : ℚ) ^ (h + 1) := by push_cast; rfl
  rw [← arrNum_div C hr hc, ← e]
  exact ⟨ratio_pow_lt_one hb hnum.1, one_lt_ratio_pow hb hnum.2⟩

/-- **The 88.093-bit target, for the bound itself** (Section `sec:segwit-params`). With
`A = 120` arrangements and the 88-bit lengths `D = (55, 59, …, 59)`, the bound
`α = 120 ∏ p_i + ∑_i (9)_{i+1} (∏_{j<i} p_j) Δ_i` satisfies `2^(-88.094) < α < 2^(-88.093)`,
stated as `α^1000 · 2^88093 < 1 < α^1000 · 2^88094`. -/
theorem segwit_bound_88 (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) :
    let α : ℚ := 120 * ∏ i, pD C (segwitD88 i)
      + ∑ i : Fin 9, (Nat.descFactorial 9 (i + 1) : ℚ)
          * (∏ j : Fin 9, if j < i then pD C (segwitD88 j) else 1) * DeltaD C (segwitD88 i)
    α ^ 1000 * 2 ^ 88093 < 1 ∧ 1 < α ^ 1000 * 2 ^ 88094 :=
  arranged_bound_bracket C hr hc 120 segwitD88 10 rfl 1000 88093 88094 segwit_target_88

/-- **The 80.093-bit target, for the bound itself** (Section `sec:segwit-params`, "Other
levels"): with first length 56, `2^(-80.094) < α < 2^(-80.093)`. -/
theorem segwit_bound_80 (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) :
    let α : ℚ := 120 * ∏ i, pD C (segwitD80 i)
      + ∑ i : Fin 9, (Nat.descFactorial 9 (i + 1) : ℚ)
          * (∏ j : Fin 9, if j < i then pD C (segwitD80 j) else 1) * DeltaD C (segwitD80 i)
    α ^ 1000 * 2 ^ 80093 < 1 ∧ 1 < α ^ 1000 * 2 ^ 80094 :=
  arranged_bound_bracket C hr hc 120 segwitD80 10 rfl 1000 80093 80094 segwit_target_80

open scoped Classical in
/-- From a numerical certificate for `arrNum A D` to the acceptance probability of the pinned
lock: if the disclosure has at most `A` arrangements and `arrNum A D ^ k · 2^e < (q^(h+1))^k`,
then the fraction `α` of accepted digest vectors satisfies `α^k · 2^e < 1`, that is,
`α < 2^(-e/k)`. -/
theorem pinned_forgery_lt (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) {N p h : ℕ} (D : Fin h → ℕ) (hD : ∀ i, D i ≤ 59)
    (s : Fin N → ZMod secpQ) (y0 y1 : Fin h → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin N))
    (A : ℕ) (hA : arrangementCount N p h G Tg ≤ A) (m : ℕ) (hm : m = h + 1) (k e : ℕ)
    (hnum : arrNum A D ^ k * 2 ^ e < (secpQ ^ m) ^ k) :
    (((univ.filter fun z : Fin (h + 1) → ZMod secpQ =>
        ∃ f : Fin h → Fin N, IsArrangement N p G Tg f ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ m) ^ k * 2 ^ e < 1 := by
  subst hm
  have hb : 0 < secpQ ^ (h + 1) := pow_pos secpQ_pos _
  have e' : ((secpQ ^ (h + 1) : ℕ) : ℚ) = (secpQ : ℚ) ^ (h + 1) := by push_cast; rfl
  rw [← e']
  refine ratio_pow_lt_one hb (lt_of_le_of_lt ?_ hnum)
  have h1 := pinned_secp (p := p) C hr hc D hD s y0 y1 G Tg
  have h2 : arrNum (arrangementCount N p h G Tg) D ≤ arrNum A D := by
    unfold arrNum arrMain
    gcongr
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (h1.trans h2) k)

open scoped Classical in
/-- **The forgery target of PQSB-segwit at the 88-bit level** (Section `sec:segwit-params`: "a
forgery target of 88.093 bits. This bound is for released signatures, which have 120
arrangements").

The lock has 79 commitments with secrets `s j`, nine positions with exact lengths
`(55, 59, …, 59)`, and four pins. Take any disclosure `(G, Tg)` that leaves at most 120
arrangements. For a uniform digest vector `z_0, …, z_9`, the probability `α` that some
arrangement of the disclosed secrets satisfies the relaxed predicate at all nine positions is
below `2^(-88.093)`: `α^1000 · 2^88093 < 1`. -/
theorem segwit_forgery_88 (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) (s : Fin 79 → ZMod secpQ)
    (y0 y1 : Fin 9 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin 79))
    (hA : arrangementCount 79 4 9 G Tg ≤ 120) :
    (((univ.filter fun z : Fin (9 + 1) → ZMod secpQ =>
        ∃ f : Fin 9 → Fin 79, IsArrangement 79 4 G Tg f ∧
          ∀ i, RelaxedAccepts C (segwitD88 i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 88093 < 1 :=
  pinned_forgery_lt C hr hc segwitD88 (by decide) s y0 y1 G Tg 120 hA 10 rfl 1000 88093
    segwit_target_88.1

open scoped Classical in
/-- **The forgery target of PQSB-segwit at the 80-bit level** (Section `sec:segwit-params`,
"Other levels"): with a first signature of 56 bytes, `α < 2^(-80.093)`. -/
theorem segwit_forgery_80 (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) (s : Fin 79 → ZMod secpQ)
    (y0 y1 : Fin 9 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin 79))
    (hA : arrangementCount 79 4 9 G Tg ≤ 120) :
    (((univ.filter fun z : Fin (9 + 1) → ZMod secpQ =>
        ∃ f : Fin 9 → Fin 79, IsArrangement 79 4 G Tg f ∧
          ∀ i, RelaxedAccepts C (segwitD80 i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 10) ^ 1000 * 2 ^ 80093 < 1 :=
  pinned_forgery_lt C hr hc segwitD80 (by decide) s y0 y1 G Tg 120 hA 10 rfl 1000 80093
    segwit_target_80.1

end Model

/-! ### The nonce count (Section `sec:segwit-params`)

With exact lengths `D i`, the honest probability at position `i` is
`a_i = p_{D_i} - p_{D_i - 1} = 4 (L_b - L_{b-1}) / q` with `b = D i - 28`. One nonce succeeds
with probability `W ∏ a_i` before the signer's filter on the number of arrangements, where `W`
is the number of ways to fill the positions (`card_picks_isSome`). The paper multiplies this by
the sampled fraction `0.95` of candidates with 120 arrangements, which is an empirical constant
and is not part of the statements below: `Q_nonce ≈ 2^39.791 = 2^39.717 / 0.95`. -/

/-- `W ∏_i a_i`, times `q^h`: `W ∏_i 4 (L_{b_i} - L_{b_i - 1})`. -/
def pinThetaNum (N p : ℕ) {h : ℕ} (D : Fin h → ℕ) : ℕ :=
  pinWays N h p * ∏ i, 4 * (Lmax (D i - 28) - Lmax (D i - 29))

/-- `W = 78·75·72·69·71·70·69·68·67 ≈ 2^55.33`: `2^55.33 < W < 2^55.34`. -/
theorem pinWays_segwit_log :
    2 ^ 5533 < pinWays 79 9 4 ^ 100 ∧ pinWays 79 9 4 ^ 100 < 2 ^ 5534 := by
  rw [pinWays_segwit.2]
  decide +kernel

set_option maxRecDepth 100000 in
/-- **The nonce count without the signer's filter, at the 88-bit lengths:**
`1 / (W ∏ a_i) ≈ 2^39.717`, certified as `2^39.717 < 1 / (W ∏ a_i) < 2^39.718`. -/
theorem segwit_nonce_88 :
    pinThetaNum 79 4 segwitD88 ^ 1000 * 2 ^ 39717 < (secpQ ^ 9) ^ 1000
    ∧ (secpQ ^ 9) ^ 1000 < pinThetaNum 79 4 segwitD88 ^ 1000 * 2 ^ 39718 := by decide +kernel

set_option maxRecDepth 100000 in
/-- The nonce count without the signer's filter at the other levels: `2^15.717`, `2^23.717`,
`2^31.717` and `2^47.717` at the 64-, 72-, 80- and 96-bit lengths, each within `(x, x + 0.001)`.
(The paper's `Q_nonce ≈ 2^31.791` at the 80-bit level includes the factor `1 / 0.95`.) -/
theorem segwit_nonce_other :
    (pinThetaNum 79 4 segwitD64 ^ 1000 * 2 ^ 15717 < (secpQ ^ 9) ^ 1000
      ∧ (secpQ ^ 9) ^ 1000 < pinThetaNum 79 4 segwitD64 ^ 1000 * 2 ^ 15718)
    ∧ (pinThetaNum 79 4 segwitD72 ^ 1000 * 2 ^ 23717 < (secpQ ^ 9) ^ 1000
      ∧ (secpQ ^ 9) ^ 1000 < pinThetaNum 79 4 segwitD72 ^ 1000 * 2 ^ 23718)
    ∧ (pinThetaNum 79 4 segwitD80 ^ 1000 * 2 ^ 31717 < (secpQ ^ 9) ^ 1000
      ∧ (secpQ ^ 9) ^ 1000 < pinThetaNum 79 4 segwitD80 ^ 1000 * 2 ^ 31718)
    ∧ (pinThetaNum 79 4 segwitD96 ^ 1000 * 2 ^ 47717 < (secpQ ^ 9) ^ 1000
      ∧ (secpQ ^ 9) ^ 1000 < pinThetaNum 79 4 segwitD96 ^ 1000 * 2 ^ 47718) := by
  decide +kernel

theorem pow_lt_ratio_pow {a b k e : ℕ} (ha : 0 < a) (h : a ^ k * 2 ^ e < b ^ k) :
    (2 : ℚ) ^ e < ((b : ℚ) / a) ^ k := by
  have ha' : (0 : ℚ) < (a : ℚ) ^ k := pow_pos (by exact_mod_cast ha) k
  rw [div_pow, lt_div_iff₀ ha', mul_comm]
  exact_mod_cast h

theorem ratio_pow_lt_pow {a b k e : ℕ} (ha : 0 < a) (h : b ^ k < a ^ k * 2 ^ e) :
    ((b : ℚ) / a) ^ k < 2 ^ e := by
  have ha' : (0 : ℚ) < (a : ℚ) ^ k := pow_pos (by exact_mod_cast ha) k
  rw [div_pow, div_lt_iff₀ ha', mul_comm]
  exact_mod_cast h

section Model

variable [Fact secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod secpQ) E]

/-- The honest probability at exact length `D`: `a = p_D - p_{D-1} = 4 (L_b - L_{b-1}) / q` with
`b = D - 28`, for the 21-byte `r`. -/
theorem pD_sub_secp (C : CurveData secpQ E) (hr : C.r.val = secpR) (D : ℕ) :
    pD C D - pD C (D - 1) = ((4 * (Lmax (D - 28) - Lmax (D - 29)) : ℕ) : ℚ) / (secpQ : ℚ) := by
  have e1 : D - 7 - 21 = D - 28 := by omega
  have e2 : D - 1 - 7 - 21 = D - 29 := by omega
  have hmono : Lmax (D - 29) ≤ Lmax (D - 28) := Lmax_mono (by omega)
  unfold pD
  rw [hr, derLen_secpR, e1, e2]
  push_cast [Nat.cast_sub hmono]
  ring

/-- `W ∏ a_i = pinThetaNum / q^h`. -/
theorem pinThetaNum_div (C : CurveData secpQ E) (hr : C.r.val = secpR) (N p : ℕ) {h : ℕ}
    (D : Fin h → ℕ) :
    (pinWays N h p : ℚ) * ∏ i, (pD C (D i) - pD C (D i - 1))
      = (pinThetaNum N p D : ℚ) / (secpQ : ℚ) ^ h := by
  simp only [pD_sub_secp C hr]
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, pinThetaNum]
  push_cast
  ring

/-- **The nonce count without the signer's filter, as stated in the paper** (Section
`sec:segwit-params`): with `W = 45407401354224000` and `a_i = p_{D_i} - p_{D_i - 1}` at the
88-bit lengths, `Q = 1 / (W ∏ a_i)` satisfies `2^39.717 < Q < 2^39.718`. -/
theorem segwit_nonce_count_88 (C : CurveData secpQ E) (hr : C.r.val = secpR) :
    let Q : ℚ := 1 / (45407401354224000 * ∏ i, (pD C (segwitD88 i) - pD C (segwitD88 i - 1)))
    (2 : ℚ) ^ 39717 < Q ^ 1000 ∧ Q ^ 1000 < 2 ^ 39718 := by
  intro Q
  have hW : (45407401354224000 : ℚ) = (pinWays 79 9 4 : ℚ) := by
    rw [pinWays_segwit.2]; norm_cast
  have hQ : Q = ((secpQ ^ 9 : ℕ) : ℚ) / (pinThetaNum 79 4 segwitD88 : ℚ) := by
    simp only [Q]
    rw [hW, pinThetaNum_div C hr, one_div_div]
    push_cast
    rfl
  have hpos : 0 < pinThetaNum 79 4 segwitD88 := by decide +kernel
  rw [hQ]
  exact ⟨pow_lt_ratio_pow hpos segwit_nonce_88.1, ratio_pow_lt_pow hpos segwit_nonce_88.2⟩

end Model

end PQSB
