/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Expected signing and forgery work: Section 4.5 (Proposition 2 and the forgery work),
Section 6.1 ("Signing work"), and Section 6.2.3 / Appendix E (the trial counts `Q_i`).

The model is the paper's independent-trial model. One nonce attempt runs the slots in
order and stops at the first failure. Slot `i` is reached with probability `∏_{j<i} θ_j`
and then costs `c_i` in expectation, so an attempt costs `A = ∑_i c_i ∏_{j<i} θ_j` in
expectation and succeeds with probability `S = ∏_j θ_j`. Attempts are independent, so attempt
`t + 1` takes place with probability `(1 - S)^t`, and the expected total work is
`∑_t (1 - S)^t A`.

The paper writes `k` for the number of slots. In the statements below it is the variable `n`
in the general formulas of Section 4.5 and `k` in those of Section 6.1.
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace PQSB

open Finset

/-! ### Section 4.5: expected signing and forgery work -/

/-- Expected cost of one nonce attempt with early rejection: slot `i` is reached with
probability `∏_{j<i} θ_j` and costs `c_i`. -/
def attemptCost (n : ℕ) (c θ : ℕ → ℝ) : ℝ := ∑ i ∈ range n, c i * ∏ j ∈ range i, θ j

/-- Probability that one nonce attempt succeeds in all `n` slots. -/
def attemptSuccess (n : ℕ) (θ : ℕ → ℝ) : ℝ := ∏ j ∈ range n, θ j

/-- Expected total work when independent attempts are repeated until one succeeds: attempt
`t + 1` takes place with probability `(1 - S)^t` and costs `A` in expectation. -/
noncomputable def expectedWork (A S : ℝ) : ℝ := ∑' t : ℕ, (1 - S) ^ t * A

/-- "Divide the expected cost of one attempt by its success probability" (proof of
Proposition 2). -/
theorem expectedWork_eq {A S : ℝ} (hS0 : 0 < S) (hS1 : S ≤ 1) : expectedWork A S = A / S := by
  unfold expectedWork
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by linarith) (by linarith), sub_sub_cancel,
    inv_mul_eq_div]

theorem attemptCost_div_success (n : ℕ) (c θ : ℕ → ℝ) (hθ : ∀ j < n, θ j ≠ 0) :
    attemptCost n c θ / attemptSuccess n θ = ∑ i ∈ range n, c i / ∏ j ∈ Ico i n, θ j := by
  unfold attemptCost attemptSuccess
  rw [sum_div]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  have hsplit := prod_range_mul_prod_Ico θ hi.le
  have hne : ∏ j ∈ range i, θ j ≠ 0 :=
    prod_ne_zero_iff.mpr fun j hj => hθ j (lt_trans (mem_range.mp hj) hi)
  rw [← hsplit, mul_comm (c i), mul_div_mul_left _ _ hne]

theorem attemptSuccess_pos (n : ℕ) (θ : ℕ → ℝ) (h0 : ∀ j < n, 0 < θ j) :
    0 < attemptSuccess n θ :=
  prod_pos fun j hj => h0 j (mem_range.mp hj)

theorem attemptSuccess_le_one (n : ℕ) (θ : ℕ → ℝ) (h0 : ∀ j < n, 0 < θ j)
    (h1 : ∀ j < n, θ j ≤ 1) : attemptSuccess n θ ≤ 1 :=
  prod_le_one₀ (fun j hj => (h0 j (mem_range.mp hj)).le) (fun j hj => h1 j (mem_range.mp hj))

/-- **Proposition 2 (Expected signing work), Section 4.5, unequal slots:**
`E[T_sign] = ∑_{i} c_i / ∏_{j ≥ i} θ_j`. "The formula includes restarts when a slot
exhausts its choices." -/
theorem expected_signing_work (n : ℕ) (c θ : ℕ → ℝ) (h0 : ∀ j < n, 0 < θ j)
    (h1 : ∀ j < n, θ j ≤ 1) :
    expectedWork (attemptCost n c θ) (attemptSuccess n θ)
      = ∑ i ∈ range n, c i / ∏ j ∈ Ico i n, θ j := by
  rw [expectedWork_eq (attemptSuccess_pos n θ h0) (attemptSuccess_le_one n θ h0 h1),
    attemptCost_div_success n c θ fun j hj => (h0 j hj).ne']

/-- Reindexing: `∑_{i<n} c / θ^(n-i) = c ∑_{j=1}^{n} θ^(-j)`. -/
theorem sum_identical (n : ℕ) (c θ : ℝ) :
    ∑ i ∈ range n, c / ∏ _j ∈ Ico i n, θ = c * ∑ j ∈ range n, (θ ^ (j + 1))⁻¹ := by
  rw [mul_sum, ← sum_range_reflect (fun j => c * (θ ^ (j + 1))⁻¹) n]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [prod_const, Nat.card_Ico, div_eq_mul_inv]
  congr 3
  omega

/-- **Proposition 2, identical slots:** `E[T_sign] = c_s ∑_{j=1}^{k} θ^(-j)`. -/
theorem expected_signing_work_identical (n : ℕ) (cs θ : ℝ) (h0 : 0 < θ) (h1 : θ ≤ 1) :
    expectedWork (attemptCost n (fun _ => cs) (fun _ => θ)) (attemptSuccess n (fun _ => θ))
      = cs * ∑ j ∈ range n, (θ ^ (j + 1))⁻¹ := by
  rw [expected_signing_work n _ _ (fun _ _ => h0) (fun _ _ => h1)]
  exact sum_identical n cs θ

/-- **Section 4.5, forgery work:** `E[T_forge] ≥ c_f ∑_{j=1}^{k} α^(-j)`, for candidate testing
with early rejection when each slot passes with probability at most `α`. -/
theorem forgery_work_lower_bound (n : ℕ) (cf α : ℝ) (a : ℕ → ℝ) (hcf : 0 ≤ cf)
    (ha0 : ∀ j < n, 0 < a j) (haα : ∀ j < n, a j ≤ α) (hα1 : α ≤ 1) :
    cf * ∑ j ∈ range n, (α ^ (j + 1))⁻¹
      ≤ expectedWork (attemptCost n (fun _ => cf) a) (attemptSuccess n a) := by
  rw [expected_signing_work n _ a ha0 (fun j hj => (haα j hj).trans hα1), ← sum_identical]
  apply sum_le_sum
  intro i hi
  rw [mem_range] at hi
  have hpos : 0 < ∏ j ∈ Ico i n, a j := prod_pos fun j hj => ha0 j (mem_Ico.mp hj).2
  have hle : ∏ j ∈ Ico i n, a j ≤ ∏ _j ∈ Ico i n, α :=
    prod_le_prod₀ (fun j hj => (ha0 j (mem_Ico.mp hj).2).le) (fun j hj => haα j (mem_Ico.mp hj).2)
  exact div_le_div_of_nonneg_left hcf hpos hle

/-- The second inequality of the same display in Section 4.5: the expected forgery work is at
least `c_f / α^k`. -/
theorem forgery_work_ge (n : ℕ) (cf α : ℝ) (a : ℕ → ℝ) (hn : 0 < n) (hcf : 0 ≤ cf)
    (ha0 : ∀ j < n, 0 < a j) (haα : ∀ j < n, a j ≤ α) (hα1 : α ≤ 1) :
    cf / α ^ n ≤ expectedWork (attemptCost n (fun _ => cf) a) (attemptSuccess n a) := by
  refine le_trans ?_ (forgery_work_lower_bound n cf α a hcf ha0 haα hα1)
  have hα0 : 0 < α := lt_of_lt_of_le (ha0 0 hn) (haα 0 hn)
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ hcf
  have hmem : n - 1 ∈ range n := mem_range.mpr (by omega)
  have hterm : (α ^ n)⁻¹ = (α ^ (n - 1 + 1))⁻¹ := by rw [Nat.sub_add_cancel hn]
  rw [hterm]
  exact single_le_sum (f := fun j => (α ^ (j + 1))⁻¹)
    (fun j _ => inv_nonneg.mpr (pow_nonneg hα0.le _)) hmem

/-- "If `k (1 - θ) ≪ 1`, the signer's expected time is approximately `k c_s`" (Section 4.5): the
exact value lies between `k c_s` and `k c_s / θ^k`. The paper states the approximation only. -/
theorem signing_work_bounds (n : ℕ) (cs θ : ℝ) (hcs : 0 ≤ cs) (h0 : 0 < θ) (h1 : θ ≤ 1) :
    n * cs ≤ cs * ∑ j ∈ range n, (θ ^ (j + 1))⁻¹
      ∧ cs * ∑ j ∈ range n, (θ ^ (j + 1))⁻¹ ≤ n * cs / θ ^ n := by
  have hlow : ∀ j ∈ range n, (1 : ℝ) ≤ (θ ^ (j + 1))⁻¹ := fun j _ =>
    (one_le_inv₀ (pow_pos h0 _)).mpr (pow_le_one₀ h0.le h1)
  have hhigh : ∀ j ∈ range n, (θ ^ (j + 1))⁻¹ ≤ (θ ^ n)⁻¹ := fun j hj =>
    inv_anti₀ (pow_pos h0 _) (pow_le_pow_of_le_one h0.le h1 (by have := mem_range.mp hj; omega))
  constructor
  · calc (n : ℝ) * cs = cs * ∑ _j ∈ range n, (1 : ℝ) := by simp [mul_comm]
      _ ≤ cs * ∑ j ∈ range n, (θ ^ (j + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (sum_le_sum hlow) hcs
  · calc cs * ∑ j ∈ range n, (θ ^ (j + 1))⁻¹ ≤ cs * ∑ _j ∈ range n, (θ ^ n)⁻¹ :=
          mul_le_mul_of_nonneg_left (sum_le_sum hhigh) hcs
      _ = n * cs / θ ^ n := by
          rw [sum_const, card_range, nsmul_eq_mul]; ring

/-! ### The PQSB-segwit lock without pins: nonce and lookup counts

This is an earlier lock, in which every assignment of distinct scalars to the positions is
valid. Its counts are not in the paper. -/

/-- **The PQSB-segwit lock without pins:** with `N` commitments and `h` positions searched in
order with early rejection, position `j` finds a new matching scalar with probability
`(N - j) a_j`. The expected number of position lookups is

  `Q_lookup = (∑_{ℓ<h} (N)_ℓ ∏_{i<ℓ} a_i) / ((N)_h ∏_{i<h} a_i)`,

and the denominator is the success probability `θ` of one nonce, so `Q_nonce = 1 / θ`. -/
theorem segwit_nopins_lookups (N h : ℕ) (a : ℕ → ℝ)
    (h0 : ∀ j < h, 0 < ((N - j : ℕ) : ℝ) * a j) (h1 : ∀ j < h, ((N - j : ℕ) : ℝ) * a j ≤ 1) :
    expectedWork (attemptCost h (fun _ => 1) (fun j => ((N - j : ℕ) : ℝ) * a j))
        (attemptSuccess h (fun j => ((N - j : ℕ) : ℝ) * a j))
      = (∑ ℓ ∈ range h, (N.descFactorial ℓ : ℝ) * ∏ i ∈ range ℓ, a i)
        / ((N.descFactorial h : ℝ) * ∏ i ∈ range h, a i) := by
  have hprod : ∀ ℓ : ℕ, ∏ j ∈ range ℓ, ((N - j : ℕ) : ℝ) * a j
      = (N.descFactorial ℓ : ℝ) * ∏ i ∈ range ℓ, a i := by
    intro ℓ
    rw [prod_mul_distrib, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  rw [expectedWork_eq (attemptSuccess_pos h _ h0) (attemptSuccess_le_one h _ h0 h1)]
  unfold attemptCost attemptSuccess
  rw [hprod h]
  congr 1
  exact sum_congr rfl fun ℓ _ => by rw [one_mul, hprod ℓ]

/-! ### Section 6.1: the composed construction

In this part `m` is the paper's `m_aux`, the number of auxiliary subsets of a slot. -/

/-- "Searching one slot at a fixed nonce costs
`c_s = τ_h ∑_{j=0}^{m-1} (1 - θ₀)^j = τ_h θ / θ₀`", with `θ = 1 - (1 - θ₀)^m`. -/
theorem subset_search_cost (τ θ0 : ℝ) (m : ℕ) (hθ0 : θ0 ≠ 0) :
    τ * ∑ j ∈ range m, (1 - θ0) ^ j = τ * ((1 - (1 - θ0) ^ m) / θ0) := by
  have hx : (1 - θ0) ≠ 1 := by
    intro h; apply hθ0; linarith
  rw [geom_sum_eq hx]
  congr 1
  have h2 : (1 - θ0 - 1) = -θ0 := by ring
  rw [h2, div_neg, ← neg_div, neg_sub]

theorem theta_pos_le_one (θ0 : ℝ) (m : ℕ) (h0 : 0 < θ0) (h1 : θ0 ≤ 1) (hm : 0 < m) :
    0 < 1 - (1 - θ0) ^ m ∧ 1 - (1 - θ0) ^ m ≤ 1 := by
  have ha : (0 : ℝ) ≤ 1 - θ0 := by linarith
  have hb : 1 - θ0 < 1 := by linarith
  have hpow : (1 - θ0) ^ m < 1 := pow_lt_one₀ ha hb hm.ne'
  have hnn : 0 ≤ (1 - θ0) ^ m := pow_nonneg ha m
  constructor <;> linarith

/-- **Section 6.1, signing work:**
`E[T_sign] = (τ_h / θ₀) ∑_{j=0}^{k-1} θ^(-j)`, where `θ = 1 - (1 - θ₀)^m` and each slot
searches up to `m` auxiliary subsets. -/
theorem composed_signing_work (τ θ0 : ℝ) (m k : ℕ) (h0 : 0 < θ0) (h1 : θ0 ≤ 1) (hm : 0 < m) :
    expectedWork
        (attemptCost k (fun _ => τ * ∑ j ∈ range m, (1 - θ0) ^ j) (fun _ => 1 - (1 - θ0) ^ m))
        (attemptSuccess k (fun _ => 1 - (1 - θ0) ^ m))
      = τ / θ0 * ∑ j ∈ range k, ((1 - (1 - θ0) ^ m) ^ j)⁻¹ := by
  obtain ⟨hθ0, hθ1⟩ := theta_pos_le_one θ0 m h0 h1 hm
  rw [expected_signing_work_identical k _ _ hθ0 hθ1, subset_search_cost τ θ0 m h0.ne', mul_sum,
    mul_sum]
  apply sum_congr rfl
  intro j _
  have hθne : (1 - (1 - θ0) ^ m) ≠ 0 := hθ0.ne'
  rw [pow_succ]
  field_simp

/-- With `k = 1`, "adding auxiliary subsets leaves the expected number of fresh challenge trials
equal to `1 / θ₀`" (take `τ_h = 1`). -/
theorem composed_signing_work_one (θ0 : ℝ) (m : ℕ) (h0 : 0 < θ0) (h1 : θ0 ≤ 1) (hm : 0 < m) :
    expectedWork
        (attemptCost 1 (fun _ => 1 * ∑ j ∈ range m, (1 - θ0) ^ j) (fun _ => 1 - (1 - θ0) ^ m))
        (attemptSuccess 1 (fun _ => 1 - (1 - θ0) ^ m))
      = 1 / θ0 := by
  rw [composed_signing_work 1 θ0 m 1 h0 h1 hm]
  simp

/-- `(1 - θ₀)^m ≤ e^(-m θ₀)`. -/
theorem pow_one_sub_le_exp (θ0 : ℝ) (m : ℕ) (h1 : θ0 ≤ 1) :
    (1 - θ0) ^ m ≤ Real.exp (-(m * θ0)) := by
  have h : (1 - θ0) ^ m ≤ Real.exp (-θ0) ^ m :=
    pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg θ0) m
  rwa [← Real.exp_nat_mul, mul_neg] at h

/-- **Section 6.1:** the probability that some slot exhausts its choices at a fixed nonce,
`1 - θ^k` with `θ = 1 - (1 - θ₀)^m`, is at most `k (1 - θ₀)^m ≤ k e^(-m θ₀)`. -/
theorem exhaustion_bound (θ0 : ℝ) (m k : ℕ) (h0 : 0 ≤ θ0) (h1 : θ0 ≤ 1) :
    1 - (1 - (1 - θ0) ^ m) ^ k ≤ k * (1 - θ0) ^ m
      ∧ (k : ℝ) * (1 - θ0) ^ m ≤ k * Real.exp (-(m * θ0)) := by
  have hnn : 0 ≤ (1 - θ0) ^ m := pow_nonneg (by linarith) m
  have hle : (1 - θ0) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  constructor
  · have hb := one_add_mul_le_pow (a := -(1 - θ0) ^ m) (by linarith) k
    have e1 : (1 : ℝ) + -(1 - θ0) ^ m = 1 - (1 - θ0) ^ m := by ring
    rw [e1] at hb
    linarith
  · exact mul_le_mul_of_nonneg_left (pow_one_sub_le_exp θ0 m h1) (Nat.cast_nonneg k)

/-! ### Section 6.2.3 and Appendix E: PQSB-legacy trial counts -/

/-- "A visited subset slot uses `θ_i / p_i` trials on average" (Appendix E): with success
probability `p` per subset and at most `m` subsets, the expected number of trials is
`∑_{j<m} (1 - p)^j = (1 - (1 - p)^m) / p`. -/
theorem visited_trials (p : ℝ) (m : ℕ) (hp : p ≠ 0) :
    ∑ j ∈ range m, (1 - p) ^ j = (1 - (1 - p) ^ m) / p := by
  have := subset_search_cost 1 p m hp
  simpa using this

/-- **Section 6.2.3 / Appendix E:** the expected numbers of nonce and subset trials of
PQSB-legacy.

One nonce attempt costs one nonce trial; it reaches slot `i ≥ 1` with probability
`p₀ θ₁ ⋯ θ_{i-1}` and then uses `θ_i / p_i` subset trials on average; it succeeds with
probability `p₀ θ₁ θ₂ θ₃`. The expected total number of trials is `Q₀ + Q₁ + Q₂ + Q₃` with

  `Q₀ = 1 / (p₀ θ₁ θ₂ θ₃)` and `Q_i = 1 / (p_i ∏_{j>i} θ_j)`. -/
theorem legacy_trials (p0 p1 p2 p3 θ1 θ2 θ3 : ℝ)
    (hp0 : 0 < p0) (hp0' : p0 ≤ 1) (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3)
    (h1 : 0 < θ1) (h1' : θ1 ≤ 1) (h2 : 0 < θ2) (h2' : θ2 ≤ 1) (h3 : 0 < θ3) (h3' : θ3 ≤ 1) :
    expectedWork (1 + p0 * (θ1 / p1) + p0 * θ1 * (θ2 / p2) + p0 * θ1 * θ2 * (θ3 / p3))
        (p0 * θ1 * θ2 * θ3)
      = 1 / (p0 * θ1 * θ2 * θ3) + 1 / (p1 * (θ2 * θ3)) + 1 / (p2 * θ3) + 1 / p3 := by
  have hS0 : 0 < p0 * θ1 * θ2 * θ3 := by positivity
  have hS1 : p0 * θ1 * θ2 * θ3 ≤ 1 := by
    have a1 : p0 * θ1 ≤ 1 := by
      calc p0 * θ1 ≤ 1 * 1 := mul_le_mul hp0' h1' h1.le zero_le_one
        _ = 1 := one_mul 1
    have a2 : p0 * θ1 * θ2 ≤ 1 := by
      calc p0 * θ1 * θ2 ≤ 1 * 1 := mul_le_mul a1 h2' h2.le zero_le_one
        _ = 1 := one_mul 1
    calc p0 * θ1 * θ2 * θ3 ≤ 1 * 1 := mul_le_mul a2 h3' h3.le zero_le_one
      _ = 1 := one_mul 1
  rw [expectedWork_eq hS0 hS1]
  field_simp

/-- The same statement through the general formula of Proposition 2 (Section 4.5), with costs
`(1, θ₁/p₁, θ₂/p₂, θ₃/p₃)` and success probabilities `(p₀, θ₁, θ₂, θ₃)`. -/
theorem legacy_attempt (p0 p1 p2 p3 θ1 θ2 θ3 : ℝ) :
    attemptCost 4 (fun i => if i = 0 then 1 else if i = 1 then θ1 / p1 else if i = 2 then θ2 / p2
        else θ3 / p3) (fun i => if i = 0 then p0 else if i = 1 then θ1 else if i = 2 then θ2 else θ3)
      = 1 + p0 * (θ1 / p1) + p0 * θ1 * (θ2 / p2) + p0 * θ1 * θ2 * (θ3 / p3)
    ∧ attemptSuccess 4 (fun i => if i = 0 then p0 else if i = 1 then θ1 else if i = 2 then θ2
        else θ3) = p0 * θ1 * θ2 * θ3 := by
  constructor
  · simp [attemptCost, sum_range_succ, prod_range_succ]
    ring
  · simp [attemptSuccess, prod_range_succ]

end PQSB
