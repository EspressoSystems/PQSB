/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Section 5.2.2: the predicate for `h > 1`. Counting assignments of distinct secrets to positions:
`θ = (N)_h p^h`, `α = h! p^h`, `θ / α = C(N, h)`; and the invertible map from `h + 1` digests to
`h` differences.
-/
module

public import PQSB.Distance
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Action.Defs

@[expose] public section

namespace PQSB

open Finset

/-! ### Assignments of distinct secrets to positions -/

section Assignments

variable {α : Type*} [DecidableEq α] {h N : ℕ}

/-- The challenge vectors `d = (d_1, …, d_h)` accepted under some assignment of distinct secrets
to the `h` positions. `T ℓ j` is the set of challenges that secret `j` accepts at position `ℓ`,
and an assignment is an injection `π : [h] → [N]`. -/
noncomputable def assignable (T : Fin h → Fin N → Finset α) : Finset (Fin h → α) :=
  (univ : Finset (Fin h ↪ Fin N)).biUnion fun π => Fintype.piFinset fun ℓ => T ℓ (π ℓ)

theorem mem_assignable {T : Fin h → Fin N → Finset α} {d : Fin h → α} :
    d ∈ assignable T ↔ ∃ π : Fin h ↪ Fin N, ∀ ℓ, d ℓ ∈ T ℓ (π ℓ) := by
  simp [assignable, Fintype.mem_piFinset]

/-- If at each position the secrets' acceptance sets are pairwise disjoint and all have `a ℓ`
elements, exactly `(N)_h · ∏ a ℓ` challenge vectors are accepted. "These formulas are exact
because the differences are independent and the assignments are disjoint." -/
theorem card_assignable (T : Fin h → Fin N → Finset α) (a : Fin h → ℕ)
    (hcard : ∀ ℓ j, (T ℓ j).card = a ℓ)
    (hdisj : ∀ ℓ j j', j ≠ j' → Disjoint (T ℓ j) (T ℓ j')) :
    (assignable T).card = N.descFactorial h * ∏ ℓ, a ℓ := by
  unfold assignable
  rw [card_biUnion]
  · simp only [Fintype.card_piFinset, hcard, sum_const, card_univ, Fintype.card_embedding_eq,
      Fintype.card_fin, smul_eq_mul]
  · intro π _ π' _ hne
    change Disjoint (Fintype.piFinset fun ℓ => T ℓ (π ℓ)) (Fintype.piFinset fun ℓ => T ℓ (π' ℓ))
    rw [disjoint_left]
    intro d hd hd'
    rw [Fintype.mem_piFinset] at hd hd'
    apply hne
    refine Function.Embedding.ext fun ℓ => ?_
    by_contra hℓ
    exact disjoint_left.mp (hdisj ℓ _ _ hℓ) (hd ℓ) (hd' ℓ)

/-- Without disjointness, and with only upper bounds on the acceptance sets, the count is at
most `(N)_h · ∏ a ℓ`. -/
theorem card_assignable_le (T : Fin h → Fin N → Finset α) (a : Fin h → ℕ)
    (hcard : ∀ ℓ j, (T ℓ j).card ≤ a ℓ) :
    (assignable T).card ≤ N.descFactorial h * ∏ ℓ, a ℓ := by
  unfold assignable
  calc _ ≤ ∑ π : Fin h ↪ Fin N, (Fintype.piFinset fun ℓ => T ℓ (π ℓ)).card := card_biUnion_le
    _ ≤ ∑ _π : Fin h ↪ Fin N, ∏ ℓ, a ℓ := by
        apply sum_le_sum
        intro π _
        rw [Fintype.card_piFinset]
        exact prod_le_prod (fun ℓ _ => hcard ℓ (π ℓ))
    _ = N.descFactorial h * ∏ ℓ, a ℓ := by
        simp only [sum_const, card_univ, Fintype.card_embedding_eq, Fintype.card_fin, smul_eq_mul]

end Assignments

/-! ### The distance predicate for `h > 1` -/

section DistanceCounts

variable {q : ℕ} [NeZero q] {h N L : ℕ}

/-- Meaning of the signer's set: `d` is accepted by the predicate of Section 5.2.2 for some
choice of `h` distinct secrets, one per position. -/
theorem mem_assignable_accSet (hL : 2 * L < q) (s : Fin N → ZMod q) (d : Fin h → ZMod q) :
    d ∈ assignable (fun (_ : Fin h) (j : Fin N) => accSet q L (s j))
      ↔ ∃ π : Fin h ↪ Fin N, ∀ ℓ, DistPred L (d ℓ) (s (π ℓ)) := by
  simp only [mem_assignable, distPred_iff_mem_accSet hL]

/-- **Section 5.2.2, signer.** With pairwise disjoint acceptance sets there are
`(N)_h · (4L)^h` accepted difference vectors out of `q^h`, so `θ = (N)_h p^h`. -/
theorem card_signer (hL : 2 * L < q) (s : Fin N → ZMod q)
    (hself : ∀ j, Disjoint ((window q L).image (fun w => w - s j))
      ((window q L).image (fun w => w + s j)))
    (hpair : ∀ i j, i ≠ j → Disjoint (accSet q L (s i)) (accSet q L (s j))) :
    (assignable (fun (_ : Fin h) (j : Fin N) => accSet q L (s j))).card
      = N.descFactorial h * (4 * L) ^ h := by
  rw [card_assignable _ (fun _ => 4 * L) (fun _ j => card_accSet hL (s j) (hself j))
    (fun _ j j' hjj' => hpair j j' hjj')]
  simp

/-- **Section 5.2.2, attacker.** After disclosure of the `h` secrets `s (ι 0), …, s (ι (h-1))`,
the attacker can use any of the `h!` assignments of the revealed secrets: `h! · (4L)^h` accepted
difference vectors, so `α = h! p^h`. -/
theorem card_attacker (hL : 2 * L < q) (s : Fin N → ZMod q) (ι : Fin h ↪ Fin N)
    (hself : ∀ j, Disjoint ((window q L).image (fun w => w - s j))
      ((window q L).image (fun w => w + s j)))
    (hpair : ∀ i j, i ≠ j → Disjoint (accSet q L (s i)) (accSet q L (s j))) :
    (assignable (fun (_ : Fin h) (j : Fin h) => accSet q L (s (ι j)))).card
      = h.factorial * (4 * L) ^ h := by
  rw [card_assignable _ (fun _ => 4 * L) (fun _ j => card_accSet hL (s (ι j)) (hself (ι j)))
    (fun _ j j' hjj' => hpair (ι j) (ι j') (fun e => hjj' (ι.injective e)))]
  simp [Nat.descFactorial_self]

/-- **Section 5.2.2:** `θ / α = C(N, h)`, as an identity between the two counts. -/
theorem signer_count_eq_choose_mul_attacker_count (N h L : ℕ) :
    N.descFactorial h * (4 * L) ^ h = N.choose h * (h.factorial * (4 * L) ^ h) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose]; ring

/-- The boxed formulas of Section 5.2.2 as probabilities over a uniform difference vector:
`θ = (N)_h p^h`, `α = h! p^h`, and `θ / α = C(N, h)`, with `p = 4L / q`. -/
theorem theta_alpha (hL : 2 * L < q) (hL0 : 0 < L) (s : Fin N → ZMod q) (ι : Fin h ↪ Fin N)
    (hself : ∀ j, Disjoint ((window q L).image (fun w => w - s j))
      ((window q L).image (fun w => w + s j)))
    (hpair : ∀ i j, i ≠ j → Disjoint (accSet q L (s i)) (accSet q L (s j))) :
    let p : ℚ := 4 * L / q
    let θ : ℚ := (assignable (fun (_ : Fin h) (j : Fin N) => accSet q L (s j))).card / (q : ℚ) ^ h
    let α : ℚ := (assignable (fun (_ : Fin h) (j : Fin h) => accSet q L (s (ι j)))).card / (q : ℚ) ^ h
    θ = N.descFactorial h * p ^ h ∧ α = h.factorial * p ^ h ∧ θ / α = N.choose h := by
  intro p θ α
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hL0' : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hL0.ne'
  have hθ : θ = N.descFactorial h * p ^ h := by
    simp only [θ, p, card_signer hL s hself hpair]
    push_cast
    rw [div_pow]; ring
  have hα : α = h.factorial * p ^ h := by
    simp only [α, p, card_attacker hL s ι hself hpair]
    push_cast
    rw [div_pow]; ring
  refine ⟨hθ, hα, ?_⟩
  rw [hθ, hα, Nat.descFactorial_eq_factorial_mul_choose]
  have hp : p ^ h ≠ 0 := pow_ne_zero _ (div_ne_zero (mul_ne_zero (by norm_num) hL0') hq0)
  have hf : (h.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h)
  push_cast
  field_simp

end DistanceCounts

/-! ### Several independent challenges (Sections 4.2 and 6.1) -/

/-- **Section 6.1:** `θ = 1 - (1 - θ₀)^m`, with `m` the paper's `m_aux`; Section 4.2
("Attempts") states the same formula per slot, with `m = m_i`. Among `m` independent uniform
challenges, at least one lies in a set `S` of density `θ₀ = |S| / |Ω|` for exactly
`|Ω|^m - (|Ω| - |S|)^m` of the `|Ω|^m` tuples. Here a challenge is the vector produced by one
auxiliary subset. -/
theorem card_exists_mem {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : Finset Ω) (m : ℕ) :
    (univ.filter fun f : Fin m → Ω => ∃ j, f j ∈ S).card
      = Fintype.card Ω ^ m - (Fintype.card Ω - S.card) ^ m := by
  have hset : (univ.filter fun f : Fin m → Ω => ∃ j, f j ∈ S)
      = univ \ Fintype.piFinset (fun _ : Fin m => Sᶜ) := by
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, Fintype.mem_piFinset, mem_compl,
      not_forall, not_not]
  rw [hset, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_piFinset,
    Fintype.card_pi_const, prod_const, card_univ, Fintype.card_fin, card_compl]

/-! ### Differences of `h + 1` digests

"Independent differences can also come from `h + 1` independent oracle outputs `z_0, …, z_h`:
set `d_ℓ = (z_ℓ - z_{ℓ-1}) / κ`. The map `(z_0, …, z_h) ↦ (z_0, d_1, …, d_h)` is invertible, so
the differences are independent uniform scalars." (Section 5.2.2; `κ = 2⁻¹ mod q`.) -/

section Diffs

variable {q : ℕ} [Fact q.Prime] {h : ℕ}

/-- The difference at position `i`: `d = (z_{i+1} - z_i) / κ = 2 (z_{i+1} - z_i)`
(positions are numbered from `0` here). -/
def dAt (z : Fin (h + 1) → ZMod q) (i : Fin h) : ZMod q := 2 * (z i.succ - z i.castSucc)

/-- The digest pair used at position `i`. -/
def pairAt (z : Fin (h + 1) → ZMod q) (i : Fin h) : ZMod q × ZMod q := (z i.castSucc, z i.succ)

/-- `(z_0, …, z_h) ↦ (z_0, d_1, …, d_h)`. -/
def diffs (z : Fin (h + 1) → ZMod q) : ZMod q × (Fin h → ZMod q) := (z 0, dAt z)

theorem diffs_injective (hq : q ≠ 2) :
    Function.Injective (diffs : (Fin (h + 1) → ZMod q) → ZMod q × (Fin h → ZMod q)) := by
  have h2 := two_ne_zero_zmod hq
  intro z z' hzz
  have h0 : z 0 = z' 0 := congrArg Prod.fst hzz
  have hd : ∀ i, dAt z i = dAt z' i := fun i => congrFun (congrArg Prod.snd hzz) i
  funext i
  induction i using Fin.induction with
  | zero => exact h0
  | succ i ih =>
    have := hd i
    unfold dAt at this
    have h3 := mul_left_cancel₀ h2 this
    rw [ih] at h3
    exact sub_left_injective h3

/-- The map `(z_0, …, z_h) ↦ (z_0, d_1, …, d_h)` is invertible. -/
theorem diffs_bijective (hq : q ≠ 2) :
    Function.Bijective (diffs : (Fin (h + 1) → ZMod q) → ZMod q × (Fin h → ZMod q)) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨diffs_injective hq, ?_⟩
  simp only [Fintype.card_prod, Fintype.card_pi_const, ZMod.card]
  ring

/-- Consequently a set `S` of difference vectors corresponds to `q · |S|` digest vectors: the
differences of uniform independent digests are uniform and independent. -/
theorem card_dAt_mem (hq : q ≠ 2) (S : Finset (Fin h → ZMod q)) :
    (univ.filter fun z : Fin (h + 1) → ZMod q => dAt z ∈ S).card = q * S.card := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hcard : ((univ : Finset (ZMod q)) ×ˢ S).card = q * S.card := by
    rw [card_product, card_univ, ZMod.card]
  rw [← hcard]
  refine card_bijective diffs (diffs_bijective hq) ?_
  intro z
  simp [diffs]

end Diffs

end PQSB
