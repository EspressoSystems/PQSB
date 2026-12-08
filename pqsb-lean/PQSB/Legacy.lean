/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Section 6.2.2: adversarial acceptance probability for PQSB-legacy.

* "Thus all selections are fixed": the admissibility rules force the forger to use the honest
  signature's scalar in every slot and the honest auxiliary subsets. In the paper's terms the
  base layer of PQSB-legacy has `μ = 1`: a released base signature has no variant other than
  itself.
* The last term `(Q + 1) ∏ (p_{D_i} + Δ_{D_i})` of the boxed advantage bound, for an adaptive
  adversary in the random-oracle model, by combining Lemma 1 with the search bound.
-/
module

public import PQSB.Alpha
public import PQSB.Search

@[expose] public section

namespace PQSB

open Finset

/-! ### The selections are fixed -/

/-- **Section 6.2.2, scalars.** The scalar index sets `I i` of the slots are pairwise
disjoint, and the honest signature discloses one scalar `s i ∈ I i` per slot. A witness
selects scalar entries `ℓ i` without reuse, taking `ℓ i` from the lists of slots up to
`i`. Consider a selection all of whose openings are disclosed, so that every selected entry is
a disclosed one. Then `ℓ = s`:
"Slot 0 uses `s₀`, and slot 1 must use `s₁`. Slot 2 cannot reuse `s₁`, so it
must use `s₂`. The same argument fixes slot 3. Allowing earlier scalar lists therefore
creates no additional assignment." -/
theorem scalar_selection_fixed {ι : Type*} {n : ℕ} (I : Fin n → Finset ι)
    (hdisj : ∀ i j, i ≠ j → Disjoint (I i) (I j))
    (s ℓ : Fin n → ι) (hs : ∀ i, s i ∈ I i)
    (hinj : Function.Injective ℓ)
    (helig : ∀ i, ∃ j, j ≤ i ∧ ℓ i ∈ I j)
    (hdisc : ∀ i, ∃ j, ℓ i = s j) : ℓ = s := by
  have key : ∀ k : ℕ, ∀ i : Fin n, (i : ℕ) = k → ℓ i = s i := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hik
      obtain ⟨j, hj⟩ := hdisc i
      obtain ⟨j', hj'i, hj'I⟩ := helig i
      have hjj' : j = j' := by
        by_contra hne
        have h1 : s j ∈ I j' := hj ▸ hj'I
        exact disjoint_left.mp (hdisj j j' hne) (hs j) h1
      subst hjj'
      rcases eq_or_lt_of_le hj'i with heq | hlt
      · rw [hj, heq]
      · -- an earlier slot already uses `s j`
        have hprev : ℓ j = s j := ih (j : ℕ) (by rw [← hik]; exact hlt) j rfl
        have : ℓ i = ℓ j := by rw [hj, hprev]
        exact absurd (hinj this) (ne_of_gt hlt)
  funext i
  exact key i i rfl

/-- **Section 6.2.2, auxiliary subsets.** The honest signature discloses the auxiliary subsets
`X0 i`. A witness selects pairwise disjoint subsets `X i` of the required sizes, and at depth
`i` the available openings come from `X0 0 ∪ ⋯ ∪ X0 i` (an earlier opening can be hashed
forward). Then `X = X0`: "The required size forces `X₁ = X₁°`. Disjointness then forces
`X₂ = X₂°` and `X₃ = X₃°`." -/
theorem aux_selection_fixed {κ : Type*} [DecidableEq κ] {n : ℕ} (X0 X : Fin n → Finset κ)
    (hcard : ∀ i, (X i).card = (X0 i).card)
    (hdisj : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    (havail : ∀ i, ∀ e ∈ X i, ∃ j, j ≤ i ∧ e ∈ X0 j) : X = X0 := by
  have key : ∀ k : ℕ, ∀ i : Fin n, (i : ℕ) = k → X i = X0 i := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hik
      have hsub : X i ⊆ X0 i := by
        intro e he
        obtain ⟨j, hji, hej⟩ := havail i e he
        rcases eq_or_lt_of_le hji with heq | hlt
        · rwa [heq] at hej
        · have hprev : X j = X0 j := ih (j : ℕ) (by rw [← hik]; exact hlt) j rfl
          rw [← hprev] at hej
          exact absurd he (disjoint_left.mp (hdisj j i (ne_of_lt hlt)) hej)
      exact eq_of_subset_of_card_le hsub (hcard i ▸ le_rfl)
  funext i
  exact key i i rfl

/-! ### The search term of the advantage bound -/

variable {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]

open scoped Classical in
/-- The challenges of one message-nonce label that the disclosed openings accept. A label's
challenge consists of the canonical digest pairs of the `k` slots and the remaining
oracle outputs `w : W`, which determine the digests `y0 w`, `y1 w` of the other
signature-hash types. -/
noncomputable def legacyAccept (C : CurveData q E) {k : ℕ} (D : Fin k → ℕ)
    (s : Fin k → ZMod q) {W : Type*} [Fintype W]
    (y0 y1 : W → Fin k → Fin 256 → ZMod q) : Finset ((Fin k → ZMod q × ZMod q) × W) :=
  univ.filter fun c =>
    ∀ i, RelaxedAccepts C (D i) (s i) (y0 c.2 i) (y1 c.2 i) (c.1 i).1 (c.1 i).2

theorem card_legacyAccept_le (C : CurveData q E) (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) {k : ℕ} (D : Fin k → ℕ)
    (s : Fin k → ZMod q) {W : Type*} [Fintype W] [DecidableEq W]
    (y0 y1 : W → Fin k → Fin 256 → ZMod q) :
    (legacyAccept C D s y0 y1).card ≤ (∏ i, accCount C (D i)) * Fintype.card W := by
  classical
  have hsub : legacyAccept C D s y0 y1 ⊆ (univ : Finset W).biUnion fun w =>
      (univ.filter fun z : Fin k → ZMod q × ZMod q =>
        ∀ i, RelaxedAccepts C (D i) (s i) (y0 w i) (y1 w i) (z i).1 (z i).2).image
          fun z => (z, w) := by
    intro c hc
    simp only [legacyAccept, mem_filter, mem_univ, true_and] at hc
    rw [mem_biUnion]
    exact ⟨c.2, mem_univ _, mem_image.mpr ⟨c.1, mem_filter.mpr ⟨mem_univ _, hc⟩, rfl⟩⟩
  calc (legacyAccept C D s y0 y1).card
      ≤ ∑ w : W, ((univ.filter fun z : Fin k → ZMod q × ZMod q =>
          ∀ i, RelaxedAccepts C (D i) (s i) (y0 w i) (y1 w i) (z i).1 (z i).2).image
            fun z => (z, w)).card := (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _w : W, ∏ i, accCount C (D i) :=
        sum_le_sum fun w _ => card_image_le.trans
          (relaxed_alpha_fixed C hq hfr hneg D s (y0 w) (y1 w))
    _ = (∏ i, accCount C (D i)) * Fintype.card W := by
        rw [sum_const, card_univ, smul_eq_mul, mul_comm]

open scoped Classical in
/-- **Section 6.2.2, the term `(Q + 1) ∏_i (p_{D_i} + Δ_{D_i})` of the boxed bound** (the last
term of Theorem 2 for PQSB-legacy).

Fix the honest signature's disclosed scalars `s i` (the selections are fixed by
`scalar_selection_fixed` and `aux_selection_fixed`). The random oracle assigns to every
message-nonce label an independent uniform challenge: canonical digest pairs for the `k`
slots, and further outputs `w` that determine the digests of the other hash types. An
adaptive adversary makes at most `Q` label queries and outputs a label. The probability that a
queried label or the output label admits witnesses passing all slots is at most
`(Q + 1) ∏_i (p_{D_i} + Δ_{D_i})`. There is no additional assignment factor. -/
theorem legacy_search_bound (C : CurveData q E) (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) {k : ℕ} (D : Fin k → ℕ)
    (s : Fin k → ZMod q)
    {X W : Type*} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] [Nonempty W]
    (y0 y1 : W → Fin k → Fin 256 → ZMod q)
    (strat : Strategy X ((Fin k → ZMod q × ZMod q) × W)) (Q : ℕ) (hQ : strat.depth ≤ Q) :
    ((univ.filter fun H : X → (Fin k → ZMod q × ZMod q) × W =>
        Strategy.hits (fun _ => legacyAccept C D s y0 y1) H strat).card : ℚ)
        / Fintype.card (X → (Fin k → ZMod q × ZMod q) × W)
      ≤ (Q + 1) * ∏ i, (pD C (D i) + DeltaD C (D i)) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hW : (Fintype.card W : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hbound := Strategy.search_bound (fun _ : X => legacyAccept C D s y0 y1)
    ((∏ i, accCount C (D i)) * Fintype.card W)
    (fun _ => card_legacyAccept_le C hq hfr hneg D s y0 y1) strat Q hQ
  refine hbound.trans (le_of_eq ?_)
  congr 1
  have hcardY : (Fintype.card ((Fin k → ZMod q × ZMod q) × W) : ℚ)
      = ((q : ℚ) ^ 2) ^ k * Fintype.card W := by
    rw [Fintype.card_prod, Fintype.card_pi_const, Fintype.card_prod, ZMod.card]
    push_cast; ring
  rw [hcardY]
  have hprod : ∏ i, (pD C (D i) + DeltaD C (D i))
      = (∏ i, (accCount C (D i) : ℚ)) / ((q : ℚ) ^ 2) ^ k := by
    rw [← Fin.prod_const k ((q : ℚ) ^ 2), ← prod_div_distrib]
    exact prod_congr rfl fun i _ => (accCount_div C (D i)).symm
  rw [hprod]
  push_cast
  field_simp

end PQSB
