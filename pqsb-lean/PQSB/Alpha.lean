/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Adversarial acceptance bounds `α` for the relaxed predicate, obtained by combining Lemma 1 with
the counting results:

* independent digest pairs (Section 5.2.4): `α ≤ h! ∏ (p_ℓ + Δ_ℓ)`;
* digests shared between neighboring positions (Section 5.2.4, "Reusing transaction hashes",
  and Appendix B), with the factor `h!`, as in the PQSB-segwit lock without pins;
* fixed selections, as in PQSB-legacy (Section 6.2.2): `∏ (p_{D_i} + Δ_{D_i})`.
-/
module

public import PQSB.Shared

@[expose] public section

namespace PQSB

open Finset

variable {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]

/-- Lemma 1's bound on the number of accepted digest pairs for the byte limit `D`:
`4 L_b q + 4 L_c q + 256 (16 K_D + 48 J_D)`. Divided by `q²` it is `p_D + Δ_D`. -/
def accCount (C : CurveData q E) (D : ℕ) : ℕ :=
  4 * Lmax (D - 7 - derLen C.r.val) * q
    + (4 * Lmax (D - 7 - derLen (-C.r).val) * q + 256 * (16 * KD q D + 48 * JD q C.c D))

/-- The exceptional-pair count `4 L_c q + 256 (16 K_D + 48 J_D)`. Divided by `q²` it is `Δ_D`. -/
def excCount (C : CurveData q E) (D : ℕ) : ℕ :=
  4 * Lmax (D - 7 - derLen (-C.r).val) * q + 256 * (16 * KD q D + 48 * JD q C.c D)

theorem accCount_div (C : CurveData q E) (D : ℕ) :
    (accCount C D : ℚ) / (q : ℚ) ^ 2 = pD C D + DeltaD C D := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  unfold accCount pD DeltaD
  push_cast
  field_simp

theorem excCount_div (C : CurveData q E) (D : ℕ) :
    (excCount C D : ℚ) / (q : ℚ) ^ 2 = DeltaD C D := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  unfold excCount DeltaD
  push_cast
  field_simp

variable (C : CurveData q E)

open scoped Classical in
/-- **Section 5.2.4, independent pairs:** `α ≤ h! (p + Δ_D)^h`, with the corresponding product
for different length limits. Each position `ℓ` has its own uniform digest pair `z ℓ`. The
attacker may assign the `h` disclosed secrets to the positions in any order and choose any
witnesses. At most `h! · ∏_ℓ accCount (D ℓ)` of the `(q²)^h` digest-pair vectors are accepted. -/
theorem relaxed_alpha_independent (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) {h : ℕ} (D : Fin h → ℕ)
    (s : Fin h → ZMod q) (y0 y1 : Fin h → Fin 256 → ZMod q) :
    (univ.filter fun z : Fin h → ZMod q × ZMod q =>
        ∃ π : Fin h ↪ Fin h,
          ∀ ℓ, RelaxedAccepts C (D ℓ) (s (π ℓ)) (y0 ℓ) (y1 ℓ) (z ℓ).1 (z ℓ).2).card
      ≤ h.factorial * ∏ ℓ, accCount C (D ℓ) := by
  have hset : (univ.filter fun z : Fin h → ZMod q × ZMod q =>
        ∃ π : Fin h ↪ Fin h,
          ∀ ℓ, RelaxedAccepts C (D ℓ) (s (π ℓ)) (y0 ℓ) (y1 ℓ) (z ℓ).1 (z ℓ).2)
      = assignable (fun (ℓ : Fin h) (j : Fin h) =>
          univ.filter fun w : ZMod q × ZMod q =>
            RelaxedAccepts C (D ℓ) (s j) (y0 ℓ) (y1 ℓ) w.1 w.2) := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_assignable]
  rw [hset, ← Nat.descFactorial_self]
  exact card_assignable_le _ _ fun ℓ j => lemma1_card C hq hfr hneg (D ℓ) (s j) (y0 ℓ) (y1 ℓ)

open scoped Classical in
/-- **Section 6.2.2, PQSB-legacy:** with the selections fixed and independent canonical digest
pairs for the slots, "Lemma 1 therefore gives `α_i ≤ p_{D_i} + Δ_{D_i}`" and a candidate
passes all slots with probability at most `∏_i (p_{D_i} + Δ_{D_i})`. There is no
assignment factor. In counting form, at most `∏_i accCount (D i)` of the `(q²)^k` digest-pair
vectors are accepted, where `k` is the number of slots. -/
theorem relaxed_alpha_fixed (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) {k : ℕ} (D : Fin k → ℕ)
    (s : Fin k → ZMod q) (y0 y1 : Fin k → Fin 256 → ZMod q) :
    (univ.filter fun z : Fin k → ZMod q × ZMod q =>
        ∀ i, RelaxedAccepts C (D i) (s i) (y0 i) (y1 i) (z i).1 (z i).2).card
      ≤ ∏ i, accCount C (D i) := by
  have hset : (univ.filter fun z : Fin k → ZMod q × ZMod q =>
        ∀ i, RelaxedAccepts C (D i) (s i) (y0 i) (y1 i) (z i).1 (z i).2)
      = Fintype.piFinset fun i => univ.filter fun w : ZMod q × ZMod q =>
          RelaxedAccepts C (D i) (s i) (y0 i) (y1 i) w.1 w.2 := by
    ext z
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  rw [hset, Fintype.card_piFinset]
  exact prod_le_prod fun i _ => lemma1_card C hq hfr hneg (D i) (s i) (y0 i) (y1 i)

open scoped Classical in
/-- **Appendix B combined with Lemma 1: the chained-digest bound of Section 5.2.4, with the
factor `h!`.** This is the layout of the PQSB-segwit lock without pins. `h` positions use `h + 1`
canonical digests; position `i` checks the relaxed predicate with `z₀ = z_{i+1}` and
`z₁ = z_i`, so adjacent positions share a digest. The attacker may assign the `h` disclosed
secrets to the positions in any order. The accepted digest vectors, out of `q^(h+1)`, number at
most

  `h! (∏ 4 L_i) q + ∑_i (h)_{i+1} (∏_{j<i} 4 L_j) (excCount (D i)) q^(h-1-i)`,

that is, `α ≤ h! ∏ p_i + ∑_i (h)_{i+1} (∏_{j<i} p_j) Δ_i`. -/
theorem relaxed_alpha_shared (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) {h : ℕ} (D : Fin h → ℕ)
    (hL : ∀ i, 2 * Lmax (D i - 7 - derLen C.r.val) < q)
    (s : Fin h → ZMod q) (y0 y1 : Fin h → Fin 256 → ZMod q) :
    (univ.filter fun z : Fin (h + 1) → ZMod q =>
        ∃ σ : Fin h ↪ Fin h,
          ∀ i, RelaxedAccepts C (D i) (s (σ i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)).card
      ≤ h.factorial * (∏ i, 4 * Lmax (D i - 7 - derLen C.r.val)) * q
        + ∑ i : Fin h, h.descFactorial (i + 1)
            * (∏ j : Fin h, if j < i then 4 * Lmax (D j - 7 - derLen C.r.val) else 1)
            * excCount C (D i) * q ^ (h - 1 - i) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hsub : (univ.filter fun z : Fin (h + 1) → ZMod q =>
        ∃ σ : Fin h ↪ Fin h,
          ∀ i, RelaxedAccepts C (D i) (s (σ i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc))
      ⊆ (univ.filter fun z : Fin (h + 1) → ZMod q =>
        ∃ σ : Fin h ↪ Fin h, ∀ i,
          dAt z i ∈ accSet q (Lmax (D i - 7 - derLen C.r.val)) (s (σ i))
          ∨ pairAt z i ∈ (excSet C (D i) (s (σ i)) (y0 i) (y1 i)).image Prod.swap) := by
    intro z hz
    rw [mem_filter] at hz ⊢
    obtain ⟨σ, hσ⟩ := hz.2
    refine ⟨mem_univ _, σ, fun i => ?_⟩
    rcases relaxed_imp C hq hfr (hL i) (hσ i) with hd | he
    · exact Or.inl ((distPred_iff_mem_accSet (hL i) _ _).mp hd)
    · exact Or.inr (mem_image.mpr ⟨(z i.succ, z i.castSucc), he, rfl⟩)
  refine (card_le_card hsub).trans ?_
  exact shared_bound hq
    (fun i j => accSet q (Lmax (D i - 7 - derLen C.r.val)) (s j))
    (fun i j => (excSet C (D i) (s j) (y0 i) (y1 i)).image Prod.swap)
    (fun i => 4 * Lmax (D i - 7 - derLen C.r.val)) (fun i => excCount C (D i))
    (fun i j => card_accSet_le q _ (s j))
    (fun i j => card_image_le.trans (card_excSet_le C hneg (D i) (s j) (y0 i) (y1 i)))

open scoped Classical in
/-- The same bound with the two digests of each position in the opposite roles
(`z₀ = z_i` and `z₁ = z_{i+1}`). The distance predicate depends on the difference only up to
sign, so the bound does not depend on which of the two neighboring digests plays which role. -/
theorem relaxed_alpha_shared' (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) {h : ℕ} (D : Fin h → ℕ)
    (hL : ∀ i, 2 * Lmax (D i - 7 - derLen C.r.val) < q)
    (s : Fin h → ZMod q) (y0 y1 : Fin h → Fin 256 → ZMod q) :
    (univ.filter fun z : Fin (h + 1) → ZMod q =>
        ∃ σ : Fin h ↪ Fin h,
          ∀ i, RelaxedAccepts C (D i) (s (σ i)) (y0 i) (y1 i) (z i.castSucc) (z i.succ)).card
      ≤ h.factorial * (∏ i, 4 * Lmax (D i - 7 - derLen C.r.val)) * q
        + ∑ i : Fin h, h.descFactorial (i + 1)
            * (∏ j : Fin h, if j < i then 4 * Lmax (D j - 7 - derLen C.r.val) else 1)
            * excCount C (D i) * q ^ (h - 1 - i) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hsub : (univ.filter fun z : Fin (h + 1) → ZMod q =>
        ∃ σ : Fin h ↪ Fin h,
          ∀ i, RelaxedAccepts C (D i) (s (σ i)) (y0 i) (y1 i) (z i.castSucc) (z i.succ))
      ⊆ (univ.filter fun z : Fin (h + 1) → ZMod q =>
        ∃ σ : Fin h ↪ Fin h, ∀ i,
          dAt z i ∈ accSet q (Lmax (D i - 7 - derLen C.r.val)) (s (σ i))
          ∨ pairAt z i ∈ excSet C (D i) (s (σ i)) (y0 i) (y1 i)) := by
    intro z hz
    rw [mem_filter] at hz ⊢
    obtain ⟨σ, hσ⟩ := hz.2
    refine ⟨mem_univ _, σ, fun i => ?_⟩
    rcases relaxed_imp C hq hfr (hL i) (hσ i) with hd | he
    · left
      have e : 2 * (z i.castSucc - z i.succ) = -(dAt z i) := by unfold dAt; ring
      rw [e, distPred_neg_diff] at hd
      exact (distPred_iff_mem_accSet (hL i) _ _).mp hd
    · exact Or.inr he
  refine (card_le_card hsub).trans ?_
  exact shared_bound hq
    (fun i j => accSet q (Lmax (D i - 7 - derLen C.r.val)) (s j))
    (fun i j => excSet C (D i) (s j) (y0 i) (y1 i))
    (fun i => 4 * Lmax (D i - 7 - derLen C.r.val)) (fun i => excCount C (D i))
    (fun i j => card_accSet_le q _ (s j))
    (fun i j => card_excSet_le C hneg (D i) (s j) (y0 i) (y1 i))

end PQSB
