/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Numerical bounds for secp256k1: Appendix A.4 (the table of `Δ_D`), the forgery targets of
PQSB-legacy (Section 6.2.2, Table 2 and Appendix E), and the forgery targets and nonce counts of
the PQSB-segwit lock without pins. That lock is an earlier one, with 90 commitments and ten
positions, or 121 commitments and nine positions. Its numbers are not in the paper.

All evaluations are exact integer computations checked by the Lean kernel. A statement such as
`Δ_59 ≈ 2^(-82.304)` is certified as `2^(-82.305) < Δ_59 < 2^(-82.303)`, written without
fractions as `X^1000 · 2^82303 < (q²)^1000 < X^1000 · 2^82305` with `Δ_59 = X / q²`.
-/
module

public import PQSB.Alpha
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.IntervalCases

@[expose] public section

set_option exponentiation.threshold 600

-- Primality of the secp256k1 group order is a hypothesis of the model, like the other curve
-- facts. It is assumed through `[Fact secpQ.Prime]` and is not proved here.
set_option linter.concreteInstances false

namespace PQSB

open Finset

/-! ### secp256k1 constants -/

/-- The secp256k1 group order `q`. -/
def secpQ : ℕ := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

/-- The secp256k1 coordinate-field prime `p_curve = 2^256 - 2^32 - 977`. -/
def secpP : ℕ := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F

/-- `r = xcoord(κ G)` for `κ = 2⁻¹ mod q`: the x-coordinate of half the generator. -/
def secpR : ℕ := 0x3b78ce563f89a0ed9414f5aa28ad0d96d6795f9c63

theorem secpP_eq : secpP = 2 ^ 256 - 2 ^ 32 - 977 := by decide +kernel

theorem secpQ_range : 2 ^ 256 - 2 ^ 129 < secpQ ∧ secpQ < 2 ^ 256 := by decide +kernel

theorem secpQ_gt : 2 ^ 255 < secpQ := by decide +kernel

theorem secpQ_ne_two : secpQ ≠ 2 := by decide +kernel

theorem secpR_pos : 0 < secpR := by decide +kernel

theorem secpR_lt : secpR < secpQ := by decide +kernel

/-- A positive integer has payload length exactly `a` when `L_{a-1} < x ≤ L_a`. -/
theorem derLen_eq_iff {x a : ℕ} (hx : 0 < x) (ha : 1 ≤ a) :
    derLen x = a ↔ Lmax (a - 1) < x ∧ x ≤ Lmax a := by
  have h1 := derLen_le_iff (a := a) hx
  have h2 := derLen_le_iff (a := a - 1) hx
  have h3 := derLen_pos x
  constructor
  · intro h
    exact ⟨by
      by_contra hcon
      have := h2.mpr (not_lt.mp hcon)
      omega, h1.mp (by omega)⟩
  · rintro ⟨hl, hu⟩
    have hle := h1.mpr hu
    have hnle : ¬ derLen x ≤ a - 1 := fun h => absurd (h2.mp h) (not_le.mpr hl)
    omega

/-- "Our fixed `r` has `Len(r) = 21`" (Section 5.2.4). -/
theorem derLen_secpR : derLen secpR = 21 := by
  rw [derLen_eq_iff secpR_pos (by norm_num)]
  decide +kernel

/-- `Len(q - r) = 33`. -/
theorem derLen_secpQ_sub_secpR : derLen (secpQ - secpR) = 33 := by
  rw [derLen_eq_iff (by decide +kernel) (by norm_num)]
  decide +kernel

/-- "Both facts follow from `r, q - r ≥ p_curve - q`" (Appendix A). -/
theorem secpR_ge : secpP - secpQ ≤ secpR ∧ secpP - secpQ ≤ secpQ - secpR := by decide +kernel

/-- For byte limits `D ≤ 59` the threshold `L = L_{D-28}` is below `q / 2`. -/
theorem two_Lmax_lt_secpQ {D : ℕ} (hD : D ≤ 59) : 2 * Lmax (D - 28) < secpQ := by
  have h1 : Lmax (D - 28) ≤ Lmax 31 := Lmax_mono (by omega)
  have h2 : 2 * Lmax 31 < secpQ := by decide +kernel
  omega

/-- The intended probabilities `p_D = 4 L / q` of the table in Appendix A.4:
`4 L_{D-28} = 2^(8(D-28)+1) - 4`,
so `p_59 ≈ 2^-7`, `p_58 ≈ 2^-15`, …, `p_55 ≈ 2^-39` (recall `2^256 - 2^129 < q < 2^256`). -/
theorem four_Lmax_table {D : ℕ} (h55 : 55 ≤ D) (h59 : D ≤ 59) :
    4 * Lmax (D - 28) * 2 ^ (8 * (59 - D) + 7) = 2 ^ 256 - 2 ^ (8 * (59 - D) + 9) := by
  interval_cases D <;> decide +kernel

/-! ### Closed forms for `K_D` and `J_D` -/

/-- `∑_{a=1}^{m} f a`, in a form the kernel evaluates directly. -/
def sumTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => sumTo f m + f (m + 1)

theorem sum_Icc_eq_sumTo (f : ℕ → ℕ) (m : ℕ) : ∑ a ∈ Icc 1 m, f a = sumTo f m := by
  induction m with
  | zero => simp [sumTo]
  | succ m ih => rw [sum_Icc_succ_top (by omega), ih, sumTo]

/-- `n_a` in closed form (Appendix A.4): `min(L_a, n-1) - min(L_{a-1}, n-1)`. -/
def nLenC (n a : ℕ) : ℕ := min (Lmax a) (n - 1) - min (Lmax (a - 1)) (n - 1)

/-- `K_D = ∑_{a=1}^{33} n_a · min(L_{D-7-a}, q-1)`. -/
def KDc (q D : ℕ) : ℕ := sumTo (fun a => nLenC q a * min (Lmax (D - 7 - a)) (q - 1)) 33

/-- `J_D = ∑_{a=1}^{33} m_a · min(L_{D-7-a}, q-1)`, with `m_a` the count below `c`. -/
def JDc (q c D : ℕ) : ℕ := sumTo (fun a => nLenC c a * min (Lmax (D - 7 - a)) (q - 1)) 33

theorem KD_eq_KDc {q : ℕ} (hq : q ≤ 2 ^ 256) (D : ℕ) : KD q D = KDc q D := by
  rw [KD_eq_sum q D 33 (derLen_le_33 hq), KDc, ← sum_Icc_eq_sumTo]
  exact sum_congr rfl fun a ha => by rw [nLen_eq q a (mem_Icc.mp ha).1, nLenC]

theorem JD_eq_JDc {q c : ℕ} (hq : q ≤ 2 ^ 256) (hc : c ≤ q) (D : ℕ) : JD q c D = JDc q c D := by
  rw [JD_eq_sum q c D 33 hc (derLen_le_33 hq), JDc, ← sum_Icc_eq_sumTo]
  exact sum_congr rfl fun a ha => by rw [nLen_eq c a (mem_Icc.mp ha).1, nLenC]

/-! ### The counts for secp256k1 -/

/-- `Δ_D · q²` for secp256k1: `4 L_c q + 256 (16 K_D + 48 J_D)` with `c = D - 40`. -/
def excNum (D : ℕ) : ℕ :=
  4 * Lmax (D - 40) * secpQ + 256 * (16 * KDc secpQ D + 48 * JDc secpQ (secpP - secpQ) D)

/-- `(p_D + Δ_D) · q²` for secp256k1, with `b = D - 28`. -/
def accNum (D : ℕ) : ℕ := 4 * Lmax (D - 28) * secpQ + excNum D

section Model

variable [Fact secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod secpQ) E]

/-- For any model of the curve with `r = xcoord(G/2)` equal to `secpR` and threshold
`c = p_curve - q`, the abstract counts of Lemma 1 are the numbers above. -/
theorem neg_r_val (C : CurveData secpQ E) (hr : C.r.val = secpR) :
    (-C.r).val = secpQ - secpR := by
  have : NeZero secpQ := ⟨(Fact.out : secpQ.Prime).ne_zero⟩
  have hne : C.r ≠ 0 := by
    intro h0
    rw [h0, ZMod.val_zero] at hr
    exact absurd hr.symm (Nat.pos_iff_ne_zero.mp secpR_pos)
  rw [ZMod.neg_val, ite_eq_right hne, hr]

theorem excCount_secp (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) (D : ℕ) : excCount C D = excNum D := by
  have hq := secpQ_range.2.le
  have hcq : secpP - secpQ ≤ secpQ := by decide +kernel
  unfold excCount excNum
  rw [neg_r_val C hr, derLen_secpQ_sub_secpR, hc, KD_eq_KDc hq, JD_eq_JDc hq hcq]
  have e : D - 7 - 33 = D - 40 := by omega
  rw [e]

theorem accCount_secp (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) (D : ℕ) : accCount C D = accNum D := by
  have h := excCount_secp C hr hc D
  unfold accCount accNum
  unfold excCount at h
  rw [hr, derLen_secpR, h]
  have e : D - 7 - 21 = D - 28 := by omega
  rw [e]

open scoped Classical in
/-- **Lemma 1 for secp256k1 parameters.** For a model of the curve with the stated value of `r`
and threshold `c = p_curve - q`, and any byte limit `D`, the numerical side conditions of
Lemma 1 hold, and the number of accepted digest pairs is at most `accNum D`, out of `q²`.
For `D ≤ 59` the threshold `L = L_{D-28}` is below `q / 2` (`two_Lmax_lt_secpQ`), which is the
range where the bound is below one. -/
theorem lemma1_secp (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) (D : ℕ) (s : ZMod secpQ)
    (y0 y1 : Fin 256 → ZMod secpQ) :
    (univ.filter fun z : ZMod secpQ × ZMod secpQ => RelaxedAccepts C D s y0 y1 z.1 z.2).card
      ≤ accNum D := by
  have hfr := C.fiber_r secpQ_ne_two (by rw [hc, hr]; exact secpR_ge.1)
  have hneg : C.c ≤ (-C.r).val := by rw [hc, neg_r_val C hr]; exact secpR_ge.2
  have h := lemma1_card C secpQ_ne_two hfr hneg D s y0 y1
  rw [← accCount_secp C hr hc D]
  exact h

end Model

/-! ### Appendix A.4: the table of `Δ_D` -/

set_option maxRecDepth 100000 in
/-- `Δ_59 ≈ 2^(-82.304)`: `2^(-82.305) < Δ_59 < 2^(-82.303)`. -/
theorem Delta_59 : excNum 59 ^ 1000 * 2 ^ 82303 < (secpQ ^ 2) ^ 1000
    ∧ (secpQ ^ 2) ^ 1000 < excNum 59 ^ 1000 * 2 ^ 82305 := by decide +kernel

set_option maxRecDepth 100000 in
/-- `Δ_58 ≈ 2^(-90.197)`: `2^(-90.198) < Δ_58 < 2^(-90.196)`. -/
theorem Delta_58 : excNum 58 ^ 1000 * 2 ^ 90196 < (secpQ ^ 2) ^ 1000
    ∧ (secpQ ^ 2) ^ 1000 < excNum 58 ^ 1000 * 2 ^ 90198 := by decide +kernel

set_option maxRecDepth 100000 in
/-- `Δ_57 ≈ 2^(-98.098)`: `2^(-98.099) < Δ_57 < 2^(-98.097)`. -/
theorem Delta_57 : excNum 57 ^ 1000 * 2 ^ 98097 < (secpQ ^ 2) ^ 1000
    ∧ (secpQ ^ 2) ^ 1000 < excNum 57 ^ 1000 * 2 ^ 98099 := by decide +kernel

set_option maxRecDepth 100000 in
/-- `Δ_56 ≈ 2^(-106.001)`: `2^(-106.002) < Δ_56 < 2^(-106.000)`. -/
theorem Delta_56 : excNum 56 ^ 1000 * 2 ^ 106000 < (secpQ ^ 2) ^ 1000
    ∧ (secpQ ^ 2) ^ 1000 < excNum 56 ^ 1000 * 2 ^ 106002 := by decide +kernel

set_option maxRecDepth 100000 in
/-- `Δ_55 ≈ 2^(-113.680)`: `2^(-113.681) < Δ_55 < 2^(-113.679)`. -/
theorem Delta_55 : excNum 55 ^ 1000 * 2 ^ 113679 < (secpQ ^ 2) ^ 1000
    ∧ (secpQ ^ 2) ^ 1000 < excNum 55 ^ 1000 * 2 ^ 113681 := by decide +kernel

/-! ### PQSB-legacy forgery targets (Section 6.2.2, Table 2, Appendix E)

The target is `-log₂ ∏_i (p_{D_i} + Δ_{D_i})`, the exponent of the last term of the bound in
Section 6.2.2, where `∏_i (p_{D_i} + Δ_{D_i}) = ∏_i accNum D_i / q⁸`. -/

set_option maxRecDepth 100000 in
/-- Lengths `(56, 56, 56, 56)`: the target lies in `(123.999, 124.001)` bits. -/
theorem legacy_target_124 :
    (accNum 56 ^ 4) ^ 1000 * 2 ^ 123999 < (secpQ ^ 8) ^ 1000
    ∧ (secpQ ^ 8) ^ 1000 < (accNum 56 ^ 4) ^ 1000 * 2 ^ 124001 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Lengths `(55, 56, 56, 56)`, in either order: the target lies in `(131.999, 132.001)` bits. -/
theorem legacy_target_132 :
    (accNum 55 * accNum 56 ^ 3) ^ 1000 * 2 ^ 131999 < (secpQ ^ 8) ^ 1000
    ∧ (secpQ ^ 8) ^ 1000 < (accNum 55 * accNum 56 ^ 3) ^ 1000 * 2 ^ 132001 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Lengths `(56, 56, 55, 55)`: the target lies in `(139.999, 140.001)` bits. -/
theorem legacy_target_140 :
    (accNum 56 ^ 2 * accNum 55 ^ 2) ^ 1000 * 2 ^ 139999 < (secpQ ^ 8) ^ 1000
    ∧ (secpQ ^ 8) ^ 1000 < (accNum 56 ^ 2 * accNum 55 ^ 2) ^ 1000 * 2 ^ 140001 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The 92-, 100-, 108- and 116-bit plotted points of Appendix E: `r` leading lengths of 56
followed by `4 - r` lengths of 57, for `r = 0, 1, 2, 3`. Each target is within `0.001` of the
displayed value. -/
theorem legacy_curve_targets :
    ((accNum 57 ^ 4) ^ 1000 * 2 ^ 91999 < (secpQ ^ 8) ^ 1000
      ∧ (secpQ ^ 8) ^ 1000 < (accNum 57 ^ 4) ^ 1000 * 2 ^ 92001)
    ∧ ((accNum 56 * accNum 57 ^ 3) ^ 1000 * 2 ^ 99999 < (secpQ ^ 8) ^ 1000
      ∧ (secpQ ^ 8) ^ 1000 < (accNum 56 * accNum 57 ^ 3) ^ 1000 * 2 ^ 100001)
    ∧ ((accNum 56 ^ 2 * accNum 57 ^ 2) ^ 1000 * 2 ^ 107999 < (secpQ ^ 8) ^ 1000
      ∧ (secpQ ^ 8) ^ 1000 < (accNum 56 ^ 2 * accNum 57 ^ 2) ^ 1000 * 2 ^ 108001)
    ∧ ((accNum 56 ^ 3 * accNum 57) ^ 1000 * 2 ^ 115999 < (secpQ ^ 8) ^ 1000
      ∧ (secpQ ^ 8) ^ 1000 < (accNum 56 ^ 3 * accNum 57) ^ 1000 * 2 ^ 116001) := by
  decide +kernel

/-! ### Forgery targets of the PQSB-segwit lock without pins

An earlier lock, in which the forger may use the disclosed scalars in all `h!` orders. Its
targets are not in the paper. The bound is the chained-digest bound of Appendix B with the
factor `h!`, as a count out of `q^(h+1)`. -/

/-- The first term `h! ∏ p_i`, times `q^(h+1)`. -/
def segwitNopinsMain {h : ℕ} (D : Fin h → ℕ) : ℕ :=
  h.factorial * (∏ i, 4 * Lmax (D i - 28)) * secpQ

/-- The second term `∑_i (h)_{i+1} (∏_{j<i} p_j) Δ_i`, times `q^(h+1)`. -/
def segwitNopinsExc {h : ℕ} (D : Fin h → ℕ) : ℕ :=
  ∑ i : Fin h, h.descFactorial (i + 1) * (∏ j : Fin h, if j < i then 4 * Lmax (D j - 28) else 1)
    * excNum (D i) * secpQ ^ (h - 1 - i)

/-- The bound `α · q^(h+1)`. -/
def segwitNopinsNum {h : ℕ} (D : Fin h → ℕ) : ℕ := segwitNopinsMain D + segwitNopinsExc D

section Model

variable [Fact secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod secpQ) E]

open scoped Classical in
/-- **The chained-digest bound of Appendix B for secp256k1 parameters, with the factor `h!`.**
For a model of the curve with the stated `r` and `c`, and byte limits `D i ≤ 59`, the digest
vectors accepted with shared digests number at most `segwitNopinsNum D`, out of `q^(h+1)`. -/
theorem segwit_nopins_secp (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) {h : ℕ} (D : Fin h → ℕ) (hD : ∀ i, D i ≤ 59)
    (s : Fin h → ZMod secpQ) (y0 y1 : Fin h → Fin 256 → ZMod secpQ) :
    (univ.filter fun z : Fin (h + 1) → ZMod secpQ =>
        ∃ σ : Fin h ↪ Fin h,
          ∀ i, RelaxedAccepts C (D i) (s (σ i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)).card
      ≤ segwitNopinsNum D := by
  have he : ∀ d : ℕ, d - 7 - 21 = d - 28 := fun d => by omega
  have hL : ∀ i, 2 * Lmax (D i - 7 - derLen C.r.val) < secpQ := by
    intro i
    rw [hr, derLen_secpR, he]; exact two_Lmax_lt_secpQ (hD i)
  have hfr := C.fiber_r secpQ_ne_two (by rw [hc, hr]; exact secpR_ge.1)
  have hneg : C.c ≤ (-C.r).val := by rw [hc, neg_r_val C hr]; exact secpR_ge.2
  have h := relaxed_alpha_shared C secpQ_ne_two hfr hneg D hL s y0 y1
  simp only [hr, derLen_secpR, he, excCount_secp C hr hc] at h
  exact h

end Model

/-- The lock without pins, ten positions: four short signatures of length 58 followed by six of
length 59. -/
def D10 : Fin 10 → ℕ := ![58, 58, 58, 58, 59, 59, 59, 59, 59, 59]

/-- The nine-position variant of the lock without pins: lengths 57, then three of 58, then five
of 59. -/
def D9 : Fin 9 → ℕ := ![57, 58, 58, 58, 59, 59, 59, 59, 59]

set_option maxRecDepth 100000 in
/-- **The 80.195-bit bound of the PQSB-segwit lock without pins** (not in the paper). For the
layout `(N, h, k) = (90, 10, 1)`, `2^(-80.196) < α-bound < 2^(-80.194)`. -/
theorem segwit_nopins_target_80 :
    segwitNopinsNum D10 ^ 1000 * 2 ^ 80194 < (secpQ ^ 11) ^ 1000
    ∧ (secpQ ^ 11) ^ 1000 < segwitNopinsNum D10 ^ 1000 * 2 ^ 80196 := by decide +kernel

set_option maxRecDepth 100000 in
/-- The two terms of that bound are approximately `2^(-80.209)` and `2^(-86.875)`. -/
theorem segwit_nopins_terms_80 :
    (segwitNopinsMain D10 ^ 1000 * 2 ^ 80208 < (secpQ ^ 11) ^ 1000
      ∧ (secpQ ^ 11) ^ 1000 < segwitNopinsMain D10 ^ 1000 * 2 ^ 80210)
    ∧ (segwitNopinsExc D10 ^ 1000 * 2 ^ 86874 < (secpQ ^ 11) ^ 1000
      ∧ (secpQ ^ 11) ^ 1000 < segwitNopinsExc D10 ^ 1000 * 2 ^ 86876) := by decide +kernel

set_option maxRecDepth 100000 in
/-- **The nine-position variant of the lock without pins** (121 commitments; not in the paper):
`α ≤ 2^(-84.531) + 2^(-94.928) ≈ 2^(-84.530)`. -/
theorem segwit_nopins_target_nine :
    (segwitNopinsNum D9 ^ 1000 * 2 ^ 84529 < (secpQ ^ 10) ^ 1000
      ∧ (secpQ ^ 10) ^ 1000 < segwitNopinsNum D9 ^ 1000 * 2 ^ 84531)
    ∧ (segwitNopinsMain D9 ^ 1000 * 2 ^ 84530 < (secpQ ^ 10) ^ 1000
      ∧ (secpQ ^ 10) ^ 1000 < segwitNopinsMain D9 ^ 1000 * 2 ^ 84532)
    ∧ (segwitNopinsExc D9 ^ 1000 * 2 ^ 94927 < (secpQ ^ 10) ^ 1000
      ∧ (secpQ ^ 10) ^ 1000 < segwitNopinsExc D9 ^ 1000 * 2 ^ 94929) := by decide +kernel

set_option maxRecDepth 100000 in
/-- **Other length choices for the lock without pins** (ten positions; not in the paper):
forgery exponents approximately 64.209, 72.209, 88.194, 96.193 and 104.189 bits, each certified
to within `0.001`. -/
theorem segwit_nopins_curve_targets :
    (segwitNopinsNum ![58, 58, 59, 59, 59, 59, 59, 59, 59, 59] ^ 1000 * 2 ^ 64208
        < (secpQ ^ 11) ^ 1000
      ∧ (secpQ ^ 11) ^ 1000
        < segwitNopinsNum ![58, 58, 59, 59, 59, 59, 59, 59, 59, 59] ^ 1000 * 2 ^ 64210)
    ∧ (segwitNopinsNum ![58, 58, 58, 59, 59, 59, 59, 59, 59, 59] ^ 1000 * 2 ^ 72208
        < (secpQ ^ 11) ^ 1000
      ∧ (secpQ ^ 11) ^ 1000
        < segwitNopinsNum ![58, 58, 58, 59, 59, 59, 59, 59, 59, 59] ^ 1000 * 2 ^ 72210)
    ∧ (segwitNopinsNum ![57, 58, 58, 58, 59, 59, 59, 59, 59, 59] ^ 1000 * 2 ^ 88193
        < (secpQ ^ 11) ^ 1000
      ∧ (secpQ ^ 11) ^ 1000
        < segwitNopinsNum ![57, 58, 58, 58, 59, 59, 59, 59, 59, 59] ^ 1000 * 2 ^ 88195)
    ∧ (segwitNopinsNum ![56, 58, 58, 58, 59, 59, 59, 59, 59, 59] ^ 1000 * 2 ^ 96192
        < (secpQ ^ 11) ^ 1000
      ∧ (secpQ ^ 11) ^ 1000
        < segwitNopinsNum ![56, 58, 58, 58, 59, 59, 59, 59, 59, 59] ^ 1000 * 2 ^ 96194)
    ∧ (segwitNopinsNum ![55, 58, 58, 58, 59, 59, 59, 59, 59, 59] ^ 1000 * 2 ^ 104188
        < (secpQ ^ 11) ^ 1000
      ∧ (secpQ ^ 11) ^ 1000
        < segwitNopinsNum ![55, 58, 58, 58, 59, 59, 59, 59, 59, 59] ^ 1000 * 2 ^ 104190) := by
  decide +kernel

/-! ### Nonce and lookup counts of the PQSB-segwit lock without pins

These counts are not in the paper. With exact lengths `D i`, the honest probability at position
`i` is
`a_i = p_{D_i} - p_{D_i - 1} = 4 (L_b - L_{b-1}) / q` with `b = D i - 28`
(see `card_accSet_sdiff`). The formulas are those of `segwit_nopins_lookups`. -/

/-- `θ · q^h = (N)_h ∏_i 4 (L_{b_i} - L_{b_i - 1})`. -/
def thetaNum (N : ℕ) {h : ℕ} (D : Fin h → ℕ) : ℕ :=
  N.descFactorial h * ∏ i, 4 * (Lmax (D i - 28) - Lmax (D i - 29))

/-- `(∑_{ℓ<h} (N)_ℓ ∏_{i<ℓ} a_i) · q^h`, so that `Q_lookup = lookupNum / thetaNum`. -/
def lookupNum (N : ℕ) {h : ℕ} (D : Fin h → ℕ) : ℕ :=
  ∑ ℓ : Fin h, N.descFactorial ℓ
    * (∏ i : Fin h, if i < ℓ then 4 * (Lmax (D i - 28) - Lmax (D i - 29)) else 1)
    * secpQ ^ (h - ℓ)

set_option maxRecDepth 100000 in
/-- `Q_nonce = θ⁻¹ ≈ 2^37.886` for the layout `(N, h, k) = (90, 10, 1)` without pins:
`2^37.885 < Q_nonce < 2^37.887`. -/
theorem segwit_nopins_Q_nonce :
    thetaNum 90 D10 ^ 1000 * 2 ^ 37885 < (secpQ ^ 10) ^ 1000
    ∧ (secpQ ^ 10) ^ 1000 < thetaNum 90 D10 ^ 1000 * 2 ^ 37887 := by decide +kernel

set_option maxRecDepth 100000 in
/-- `Q_lookup ≈ 2^37.890` for the same layout: `2^37.889 < Q_lookup < 2^37.891`. -/
theorem segwit_nopins_Q_lookup :
    thetaNum 90 D10 ^ 1000 * 2 ^ 37889 < lookupNum 90 D10 ^ 1000
    ∧ lookupNum 90 D10 ^ 1000 < thetaNum 90 D10 ^ 1000 * 2 ^ 37891 := by decide +kernel

set_option maxRecDepth 100000 in
/-- The nine-position variant of the lock without pins (121 commitments):
`Q_nonce ≈ 2^41.221`. -/
theorem segwit_nopins_nine_Q_nonce :
    thetaNum 121 D9 ^ 1000 * 2 ^ 41220 < (secpQ ^ 9) ^ 1000
    ∧ (secpQ ^ 9) ^ 1000 < thetaNum 121 D9 ^ 1000 * 2 ^ 41222 := by decide +kernel

/-- `p_56 - p_55 = (255/256) · 2^225 / q ≈ (255/256) · 2^-31` (Appendix E). -/
theorem honest_probability_56 : 4 * (Lmax 28 - Lmax 27) * 256 = 255 * 2 ^ 225 := by
  decide +kernel

/-! ### The packing condition (Section 5.2.1) -/

/-- "The displayed parameters satisfy the sufficient packing condition `4 N (L + 1) < q`":
checked here for the largest threshold `L = L_31` and `N = 90` or `N = 121`, the list sizes of
the lock without pins (`4 · 121 · 2^247 < q`). The condition is monotone in `N` and `L`, so it
holds for every shorter list and smaller threshold. -/
theorem packing_condition :
    4 * 90 * (Lmax 31 + 1) < secpQ ∧ 4 * 121 * (Lmax 31 + 1) < secpQ
    ∧ 4 * 121 * (Lmax 31 + 1) = 4 * 121 * 2 ^ 247 := by decide +kernel

end PQSB
