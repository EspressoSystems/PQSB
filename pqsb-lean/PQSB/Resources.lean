/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Arithmetic behind resource counts: script bytes, counted operations, witness sizes, fees, and
subset counts. For PQSB-legacy these are the numbers of Appendix C, Section 8.2, and
Appendix E. For PQSB-segwit they are the numbers of an earlier lock without pins, with 90
commitments and ten positions, and of its variant with 121 commitments and nine positions. Those
numbers are not in the paper. These are plain integer identities, checked by evaluation. They
confirm the sums and formulas, not the Script layouts they describe.
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace PQSB

/-! ### The PQSB-segwit lock without pins, `N = 90`, `h = 10` (not in the paper) -/

/-- Script bytes: 90 commitment pushes, ten selections, 40 `OP_2DROP`, ten ECDSA blocks, and the
ordinary public key with the final check. -/
theorem segwit_nopins_bytes : 90 * 21 + 10 * 9 + 40 + 10 * 15 + 35 = 2205 := by norm_num

/-- Counted operations: exactly the 201-operation allowance. -/
theorem segwit_nopins_ops : 10 * 5 + 40 + 10 * 11 + 1 = 201 := by norm_num

/-- Without pins the operation count is `16h + ⌈(N-h)/2⌉ + 1` (Section 7.3).
Within the 201-operation budget it allows at most `N = 90` at `h = 10`, the layout of the earlier
lock, and at most `N = 121` at `h = 9`. The paper states the second fact only. -/
theorem segwit_nopins_max_commitments (N : ℕ) :
    (10 ≤ N → (16 * 10 + (N - 10 + 1) / 2 + 1 ≤ 201 ↔ N ≤ 90))
    ∧ (9 ≤ N → (16 * 9 + (N - 9 + 1) / 2 + 1 ≤ 201 ↔ N ≤ 121)) := by
  constructor <;> intro _ <;> omega

/-- Witness of the lock without pins: the ten groups use 1906 bytes, the whole witness at most
4188, and the spend has weight at most 4690, that is at most 1173 virtual bytes. -/
theorem segwit_nopins_witness :
    4 * 58 + 6 * 59 + 10 * 132 = 1906
    ∧ 1 + 73 + 1906 + (3 + 2205) = 4188
    ∧ 4 * 125 + 2 + 4188 = 4690
    ∧ (4690 + 3) / 4 = 1173 := by norm_num

/-- Relative to a still earlier 88-commitment layout, the success probability of the
90-commitment lock is larger by `(90)_10 / (88)_10 = (90 · 89) / (80 · 79)`. Not in the paper. -/
theorem descFactorial_ratio :
    Nat.descFactorial 90 10 * (80 * 79) = Nat.descFactorial 88 10 * (90 * 89) := by decide +kernel

/-! ### The nine-position variant without pins, `N = 121`, `h = 9` (not in the paper) -/

/-- Selection bytes: 45 opcodes, five two-byte constants and thirteen three-byte constants. -/
theorem segwit_nopins_nine_selection_bytes : 9 * 5 + 5 * 2 + 13 * 3 = 94 := by norm_num

/-- Script bytes of the nine-position variant without pins: 121 commitment pushes, the
selections, 56 `OP_2DROP`, nine ECDSA blocks, and the ordinary public key with the final check. -/
theorem segwit_nopins_nine_bytes : 121 * 21 + 94 + 56 + 9 * 15 + 35 = 2861 := by norm_num

/-- Counted operations of the nine-position variant without pins: the 201-operation allowance. -/
theorem segwit_nopins_nine_ops : 9 * 5 + 56 + 9 * 11 + 1 = 201 := by norm_num

/-- Witness of the nine-position variant without pins: the nine groups use 1714 bytes, the whole
witness at most 4652, and the spend has weight at most 5154, that is at most 1289 virtual
bytes. -/
theorem segwit_nopins_nine_witness :
    57 + 3 * 58 + 5 * 59 + 9 * 132 = 1714
    ∧ 1 + 73 + 1714 + (3 + 2861) = 4652
    ∧ 4 * 125 + 2 + 4652 = 5154
    ∧ (5154 + 3) / 4 = 1289 := by norm_num

/-! ### PQSB-legacy (Appendix C) -/

/-- "With `t₁ + t₂ + t₃ = 12`, the counted-operation total is
`21 + ∑ (22 + 9 t_i) + t₁ = 195 + t₁`" (Appendix C.4). -/
theorem legacy_ops (t1 t2 t3 : ℕ) (h : t1 + t2 + t3 = 12) :
    21 + ((22 + 9 * t1) + (22 + 9 * t2) + (22 + 9 * t3)) + t1 = 195 + t1 := by omega

/-- The initial stack has `21 + 3 ∑ t_i = 57` items (Appendix C.1). -/
theorem legacy_stack_items (t1 t2 t3 : ℕ) (h : t1 + t2 + t3 = 12) :
    21 + 3 * (t1 + t2 + t3) = 57 := by omega

/-- The script size formula `447 + t₁ + 31 K + 21 ∑ N_i` of Appendix C.4. -/
def legacyBytes (t1 K N0 N1 N2 N3 : ℕ) : ℕ := 447 + t1 + 31 * K + 21 * (N0 + N1 + N2 + N3)

/-- Script sizes of the displayed parameter choices (Appendix C.4 and the table of Appendix E):
9,987 (124-bit main), 10,000 (132-bit), 9,995 (140-bit), 10,000 (alternative 132-bit), 6,998 and
4,992 (smaller 124-bit choices; the last is three bytes below the formula). -/
theorem legacy_script_sizes :
    legacyBytes 4 206 30 37 40 43 = 9987
    ∧ legacyBytes 4 222 48 26 26 27 = 10000
    ∧ legacyBytes 3 230 28 29 30 28 = 9995
    ∧ legacyBytes 3 220 30 30 20 50 = 10000
    ∧ legacyBytes 4 157 18 20 21 21 = 6998
    ∧ legacyBytes 4 110 13 13 14 14 - 3 = 4992 := by
  simp [legacyBytes]

/-- The depth constants of Appendix C.2 for the 124-bit main choice, with the values given in
Appendix C.4: `U = 562`, the triples `(a_i, c_i, b_i)` are `(580, 449, 579)`, `(579, 484, 578)`,
`(578, 522, 577)`, and `C = 551`. -/
theorem legacy_depths :
    let K := 206
    let N : ℕ → ℕ := fun i => if i = 0 then 30 else if i = 1 then 37 else if i = 2 then 40 else 43
    let t := 4
    let U := 2 * K + (N 0 + N 1 + N 2 + N 3)
    let G : ℕ → ℕ := fun i => t * (i - 1)
    let H : ℕ → ℕ := fun i => U + 2 + 3 * (i - 1) - G i
    let a : ℕ → ℕ := fun i => H i + 3 * t + 4
    let b : ℕ → ℕ := fun i => H i + 3 * t + 3
    U = 562
    ∧ (a 1, 2 * K + N 1 - G 1 - 0, b 1) = (580, 449, 579)
    ∧ (a 2, 2 * K + (N 1 + N 2) - G 2 - 1, b 2) = (579, 484, 578)
    ∧ (a 3, 2 * K + (N 1 + N 2 + N 3) - G 3 - 2, b 3) = (578, 522, 577)
    ∧ U + 1 - 12 = 551 := by
  decide

/-- "The next boundary `Σ_i`, four places below it, has depth `H_i - t_i + 2 = H_{i+1} - 1`"
(proof of Lemma 2 in Appendix C.3, the layout invariant), with `H_i = U + 2 + 3 (i - 1) - G_i`
and `G_{i+1} = G_i + t_i`. -/
theorem legacy_boundary (U G t i : ℕ) (hi : 1 ≤ i) (hG : G + t ≤ U + 2 + 3 * (i - 1)) :
    (U + 2 + 3 * (i - 1) - G) - t + 2 = (U + 2 + 3 * i - (G + t)) - 1 := by omega

/-- The scriptSig bound and spending size of Appendix C.4: 1,668 bytes and 1,795 vbytes for the
124-bit main choice; 1,666 and 1,793 for the 140-bit choice; and the funding outputs of 9,998 and
10,006 bytes. -/
theorem legacy_scriptsig :
    4 * 61 + 4 * (56 + 1) + 20 * 34 + 12 * 33 + (2 + 15 * 3) + 73 = 1668
    ∧ 1668 + 84 + 43 = 1795
    ∧ 4 * 61 + (2 * (56 + 1) + 2 * (55 + 1)) + 20 * 34 + 12 * 33 + (2 + 15 * 3) + 73 = 1666
    ∧ 1666 + 84 + 43 = 1793
    ∧ 11 + 9987 = 9998 ∧ 11 + 9995 = 10006 := by norm_num

/-- Commitments and peak stack sizes (Appendix C.4): `K + ∑ N_i` commitments and at most
`U + 55` stack items. -/
theorem legacy_commitments :
    206 + (30 + 37 + 40 + 43) = 356 ∧ 562 + 55 = 617
    ∧ 230 + (28 + 29 + 30 + 28) = 345 ∧ (2 * 230 + 115) + 55 = 630 := by norm_num

/-! ### Subset counts of PQSB-legacy (Appendix E) -/

theorem subset_counts_124 :
    Nat.choose 206 4 = 72867865 ∧ Nat.choose 202 4 = 67331650 ∧ Nat.choose 198 4 = 62117055 := by
  decide +kernel

theorem subset_counts_140 :
    Nat.choose 230 3 = 2001460 ∧ Nat.choose 227 4 = 107734200
    ∧ Nat.choose 223 5 = 4392741639 := by
  decide +kernel

/-! ### Fees at 2.3 sat/vbyte, rounded up (Section 8.2) -/

/-- `⌈23 n / 10⌉` satoshis for `n` bytes. In Section 8.2: 99 for the 43-byte P2WSH output, and
for PQSB-legacy 22,996 for 9,998 bytes and 4,129 for 1,795 vbytes. Not in the paper: 2,698 for
the 1,173 vbytes of the lock without pins, and 2,965 for the 1,289 vbytes of its nine-position
variant. -/
theorem fees :
    (23 * 43 + 9) / 10 = 99 ∧ (23 * 1173 + 9) / 10 = 2698 ∧ (23 * 1289 + 9) / 10 = 2965
    ∧ (23 * 9998 + 9) / 10 = 22996 ∧ (23 * 1795 + 9) / 10 = 4129 := by norm_num

end PQSB
