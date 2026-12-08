/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Arithmetic behind the resource counts of the earlier single-position-pin PQSB-segwit layout
(`N = 79`, `h = 9`, four pins; see Section 8.1 and Appendix G). The current paper's
105-commitment multi-position pin lock is in `MultiPins.lean`. These are plain integer
identities, checked by evaluation. As in `Resources.lean`, they confirm the sums and formulas,
not the Script layout they describe.
-/
module

public import Mathlib.Tactic.NormNum

@[expose] public section

namespace PQSB

/-! ### PQSB-segwit, `N = 79`, `h = 9`, four pins (Appendix `app:script`) -/

/-- "The count is `16h + 23 + ⌈(N-h-4)/2⌉ + 1`, where 23 operations pay for the pins": 201
counted operations for `N = 79`, `h = 9`. -/
theorem segwit_ops : 16 * 9 + 23 + (79 - 9 - 4 + 1) / 2 + 1 = 201 := by norm_num

/-- "A selection costs 5 counted operations, the first pin 5 and each later pin 6, and a gate
11." The table of Appendix `app:script`: nine selections and four pins use `9·5 + 5 + 3·6 = 68`
operations, the 33 `OP_2DROP` instructions remove the remaining `79 - 9 - 4 = 66` commitments,
the nine gates use `9·11 = 99`, and the total is 201. -/
theorem segwit_ops_table :
    5 + 6 * (4 - 1) = 23
    ∧ 9 * 5 + 23 = 68
    ∧ 79 - 9 - 4 = 66 ∧ (66 + 1) / 2 = 33
    ∧ 9 * 11 = 99
    ∧ 0 + 68 + 33 + 99 + 1 = 201 := by norm_num

/-- The operation count for `N` commitments, `h` positions and `p ≥ 1` pins: 16 per position
(selection and gate), `5 + 6 (p - 1)` for the pins, one `OP_2DROP` or `OP_DROP` for every two
of the `N - h - p` remaining commitments, and the final check. For `p = 4` this is
`16h + 23 + ⌈(N-h-4)/2⌉ + 1`. -/
def pinOps (N h p : ℕ) : ℕ := 16 * h + (5 + 6 * (p - 1)) + (N - h - p + 1) / 2 + 1

theorem pinOps_four (N h : ℕ) : pinOps N h 4 = 16 * h + 23 + (N - h - 4 + 1) / 2 + 1 := rfl

/-- **The largest pool within the 201-operation limit.** For `p ≥ 1` pins and a pool that holds
at least the `h + p` commitments that are taken out, the operation count is at most 201 if and
only if `N ≤ 402 - 31 h - 11 p`. -/
theorem pinOps_le_iff (N h p : ℕ) (hp : 1 ≤ p) (hN : h + p ≤ N) :
    pinOps N h p ≤ 201 ↔ N ≤ 402 - 31 * h - 11 * p := by
  unfold pinOps
  omega

/-- The same condition without truncated subtraction: `N + 31 h + 11 p ≤ 402`. -/
theorem pinOps_le_iff' (N h p : ℕ) (hp : 1 ≤ p) (hN : h + p ≤ N) :
    pinOps N h p ≤ 201 ↔ N + 31 * h + 11 * p ≤ 402 := by
  unfold pinOps
  omega

/-- "So `N = 79` is the largest list for nine positions and four pins": `402 - 31·9 - 11·4 = 79`,
and the lock uses exactly the 201-operation allowance. -/
theorem segwit_max_commitments (N : ℕ) (hN : 13 ≤ N) :
    (pinOps N 9 4 ≤ 201 ↔ N ≤ 79) ∧ pinOps 79 9 4 = 201 := by
  unfold pinOps
  omega

/-- "Without pins it would be `16h + ⌈(N-h)/2⌉ + 1`, which allows `N = 121` at `h = 9`." -/
theorem segwit_no_pins_max (N : ℕ) (hN : 9 ≤ N) :
    16 * 9 + (N - 9 + 1) / 2 + 1 ≤ 201 ↔ N ≤ 121 := by omega

/-- Script bytes (the table of Appendix `app:script`): 79 commitment pushes of 21 bytes, the
selections and pins, 33 `OP_2DROP`, nine ECDSA blocks of 15 bytes, and the ordinary public key
with the final check. -/
theorem segwit_bytes :
    79 * 21 = 1659 ∧ 9 * 15 = 135 ∧ 1659 + 123 + 33 + 135 + 35 = 1985 := by norm_num

/-- "A spend has 50 witness items before the script and 37 signature checks": nine groups of
five items, four tags and the ordinary signature (`m = 5h + 5`); four checks per position and
the final one. -/
theorem segwit_witness_items : 9 * 5 + 4 + 1 = 50 ∧ 5 * 9 + 5 = 50 ∧ 4 * 9 + 1 = 37 := by
  norm_num

/-- **Transaction size** (Appendix `app:script`): the nine witness groups and the four tags use
`55 + 8·59 + 9·132 + 4·33 = 1847` bytes, the witness at most 3,909 bytes, and the spend has
weight at most 4,411, that is at most 1,103 virtual bytes. -/
theorem segwit_witness :
    55 + 8 * 59 + 9 * 132 + 4 * 33 = 1847
    ∧ 1 + 73 + 1847 + (3 + 1985) = 3909
    ∧ 4 * 125 + 2 + 3909 = 4411
    ∧ (4411 + 3) / 4 = 1103 := by norm_num

/-- "The measured spends … have weight 4,238 and 1,060 virtual bytes." -/
theorem segwit_measured_vsize : (4238 + 3) / 4 = 1060 := by norm_num

end PQSB
