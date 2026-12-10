/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

PQSB-segwit, earlier 91.42-bit single-position-pin layout (`N = 110`, `h = 8`, four pins,
24 arrangements; see Section 8.1 and Appendix G; the current paper's 105-commitment
multi-position pin lock is in `MultiPins.lean`): a lock with eight positions, 110 commitments
and four pins, whose released signatures have 24 arrangements, with short signatures of exact
length 54 at the first position and 59 at the other seven.

The statements are those of `PinsParams.lean` and `PinsResources.lean` for the lock with 79
commitments, evaluated for this layout. As there, `α ≈ 2^(-91.415)` is certified as
`2^(-91.416) < α < 2^(-91.415)`, written without fractions.
-/
module

public import PQSB.PinsParams
public import PQSB.PinsResources

@[expose] public section

set_option exponentiation.threshold 600

-- Primality of the secp256k1 group order is a hypothesis of the model, as in `Params.lean`.
set_option linter.concreteInstances false

namespace PQSB

open Finset

/-! ### The count `W` and the arrangements -/

/-- `N = 110`, `h = 8`, `p = 4` gives
`W = 109·106·103·100·102·101·100·99 = 12137418536760000`. -/
theorem pinWays_segwit91 :
    pinWays 110 8 4 = 109 * 106 * 103 * 100 * 102 * 101 * 100 * 99
    ∧ pinWays 110 8 4 = 12137418536760000 := by
  simp [pinWays, pinChoices, prod_range_succ]

/-- **`W` for the 91.42-bit lock.** Of the sequences of eight gate entries from the pool of 110
commitments, with the first four positions pinned, exactly `12137418536760000` have every pick
and every pin valid. -/
theorem card_picks_segwit91 :
    (univ.filter fun es : Fin 8 → Fin 110 => (picks 110 4 (List.ofFn es)).isSome).card
      = 12137418536760000 := by
  rw [card_picks_isSome]
  exact pinWays_segwit91.2

/-- `W ≈ 2^53.43`: `2^53.43 < W < 2^53.44`. -/
theorem pinWays_segwit91_log :
    2 ^ 5343 < pinWays 110 8 4 ^ 100 ∧ pinWays 110 8 4 ^ 100 < 2 ^ 5344 := by
  rw [pinWays_segwit91.2]
  decide +kernel

/-- A released signature of the 91.42-bit lock has at least `4! = 24` arrangements, and their
number is a multiple of `24`. -/
theorem arrangementCount_segwit91 {es : Fin 8 → Fin 110} {tags : List (Fin 110)}
    (hes : picks 110 4 (List.ofFn es) = some tags) :
    24 ≤ arrangementCount 110 4 8 (univ.image es) tags.toFinset
    ∧ 24 ∣ arrangementCount 110 4 8 (univ.image es) tags.toFinset :=
  ⟨factorial_le_arrangementCount (by norm_num) hes,
    factorial_dvd_arrangementCount (by norm_num) _ _ (card_gates_of_picks hes)
      (disjoint_of_picks hes)⟩

/-! ### The forgery target -/

/-- The 91.42-bit level: length 54 at the first position and 59 at the other seven. -/
def segwitD91 : Fin 8 → ℕ := ![54, 59, 59, 59, 59, 59, 59, 59]

set_option maxRecDepth 100000 in
/-- **The 91.415-bit forgery target** (earlier single-position-pin layout). For 24 arrangements at
these lengths, `2^(-91.416) < α-bound < 2^(-91.415)`. -/
theorem segwit_target_91 :
    arrNum 24 segwitD91 ^ 1000 * 2 ^ 91415 < (secpQ ^ 9) ^ 1000
    ∧ (secpQ ^ 9) ^ 1000 < arrNum 24 segwitD91 ^ 1000 * 2 ^ 91416 := by decide +kernel

set_option maxRecDepth 100000 in
/-- The two terms of the bound: `2^(-91.4151) < 24 ∏ p_i < 2^(-91.4150)` and
`2^(-118.3734) < ∑_i (8)_i (∏_{j<i} p_j) Δ_i < 2^(-118.3733)`. -/
theorem segwit_terms_91 :
    (arrMain 24 segwitD91 ^ 10000 * 2 ^ 914150 < (secpQ ^ 9) ^ 10000
      ∧ (secpQ ^ 9) ^ 10000 < arrMain 24 segwitD91 ^ 10000 * 2 ^ 914151)
    ∧ (arrExc segwitD91 ^ 10000 * 2 ^ 1183733 < (secpQ ^ 9) ^ 10000
      ∧ (secpQ ^ 9) ^ 10000 < arrExc segwitD91 ^ 10000 * 2 ^ 1183734) := by decide +kernel

section Model

variable [Fact secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod secpQ) E]

open scoped Classical in
/-- **The forgery target of PQSB-segwit at the 91.42-bit level.**

The lock has 110 commitments with secrets `s j`, eight positions with exact lengths
`(54, 59, …, 59)`, and four pins. Take any disclosure `(G, Tg)` that leaves at most 24
arrangements. For a uniform digest vector `z_0, …, z_8`, the probability `α` that some
arrangement of the disclosed secrets satisfies the relaxed predicate at all eight positions is
below `2^(-91.415)`: `α^1000 · 2^91415 < 1`. -/
theorem segwit_forgery_91 (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) (s : Fin 110 → ZMod secpQ)
    (y0 y1 : Fin 8 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin 110))
    (hA : arrangementCount 110 4 8 G Tg ≤ 24) :
    (((univ.filter fun z : Fin (8 + 1) → ZMod secpQ =>
        ∃ f : Fin 8 → Fin 110, IsArrangement 110 4 G Tg f ∧
          ∀ i, RelaxedAccepts C (segwitD91 i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 91415 < 1 :=
  pinned_forgery_lt C hr hc segwitD91 (by decide) s y0 y1 G Tg 24 hA 9 rfl 1000 91415
    segwit_target_91.1

end Model

/-! ### The nonce count and the resources -/

set_option maxRecDepth 100000 in
/-- **The nonce count without the signer's filter:** `1 / (W ∏ a_i) ≈ 2^42.614`, certified as
`2^42.614 < 1 / (W ∏ a_i) < 2^42.615`. The paper's `2^42.64` includes the fraction `f` of
candidates with 24 arrangements, which is an estimate and is not part of this statement. -/
theorem segwit_nonce_91 :
    pinThetaNum 110 4 segwitD91 ^ 1000 * 2 ^ 42614 < (secpQ ^ 8) ^ 1000
    ∧ (secpQ ^ 8) ^ 1000 < pinThetaNum 110 4 segwitD91 ^ 1000 * 2 ^ 42615 := by decide +kernel

/-- `N = 110` is the largest list for eight positions and four pins, and the lock then uses
exactly the 201-operation allowance. A spend has `8·5 + 4 + 1 = 45` witness items before the
script and `4·8 + 1 = 33` signature checks. -/
theorem segwit91_resources (N : ℕ) (hN : 12 ≤ N) :
    (pinOps N 8 4 ≤ 201 ↔ N ≤ 110) ∧ pinOps 110 8 4 = 201
    ∧ 8 * 5 + 4 + 1 = 45 ∧ 4 * 8 + 1 = 33 := by
  unfold pinOps
  omega

end PQSB
