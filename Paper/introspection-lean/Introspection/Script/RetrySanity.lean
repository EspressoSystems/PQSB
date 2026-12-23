import Introspection.Script.Toy
import Introspection.Script.RetryComposition

/-! Independently checkable finite-cap sanity fixture for `Introspection.Script.RetryComposition`.

    Built on `Introspection.Script.Toy.toy` (`W = Bool`, `search` succeeds iff `w = true`,
    `α = 1/2`, `Γ = 1`, fresh-round success probability `θ = 1/2 > 0`), with `M = Bool` and
    `R = Bool`. Nothing here is used by the main theorems; these checks verify that:
    1. Finite-cap execution behaves as specified at cap `T = 1` (success and timeout) and
       cap `T = 2` (early stop on round 0, retry recovery on round 1, and full timeout).
    2. An adversary can continue after timeout (`⊥ = none`) and either win or lose depending
       on the challenge table.
    3. `unforgeable_uniform` and `unforgeable_expected` instantiate with strictly positive
       `θ = 1/2 > 0`, giving explicit timeout decay `(1/2)^T` and a strictly finite (`< ⊤`)
       right-hand side (confirming non-vacuity when `0 < θ`, in contrast to `θ = 0`). -/
namespace Introspection.Script.RetrySanity
open OracleComp OracleSpec Malleable Toy
open scoped ENNReal

/-! ## 1. Executable finite-cap semantics: cap 1, retry, and timeout -/

/-- Cap `T = 1`, round 0 succeeds: returns `some (ρs 0, ())`. -/
theorem cap1_sign_success :
    toy.sign (fun _ => ()) (fun (_ : Bool × Bool) => true) () true ![false] =
      some (false, ()) := by
  decide

/-- Cap `T = 1`, round 0 fails: times out with `none` (`⊥`). -/
theorem cap1_sign_timeout :
    toy.sign (fun _ => ()) (fun (_ : Bool × Bool) => false) () true ![false] = none := by
  decide

/-- Cap `T = 1`: `idealStopIdx` is `0` whether round 0 succeeds or times out. -/
theorem cap1_stop_success : toy.idealStopIdx (fun _ => ()) () ![true] = 0 := by
  simp [Construction.idealStopIdx, Introspection.Retry.stopIndex]

theorem cap1_stop_timeout : toy.idealStopIdx (fun _ => ()) () ![false] = 0 := by
  simp [Construction.idealStopIdx, Introspection.Retry.stopIndex]

/-- Cap `T = 2`, round 0 fails and round 1 succeeds: replies with round 1's nonce `true`. -/
theorem cap2_sign_retry_second :
    toy.sign (fun _ => ()) (fun p : Bool × Bool => p.2) () true ![false, true] =
      some (true, ()) := by
  decide

theorem cap2_stop_retry_second :
    toy.idealStopIdx (fun _ => ()) () ![false, true] = (1 : Fin 2) := by
  simp [Construction.idealStopIdx, Introspection.Retry.stopIndex, toy]

/-- Cap `T = 2`, round 0 succeeds: stops at round 0 without advancing to round 1. -/
theorem cap2_sign_early_stop :
    toy.sign (fun _ => ()) (fun (_ : Bool × Bool) => true) () true ![false, true] =
      some (false, ()) := by
  decide

theorem cap2_stop_early_stop :
    toy.idealStopIdx (fun _ => ()) () ![true, true] = (0 : Fin 2) := by
  simp [Construction.idealStopIdx, Introspection.Retry.stopIndex, toy]

/-- Cap `T = 2`, both rounds fail: times out with `none` (`⊥`), stopping at final index `1`. -/
theorem cap2_sign_timeout :
    toy.sign (fun _ => ()) (fun (_ : Bool × Bool) => false) () true ![false, true] = none := by
  decide

theorem cap2_stop_timeout :
    toy.idealStopIdx (fun _ => ()) () ![false, false] = (1 : Fin 2) := by
  simp [Construction.idealStopIdx, Introspection.Retry.stopIndex, toy]

/-! ## 2. Post-timeout continuation in the real game -/

/-- A client that requests a signature on `true`; if signing times out (`none`), it continues
    and outputs a forgery attempt on the fresh message `false`. -/
def afterTimeout : Tree Unit Unit Bool Bool Bool Unit :=
  .done (.request true fun r =>
    .done (if r.isNone then (false, false, ()) else (true, false, ())))

/-- On cap `T = 1`, signing `true` times out (`none`), and `afterTimeout` still wins when the
    fresh message's puzzle challenge passes (`chal (false, false) = true`). -/
theorem cap1_timeout_can_win :
    toy.wins (fun _ => ()) (fun p : Bool × Bool => !p.1) () ![false] afterTimeout := by
  unfold Construction.wins
  simp [afterTimeout, Strategy.run, Construction.sign, Construction.rounds, Construction.verify,
    toy, base]

/-- On cap `T = 2`, both signing rounds fail (`none`), and `afterTimeout` still wins when the
    fresh message's puzzle challenge passes. -/
theorem cap2_timeout_can_win :
    toy.wins (fun _ => ()) (fun p : Bool × Bool => !p.1) () ![false, true] afterTimeout := by
  unfold Construction.wins
  simp [afterTimeout, Strategy.run, Construction.sign, Construction.rounds, Construction.verify,
    toy, base]

/-- On cap `T = 1`, `afterTimeout` loses when the puzzle fails everywhere. -/
theorem cap1_timeout_can_lose :
    ¬ toy.wins (fun _ => ()) (fun (_ : Bool × Bool) => false) () ![false] afterTimeout := by
  unfold Construction.wins
  simp [afterTimeout, Strategy.run, Construction.sign, Construction.rounds, Construction.verify,
    toy, base]

/-! ## 3. Non-vacuous finite uniform bound with strictly positive `θ = 1/2 > 0` -/

/-- Fresh-round success probability of `Toy.toy` is exactly `1/2 > 0`. -/
theorem toy_roundSuccess_eq_half (H : Unit → Unit) (k : Unit) :
    Pr{let w ← $ᵗ Bool}[(toy.search H k w).isSome] = (2 : ℝ≥0∞)⁻¹ := by
  have h := SampleableType.prEvent_uniformSample_eq_singleton true
  rw [Fintype.card_bool, show ((2 : ℕ) : ℝ≥0∞) = 2 from rfl] at h
  rw [← h]
  refine prEvent_congr _ _ _ fun w => ?_
  cases w <;> simp [toy]

theorem toy_roundSuccess_ge_half :
    ∀ (H : Unit → Unit), ∀ k ∈ support (toy.base.keygen H),
      (2 : ℝ≥0∞)⁻¹ ≤ Pr{let w ← $ᵗ Bool}[(toy.search H k w).isSome] := by
  intro H k _
  exact (toy_roundSuccess_eq_half H k).ge

theorem one_sub_half : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
  refine ENNReal.sub_eq_of_eq_add (by simp) ?_
  rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

/-- `unforgeable_uniform` instantiated on `Toy.toy` for every finite cap `T ≥ 1`, with
    strictly positive `θ = 1/2`: timeout decay is `(1/2)^T` and the nonce term is
    `(2 * Qc + 4) / |R|`. -/
theorem toy_unforgeable_uniform {M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType R] (T Qc : Nat) (hT : 0 < T)
    (adv : Adversary Unit Unit Unit M R Bool Unit)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc) :
    toy.advantage T adv ≤
      1 * Malleable.advantage toy.base (toy.simReduction sim adv) +
      ((2 : ℝ≥0∞)⁻¹) ^ T * Malleable.advantage toy.base (toy.botReduction adv) +
      ((Qc : ℝ≥0∞) * 2 + 4) / Fintype.card R + (Qc + 1) * (2 : ℝ≥0∞)⁻¹ := by
  have h := toy.unforgeable_uniform sim (2 : ℝ≥0∞)⁻¹ 1 (2 : ℝ≥0∞)⁻¹
    forgerBound simulatable toy_roundSuccess_ge_half T Qc hT adv hadv
  rw [one_sub_half, inv_inv] at h
  simpa [show (2 : ℝ≥0∞) * 2 = 4 by norm_num] using h

/-- Concrete cap `T = 1` specialization on `Toy.toy` (`θ = 1/2`), keeping the `(1/2)` factor on
    the timeout adversary `B₂`. -/
theorem toy_unforgeable_cap1 {M R : Type} [Fintype M] [Fintype R] [DecidableEq M]
    [DecidableEq R] [SampleableType R] (Qc : Nat)
    (adv : Adversary Unit Unit Unit M R Bool Unit)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc) :
    toy.advantage 1 adv ≤
      1 * Malleable.advantage toy.base (toy.simReduction sim adv) +
      (2 : ℝ≥0∞)⁻¹ * Malleable.advantage toy.base (toy.botReduction adv) +
      ((Qc : ℝ≥0∞) * 2 + 4) / Fintype.card R + (Qc + 1) * (2 : ℝ≥0∞)⁻¹ := by
  simpa only [pow_one] using toy_unforgeable_uniform 1 Qc Nat.one_pos adv hadv

/-- Non-vacuity witness: because `θ = 1/2 > 0` and `R` is nonempty, the uniform upper bound
    in `toy_unforgeable_uniform` is strictly finite (`< ⊤`) for every `T` and `Qc`. -/
theorem toy_uniform_bound_lt_top {M R : Type} [Fintype M] [Fintype R] [Nonempty R]
    [DecidableEq M] [DecidableEq R] [SampleableType R] (T Qc : Nat)
    (adv : Adversary Unit Unit Unit M R Bool Unit) :
    1 * Malleable.advantage toy.base (toy.simReduction sim adv) +
      ((2 : ℝ≥0∞)⁻¹) ^ T * Malleable.advantage toy.base (toy.botReduction adv) +
      ((Qc : ℝ≥0∞) * 2 + 4) / Fintype.card R + (Qc + 1) * (2 : ℝ≥0∞)⁻¹ < ⊤ := by
  have hcard0 : (Fintype.card R : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hsim : Malleable.advantage toy.base (toy.simReduction sim adv) < ⊤ :=
    (prEvent_le_one _).trans_lt ENNReal.one_lt_top
  have hbot : Malleable.advantage toy.base (toy.botReduction adv) < ⊤ :=
    (prEvent_le_one _).trans_lt ENNReal.one_lt_top
  have hhalf : (2 : ℝ≥0∞)⁻¹ < ⊤ := by simp
  have hpow : ((2 : ℝ≥0∞)⁻¹) ^ T < ⊤ := ENNReal.pow_lt_top hhalf
  have hnonce : ((Qc : ℝ≥0∞) * 2 + 4) / Fintype.card R < ⊤ :=
    ENNReal.div_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (ENNReal.natCast_lt_top Qc) (by norm_num),
        by norm_num⟩).ne hcard0
  have hvar : ((Qc : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ < ⊤ :=
    ENNReal.mul_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top Qc, ENNReal.one_lt_top⟩) hhalf
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top ENNReal.one_lt_top hsim, ENNReal.mul_lt_top hpow hbot⟩,
        hnonce⟩,
      hvar⟩

end Introspection.Script.RetrySanity
