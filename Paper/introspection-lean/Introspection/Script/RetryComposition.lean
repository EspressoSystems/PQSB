import Introspection.Script.Main
import Introspection.Script.Queries
import Introspection.Script.Signer
import Introspection.Retry.Uniform

/-! Refined finite-retry composition and stopping-time bounds for Construction 2 (Theorem 2).

    Upstream already formalizes Corollary 1 (`Introspection/Retry/`) and capped-`T` Theorem 2
    (`Introspection/Script/Main.lean`, `Script.Construction.unforgeable`). In `Main.lean`,
    Theorem 2 uses the worst-case cap nonce bound `(Qc * T + T(T - 1)/2) / |R|` and an
    un-decayed all-rounds-fail base advantage `Malleable.advantage c.base B₂`.

    This module adds a refined finite-retry composition layer for Theorem 2 without altering
    any existing declaration:
    1. **Abstract event-union composition helpers (`AbstractRetryModel.compose_total`,
       `AbstractRetryModel.compose`):**
       - `compose_total` is a conditional event-union lemma combining assumed nonce (`ε_ρ`),
         base/hidden-input (`ε_H`), and variant-search (`ε_search`) bounds under explicit
         Step-1 coupling (`couple`) and ideal-win dichotomy (`split`) hypotheses.
       - `compose` is a composition helper specializing `ε_H` to a caller-supplied decomposed
         bound `Γ * (ε_base + ε_hid) + failRate ^ T * ε_bot`.
    2. **Refined stopping-time and cap-independent bounds for `Script.Construction`:**
       - Tightened Step 2 (`rounds_dominated_decay`, `step2_decay`): under a uniform
         fresh-round success lower bound `θ ≤ Pr[w ← W; (c.search H k w).isSome]`, the
         all-rounds-fail term decays exponentially as `(1 - θ) ^ T * Adv_base(B₂)`.
       - Stopping-time Step 1 (`step1_stopped`, `badUpto_bound`, `badUpto_expected_bound`,
         `badUpto_expected_exp`, `badUpto_uniform_bound`): couples real and ideal tables via
         a finite composition of per-round involutions (`seqSwap`), charging nonce events only
         up to the ideal stopping round `T_ρ = idealStopIdx + 1`. This yields the expectation
         nonce term `(Qc * E[T_ρ] + E[T_ρ(T_ρ - 1)] / 2) / |R|` (`unforgeable_expected`) and
         the cap-independent geometric bound `(Qc * θ⁻¹ + θ⁻¹ * θ⁻¹) / |R|`
         (`unforgeable_uniform`) for every finite cap `T ≥ 1`.
       - Explicit-assumption and query-budgeted composition (`retry_compose_assumed`,
         `unforgeable_uniform`, `retry_compose_budgeted`): explicitly takes assumed
         base-signature bounds (directly on `B₁`/`B₂` or universally over query-budgeted
         `Malleable.Adversary`s via `simReduction_within` and `botReduction_within`) and/or
         an assumed nonce bound `ε_ρ`.

    **Dependence assumptions:**
    - `H : X → V`, `chal : M × R → W`, and `ρs : Fin T → R` are mutually independent uniform
      tables/tuples (finite-domain classical random-oracle model).
    - `c.search H k w` depends on `(m, ρ)` solely through `w = chal (m, ρ)` (no hidden
      oracle inputs: `ε_hid = 0` in the `Script.Construction` theorems; nonzero `ε_hid` is
      carried only in the abstract helper `AbstractRetryModel.compose`).
    - Conditional on fixed `(H, k)`, fresh round challenges `ws j` are i.i.d. uniform on `W`.

    **Stopping assumptions and `ℝ≥0∞` vacuity caveat:**
    - The signer is capped at a finite number of rounds (`T + 1` or `T ≥ 1`) and returns
      `none` (`⊥`) if every round fails; the adversary may continue after `none`.
    - `unforgeable_uniform` and `retry_compose_budgeted` (and `badUpto_uniform_bound`,
      `scriptRoundsMean_id_le`, `scriptRoundsMean_sq_le`) give a cap-independent bound for
      every finite cap `T ≥ 1` under a uniform per-round success lower bound `θ`. Because
      bounds live in `ℝ≥0∞` where `0⁻¹ = ⊤`, obtaining a meaningful finite uniform bound
      requires a strictly positive success lower bound (`0 < θ`) and `Fintype.card R > 0`;
      taking `θ = 0` makes the right-hand side `⊤` and yields a vacuous inequality.
    - Passing to the unbounded limit `T → ∞` and instantiating Theorem 2 with a concrete
      PQSB protocol (beyond the toy sanity fixtures in `Script/Toy.lean` and
      `Script/RetrySanity.lean`) remain separate open gaps.

    **Scope / non-claims:**
    This file proves classical, finite-domain probability inequalities in `ℝ≥0∞`. It does
    not prove computational hardness of any hash or curve primitive, does not prove Bitcoin
    Script interpreter soundness, and makes no quantum-security claim. -/
namespace Introspection.Script
open OracleComp OracleSpec Malleable MeasureTheory
open scoped ENNReal

/-! ## 1. Abstract event-union composition helpers -/

/-- An abstract coupled retry experiment on a sample space `Ω`, separating the real winning
    event into a nonce bad event (`nonceBad`), a base-layer / hidden-input break (`baseBad`),
    and a variant puzzle win (`varWin`). -/
structure AbstractRetryModel (Ω : Type) where
  world : ProbComp Ω
  realWin : Ω → Prop
  idealWin : Ω → Prop
  nonceBad : Ω → Prop
  baseBad : Ω → Prop
  varWin : Ω → Prop
  /-- Step 1 coupling assumption: outside `nonceBad`, every real win is an ideal win. -/
  couple : ∀ ω ∈ support world, realWin ω → idealWin ω ∨ nonceBad ω
  /-- Ideal-win dichotomy: every ideal win is either a base-layer / hidden-input break or
      a variant puzzle win on a fresh message. -/
  split : ∀ ω ∈ support world, idealWin ω → baseBad ω ∨ varWin ω

/-- **Abstract event-union composition lemma (total form):** under the explicit coupling and
    dichotomy assumptions of `M`, assumed bounds `ε_ρ` (nonce events), `ε_H` (base-layer and
    hidden-input events), and `ε_search` (variant puzzle search) compose additively. -/
theorem AbstractRetryModel.compose_total {Ω : Type} (M : AbstractRetryModel Ω)
    (ε_H ε_ρ ε_search : ℝ≥0∞)
    (hNonce : Pr{let ω ← M.world}[M.nonceBad ω] ≤ ε_ρ)
    (hBase : Pr{let ω ← M.world}[M.baseBad ω] ≤ ε_H)
    (hSearch : Pr{let ω ← M.world}[M.varWin ω] ≤ ε_search) :
    Pr{let ω ← M.world}[M.realWin ω] ≤ ε_H + ε_ρ + ε_search := by
  calc Pr{let ω ← M.world}[M.realWin ω]
      ≤ Pr{let ω ← M.world}[(M.baseBad ω ∨ M.varWin ω) ∨ M.nonceBad ω] :=
        prEvent_mono_of_support _ _ _ fun ω hω hw =>
          (M.couple ω hω hw).imp (M.split ω hω) id
    _ ≤ (Pr{let ω ← M.world}[M.baseBad ω] + Pr{let ω ← M.world}[M.varWin ω]) +
          Pr{let ω ← M.world}[M.nonceBad ω] :=
        (prEvent_or_le _ _ _).trans (add_le_add (prEvent_or_le _ _ _) le_rfl)
    _ ≤ (ε_H + ε_search) + ε_ρ := by gcongr
    _ = ε_H + ε_ρ + ε_search := by ring

/-- **Abstract retry-composition helper (decomposed form):** specializes `compose_total` to a
    caller-assumed decomposed base bound `Γ * (ε_base + ε_hid) + failRate ^ T * ε_bot`,
    keeping simulation loss `Γ`, base-signature bound `ε_base`, hidden-input bound `ε_hid`,
    finite-cap timeout decay `failRate ^ T * ε_bot`, nonce bound `ε_ρ`, and variant-search
    bound `ε_search` syntactically explicit. This helper assumes its component bounds and
    does not establish hardness or quantum security. -/
theorem AbstractRetryModel.compose {Ω : Type} (M : AbstractRetryModel Ω)
    (Γ ε_base ε_hid ε_bot failRate ε_ρ ε_search : ℝ≥0∞) (T : Nat)
    (hNonce : Pr{let ω ← M.world}[M.nonceBad ω] ≤ ε_ρ)
    (hBase : Pr{let ω ← M.world}[M.baseBad ω] ≤
      Γ * (ε_base + ε_hid) + failRate ^ T * ε_bot)
    (hSearch : Pr{let ω ← M.world}[M.varWin ω] ≤ ε_search) :
    Pr{let ω ← M.world}[M.realWin ω] ≤
      Γ * (ε_base + ε_hid) + failRate ^ T * ε_bot + ε_ρ + ε_search :=
  M.compose_total (Γ * (ε_base + ε_hid) + failRate ^ T * ε_bot) ε_ρ ε_search hNonce hBase hSearch

/-! ## 2. Probability helpers -/

theorem prEvent_bind_le_combo_scaled_all {m : Type → Type} [Monad m] [LawfulMonad m]
    [EvalDistSemantics m] [LawfulEvalDistSemantics m] {α : Type} (mx : m α)
    (f g₁ g₂ : α → m Prop) (Γ δ ε : ℝ≥0∞)
    (h : ∀ a, prEvent (f a) ≤ Γ * prEvent (g₁ a) + δ * prEvent (g₂ a) + ε) :
    prEvent (mx >>= f) ≤ Γ * prEvent (mx >>= g₁) + δ * prEvent (mx >>= g₂) + ε := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete, prEvent_bind_of_discrete]
  calc
    _ ≤ ∫⁻ a, (Γ * prEvent (g₁ a) + δ * prEvent (g₂ a) + ε) ∂𝒟[mx] := lintegral_mono h
    _ = Γ * ∫⁻ a, prEvent (g₁ a) ∂𝒟[mx] + δ * ∫⁻ a, prEvent (g₂ a) ∂𝒟[mx] +
        ε * 𝒟[mx] Set.univ := by
      rw [lintegral_add_right _ measurable_const, lintegral_add_right _ Measurable.of_discrete,
        lintegral_const_mul _ Measurable.of_discrete, lintegral_const_mul _ Measurable.of_discrete,
        lintegral_const]
    _ ≤ _ := by
      gcongr
      exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)

/-- A bound of the form `Γ * p₁ + δ * p₂ + ε` on every continuation in the support survives
    a common draw. -/
theorem prEvent_bind_le_combo_scaled {α : Type} (mx : ProbComp α) (f g₁ g₂ : α → ProbComp Prop)
    (Γ δ ε : ℝ≥0∞)
    (h : ∀ a ∈ support mx, prEvent (f a) ≤ Γ * prEvent (g₁ a) + δ * prEvent (g₂ a) + ε) :
    prEvent (mx >>= f) ≤ Γ * prEvent (mx >>= g₁) + δ * prEvent (mx >>= g₂) + ε := by
  rw [bind_eq_attach_bind mx f, bind_eq_attach_bind mx g₁, bind_eq_attach_bind mx g₂]
  exact prEvent_bind_le_combo_scaled_all _ _ _ _ _ _ _ fun a => h a.1 a.2

/-- Independent uniform draws: the prefix before `i` all satisfy `P` with probability at most
    `p ^ i`, where `p` bounds `Pr[P]` for a single draw. -/
theorem uniformFin_prefix_le {A : Type} [SampleableType A] (P : A → Prop) (p : ℝ≥0∞)
    (hp : Pr{let a ← $ᵗ A}[P a] ≤ p) : ∀ {n : Nat} (i : Fin n),
    Pr{let v ← $ᵗ (Fin n → A)}[∀ i' : Fin n, i' < i → P (v i')] ≤ p ^ (i : Nat) := by
  intro n
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    intro i
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, pow_zero]
      exact prEvent_le_one _
    | succ i =>
      rw [prEvent_uniformSample_finCons]
      calc
        _ ≤ Pr{let x ← $ᵗ A; let w ← $ᵗ (Fin n → A)}[P x ∧ ∀ i' : Fin n, i' < i → P (w i')] := by
          refine prEvent_bind_mono' _ _ _ fun x _ => prEvent_mono _ _ _ fun w hw => ?_
          exact ⟨by simpa using hw 0 (Fin.succ_pos i),
            fun i' hi' => by simpa using hw i'.succ (Fin.succ_lt_succ_iff.mpr hi')⟩
        _ = Pr{let x ← $ᵗ A}[P x] *
              Pr{let w ← $ᵗ (Fin n → A)}[∀ i' : Fin n, i' < i → P (w i')] :=
          prEvent_bind_bind_and _ _ _ _
        _ ≤ p * p ^ (i : Nat) := mul_le_mul' hp (ih i)
        _ = p ^ ((i.succ : Fin (n + 1)) : Nat) := by rw [Fin.val_succ, pow_succ']

/-! ## 3. Tightened Step 2 with exponential timeout decay `(1 - θ)^T` -/

namespace Construction
variable {X V K P N S M R W G : Type} {t T : Nat}
variable (c : Construction X V K P N S t W G)

/-- Tightened `rounds_dominated`: when each fresh round succeeds with probability at least
    `θ`, the all-rounds-fail penalty `ι` is multiplied by `(1 - θ) ^ n`. Taking `θ = 0`
    recovers `rounds_dominated`. -/
theorem rounds_dominated_decay [SampleableType W] [SampleableType R]
    (sim : Simulator X V P N S t G W) (Γ θ : ℝ≥0∞) (hΓ : c.Simulatable sim Γ)
    (H : X → V) (k : K)
    (hθ : θ ≤ Pr{let w ← $ᵗ W}[(c.search H k w).isSome])
    (E : Option (R × G × W) → Prop) (ι : ℝ≥0∞) (hι : E none → 1 ≤ ι) (n : Nat) :
    Pr{let rs ← $ᵗ (Fin n → R × W)}[E (c.rounds H k (List.ofFn rs))] ≤
      Γ * Pr{let ρ ← $ᵗ R; let s ← sim (c.base.pk k)}[
        ∃ o ∈ c.simOut H k s, E (some (ρ, o.1, o.2))] + (1 - θ) ^ n * ι := by
  set P₁ := Pr{let ρ ← $ᵗ R; let s ← sim (c.base.pk k)}[
        ∃ o ∈ c.simOut H k s, E (some (ρ, o.1, o.2))] with hP₁
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
    by_cases hE : E none
    · exact (prEvent_le_one _).trans ((hι hE).trans le_add_self)
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun rs h => hE ?_) zero_le
      simpa [rounds] using h
  | succ n ih =>
    set θr := Pr{let w ← $ᵗ W}[(c.search H k w).isSome] with hθr
    set θ' := Pr{let w ← $ᵗ W}[¬ (c.search H k w).isSome] with hθ'
    have hsum : θr + θ' ≤ 1 := by
      rw [hθr, hθ', prEvent_add_prEvent_not_eq_prEvent_true]
      exact prEvent_le_one _
    have hfail : θ' ≤ 1 - θ := by
      rw [hθ', prEvent_not_eq_one_sub]
      exact tsub_le_tsub_left hθ 1
    let A (x : R × W) : Prop := ∃ g, c.search H k x.2 = some g ∧ E (some (x.1, g, x.2))
    let B (x : R × W) : Prop := ¬ (c.search H k x.2).isSome
    let C (rs : Fin n → R × W) : Prop := E (c.rounds H k (List.ofFn rs))
    have hA : Pr{let x ← $ᵗ (R × W)}[A x] ≤ Γ * θr * P₁ := by
      rw [SampleableType.prEvent_uniformSample_prod, hP₁]
      refine prEvent_bind_le_const_mul _ _ _ _ fun ρ _ => ?_
      exact hΓ.dominates H k {o | E (some (ρ, o.1, o.2))}
    have hB : Pr{let x ← $ᵗ (R × W)}[B x] = θ' := by
      rw [SampleableType.prEvent_uniformSample_prod]
      exact OracleComp.prEvent_bind_const ($ᵗ R : ProbComp R)
        ((fun w => ¬ (c.search H k w).isSome) <$> ($ᵗ W : ProbComp W))
    calc
      _ = Pr{let x ← $ᵗ (R × W); let rs ← $ᵗ (Fin n → R × W)}[
            E (c.rounds H k (List.ofFn (Fin.cons x rs : Fin (n + 1) → R × W)))] :=
        prEvent_uniformSample_finCons _
      _ ≤ Pr{let x ← $ᵗ (R × W); let rs ← $ᵗ (Fin n → R × W)}[A x ∨ (B x ∧ C rs)] := by
        refine prEvent_bind_mono' _ _ _ fun x _ => prEvent_mono _ _ _ fun rs h => ?_
        obtain ⟨ρ, w⟩ := x
        rw [List.ofFn_cons] at h
        cases hs : c.search H k w with
        | none =>
          have e : c.rounds H k ((ρ, w) :: List.ofFn rs) = c.rounds H k (List.ofFn rs) := by
            simp only [rounds, hs]
          rw [e] at h
          exact Or.inr ⟨by simp [B, hs], h⟩
        | some g =>
          have e : c.rounds H k ((ρ, w) :: List.ofFn rs) = some (ρ, g, w) := by
            simp only [rounds, hs]
          rw [e] at h
          exact Or.inl ⟨g, hs, h⟩
      _ ≤ Pr{let x ← $ᵗ (R × W); let rs ← $ᵗ (Fin n → R × W)}[A x] +
          Pr{let x ← $ᵗ (R × W); let rs ← $ᵗ (Fin n → R × W)}[B x ∧ C rs] := by
        have h := prEvent_or_le
          (do let x ← $ᵗ (R × W); let rs ← $ᵗ (Fin n → R × W); pure (x, rs) : ProbComp _)
          (fun z => A z.1) (fun z => B z.1 ∧ C z.2)
        simpa only [prEvent_norm] using h
      _ ≤ Γ * θr * P₁ + θ' * (Γ * P₁ + (1 - θ) ^ n * ι) := by
        refine add_le_add ((pr_drop_le _ _ A).trans hA) ?_
        rw [prEvent_bind_bind_and, hB]
        gcongr
      _ = (θr + θ') * (Γ * P₁) + θ' * ((1 - θ) ^ n * ι) := by ring
      _ ≤ 1 * (Γ * P₁) + (1 - θ) * ((1 - θ) ^ n * ι) := by gcongr
      _ = Γ * P₁ + (1 - θ) ^ (n + 1) * ι := by rw [one_mul, ← mul_assoc, pow_succ']

/-- Step 2 with exponential decay `(1 - θ) ^ T` on the all-rounds-fail base adversary `B₂`. -/
theorem step2_decay [DecidableEq M] [DecidableEq R] [SampleableType W] [SampleableType R]
    (sim : Simulator X V P N S t G W) (Γ θ : ℝ≥0∞) (hΓ : c.Simulatable sim Γ) (H : X → V)
    (k : K) (hθ : θ ≤ Pr{let w ← $ᵗ W}[(c.search H k w).isSome])
    (a : Tree X V M R W G) (chal : M × R → W) (T : Nat) :
    Pr{let rs ← $ᵗ (Fin T → R × W)}[c.badH H chal k a (c.rounds H k (List.ofFn rs))] ≤
      Γ * Pr{let ρ ← $ᵗ R; let s ← sim (c.base.pk k)}[
        Malleable.wins c.base H k (c.simTree chal ρ s a)] +
      (1 - θ) ^ T * prEvent (pure (Malleable.wins c.base H k (c.botTree chal a)) : ProbComp Prop) := by
  classical
  refine (c.rounds_dominated_decay sim Γ θ hΓ H k hθ (c.badH H chal k a)
    (prEvent (pure (Malleable.wins c.base H k (c.botTree chal a)) : ProbComp Prop)) ?_ T).trans ?_
  · intro h
    simp [c.wins_botTree H k chal a h]
  · gcongr
    refine prEvent_bind_mono' _ _ _ fun ρ _ => prEvent_mono_of_support _ _ _ fun s hs h => ?_
    obtain ⟨g, w, hrun⟩ := hΓ.requests H k s hs
    obtain ⟨o, ho, hE⟩ := h
    simp only [simOut, hrun, Option.map_some, Option.mem_def, Option.some.injEq] at ho
    subst ho
    exact c.wins_simTree H k chal ρ s a g w hrun hE

/-! ## 4. Stopping-time Step 1 coupling and expectation / cap-independent nonce bounds -/

/-- The round index at which the ideal signer stops among `T + 1` rounds: the first round
    whose search succeeds, or the final round `T`. The number of executed rounds is
    `T_ρ = idealStopIdx + 1`. -/
def idealStopIdx (H : X → V) (k : K) (ws : Fin (T + 1) → W) : Fin (T + 1) :=
  Introspection.Retry.stopIndex T (fun j => (c.search H k (ws j)).isSome)

theorem idealStopIdx_fail_lt (H : X → V) (k : K) (ws : Fin (T + 1) → W) (i : Fin (T + 1))
    (hi : i < c.idealStopIdx H k ws) : c.search H k (ws i) = none := by
  have h := (Introspection.Retry.stopIndex_spec T
    (fun j => (c.search H k (ws j)).isSome)).1 i hi
  exact Option.not_isSome_iff_eq_none.mp (by simpa using h)

theorem idealStopIdx_stop (H : X → V) (k : K) (ws : Fin (T + 1) → W) :
    (c.search H k (ws (c.idealStopIdx H k ws))).isSome = true ∨
      (c.idealStopIdx H k ws).val + 1 = T + 1 :=
  (Introspection.Retry.stopIndex_spec T (fun j => (c.search H k (ws j)).isSome)).2

theorem rounds_eq_some_of_stop (H : X → V) (k : K) (ρs : Fin (T + 1) → R)
    (ws : Fin (T + 1) → W) (g : G)
    (hg : c.search H k (ws (c.idealStopIdx H k ws)) = some g) :
    c.rounds H k (List.ofFn fun j => (ρs j, ws j)) =
      some (ρs (c.idealStopIdx H k ws), g, ws (c.idealStopIdx H k ws)) :=
  (c.rounds_ofFn_eq_some_iff H k (fun j => (ρs j, ws j)) _ g _).mpr
    ⟨c.idealStopIdx H k ws, rfl, hg, fun i hi => c.idealStopIdx_fail_lt H k ws i hi⟩

theorem rounds_eq_none_of_stop (H : X → V) (k : K) (ρs : Fin (T + 1) → R)
    (ws : Fin (T + 1) → W)
    (hn : c.search H k (ws (c.idealStopIdx H k ws)) = none) :
    c.rounds H k (List.ofFn fun j => (ρs j, ws j)) = none := by
  refine (c.rounds_ofFn_eq_none_iff H k (fun j => (ρs j, ws j))).mpr fun i => ?_
  have hlast : (c.idealStopIdx H k ws).val + 1 = T + 1 := by
    rcases c.idealStopIdx_stop H k ws with hs | hlast
    · simp [hn] at hs
    · exact hlast
  have hle : i ≤ c.idealStopIdx H k ws := by
    change i.val ≤ (c.idealStopIdx H k ws).val
    omega
  rcases lt_or_eq_of_le hle with hlt | rfl
  · exact c.idealStopIdx_fail_lt H k ws i hlt
  · exact hn

theorem sign_eq_pub_rounds_of_agree (H : X → V) (chal' : M × R → W) (k : K) (m : M)
    (ρs : Fin (T + 1) → R) (ws : Fin (T + 1) → W)
    (hagree : ∀ i : Fin (T + 1), i ≤ c.idealStopIdx H k ws → chal' (m, ρs i) = ws i) :
    c.sign H chal' k m ρs = pub (c.rounds H k (List.ofFn fun j => (ρs j, ws j))) := by
  set j₀ := c.idealStopIdx H k ws
  cases hs : c.search H k (ws j₀) with
  | some g =>
    rw [c.rounds_eq_some_of_stop H k ρs ws g hs, pub, Option.map_some]
    refine (c.sign_eq_some_iff H chal' k m ρs (ρs j₀) g).mpr ⟨j₀, rfl, ?_, fun i hi => ?_⟩
    · rw [hagree j₀ le_rfl]; exact hs
    · rw [hagree i (le_of_lt hi)]; exact c.idealStopIdx_fail_lt H k ws i hi
  | none =>
    rw [c.rounds_eq_none_of_stop H k ρs ws hs, pub, Option.map_none]
    refine (c.sign_eq_none_iff H chal' k m ρs).mpr fun i => ?_
    have hlast : j₀.val + 1 = T + 1 := by
      rcases c.idealStopIdx_stop H k ws with h | h
      · change (c.search H k (ws j₀)).isSome = true at h
        rw [hs] at h
        simp at h
      · exact h
    have hle : i ≤ j₀ := by change i.val ≤ j₀.val; omega
    rw [hagree i hle]
    rcases lt_or_eq_of_le hle with hlt | rfl
    · exact c.idealStopIdx_fail_lt H k ws i hlt
    · exact hs

section stopped
variable [DecidableEq M] [DecidableEq R]

/-- Stopping-time nonce bad event: only rounds `j ≤ idealStopIdx H k ws` (those actually
    executed before stopping) are charged for pre-query hits, nonce collisions, or
    post-query hits on failed rounds. -/
def badUpto (H : X → V) (chal : M × R → W) (k : K) (a : Tree X V M R W G)
    (ρs : Fin (T + 1) → R) (ws : Fin (T + 1) → W) : Prop :=
  let j₀ := c.idealStopIdx H k ws
  match a.run H chal with
  | .output _ _ _ => False
  | .request m next =>
    (∃ l ∈ a.labels H chal, ∃ j, j ≤ j₀ ∧ l = (m, ρs j)) ∨
    (∃ i j, i < j ∧ j ≤ j₀ ∧ ρs i = ρs j) ∨
    let r := c.rounds H k (List.ofFn fun j => (ρs j, ws j))
    ∃ l ∈ (next (pub r)).labels H (patch chal m r),
      (∃ j, j ≤ j₀ ∧ l = (m, ρs j)) ∧ ∀ ρ g w, r = some (ρ, g, w) → l ≠ (m, ρ)

/-- Single-round involution: when the pre-queries avoid `(m, ρs i)` for `i ≤ j`, the nonces
    up to `j` are distinct, and every earlier round `i < j` failed on the current table,
    exchange `chal (m, ρs j)` with `ws j`. -/
noncomputable def stepSwap (H : X → V) (k : K) (a : Tree X V M R W G)
    (ρs : Fin (T + 1) → R) (j : Fin (T + 1))
    (x : (M × R → W) × (Fin (T + 1) → W)) : (M × R → W) × (Fin (T + 1) → W) :=
  open Classical in
  match a.run H x.1 with
  | .output _ _ _ => x
  | .request m _ =>
    if (∀ i, i ≤ j → ∀ l ∈ a.labels H x.1, l ≠ (m, ρs i)) ∧
       (∀ i i', i < i' → i' ≤ j → ρs i ≠ ρs i') ∧
       (∀ i, i < j → c.search H k (x.1 (m, ρs i)) = none) then
      (Function.update x.1 (m, ρs j) (x.2 j), Function.update x.2 j (x.1 (m, ρs j)))
    else x

theorem stepSwap_involutive (H : X → V) (k : K) (a : Tree X V M R W G)
    (ρs : Fin (T + 1) → R) (j : Fin (T + 1))
    (x : (M × R → W) × (Fin (T + 1) → W)) :
    c.stepSwap H k a ρs j (c.stepSwap H k a ρs j x) = x := by
  classical
  obtain ⟨chal, ws⟩ := x
  cases hp : a.run H chal with
  | output m ρ g =>
    have e : c.stepSwap H k a ρs j (chal, ws) = (chal, ws) := by simp only [stepSwap, hp]
    rw [e, e]
  | request m next =>
    by_cases hg : (∀ i, i ≤ j → ∀ l ∈ a.labels H chal, l ≠ (m, ρs i)) ∧
        (∀ i i', i < i' → i' ≤ j → ρs i ≠ ρs i') ∧
        (∀ i, i < j → c.search H k (chal (m, ρs i)) = none)
    · have e : c.stepSwap H k a ρs j (chal, ws) =
          (Function.update chal (m, ρs j) (ws j), Function.update ws j (chal (m, ρs j))) := by
        simp only [stepSwap, hp, ite_eq_left hg]
      set chal' := Function.update chal (m, ρs j) (ws j) with hchal'
      set ws' := Function.update ws j (chal (m, ρs j)) with hws'
      have hagree : ∀ l ∈ a.labels H chal, chal' l = chal l := fun l hl =>
        Function.update_of_ne (hg.1 j le_rfl l hl) _ _
      obtain ⟨hrun, hlab⟩ := Strategy.run_congr H chal chal' a hagree
      have hg' : (∀ i, i ≤ j → ∀ l ∈ a.labels H chal', l ≠ (m, ρs i)) ∧
          (∀ i i', i < i' → i' ≤ j → ρs i ≠ ρs i') ∧
          (∀ i, i < j → c.search H k (chal' (m, ρs i)) = none) := by
        refine ⟨by rw [hlab]; exact hg.1, hg.2.1, fun i hi => ?_⟩
        have hne : (m, ρs i) ≠ (m, ρs j) := fun he => hg.2.1 i j hi le_rfl (Prod.mk.inj he).2
        rw [hchal', Function.update_of_ne hne]
        exact hg.2.2 i hi
      have e' : c.stepSwap H k a ρs j (chal', ws') =
          (Function.update chal' (m, ρs j) (ws' j), Function.update ws' j (chal' (m, ρs j))) := by
        simp only [stepSwap, hrun, hp, ite_eq_left hg']
      rw [e, e']
      refine Prod.ext ?_ ?_
      · simp only [hws', Function.update_self, hchal', Function.update_idem, Function.update_eq_self]
      · simp only [hchal', Function.update_self, hws', Function.update_idem, Function.update_eq_self]
    · have e : c.stepSwap H k a ρs j (chal, ws) = (chal, ws) := by
        simp only [stepSwap, hp, ite_eq_right hg]
      rw [e, e]

theorem stepSwap_bijective (H : X → V) (k : K) (a : Tree X V M R W G)
    (ρs : Fin (T + 1) → R) (j : Fin (T + 1)) :
    Function.Bijective (c.stepSwap H k a ρs j) :=
  Function.Involutive.bijective (c.stepSwap_involutive H k a ρs j)

/-- Sequential composition of `stepSwap` across rounds `0, …, n - 1`. -/
noncomputable def seqSwapAux (H : X → V) (k : K) (a : Tree X V M R W G)
    (ρs : Fin (T + 1) → R) : (n : Nat) → n ≤ T + 1 →
    (M × R → W) × (Fin (T + 1) → W) → (M × R → W) × (Fin (T + 1) → W)
  | 0, _, x => x
  | n + 1, hn, x =>
    c.stepSwap H k a ρs ⟨n, hn⟩ (seqSwapAux H k a ρs n (Nat.le_of_succ_le hn) x)

/-- The stopping-time coupling bijection across all `T + 1` rounds. -/
noncomputable def seqSwap (H : X → V) (k : K) (a : Tree X V M R W G)
    (ρs : Fin (T + 1) → R) :
    (M × R → W) × (Fin (T + 1) → W) → (M × R → W) × (Fin (T + 1) → W) :=
  c.seqSwapAux H k a ρs (T + 1) le_rfl

theorem seqSwapAux_bijective (H : X → V) (k : K) (a : Tree X V M R W G)
    (ρs : Fin (T + 1) → R) : ∀ (n : Nat) (hn : n ≤ T + 1),
    Function.Bijective (c.seqSwapAux H k a ρs n hn)
  | 0, _ => Function.bijective_id
  | n + 1, hn => (c.stepSwap_bijective H k a ρs ⟨n, hn⟩).comp
      (seqSwapAux_bijective H k a ρs n (Nat.le_of_succ_le hn))

theorem seqSwap_bijective (H : X → V) (k : K) (a : Tree X V M R W G)
    (ρs : Fin (T + 1) → R) : Function.Bijective (c.seqSwap H k a ρs) :=
  c.seqSwapAux_bijective H k a ρs (T + 1) le_rfl

theorem seqSwapAux_output (H : X → V) (k : K) (a : Tree X V M R W G)
    (ρs : Fin (T + 1) → R) (chal : M × R → W) (ws : Fin (T + 1) → W)
    (m : M) (ρ : R) (g : G) (hp : a.run H chal = .output m ρ g) :
    ∀ (n : Nat) (hn : n ≤ T + 1), c.seqSwapAux H k a ρs n hn (chal, ws) = (chal, ws)
  | 0, _ => rfl
  | n + 1, hn => by
    simp only [seqSwapAux, seqSwapAux_output H k a ρs chal ws m ρ g hp n (Nat.le_of_succ_le hn),
      stepSwap, hp]

/-- Outside pre-query hits and nonce collisions up to `j₀ = idealStopIdx`, `seqSwapAux`
    swaps exactly the executed rounds `i < n` with `i ≤ j₀`, and leaves all later rounds
    and all other labels untouched. -/
theorem seqSwapAux_spec (H : X → V) (k : K) (a : Tree X V M R W G)
    (ρs : Fin (T + 1) → R) (chal : M × R → W) (ws : Fin (T + 1) → W)
    (m : M) (next : Option (R × G) → Strategy X V (M × R) W (M × R × G))
    (hp : a.run H chal = .request m next)
    (hpre : ∀ l ∈ a.labels H chal, ∀ j : Fin (T + 1), j ≤ c.idealStopIdx H k ws → l ≠ (m, ρs j))
    (hdist : ∀ i j : Fin (T + 1), i < j → j ≤ c.idealStopIdx H k ws → ρs i ≠ ρs j) :
    ∀ (n : Nat) (hn : n ≤ T + 1),
      let z := c.seqSwapAux H k a ρs n hn (chal, ws)
      (∀ l, (∀ i : Fin (T + 1), i.val < n → i ≤ c.idealStopIdx H k ws → l ≠ (m, ρs i)) →
        z.1 l = chal l) ∧
      (∀ i : Fin (T + 1), i.val < n → i ≤ c.idealStopIdx H k ws → z.1 (m, ρs i) = ws i) ∧
      (∀ i : Fin (T + 1), n ≤ i.val → z.2 i = ws i) := by
  classical
  set j₀ := c.idealStopIdx H k ws
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨fun l _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun i _ => rfl⟩
  | succ n ih =>
    intro hn
    obtain ⟨hout, hat, hws⟩ := ih (Nat.le_of_succ_le hn)
    set z := c.seqSwapAux H k a ρs n (Nat.le_of_succ_le hn) (chal, ws) with hz
    let j : Fin (T + 1) := ⟨n, hn⟩
    have hagree : ∀ l ∈ a.labels H chal, z.1 l = chal l := fun l hl =>
      hout l fun i _ hij => hpre l hl i hij
    obtain ⟨hrun, hlab⟩ := Strategy.run_congr H chal z.1 a hagree
    by_cases hle : j ≤ j₀
    · have hg : (∀ i, i ≤ j → ∀ l ∈ a.labels H z.1, l ≠ (m, ρs i)) ∧
          (∀ i i', i < i' → i' ≤ j → ρs i ≠ ρs i') ∧
          (∀ i, i < j → c.search H k (z.1 (m, ρs i)) = none) := by
        refine ⟨fun i hij l hl => ?_, fun i i' hlt hi' => hdist i i' hlt (hi'.trans hle),
          fun i hi => ?_⟩
        · rw [hlab] at hl
          exact hpre l hl i (hij.trans hle)
        · have hiLt : i.val < n := hi
          rw [hat i hiLt ((le_of_lt hi).trans hle)]
          exact c.idealStopIdx_fail_lt H k ws i (lt_of_lt_of_le hi hle)
      have hstep : c.seqSwapAux H k a ρs (n + 1) hn (chal, ws) =
          (Function.update z.1 (m, ρs j) (z.2 j), Function.update z.2 j (z.1 (m, ρs j))) := by
        simp only [seqSwapAux, ← hz, stepSwap, hrun, hp]
        exact ite_eq_left hg
      rw [hstep]
      dsimp only
      refine ⟨fun l hl => ?_, fun i hi hij => ?_, fun i hi => ?_⟩
      · have hne : l ≠ (m, ρs j) := hl j (Nat.lt_succ_self n) hle
        rw [Function.update_of_ne hne]
        exact hout l fun i hi' hij => hl i (Nat.lt_succ_of_lt hi') hij
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · have hij' : i < j := hlt
          have hne : (m, ρs i) ≠ (m, ρs j) := fun he =>
            hdist i j hij' hle (Prod.mk.inj he).2
          rw [Function.update_of_ne hne]
          exact hat i hlt hij
        · have hijEq : i = j := Fin.ext heq
          subst hijEq
          rw [Function.update_self, hws j le_rfl]
      · have hne : i ≠ j := fun he => by
          have : i.val = n := congrArg Fin.val he
          omega
        rw [Function.update_of_ne hne]
        exact hws i (Nat.le_of_succ_le hi)
    · have hgt : j₀ < j := lt_of_not_ge hle
      have hj₀Lt : j₀.val < n := hgt
      have hok : c.search H k (ws j₀) ≠ none := by
        rcases c.idealStopIdx_stop H k ws with hs | hlast
        · exact Option.isSome_iff_ne_none.mp hs
        · exfalso
          have : j.val < T + 1 := j.isLt
          have : j₀.val < j.val := hgt
          omega
      have hnotg : ¬ ((∀ i, i ≤ j → ∀ l ∈ a.labels H z.1, l ≠ (m, ρs i)) ∧
          (∀ i i', i < i' → i' ≤ j → ρs i ≠ ρs i') ∧
          (∀ i, i < j → c.search H k (z.1 (m, ρs i)) = none)) := by
        rintro ⟨-, -, hnone⟩
        have := hnone j₀ hgt
        rw [hat j₀ hj₀Lt le_rfl] at this
        exact hok this
      have hstep : c.seqSwapAux H k a ρs (n + 1) hn (chal, ws) = z := by
        simp only [seqSwapAux, ← hz, stepSwap, hrun, hp]
        exact ite_eq_right hnotg
      rw [hstep]
      refine ⟨fun l hl => hout l fun i hi' hij => hl i (Nat.lt_succ_of_lt hi') hij,
        fun i hi hij => hat i (by
          have : i.val ≤ j₀.val := hij
          omega) hij,
        fun i hi => hws i (Nat.le_of_succ_le hi)⟩

/-- Outside `badUpto`, a real win on the coupled table is an ideal win. -/
theorem wins_seqSwap (H : X → V) (k : K) (a : Tree X V M R W G) (ρs : Fin (T + 1) → R)
    (chal : M × R → W) (ws : Fin (T + 1) → W)
    (h : c.wins H (c.seqSwap H k a ρs (chal, ws)).1 k ρs a) :
    c.idealWin H chal k a (c.rounds H k (List.ofFn fun j => (ρs j, ws j))) ∨
      c.badUpto H chal k a ρs ws := by
  by_cases hb : c.badUpto H chal k a ρs ws
  · exact Or.inr hb
  · left
    set j₀ := c.idealStopIdx H k ws
    cases hp : a.run H chal with
    | output m ρ g =>
      have e := c.seqSwapAux_output H k a ρs chal ws m ρ g hp (T + 1) le_rfl
      change c.wins H (c.seqSwapAux H k a ρs (T + 1) le_rfl (chal, ws)).1 k ρs a at h
      rw [e] at h
      unfold wins at h
      unfold idealWin
      simpa only [hp] using h
    | request m next =>
      unfold badUpto at hb
      simp only [hp, not_or, not_exists, not_and] at hb
      have hpre : ∀ l ∈ a.labels H chal, ∀ j : Fin (T + 1), j ≤ j₀ → l ≠ (m, ρs j) :=
        fun l hl j hj he => hb.1 l hl j hj he
      have hdist : ∀ i j : Fin (T + 1), i < j → j ≤ j₀ → ρs i ≠ ρs j :=
        fun i j hij hj he => hb.2.1 i j hij hj he
      obtain ⟨hout, hat, -⟩ := c.seqSwapAux_spec H k a ρs chal ws m next hp hpre hdist (T + 1) le_rfl
      set chal' := (c.seqSwap H k a ρs (chal, ws)).1 with hchal'
      have hout' : ∀ l, (∀ i : Fin (T + 1), i ≤ j₀ → l ≠ (m, ρs i)) → chal' l = chal l :=
        fun l hl => hout l fun i _ hij => hl i hij
      have hat' : ∀ i : Fin (T + 1), i ≤ j₀ → chal' (m, ρs i) = ws i :=
        fun i hij => hat i i.isLt hij
      have hagree : ∀ l ∈ a.labels H chal, chal' l = chal l := fun l hl =>
        hout' l fun i hij => hpre l hl i hij
      obtain ⟨hrun, -⟩ := Strategy.run_congr H chal chal' a hagree
      set r := c.rounds H k (List.ofFn fun j => (ρs j, ws j)) with hr
      have hsign : c.sign H chal' k m ρs = pub r :=
        c.sign_eq_pub_rounds_of_agree H chal' k m ρs ws hat'
      unfold wins at h
      simp only [hrun, hp, hsign] at h
      obtain ⟨hne, hv⟩ := h
      have hpost : ∀ l ∈ (next (pub r)).labels H (patch chal m r), chal' l = patch chal m r l := by
        intro l hl
        by_cases hrange : ∃ i : Fin (T + 1), i ≤ j₀ ∧ l = (m, ρs i)
        · have hex : ∃ ρ g w, r = some (ρ, g, w) ∧ l = (m, ρ) := by
            by_contra hcon
            exact hb.2.2 l hl hrange fun ρ g w hrr hlm => hcon ⟨ρ, g, w, hrr, hlm⟩
          obtain ⟨ρ, g, w, hrr, rfl⟩ := hex
          cases hs : c.search H k (ws j₀) with
          | none =>
            have hnone := c.rounds_eq_none_of_stop H k ρs ws hs
            rw [← hr, hrr] at hnone
            simp at hnone
          | some g' =>
            have hsome := c.rounds_eq_some_of_stop H k ρs ws g' hs
            rw [← hr, hrr] at hsome
            simp only [Option.some.injEq, Prod.mk.injEq] at hsome
            obtain ⟨rfl, rfl, rfl⟩ := hsome
            rw [hat' j₀ le_rfl, hrr]
            simp [patch, j₀]
        · push Not at hrange
          rw [hout' l hrange]
          cases hs : c.search H k (ws j₀) with
          | none =>
            have hnone := c.rounds_eq_none_of_stop H k ρs ws hs
            rw [← hr] at hnone
            rw [hnone]
            rfl
          | some g' =>
            have hsome := c.rounds_eq_some_of_stop H k ρs ws g' hs
            rw [← hr] at hsome
            rw [hsome]
            exact (Function.update_of_ne (hrange j₀ le_rfl) _ _).symm
      obtain ⟨hrun', -⟩ := Strategy.run_congr H (patch chal m r) chal' _ hpost
      rw [hrun'] at hne hv
      unfold idealWin
      simp only [hp]
      refine ⟨hne, ?_⟩
      rw [← hv]
      refine c.verify_congr H _ _ _ _ _ _ ?_
      rw [patch_of_ne chal m r (_, _) hne]
      exact (hout' _ fun i _ he => hne (congrArg Prod.fst he)).symm

/-- Step 1 (stopping-time form): the real game with `T + 1` rounds is bounded by the ideal
    game plus `Pr[badUpto]`, where `badUpto` only inspects rounds up to `idealStopIdx`. -/
theorem step1_stopped [Fintype M] [Fintype R] [SampleableType W] [SampleableType R]
    (H : X → V) (k : K) (a : Tree X V M R W G) (T : Nat) :
    Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin (T + 1) → R)}[c.wins H chal k ρs a] ≤
      Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin (T + 1) → R);
         let ws ← $ᵗ (Fin (T + 1) → W)}[
        c.idealWin H chal k a (c.rounds H k (List.ofFn fun j => (ρs j, ws j)))] +
      Pr{let chal ← $ᵗ (M × R → W); let ws ← $ᵗ (Fin (T + 1) → W);
         let ρs ← $ᵗ (Fin (T + 1) → R)}[c.badUpto H chal k a ρs ws] := by
  calc
    _ = Pr{let ρs ← $ᵗ (Fin (T + 1) → R); let chal ← $ᵗ (M × R → W)}[c.wins H chal k ρs a] :=
      pr_swap _ _ _
    _ = Pr{let ρs ← $ᵗ (Fin (T + 1) → R); let chal ← $ᵗ (M × R → W);
           let ws ← $ᵗ (Fin (T + 1) → W)}[
          c.wins H (c.seqSwap H k a ρs (chal, ws)).1 k ρs a] := by
      refine prEvent_bind_congr' _ _ _ fun ρs => ?_
      have hb : Function.Bijective (Function.uncurry fun (chal : M × R → W)
          (ws : Fin (T + 1) → W) => c.seqSwap H k a ρs (chal, ws)) :=
        c.seqSwap_bijective H k a ρs
      rw [← SampleableType.prEvent_uniformSample_fst (β := Fin (T + 1) → W)
        (fun chal => c.wins H chal k ρs a)]
      exact (SampleableType.prEvent_uniformSample_pair_of_bijective hb
        (fun z => c.wins H z.1 k ρs a)).symm
    _ ≤ Pr{let ρs ← $ᵗ (Fin (T + 1) → R); let chal ← $ᵗ (M × R → W);
           let ws ← $ᵗ (Fin (T + 1) → W)}[
          c.idealWin H chal k a (c.rounds H k (List.ofFn fun j => (ρs j, ws j))) ∨
            c.badUpto H chal k a ρs ws] :=
      prEvent_bind_mono' _ _ _ fun ρs _ => prEvent_bind_mono' _ _ _ fun chal _ =>
        prEvent_mono _ _ _ fun ws h => c.wins_seqSwap H k a ρs chal ws h
    _ ≤ Pr{let ρs ← $ᵗ (Fin (T + 1) → R); let chal ← $ᵗ (M × R → W);
           let ws ← $ᵗ (Fin (T + 1) → W)}[
          c.idealWin H chal k a (c.rounds H k (List.ofFn fun j => (ρs j, ws j)))] +
        Pr{let ρs ← $ᵗ (Fin (T + 1) → R); let chal ← $ᵗ (M × R → W);
           let ws ← $ᵗ (Fin (T + 1) → W)}[c.badUpto H chal k a ρs ws] := by
      have h := prEvent_or_le
        (do
          let ρs ← $ᵗ (Fin (T + 1) → R)
          let chal ← $ᵗ (M × R → W)
          let ws ← $ᵗ (Fin (T + 1) → W)
          pure (ρs, chal, ws) : ProbComp _)
        (fun z => c.idealWin H z.2.1 k a (c.rounds H k (List.ofFn fun j => (z.1 j, z.2.2 j))))
        (fun z => c.badUpto H z.2.1 k a z.1 z.2.2)
      simpa only [prEvent_norm] using h
    _ = _ := by
      rw [pr_swap_first, pr_rotate ($ᵗ (Fin (T + 1) → R)) ($ᵗ (M × R → W)) ($ᵗ (Fin (T + 1) → W))
        fun ρs chal ws => c.badUpto H chal k a ρs ws]

/-- For fixed `H, k, a, chal, ws`, the stopping index `j₀ = idealStopIdx H k ws` is fixed,
    and `badUpto` holds over uniform nonces with probability at most
    `((j₀ + 1) * Qc + C(j₀ + 1, 2)) / |R|`. -/
theorem badUpto_bound [Fintype R] [SampleableType R]
    (H : X → V) (k : K) (a : Tree X V M R W G) (chal : M × R → W)
    (ws : Fin (T + 1) → W) (Qc : Nat) (ha : a.Within Qc) :
    Pr{let ρs ← $ᵗ (Fin (T + 1) → R)}[c.badUpto H chal k a ρs ws] ≤
      let tρ : Nat := (c.idealStopIdx H k ws).val + 1
      ((tρ * Qc : ℝ≥0∞) + ((tρ.choose 2 : Nat) : ℝ≥0∞)) / Fintype.card R := by
  classical
  set j₀ := c.idealStopIdx H k ws with hj₀
  set tρ : Nat := j₀.val + 1 with htρ
  cases hp : a.run H chal with
  | output m ρ g =>
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun ρs h => ?_) zero_le
    unfold badUpto at h
    simp only [hp] at h
  | request m next =>
    obtain ⟨q', hq, hleaf⟩ := Strategy.within_run Move.Within H chal a Qc ha
    rw [hp] at hleaf
    have hpostlen (r : Option (R × G)) (chal' : M × R → W) :
        ((next r).labels H chal').length ≤ q' := by
      obtain ⟨q'', hq'', -⟩ := Strategy.within_run _ H chal' (next r) q' (hleaf r)
      omega
    let E₁ (ρs : Fin (T + 1) → R) : Prop :=
      ∃ j ∈ Finset.Iic j₀, ρs j ∈ (a.labels H chal).map Prod.snd
    let E₂ (ρs : Fin (T + 1) → R) : Prop :=
      ∃ i j : Fin (T + 1), i < j ∧ j ≤ j₀ ∧ ρs i = ρs j
    let E₃ (ρs : Fin (T + 1) → R) : Prop :=
      let r := c.rounds H k (List.ofFn fun j => (ρs j, ws j))
      ∃ l ∈ (next (pub r)).labels H (patch chal m r),
        (∃ j, j ≤ j₀ ∧ l = (m, ρs j)) ∧ ∀ ρ g w, r = some (ρ, g, w) → l ≠ (m, ρ)
    have h₁ : Pr{let ρs ← $ᵗ (Fin (T + 1) → R)}[E₁ ρs] ≤
        (tρ : ℝ≥0∞) * (((a.labels H chal).length : ℕ) / Fintype.card R) := by
      have h := prEvent_exists_finset_le_card_mul (Finset.Iic j₀) ($ᵗ (Fin (T + 1) → R))
        (fun j ρs => ρs j ∈ (a.labels H chal).map Prod.snd)
        (ε := ((a.labels H chal).length : ℕ) / Fintype.card R)
        (fun j _ => nonce_hit j (fun _ => (a.labels H chal).map Prod.snd)
          (fun _ _ => rfl) (a.labels H chal).length (fun _ => by simp))
      simpa only [Fin.card_Iic, htρ] using h
    have h₂ : Pr{let ρs ← $ᵗ (Fin (T + 1) → R)}[E₂ ρs] ≤
        ((tρ.choose 2 : ℕ) : ℝ≥0∞) * ((1 : ℕ) / Fintype.card R) := by
      let pairs := (Finset.Iic j₀).powersetCard 2
      have hcard : pairs.card = tρ.choose 2 := by
        simp [pairs, Finset.card_powersetCard, Fin.card_Iic, htρ]
      rw [← hcard]
      refine le_trans (prEvent_mono _ _
        (fun ρs => ∃ s ∈ pairs, ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ρs i = ρs j) fun ρs h => ?_)
        (prEvent_exists_finset_le_card_mul pairs _ _ fun s hs => ?_)
      · obtain ⟨i, j, hij, hle, he⟩ := h
        exact ⟨{i, j}, Finset.mem_powersetCard.mpr
            ⟨Finset.insert_subset (Finset.mem_Iic.mpr (le_trans (le_of_lt hij) hle))
              (Finset.singleton_subset_iff.mpr (Finset.mem_Iic.mpr hle)),
             Finset.card_pair (ne_of_lt hij)⟩,
          i, by simp, j, by simp, ne_of_lt hij, he⟩
      · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
        refine le_trans (prEvent_mono _ _ (fun ρs => ρs v ∈ [ρs u]) fun ρs h => ?_)
          (nonce_hit v (fun ρs => [ρs u]) (fun ρs x => by simp [Function.update_of_ne huv]) 1
            fun _ => by simp)
        obtain ⟨i, hi, j, hj, hne, he⟩ := h
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · exact absurd rfl hne
        · simp [he]
        · simp [he]
        · exact absurd rfl hne
    have h₃ : Pr{let ρs ← $ᵗ (Fin (T + 1) → R)}[E₃ ρs] ≤
        (tρ : ℝ≥0∞) * ((q' : ℝ≥0∞) / Fintype.card R) := by
      cases hs : c.search H k (ws j₀) with
      | none =>
        have hnone (ρs : Fin (T + 1) → R) :
            c.rounds H k (List.ofFn fun j => (ρs j, ws j)) = none :=
          c.rounds_eq_none_of_stop H k ρs ws hs
        refine le_trans (prEvent_mono _ _
          (fun ρs => ∃ j ∈ Finset.Iic j₀, ρs j ∈ ((next none).labels H chal).map Prod.snd)
          fun ρs h => ?_) ?_
        · simp only [E₃, hnone ρs, pub, patch, Option.map_none] at h
          obtain ⟨l, hl, ⟨j, hj, rfl⟩, -⟩ := h
          exact ⟨j, Finset.mem_Iic.mpr hj, List.mem_map.mpr ⟨_, hl, rfl⟩⟩
        · have h := prEvent_exists_finset_le_card_mul (Finset.Iic j₀) ($ᵗ (Fin (T + 1) → R))
            (fun j ρs => ρs j ∈ ((next none).labels H chal).map Prod.snd)
            (ε := (q' : ℝ≥0∞) / Fintype.card R)
            (fun j _ => nonce_hit j (fun _ => ((next none).labels H chal).map Prod.snd)
              (fun _ _ => rfl) q' (fun _ => by simpa using hpostlen none chal))
          simpa only [Fin.card_Iic, htρ] using h
      | some g =>
        have hsome (ρs : Fin (T + 1) → R) :
            c.rounds H k (List.ofFn fun j => (ρs j, ws j)) = some (ρs j₀, g, ws j₀) :=
          c.rounds_eq_some_of_stop H k ρs ws g hs
        let F (ρs : Fin (T + 1) → R) : List R :=
          ((next (some (ρs j₀, g))).labels H
            (Function.update chal (m, ρs j₀) (ws j₀))).map Prod.snd
        have hstep (j : Fin (T + 1)) (_ : j ∈ Finset.Iic j₀) :
            Pr{let ρs ← $ᵗ (Fin (T + 1) → R)}[j ≠ j₀ ∧ ρs j ∈ F ρs] ≤
              (q' : ℝ≥0∞) / Fintype.card R := by
          by_cases hj : j = j₀
          · exact le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun ρs h => h.1 hj) zero_le
          · refine le_trans (prEvent_mono _ _ _ fun ρs h => h.2) (nonce_hit j F
              (fun ρs u => by simp only [F, Function.update_of_ne (Ne.symm hj)]) q'
              fun ρs => by simpa [F] using hpostlen _ _)
        refine le_trans (prEvent_mono _ _
          (fun ρs => ∃ j ∈ Finset.Iic j₀, j ≠ j₀ ∧ ρs j ∈ F ρs) fun ρs h => ?_) ?_
        · simp only [E₃, hsome ρs, pub, patch, Option.map_some] at h
          obtain ⟨l, hl, ⟨j, hj, rfl⟩, hne⟩ := h
          exact ⟨j, Finset.mem_Iic.mpr hj, fun e => hne _ _ _ rfl (by rw [e]),
            List.mem_map.mpr ⟨_, hl, rfl⟩⟩
        · simpa only [Fin.card_Iic, htρ] using
            prEvent_exists_finset_le_card_mul (Finset.Iic j₀) ($ᵗ (Fin (T + 1) → R))
              (fun j ρs => j ≠ j₀ ∧ ρs j ∈ F ρs) hstep
    calc
      _ ≤ Pr{let ρs ← $ᵗ (Fin (T + 1) → R)}[(E₁ ρs ∨ E₂ ρs) ∨ E₃ ρs] := by
        refine prEvent_mono _ _ _ fun ρs h => ?_
        unfold badUpto at h
        simp only [hp] at h
        rcases h with ⟨l, hl, j, hj, rfl⟩ | h | h
        · exact Or.inl (Or.inl ⟨j, Finset.mem_Iic.mpr hj, List.mem_map.mpr ⟨_, hl, rfl⟩⟩)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      _ ≤ (tρ : ℝ≥0∞) * (((a.labels H chal).length : ℕ) / Fintype.card R) +
          ((tρ.choose 2 : ℕ) : ℝ≥0∞) * ((1 : ℕ) / Fintype.card R) +
          (tρ : ℝ≥0∞) * ((q' : ℝ≥0∞) / Fintype.card R) :=
        (prEvent_or_le _ _ _).trans (add_le_add ((prEvent_or_le _ _ _).trans
          (add_le_add h₁ h₂)) h₃)
      _ = _ := by
        rw [← hq]
        simp only [div_eq_mul_inv]
        push_cast
        ring

end stopped

/-- The expectation `E[f(T_ρ)]` of a function of the number of rounds `T_ρ = idealStopIdx + 1`
    in the ideal fresh-challenge execution of `T + 1` rounds, under fixed `(H, k)`. -/
noncomputable def scriptRoundsMean [SampleableType W] (H : X → V) (k : K) (T : Nat)
    (f : Nat → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ j : Fin (T + 1), Pr{let ws ← $ᵗ (Fin (T + 1) → W)}[c.idealStopIdx H k ws = j] *
    f (j.val + 1)

theorem scriptRoundsMean_split [Fintype R] [SampleableType W] (H : X → V) (k : K) (T Qc : Nat) :
    c.scriptRoundsMean H k T (fun t =>
        ((t * Qc : ℝ≥0∞) + ((t.choose 2 : Nat) : ℝ≥0∞)) / Fintype.card R) =
      (Qc * c.scriptRoundsMean H k T (fun t => (t : ℝ≥0∞)) +
        c.scriptRoundsMean H k T (fun t => (t : ℝ≥0∞) * ((t : ℝ≥0∞) - 1)) / 2) /
          Fintype.card R := by
  unfold scriptRoundsMean
  simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Introspection.Retry.choose_two_cast]
  simp only [div_eq_mul_inv]
  ring

theorem scriptStop_tail [SampleableType W] (H : X → V) (k : K) (θ : ℝ≥0∞)
    (hθ : θ ≤ Pr{let w ← $ᵗ W}[(c.search H k w).isSome]) (T : Nat) (i : Fin (T + 1)) :
    Pr{let ws ← $ᵗ (Fin (T + 1) → W)}[i ≤ c.idealStopIdx H k ws] ≤ (1 - θ) ^ (i : Nat) := by
  have hfail : Pr{let w ← $ᵗ W}[¬ (c.search H k w).isSome] ≤ 1 - θ := by
    rw [prEvent_not_eq_one_sub]
    exact tsub_le_tsub_left hθ 1
  calc Pr{let ws ← $ᵗ (Fin (T + 1) → W)}[i ≤ c.idealStopIdx H k ws]
      ≤ Pr{let ws ← $ᵗ (Fin (T + 1) → W)}[
          ∀ i' : Fin (T + 1), i' < i → ¬ (c.search H k (ws i')).isSome] := by
        refine prEvent_mono _ _ _ fun ws hle i' hi' => ?_
        have hn := c.idealStopIdx_fail_lt H k ws i' (lt_of_lt_of_le hi' hle)
        simp [hn]
    _ ≤ (1 - θ) ^ (i : Nat) := uniformFin_prefix_le _ (1 - θ) hfail i

/-- `E[T_ρ] ≤ 1 / θ` for every finite cap `T + 1`. Requires `0 < θ` for a finite
    non-vacuous bound (at `θ = 0`, `θ⁻¹ = ⊤` in `ℝ≥0∞`). -/
theorem scriptRoundsMean_id_le [SampleableType W] (H : X → V) (k : K) (θ : ℝ≥0∞)
    (hθ : θ ≤ Pr{let w ← $ᵗ W}[(c.search H k w).isSome]) (T : Nat) :
    c.scriptRoundsMean H k T (fun t => (t : ℝ≥0∞)) ≤ θ⁻¹ := by
  have h1 : θ ≤ 1 := hθ.trans (prEvent_le_one _)
  have hrw (j : Fin (T + 1)) :
      (((j : Nat) + 1 : Nat) : ℝ≥0∞) = ∑ i ∈ Finset.Iic j, (1 : ℝ≥0∞) := by
    rw [Finset.sum_const, Fin.card_Iic, nsmul_eq_mul, mul_one]
  unfold scriptRoundsMean
  simp_rw [hrw]
  have htail := Introspection.Retry.tail_sum
    ((c.idealStopIdx H k) <$> ($ᵗ (Fin (T + 1) → W))) (fun _ => (1 : ℝ≥0∞))
  simp only [prEvent_map] at htail
  rw [htail]
  calc
    _ ≤ ∑ i : Fin (T + 1), (1 - θ) ^ (i : Nat) :=
      Finset.sum_le_sum fun i _ => by rw [one_mul]; exact c.scriptStop_tail H k θ hθ T i
    _ ≤ θ⁻¹ := Introspection.Retry.geom_sum_le θ h1 (T + 1)

/-- `E[T_ρ (T_ρ - 1)] ≤ 2 / θ²` for every finite cap `T + 1`. Requires `0 < θ` for a finite
    non-vacuous bound (at `θ = 0`, `θ⁻¹ = ⊤` in `ℝ≥0∞`). -/
theorem scriptRoundsMean_sq_le [SampleableType W] (H : X → V) (k : K) (θ : ℝ≥0∞)
    (hθ : θ ≤ Pr{let w ← $ᵗ W}[(c.search H k w).isSome]) (T : Nat) :
    c.scriptRoundsMean H k T (fun t => (t : ℝ≥0∞) * ((t : ℝ≥0∞) - 1)) ≤
      2 * (θ⁻¹ * θ⁻¹) := by
  by_cases h0 : θ = 0
  · subst h0; simp
  have h1 : θ ≤ 1 := hθ.trans (prEvent_le_one _)
  unfold scriptRoundsMean
  simp_rw [← Introspection.Retry.two_mul_sum_Iic]
  have htail := Introspection.Retry.tail_sum
    ((c.idealStopIdx H k) <$> ($ᵗ (Fin (T + 1) → W))) (fun i => 2 * ((i : Nat) : ℝ≥0∞))
  simp only [prEvent_map] at htail
  rw [htail]
  calc
    _ ≤ ∑ i : Fin (T + 1), 2 * (((i : Nat) : ℝ≥0∞) * (1 - θ) ^ (i : Nat)) :=
      Finset.sum_le_sum fun i _ => by
        rw [mul_assoc]
        exact mul_le_mul_right (mul_le_mul_right (c.scriptStop_tail H k θ hθ T i) _) _
    _ = 2 * ∑ i ∈ Finset.range (T + 1), (i : ℝ≥0∞) * (1 - θ) ^ i := by
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => (i : ℝ≥0∞) * (1 - θ) ^ i) (T + 1)]
    _ ≤ _ := mul_le_mul_right (Introspection.Retry.weighted_geom_le θ h0 h1 (T + 1)) _

/-- Averaging `badUpto_bound` over `ws` gives the stopping-time expectation nonce bound
    `(Qc * E[T_ρ] + E[T_ρ(T_ρ - 1)] / 2) / |R|`. -/
theorem badUpto_expected_bound [DecidableEq M] [DecidableEq R] [Fintype R]
    [SampleableType W] [SampleableType R] (H : X → V) (k : K) (a : Tree X V M R W G)
    (chal : M × R → W) (T Qc : Nat) (ha : a.Within Qc) :
    Pr{let ws ← $ᵗ (Fin (T + 1) → W); let ρs ← $ᵗ (Fin (T + 1) → R)}[
        c.badUpto H chal k a ρs ws] ≤
      (Qc * c.scriptRoundsMean H k T (fun t => (t : ℝ≥0∞)) +
        c.scriptRoundsMean H k T (fun t => (t : ℝ≥0∞) * ((t : ℝ≥0∞) - 1)) / 2) /
          Fintype.card R := by
  classical
  rw [← c.scriptRoundsMean_split H k T Qc]
  unfold scriptRoundsMean
  calc
    _ ≤ Pr{let ws ← $ᵗ (Fin (T + 1) → W); let ρs ← $ᵗ (Fin (T + 1) → R)}[
          ∃ j : Fin (T + 1), c.idealStopIdx H k ws = j ∧ c.badUpto H chal k a ρs ws] :=
      prEvent_bind_mono' _ _ _ fun ws _ => prEvent_mono _ _ _ fun ρs h =>
        ⟨c.idealStopIdx H k ws, rfl, h⟩
    _ ≤ ∑ j : Fin (T + 1), Pr{let ws ← $ᵗ (Fin (T + 1) → W); let ρs ← $ᵗ (Fin (T + 1) → R)}[
          c.idealStopIdx H k ws = j ∧ c.badUpto H chal k a ρs ws] := by
      have h := prEvent_exists_le
        (do let ws ← $ᵗ (Fin (T + 1) → W); let ρs ← $ᵗ (Fin (T + 1) → R); pure (ws, ρs) : ProbComp _)
        (fun j z => c.idealStopIdx H k z.1 = j ∧ c.badUpto H chal k a z.2 z.1)
      simpa only [prEvent_norm] using h
    _ ≤ _ := Finset.sum_le_sum fun j _ => ?_
  have hbound :
      Pr{let z ← (do let ws ← $ᵗ (Fin (T + 1) → W);
                     let ρs ← $ᵗ (Fin (T + 1) → R); pure (ws, ρs))}[
        c.idealStopIdx H k z.1 = j ∧ c.badUpto H chal k a z.2 z.1] ≤
      Pr{let ws ← $ᵗ (Fin (T + 1) → W)}[c.idealStopIdx H k ws = j] *
        ((((j.val + 1 : ℕ) * Qc : ℝ≥0∞) + (((j.val + 1).choose 2 : ℕ) : ℝ≥0∞)) /
          Fintype.card R) := by
    have hrewrite :
        (do let ws ← $ᵗ (Fin (T + 1) → W); let ρs ← $ᵗ (Fin (T + 1) → R); pure (ws, ρs) : ProbComp _) =
          ($ᵗ (Fin (T + 1) → W)) >>= fun ws => (fun ρs => (ws, ρs)) <$> ($ᵗ (Fin (T + 1) → R)) := by
      simp only [map_eq_pure_bind]
    rw [hrewrite]
    refine prEvent_bind_le_prEvent_mul_of_forall_le _ _ (fun ws => c.idealStopIdx H k ws = j)
      (fun (z : (Fin (T + 1) → W) × (Fin (T + 1) → R)) =>
        c.idealStopIdx H k z.1 = j ∧ c.badUpto H chal k a z.2 z.1) ?_ ?_
    · intro ws hws
      simp only [prEvent_map]
      refine (prEvent_mono _ _ _ fun ρs h => h.2).trans ?_
      have h := c.badUpto_bound H k a chal ws Qc ha
      simpa only [hws] using h
    · intro ws hws
      simp only [prEvent_map]
      exact prEvent_eq_zero_of_forall_not _ _ fun ρs h => hws h.1
  simpa only [prEvent_norm] using hbound

/-- Uniform-in-cap nonce bound for `Script.Construction`: under `θ ≤ Pr[round succeeds]`,
    `Pr[badUpto] ≤ (Qc / θ + 1 / θ²) / |R|` for every finite cap `T + 1`. Meaningful finite
    bounds require `0 < θ` and `Fintype.card R > 0`; `θ = 0` yields `⊤` in `ℝ≥0∞`. -/
theorem badUpto_uniform_bound [DecidableEq M] [DecidableEq R] [Fintype R]
    [SampleableType W] [SampleableType R] (H : X → V) (k : K) (a : Tree X V M R W G)
    (chal : M × R → W) (T Qc : Nat) (θ : ℝ≥0∞)
    (hθ : θ ≤ Pr{let w ← $ᵗ W}[(c.search H k w).isSome]) (ha : a.Within Qc) :
    Pr{let ws ← $ᵗ (Fin (T + 1) → W); let ρs ← $ᵗ (Fin (T + 1) → R)}[
        c.badUpto H chal k a ρs ws] ≤
      (Qc * θ⁻¹ + θ⁻¹ * θ⁻¹ : ℝ≥0∞) / Fintype.card R := by
  refine (c.badUpto_expected_bound H k a chal T Qc ha).trans ?_
  refine ENNReal.div_le_div_right (add_le_add
    (mul_le_mul_right (c.scriptRoundsMean_id_le H k θ hθ T) _) ?_) _
  calc
    _ ≤ 2 * (θ⁻¹ * θ⁻¹) / 2 := ENNReal.div_le_div_right (c.scriptRoundsMean_sq_le H k θ hθ T) _
    _ = θ⁻¹ * θ⁻¹ := by
      rw [mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]

/-! ## 5. Composed retry theorems for `Script.Construction` (Theorem 2) -/

section composed
variable [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R]
variable [SampleableType W] [SampleableType R]

/-- Pointwise fixed-`(H, k, a)` composition with stopping-time expectation nonce bound and
    exponential timeout decay `(1 - θ) ^ (T + 1)`. -/
theorem fixed_bound_expected (sim : Simulator X V P N S t G W) (α Γ θ : ℝ≥0∞)
    (hα : c.ForgerBound α) (hΓ : c.Simulatable sim Γ)
    (T Qc : Nat) (H : X → V) (k : K)
    (hθ : θ ≤ Pr{let w ← $ᵗ W}[(c.search H k w).isSome])
    (a : Tree X V M R W G) (ha : a.Within Qc) :
    Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin (T + 1) → R)}[c.wins H chal k ρs a] ≤
      Γ * Pr{let chal ← $ᵗ (M × R → W); let ρ ← $ᵗ R; let s ← sim (c.base.pk k)}[
        Malleable.wins c.base H k (c.simTree chal ρ s a)] +
      (1 - θ) ^ (T + 1) * Pr{let chal ← $ᵗ (M × R → W)}[
        Malleable.wins c.base H k (c.botTree chal a)] +
      ((Qc * c.scriptRoundsMean H k T (fun t => (t : ℝ≥0∞)) +
        c.scriptRoundsMean H k T (fun t => (t : ℝ≥0∞) * ((t : ℝ≥0∞) - 1)) / 2) /
          Fintype.card R + (Qc + 1) * α) := by
  let r (ρs : Fin (T + 1) → R) (ws : Fin (T + 1) → W) : Option (R × G × W) :=
    c.rounds H k (List.ofFn fun j => (ρs j, ws j))
  have h3 :
      Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin (T + 1) → R);
         let ws ← $ᵗ (Fin (T + 1) → W)}[
        c.varWin H chal k a (r ρs ws)] ≤ (Qc + 1) * α := by
    rw [pr_rotate ($ᵗ (M × R → W)) ($ᵗ (Fin (T + 1) → R)) ($ᵗ (Fin (T + 1) → W))
      fun chal ρs ws => c.varWin H chal k a (r ρs ws)]
    exact prEvent_bind_le' _ _ _ fun ρs _ => prEvent_bind_le' _ _ _ fun ws _ =>
      c.step3 α hα H k a Qc ha (r ρs ws) fun ρ g w h => c.rounds_search H k _ ρ g w h
  have h2 :
      Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin (T + 1) → R);
         let ws ← $ᵗ (Fin (T + 1) → W)}[
        c.badH H chal k a (r ρs ws)] ≤
      Γ * Pr{let chal ← $ᵗ (M × R → W); let ρ ← $ᵗ R; let s ← sim (c.base.pk k)}[
        Malleable.wins c.base H k (c.simTree chal ρ s a)] +
      (1 - θ) ^ (T + 1) * Pr{let chal ← $ᵗ (M × R → W)}[
        Malleable.wins c.base H k (c.botTree chal a)] := by
    have hb : Function.Bijective (Function.uncurry fun (ρs : Fin (T + 1) → R)
        (ws : Fin (T + 1) → W) => (fun j => (ρs j, ws j) : Fin (T + 1) → R × W)) :=
      ⟨fun x y h => Prod.ext (funext fun j => (Prod.mk.inj (congrFun h j)).1)
        (funext fun j => (Prod.mk.inj (congrFun h j)).2),
       fun rs => ⟨(fun j => (rs j).1, fun j => (rs j).2), rfl⟩⟩
    have key := prEvent_bind_le_combo_scaled ($ᵗ (M × R → W))
      (fun chal => do
        let ρs ← $ᵗ (Fin (T + 1) → R)
        let ws ← $ᵗ (Fin (T + 1) → W)
        pure (c.badH H chal k a (r ρs ws)))
      (fun chal => do
        let ρ ← $ᵗ R
        let s ← sim (c.base.pk k)
        pure (Malleable.wins c.base H k (c.simTree chal ρ s a)))
      (fun chal => pure (Malleable.wins c.base H k (c.botTree chal a)))
      Γ ((1 - θ) ^ (T + 1)) 0
      (fun chal _ => by
        have h := c.step2_decay sim Γ θ hΓ H k hθ a chal (T + 1)
        rw [← SampleableType.prEvent_uniformSample_pair_of_bijective hb
          (fun rs => c.badH H chal k a (c.rounds H k (List.ofFn rs)))] at h
        simpa only [prEvent_norm, add_zero] using h)
    simpa only [prEvent_norm, add_zero] using key
  have h1 :
      Pr{let chal ← $ᵗ (M × R → W); let ws ← $ᵗ (Fin (T + 1) → W);
         let ρs ← $ᵗ (Fin (T + 1) → R)}[c.badUpto H chal k a ρs ws] ≤
      (Qc * c.scriptRoundsMean H k T (fun t => (t : ℝ≥0∞)) +
        c.scriptRoundsMean H k T (fun t => (t : ℝ≥0∞) * ((t : ℝ≥0∞) - 1)) / 2) /
          Fintype.card R :=
    prEvent_bind_le' _ _ _ fun chal _ => c.badUpto_expected_bound H k a chal T Qc ha
  calc
    _ ≤ Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin (T + 1) → R);
           let ws ← $ᵗ (Fin (T + 1) → W)}[c.idealWin H chal k a (r ρs ws)] +
        Pr{let chal ← $ᵗ (M × R → W); let ws ← $ᵗ (Fin (T + 1) → W);
           let ρs ← $ᵗ (Fin (T + 1) → R)}[c.badUpto H chal k a ρs ws] :=
      c.step1_stopped H k a T
    _ ≤ (Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin (T + 1) → R);
            let ws ← $ᵗ (Fin (T + 1) → W)}[c.badH H chal k a (r ρs ws)] +
         Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin (T + 1) → R);
            let ws ← $ᵗ (Fin (T + 1) → W)}[c.varWin H chal k a (r ρs ws)]) +
        Pr{let chal ← $ᵗ (M × R → W); let ws ← $ᵗ (Fin (T + 1) → W);
           let ρs ← $ᵗ (Fin (T + 1) → R)}[c.badUpto H chal k a ρs ws] := by
      gcongr
      have h := prEvent_or_le
        (do
          let chal ← $ᵗ (M × R → W)
          let ρs ← $ᵗ (Fin (T + 1) → R)
          let ws ← $ᵗ (Fin (T + 1) → W)
          pure (chal, ρs, ws) : ProbComp _)
        (fun z => c.badH H z.1 k a (r z.2.1 z.2.2))
        (fun z => c.varWin H z.1 k a (r z.2.1 z.2.2))
      refine le_trans ?_ (by simpa only [prEvent_norm] using h)
      exact prEvent_bind_mono' _ _ _ fun chal _ => prEvent_bind_mono' _ _ _ fun ρs _ =>
        prEvent_mono _ _ _ fun ws hw => c.idealWin_cover H chal k a _ hw
    _ ≤ (Γ * Pr{let chal ← $ᵗ (M × R → W); let ρ ← $ᵗ R; let s ← sim (c.base.pk k)}[
          Malleable.wins c.base H k (c.simTree chal ρ s a)] +
        (1 - θ) ^ (T + 1) * Pr{let chal ← $ᵗ (M × R → W)}[
          Malleable.wins c.base H k (c.botTree chal a)] + (Qc + 1) * α) +
        (Qc * c.scriptRoundsMean H k T (fun t => (t : ℝ≥0∞)) +
          c.scriptRoundsMean H k T (fun t => (t : ℝ≥0∞) * ((t : ℝ≥0∞) - 1)) / 2) /
            Fintype.card R := by
      gcongr
    _ = _ := by ring

/-- Pointwise fixed-`(H, k, a)` composition with cap-independent geometric nonce bound
    `(Qc / θ + 1 / θ²) / |R|` and exponential timeout decay `(1 - θ) ^ (T + 1)`. -/
theorem fixed_bound_uniform (sim : Simulator X V P N S t G W) (α Γ θ : ℝ≥0∞)
    (hα : c.ForgerBound α) (hΓ : c.Simulatable sim Γ)
    (T Qc : Nat) (H : X → V) (k : K)
    (hθ : θ ≤ Pr{let w ← $ᵗ W}[(c.search H k w).isSome])
    (a : Tree X V M R W G) (ha : a.Within Qc) :
    Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin (T + 1) → R)}[c.wins H chal k ρs a] ≤
      Γ * Pr{let chal ← $ᵗ (M × R → W); let ρ ← $ᵗ R; let s ← sim (c.base.pk k)}[
        Malleable.wins c.base H k (c.simTree chal ρ s a)] +
      (1 - θ) ^ (T + 1) * Pr{let chal ← $ᵗ (M × R → W)}[
        Malleable.wins c.base H k (c.botTree chal a)] +
      ((Qc * θ⁻¹ + θ⁻¹ * θ⁻¹ : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α) := by
  refine (c.fixed_bound_expected sim α Γ θ hα hΓ T Qc H k hθ a ha).trans ?_
  gcongr
  · exact c.scriptRoundsMean_id_le H k θ hθ T
  · calc
      _ ≤ 2 * (θ⁻¹ * θ⁻¹) / 2 := ENNReal.div_le_div_right (c.scriptRoundsMean_sq_le H k θ hθ T) _
      _ = θ⁻¹ * θ⁻¹ := by
        rw [mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]

/-- Pointwise fixed-`(H, k, a)` composition taking an explicitly assumed nonce bound `ε_ρ`
    on `badUpto`. -/
theorem fixed_bound_with_nonce (sim : Simulator X V P N S t G W) (α Γ θ ε_ρ : ℝ≥0∞)
    (hα : c.ForgerBound α) (hΓ : c.Simulatable sim Γ)
    (T Qc : Nat) (H : X → V) (k : K)
    (hθ : θ ≤ Pr{let w ← $ᵗ W}[(c.search H k w).isSome])
    (a : Tree X V M R W G) (ha : a.Within Qc)
    (hNonce :
      Pr{let chal ← $ᵗ (M × R → W); let ws ← $ᵗ (Fin (T + 1) → W);
         let ρs ← $ᵗ (Fin (T + 1) → R)}[c.badUpto H chal k a ρs ws] ≤ ε_ρ) :
    Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin (T + 1) → R)}[c.wins H chal k ρs a] ≤
      Γ * Pr{let chal ← $ᵗ (M × R → W); let ρ ← $ᵗ R; let s ← sim (c.base.pk k)}[
        Malleable.wins c.base H k (c.simTree chal ρ s a)] +
      (1 - θ) ^ (T + 1) * Pr{let chal ← $ᵗ (M × R → W)}[
        Malleable.wins c.base H k (c.botTree chal a)] +
      (ε_ρ + (Qc + 1) * α) := by
  let r (ρs : Fin (T + 1) → R) (ws : Fin (T + 1) → W) : Option (R × G × W) :=
    c.rounds H k (List.ofFn fun j => (ρs j, ws j))
  have h3 :
      Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin (T + 1) → R);
         let ws ← $ᵗ (Fin (T + 1) → W)}[c.varWin H chal k a (r ρs ws)] ≤ (Qc + 1) * α := by
    rw [pr_rotate ($ᵗ (M × R → W)) ($ᵗ (Fin (T + 1) → R)) ($ᵗ (Fin (T + 1) → W))
      fun chal ρs ws => c.varWin H chal k a (r ρs ws)]
    exact prEvent_bind_le' _ _ _ fun ρs _ => prEvent_bind_le' _ _ _ fun ws _ =>
      c.step3 α hα H k a Qc ha (r ρs ws) fun ρ g w h => c.rounds_search H k _ ρ g w h
  have h2 :
      Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin (T + 1) → R);
         let ws ← $ᵗ (Fin (T + 1) → W)}[c.badH H chal k a (r ρs ws)] ≤
      Γ * Pr{let chal ← $ᵗ (M × R → W); let ρ ← $ᵗ R; let s ← sim (c.base.pk k)}[
        Malleable.wins c.base H k (c.simTree chal ρ s a)] +
      (1 - θ) ^ (T + 1) * Pr{let chal ← $ᵗ (M × R → W)}[
        Malleable.wins c.base H k (c.botTree chal a)] := by
    have hb : Function.Bijective (Function.uncurry fun (ρs : Fin (T + 1) → R)
        (ws : Fin (T + 1) → W) => (fun j => (ρs j, ws j) : Fin (T + 1) → R × W)) :=
      ⟨fun x y h => Prod.ext (funext fun j => (Prod.mk.inj (congrFun h j)).1)
        (funext fun j => (Prod.mk.inj (congrFun h j)).2),
       fun rs => ⟨(fun j => (rs j).1, fun j => (rs j).2), rfl⟩⟩
    have key := prEvent_bind_le_combo_scaled ($ᵗ (M × R → W))
      (fun chal => do
        let ρs ← $ᵗ (Fin (T + 1) → R)
        let ws ← $ᵗ (Fin (T + 1) → W)
        pure (c.badH H chal k a (r ρs ws)))
      (fun chal => do
        let ρ ← $ᵗ R
        let s ← sim (c.base.pk k)
        pure (Malleable.wins c.base H k (c.simTree chal ρ s a)))
      (fun chal => pure (Malleable.wins c.base H k (c.botTree chal a)))
      Γ ((1 - θ) ^ (T + 1)) 0
      (fun chal _ => by
        have h := c.step2_decay sim Γ θ hΓ H k hθ a chal (T + 1)
        rw [← SampleableType.prEvent_uniformSample_pair_of_bijective hb
          (fun rs => c.badH H chal k a (c.rounds H k (List.ofFn rs)))] at h
        simpa only [prEvent_norm, add_zero] using h)
    simpa only [prEvent_norm, add_zero] using key
  calc
    _ ≤ Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin (T + 1) → R);
           let ws ← $ᵗ (Fin (T + 1) → W)}[c.idealWin H chal k a (r ρs ws)] +
        Pr{let chal ← $ᵗ (M × R → W); let ws ← $ᵗ (Fin (T + 1) → W);
           let ρs ← $ᵗ (Fin (T + 1) → R)}[c.badUpto H chal k a ρs ws] :=
      c.step1_stopped H k a T
    _ ≤ (Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin (T + 1) → R);
            let ws ← $ᵗ (Fin (T + 1) → W)}[c.badH H chal k a (r ρs ws)] +
         Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin (T + 1) → R);
            let ws ← $ᵗ (Fin (T + 1) → W)}[c.varWin H chal k a (r ρs ws)]) +
        Pr{let chal ← $ᵗ (M × R → W); let ws ← $ᵗ (Fin (T + 1) → W);
           let ρs ← $ᵗ (Fin (T + 1) → R)}[c.badUpto H chal k a ρs ws] := by
      gcongr
      have h := prEvent_or_le
        (do
          let chal ← $ᵗ (M × R → W)
          let ρs ← $ᵗ (Fin (T + 1) → R)
          let ws ← $ᵗ (Fin (T + 1) → W)
          pure (chal, ρs, ws) : ProbComp _)
        (fun z => c.badH H z.1 k a (r z.2.1 z.2.2))
        (fun z => c.varWin H z.1 k a (r z.2.1 z.2.2))
      refine le_trans ?_ (by simpa only [prEvent_norm] using h)
      exact prEvent_bind_mono' _ _ _ fun chal _ => prEvent_bind_mono' _ _ _ fun ρs _ =>
        prEvent_mono _ _ _ fun ws hw => c.idealWin_cover H chal k a _ hw
    _ ≤ (Γ * Pr{let chal ← $ᵗ (M × R → W); let ρ ← $ᵗ R; let s ← sim (c.base.pk k)}[
          Malleable.wins c.base H k (c.simTree chal ρ s a)] +
        (1 - θ) ^ (T + 1) * Pr{let chal ← $ᵗ (M × R → W)}[
          Malleable.wins c.base H k (c.botTree chal a)] + (Qc + 1) * α) + ε_ρ := by
      gcongr
    _ = _ := by ring

variable [Fintype X] [DecidableEq X] [SampleableType V]

/-- The stopping round index `idealStopIdx` of an ideal signing execution averaged over
    the random oracle `H`, key generation `k ← c.base.keygen H`, and `T + 1` fresh
    uniform round challenges `ws`. The executed round count is `T_ρ = scriptIdealStop + 1`. -/
noncomputable def scriptIdealStop (T : Nat) : ProbComp (Fin (T + 1)) := do
  let H ← $ᵗ (X → V)
  let k ← c.base.keygen H
  let ws ← $ᵗ (Fin (T + 1) → W)
  return c.idealStopIdx H k ws

/-- The global expectation `E[f(T_ρ)]` of a function of the ideal stopping round count
    `T_ρ = scriptIdealStop + 1`, averaged over `(H, k, ws)`. -/
noncomputable def scriptRoundsMeanExp (T : Nat) (f : Nat → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ j : Fin (T + 1), Pr{let J ← c.scriptIdealStop T}[J = j] * f (j.val + 1)

omit [DecidableEq R] [SampleableType R] [DecidableEq X] in
theorem scriptRoundsMeanExp_split (T Qc : Nat) :
    c.scriptRoundsMeanExp T (fun t =>
        ((t * Qc : ℝ≥0∞) + ((t.choose 2 : Nat) : ℝ≥0∞)) / Fintype.card R) =
      (Qc * c.scriptRoundsMeanExp T (fun t => (t : ℝ≥0∞)) +
        c.scriptRoundsMeanExp T (fun t => (t : ℝ≥0∞) * ((t : ℝ≥0∞) - 1)) / 2) /
          Fintype.card R := by
  unfold scriptRoundsMeanExp
  simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Introspection.Retry.choose_two_cast]
  simp only [div_eq_mul_inv]
  ring

omit [DecidableEq X] in
theorem scriptRoundsMeanExp_le (T : Nat) (f : Nat → ℝ≥0∞) (hf : Monotone f) :
    c.scriptRoundsMeanExp T f ≤ f (T + 1) := by
  unfold scriptRoundsMeanExp
  have hsum : ∑ j : Fin (T + 1), Pr{let J ← c.scriptIdealStop T}[J = j] ≤ 1 := by
    have h := prEvent_exists_finset_eq_sum Finset.univ (c.scriptIdealStop T)
      (fun j x => x = j) (fun x i _ j _ hi hj => hi.symm.trans hj)
    simp only [Finset.mem_univ, true_and] at h
    rw [← h]
    exact prEvent_le_one _
  calc
    _ ≤ ∑ j : Fin (T + 1), Pr{let J ← c.scriptIdealStop T}[J = j] * f (T + 1) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_right (hf (Nat.succ_le_of_lt j.isLt)) _
    _ = (∑ j : Fin (T + 1), Pr{let J ← c.scriptIdealStop T}[J = j]) * f (T + 1) :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * f (T + 1) := mul_le_mul_left hsum _
    _ = _ := one_mul _

omit [DecidableEq X] in
/-- Global stopping-time expectation bound on `badUpto` across `(H, k, a, chal, ws, ρs)`. -/
theorem badUpto_expected_exp (T Qc : Nat) (adv : Adversary X V P M R W G)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc) :
    Pr{let H ← $ᵗ (X → V); let k ← c.base.keygen H; let a ← adv (c.base.pk k);
       let chal ← $ᵗ (M × R → W); let ws ← $ᵗ (Fin (T + 1) → W);
       let ρs ← $ᵗ (Fin (T + 1) → R)}[c.badUpto H chal k a ρs ws] ≤
      (Qc * c.scriptRoundsMeanExp T (fun t => (t : ℝ≥0∞)) +
        c.scriptRoundsMeanExp T (fun t => (t : ℝ≥0∞) * ((t : ℝ≥0∞) - 1)) / 2) /
          Fintype.card R := by
  classical
  let mx : ProbComp ((X → V) × K × (Fin (T + 1) → W)) := do
    let H ← $ᵗ (X → V)
    let k ← c.base.keygen H
    let ws ← $ᵗ (Fin (T + 1) → W)
    pure (H, k, ws)
  let rest (z : (X → V) × K × (Fin (T + 1) → W)) :
      ProbComp (((X → V) × K × (Fin (T + 1) → W)) × Tree X V M R W G × (M × R → W) × (Fin (T + 1) → R)) := do
    let a ← adv (c.base.pk z.2.1)
    let chal ← $ᵗ (M × R → W)
    let ρs ← $ᵗ (Fin (T + 1) → R)
    pure (z, a, chal, ρs)
  have hswap :
      Pr{let H ← $ᵗ (X → V); let k ← c.base.keygen H; let a ← adv (c.base.pk k);
         let chal ← $ᵗ (M × R → W); let ws ← $ᵗ (Fin (T + 1) → W);
         let ρs ← $ᵗ (Fin (T + 1) → R)}[c.badUpto H chal k a ρs ws] =
      Pr{let u ← mx >>= rest}[c.badUpto u.1.1 u.2.2.1 u.1.2.1 u.2.1 u.2.2.2 u.1.2.2] := by
    simp only [mx, rest, prEvent_norm]
    refine prEvent_bind_congr' _ _ _ fun H => prEvent_bind_congr' _ _ _ fun k => ?_
    have h := prEvent_swap (do let a ← adv (c.base.pk k); let chal ← $ᵗ (M × R → W); pure (a, chal))
      ($ᵗ (Fin (T + 1) → W))
      (fun ac ws => (fun ρs => c.badUpto H ac.2 k ac.1 ρs ws) <$> ($ᵗ (Fin (T + 1) → R)))
    simpa only [prEvent_norm] using h
  have hJ (j : Fin (T + 1)) :
      Pr{let J ← c.scriptIdealStop T}[J = j] = Pr{let z ← mx}[c.idealStopIdx z.1 z.2.1 z.2.2 = j] := by
    simp only [scriptIdealStop, mx, prEvent_norm]
  rw [hswap, ← c.scriptRoundsMeanExp_split T Qc]
  unfold scriptRoundsMeanExp
  calc
    _ ≤ Pr{let u ← mx >>= rest}[
          ∃ j : Fin (T + 1), c.idealStopIdx u.1.1 u.1.2.1 u.1.2.2 = j ∧
            c.badUpto u.1.1 u.2.2.1 u.1.2.1 u.2.1 u.2.2.2 u.1.2.2] :=
      prEvent_mono _ _ _ fun u h => ⟨c.idealStopIdx u.1.1 u.1.2.1 u.1.2.2, rfl, h⟩
    _ ≤ ∑ j : Fin (T + 1), Pr{let u ← mx >>= rest}[
          c.idealStopIdx u.1.1 u.1.2.1 u.1.2.2 = j ∧
            c.badUpto u.1.1 u.2.2.1 u.1.2.1 u.2.1 u.2.2.2 u.1.2.2] :=
      prEvent_exists_le _ _
    _ ≤ _ := Finset.sum_le_sum fun j _ => ?_
  rw [hJ j]
  refine prEvent_bind_le_prEvent_mul_of_forall_le_of_support mx rest
    (fun z => c.idealStopIdx z.1 z.2.1 z.2.2 = j)
    (fun u => c.idealStopIdx u.1.1 u.1.2.1 u.1.2.2 = j ∧
      c.badUpto u.1.1 u.2.2.1 u.1.2.1 u.2.1 u.2.2.2 u.1.2.2) ?_ ?_
  · intro z _ hj
    simp only [rest, prEvent_norm]
    refine prEvent_bind_le' _ _ _ fun a ha => prEvent_bind_le' _ _ _ fun chal _ => ?_
    refine (prEvent_mono _ _ _ fun ρs h => h.2).trans ?_
    have h := c.badUpto_bound z.1 z.2.1 a chal z.2.2 Qc (hadv _ a ha)
    simpa only [hj] using h
  · intro z _ hj
    apply prEvent_eq_zero_of_forall_mem_support
    intro u hu h
    simp only [rest, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hu
    obtain ⟨a, _, chal, _, ρs, _, rfl⟩ := hu
    exact hj h.1

/-- **Theorem 2 (`thm:script`), stopping-time expectation form:** for a signer capped at
    `T + 1` rounds, under a uniform fresh-round success lower bound `θ` (take `θ = 0` when
    omitting timeout decay),
    `Adv(T + 1, A) ≤ Γ * Adv_base(B₁) + (1 - θ)^(T + 1) * Adv_base(B₂)
      + (Qc * E[T_ρ] + E[T_ρ(T_ρ - 1)] / 2) / |R| + (Qc + 1) * α`. -/
theorem unforgeable_expected (sim : Simulator X V P N S t G W) (α Γ θ : ℝ≥0∞)
    (hα : c.ForgerBound α) (hΓ : c.Simulatable sim Γ)
    (hθ : ∀ H, ∀ k ∈ support (c.base.keygen H),
      θ ≤ Pr{let w ← $ᵗ W}[(c.search H k w).isSome])
    (T Qc : Nat) (adv : Adversary X V P M R W G)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc) :
    c.advantage (T + 1) adv ≤
      Γ * Malleable.advantage c.base (c.simReduction sim adv) +
      (1 - θ) ^ (T + 1) * Malleable.advantage c.base (c.botReduction adv) +
      (Qc * c.scriptRoundsMeanExp T (fun t => (t : ℝ≥0∞)) +
        c.scriptRoundsMeanExp T (fun t => (t : ℝ≥0∞) * ((t : ℝ≥0∞) - 1)) / 2) /
          Fintype.card R + (Qc + 1) * α := by
  let r (H : X → V) (k : K) (ρs : Fin (T + 1) → R) (ws : Fin (T + 1) → W) : Option (R × G × W) :=
    c.rounds H k (List.ofFn fun j => (ρs j, ws j))
  have hreal : c.advantage (T + 1) adv = prEvent (do
      let H ← $ᵗ (X → V)
      let k ← c.base.keygen H
      let a ← adv (c.base.pk k)
      let chal ← $ᵗ (M × R → W)
      let ρs ← $ᵗ (Fin (T + 1) → R)
      pure (c.wins H chal k ρs a)) := by
    simp only [advantage, experiment, prEvent_norm]
    refine prEvent_bind_congr' _ _ _ fun H => ?_
    have h := prEvent_swap ($ᵗ (M × R → W))
      (do let k ← c.base.keygen H; let a ← adv (c.base.pk k); pure (k, a))
      (fun chal ka => (fun ρs => c.wins H chal ka.1 ρs ka.2) <$> ($ᵗ (Fin (T + 1) → R)))
    simpa only [prEvent_norm] using h
  have hsim : Malleable.advantage c.base (c.simReduction sim adv) = prEvent (do
      let H ← $ᵗ (X → V)
      let k ← c.base.keygen H
      let a ← adv (c.base.pk k)
      let chal ← $ᵗ (M × R → W)
      let ρ ← $ᵗ R
      let s ← sim (c.base.pk k)
      pure (Malleable.wins c.base H k (c.simTree chal ρ s a))) := by
    simp only [Malleable.advantage, Malleable.experiment, simReduction, prEvent_norm]
  have hbot : Malleable.advantage c.base (c.botReduction adv) = prEvent (do
      let H ← $ᵗ (X → V)
      let k ← c.base.keygen H
      let a ← adv (c.base.pk k)
      let chal ← $ᵗ (M × R → W)
      pure (Malleable.wins c.base H k (c.botTree chal a))) := by
    simp only [Malleable.advantage, Malleable.experiment, botReduction, prEvent_norm]
  have hstep1 : c.advantage (T + 1) adv ≤
      prEvent (do
        let H ← $ᵗ (X → V); let k ← c.base.keygen H; let a ← adv (c.base.pk k)
        let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin (T + 1) → R); let ws ← $ᵗ (Fin (T + 1) → W)
        pure (c.idealWin H chal k a (r H k ρs ws))) +
      prEvent (do
        let H ← $ᵗ (X → V); let k ← c.base.keygen H; let a ← adv (c.base.pk k)
        let chal ← $ᵗ (M × R → W); let ws ← $ᵗ (Fin (T + 1) → W); let ρs ← $ᵗ (Fin (T + 1) → R)
        pure (c.badUpto H chal k a ρs ws)) := by
    rw [hreal]
    have key := prEvent_bind_le_combo_scaled ($ᵗ (X → V))
      (fun H => do
        let k ← c.base.keygen H; let a ← adv (c.base.pk k)
        let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin (T + 1) → R); pure (c.wins H chal k ρs a))
      (fun H => do
        let k ← c.base.keygen H; let a ← adv (c.base.pk k)
        let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin (T + 1) → R); let ws ← $ᵗ (Fin (T + 1) → W)
        pure (c.idealWin H chal k a (r H k ρs ws)))
      (fun H => do
        let k ← c.base.keygen H; let a ← adv (c.base.pk k)
        let chal ← $ᵗ (M × R → W); let ws ← $ᵗ (Fin (T + 1) → W); let ρs ← $ᵗ (Fin (T + 1) → R)
        pure (c.badUpto H chal k a ρs ws))
      1 1 0
      (fun H _ => by
        refine prEvent_bind_le_combo_scaled (c.base.keygen H) _ _ _ 1 1 0 fun k _ => ?_
        refine prEvent_bind_le_combo_scaled (adv (c.base.pk k)) _ _ _ 1 1 0 fun a _ => ?_
        simpa only [one_mul, add_zero, prEvent_norm] using c.step1_stopped H k a T)
    simpa only [one_mul, add_zero] using key
  have hideal :
      prEvent (do
        let H ← $ᵗ (X → V); let k ← c.base.keygen H; let a ← adv (c.base.pk k)
        let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin (T + 1) → R); let ws ← $ᵗ (Fin (T + 1) → W)
        pure (c.idealWin H chal k a (r H k ρs ws))) ≤
      Γ * Malleable.advantage c.base (c.simReduction sim adv) +
      (1 - θ) ^ (T + 1) * Malleable.advantage c.base (c.botReduction adv) + (Qc + 1) * α := by
    rw [hsim, hbot]
    refine prEvent_bind_le_combo_scaled _ _ _ _ _ _ _ fun H _ => ?_
    refine prEvent_bind_le_combo_scaled _ _ _ _ _ _ _ fun k hk => ?_
    refine prEvent_bind_le_combo_scaled _ _ _ _ _ _ _ fun a ha => ?_
    have h3 :
        Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin (T + 1) → R);
           let ws ← $ᵗ (Fin (T + 1) → W)}[c.varWin H chal k a (r H k ρs ws)] ≤ (Qc + 1) * α := by
      rw [pr_rotate ($ᵗ (M × R → W)) ($ᵗ (Fin (T + 1) → R)) ($ᵗ (Fin (T + 1) → W))
        fun chal ρs ws => c.varWin H chal k a (r H k ρs ws)]
      exact prEvent_bind_le' _ _ _ fun ρs _ => prEvent_bind_le' _ _ _ fun ws _ =>
        c.step3 α hα H k a Qc (hadv _ a ha) (r H k ρs ws) fun ρ g w h => c.rounds_search H k _ ρ g w h
    have h2 :
        Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin (T + 1) → R);
           let ws ← $ᵗ (Fin (T + 1) → W)}[c.badH H chal k a (r H k ρs ws)] ≤
        Γ * Pr{let chal ← $ᵗ (M × R → W); let ρ ← $ᵗ R; let s ← sim (c.base.pk k)}[
          Malleable.wins c.base H k (c.simTree chal ρ s a)] +
        (1 - θ) ^ (T + 1) * Pr{let chal ← $ᵗ (M × R → W)}[
          Malleable.wins c.base H k (c.botTree chal a)] := by
      have hb : Function.Bijective (Function.uncurry fun (ρs : Fin (T + 1) → R)
          (ws : Fin (T + 1) → W) => (fun j => (ρs j, ws j) : Fin (T + 1) → R × W)) :=
        ⟨fun x y h => Prod.ext (funext fun j => (Prod.mk.inj (congrFun h j)).1)
          (funext fun j => (Prod.mk.inj (congrFun h j)).2),
         fun rs => ⟨(fun j => (rs j).1, fun j => (rs j).2), rfl⟩⟩
      have key := prEvent_bind_le_combo_scaled ($ᵗ (M × R → W))
        (fun chal => do
          let ρs ← $ᵗ (Fin (T + 1) → R); let ws ← $ᵗ (Fin (T + 1) → W)
          pure (c.badH H chal k a (r H k ρs ws)))
        (fun chal => do
          let ρ ← $ᵗ R; let s ← sim (c.base.pk k)
          pure (Malleable.wins c.base H k (c.simTree chal ρ s a)))
        (fun chal => pure (Malleable.wins c.base H k (c.botTree chal a)))
        Γ ((1 - θ) ^ (T + 1)) 0
        (fun chal _ => by
          have h := c.step2_decay sim Γ θ hΓ H k (hθ H k hk) a chal (T + 1)
          rw [← SampleableType.prEvent_uniformSample_pair_of_bijective hb
            (fun rs => c.badH H chal k a (c.rounds H k (List.ofFn rs)))] at h
          simpa only [prEvent_norm, add_zero] using h)
      simpa only [prEvent_norm, add_zero] using key
    have hsplit :
        Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin (T + 1) → R);
           let ws ← $ᵗ (Fin (T + 1) → W)}[c.idealWin H chal k a (r H k ρs ws)] ≤
        Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin (T + 1) → R);
           let ws ← $ᵗ (Fin (T + 1) → W)}[c.badH H chal k a (r H k ρs ws)] +
        Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin (T + 1) → R);
           let ws ← $ᵗ (Fin (T + 1) → W)}[c.varWin H chal k a (r H k ρs ws)] := by
      have h := prEvent_or_le
        (do let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin (T + 1) → R)
            let ws ← $ᵗ (Fin (T + 1) → W); pure (chal, ρs, ws) : ProbComp _)
        (fun z => c.badH H z.1 k a (r H k z.2.1 z.2.2))
        (fun z => c.varWin H z.1 k a (r H k z.2.1 z.2.2))
      refine le_trans ?_ (by simpa only [prEvent_norm] using h)
      exact prEvent_bind_mono' _ _ _ fun chal _ => prEvent_bind_mono' _ _ _ fun ρs _ =>
        prEvent_mono _ _ _ fun ws hw => c.idealWin_cover H chal k a _ hw
    simpa only [prEvent_norm] using hsplit.trans (add_le_add h2 h3)
  calc c.advantage (T + 1) adv
      ≤ _ := hstep1
    _ ≤ (Γ * Malleable.advantage c.base (c.simReduction sim adv) +
         (1 - θ) ^ (T + 1) * Malleable.advantage c.base (c.botReduction adv) + (Qc + 1) * α) +
        (Qc * c.scriptRoundsMeanExp T (fun t => (t : ℝ≥0∞)) +
          c.scriptRoundsMeanExp T (fun t => (t : ℝ≥0∞) * ((t : ℝ≥0∞) - 1)) / 2) /
            Fintype.card R :=
      add_le_add hideal (by simpa only [prEvent_norm] using c.badUpto_expected_exp T Qc adv hadv)
    _ = _ := by ring

/-- **Theorem 2 (`thm:script`), cap-independent geometric form:** for every finite round cap
    `T ≥ 1`, assuming every supported key `(H, k)` has fresh-round success probability at
    least `θ`, the retry advantage satisfies
    `Adv(T, A) ≤ Γ * Adv_base(B₁) + (1 - θ)^T * Adv_base(B₂) + (Qc/θ + 1/θ²)/|R| + (Qc + 1)*α`.
    The nonce term is independent of `T`, and the timeout term decays as `(1 - θ)^T`.
    Meaningful finite bounds require `0 < θ` (and `Fintype.card R > 0`), since `0⁻¹ = ⊤` in
    `ℝ≥0∞` makes the `θ = 0` case vacuous; the unbounded limit `T → ∞` is not formalized. -/
theorem unforgeable_uniform (sim : Simulator X V P N S t G W) (α Γ θ : ℝ≥0∞)
    (hα : c.ForgerBound α) (hΓ : c.Simulatable sim Γ)
    (hθ : ∀ H, ∀ k ∈ support (c.base.keygen H),
      θ ≤ Pr{let w ← $ᵗ W}[(c.search H k w).isSome])
    (T Qc : Nat) (hT : 0 < T) (adv : Adversary X V P M R W G)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc) :
    c.advantage T adv ≤
      Γ * Malleable.advantage c.base (c.simReduction sim adv) +
      (1 - θ) ^ T * Malleable.advantage c.base (c.botReduction adv) +
      (Qc * θ⁻¹ + θ⁻¹ * θ⁻¹ : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α := by
  obtain ⟨T, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hT)
  have hreal : c.advantage (T + 1) adv = prEvent (do
      let H ← $ᵗ (X → V)
      let k ← c.base.keygen H
      let a ← adv (c.base.pk k)
      let chal ← $ᵗ (M × R → W)
      let ρs ← $ᵗ (Fin (T + 1) → R)
      pure (c.wins H chal k ρs a)) := by
    simp only [advantage, experiment, prEvent_norm]
    refine prEvent_bind_congr' _ _ _ fun H => ?_
    have h := prEvent_swap ($ᵗ (M × R → W))
      (do let k ← c.base.keygen H; let a ← adv (c.base.pk k); pure (k, a))
      (fun chal ka => (fun ρs => c.wins H chal ka.1 ρs ka.2) <$> ($ᵗ (Fin (T + 1) → R)))
    simpa only [prEvent_norm] using h
  have hsim : Malleable.advantage c.base (c.simReduction sim adv) = prEvent (do
      let H ← $ᵗ (X → V)
      let k ← c.base.keygen H
      let a ← adv (c.base.pk k)
      let chal ← $ᵗ (M × R → W)
      let ρ ← $ᵗ R
      let s ← sim (c.base.pk k)
      pure (Malleable.wins c.base H k (c.simTree chal ρ s a))) := by
    simp only [Malleable.advantage, Malleable.experiment, simReduction, prEvent_norm]
  have hbot : Malleable.advantage c.base (c.botReduction adv) = prEvent (do
      let H ← $ᵗ (X → V)
      let k ← c.base.keygen H
      let a ← adv (c.base.pk k)
      let chal ← $ᵗ (M × R → W)
      pure (Malleable.wins c.base H k (c.botTree chal a))) := by
    simp only [Malleable.advantage, Malleable.experiment, botReduction, prEvent_norm]
  rw [hreal, hsim, hbot, add_assoc]
  refine prEvent_bind_le_combo_scaled _ _ _ _ _ _ _ fun H _ => ?_
  refine prEvent_bind_le_combo_scaled _ _ _ _ _ _ _ fun k hk => ?_
  refine prEvent_bind_le_combo_scaled _ _ _ _ _ _ _ fun a ha => ?_
  have h := c.fixed_bound_uniform sim α Γ θ hα hΓ T Qc H k (hθ H k hk) a (hadv _ a ha)
  simpa only [prEvent_norm] using h

/-- **Retry-composition theorem with explicitly assumed nonce and base-signature bounds:**
    for `Script.Construction` capped at `T + 1` rounds, explicitly assumes:
    - `hα`: per-label variant bound `α`
    - `hΓ`: `Γ`-simulatable search
    - `hθ`: uniform fresh-round success lower bound `θ` (stopping assumption)
    - `hNonce`: explicit bound `ε_ρ` on the stopping-time nonce bad event `badUpto`
    - `hBaseSim`, `hBaseBot`: explicit base-signature unforgeability bounds `ε_sim`, `ε_bot`
      on the reductions `B₁` and `B₂`.
    Does not claim computational hardness or quantum security. -/
theorem retry_compose_assumed (sim : Simulator X V P N S t G W) (α Γ θ ε_ρ ε_sim ε_bot : ℝ≥0∞)
    (hα : c.ForgerBound α) (hΓ : c.Simulatable sim Γ)
    (hθ : ∀ H, ∀ k ∈ support (c.base.keygen H),
      θ ≤ Pr{let w ← $ᵗ W}[(c.search H k w).isSome])
    (T Qc : Nat) (adv : Adversary X V P M R W G)
    (hadv : ∀ p, ∀ a ∈ support (adv p), a.Within Qc)
    (hNonce : ∀ H, ∀ k ∈ support (c.base.keygen H), ∀ a ∈ support (adv (c.base.pk k)),
      Pr{let chal ← $ᵗ (M × R → W); let ws ← $ᵗ (Fin (T + 1) → W);
         let ρs ← $ᵗ (Fin (T + 1) → R)}[c.badUpto H chal k a ρs ws] ≤ ε_ρ)
    (hBaseSim : Malleable.advantage c.base (c.simReduction sim adv) ≤ ε_sim)
    (hBaseBot : Malleable.advantage c.base (c.botReduction adv) ≤ ε_bot) :
    c.advantage (T + 1) adv ≤
      Γ * ε_sim + (1 - θ) ^ (T + 1) * ε_bot + ε_ρ + (Qc + 1) * α := by
  have hreal : c.advantage (T + 1) adv = prEvent (do
      let H ← $ᵗ (X → V)
      let k ← c.base.keygen H
      let a ← adv (c.base.pk k)
      let chal ← $ᵗ (M × R → W)
      let ρs ← $ᵗ (Fin (T + 1) → R)
      pure (c.wins H chal k ρs a)) := by
    simp only [advantage, experiment, prEvent_norm]
    refine prEvent_bind_congr' _ _ _ fun H => ?_
    have h := prEvent_swap ($ᵗ (M × R → W))
      (do let k ← c.base.keygen H; let a ← adv (c.base.pk k); pure (k, a))
      (fun chal ka => (fun ρs => c.wins H chal ka.1 ρs ka.2) <$> ($ᵗ (Fin (T + 1) → R)))
    simpa only [prEvent_norm] using h
  have hsim : Malleable.advantage c.base (c.simReduction sim adv) = prEvent (do
      let H ← $ᵗ (X → V)
      let k ← c.base.keygen H
      let a ← adv (c.base.pk k)
      let chal ← $ᵗ (M × R → W)
      let ρ ← $ᵗ R
      let s ← sim (c.base.pk k)
      pure (Malleable.wins c.base H k (c.simTree chal ρ s a))) := by
    simp only [Malleable.advantage, Malleable.experiment, simReduction, prEvent_norm]
  have hbot : Malleable.advantage c.base (c.botReduction adv) = prEvent (do
      let H ← $ᵗ (X → V)
      let k ← c.base.keygen H
      let a ← adv (c.base.pk k)
      let chal ← $ᵗ (M × R → W)
      pure (Malleable.wins c.base H k (c.botTree chal a))) := by
    simp only [Malleable.advantage, Malleable.experiment, botReduction, prEvent_norm]
  have hmain : c.advantage (T + 1) adv ≤
      Γ * Malleable.advantage c.base (c.simReduction sim adv) +
      (1 - θ) ^ (T + 1) * Malleable.advantage c.base (c.botReduction adv) +
      ε_ρ + (Qc + 1) * α := by
    rw [hreal, hsim, hbot, add_assoc]
    refine prEvent_bind_le_combo_scaled _ _ _ _ _ _ _ fun H _ => ?_
    refine prEvent_bind_le_combo_scaled _ _ _ _ _ _ _ fun k hk => ?_
    refine prEvent_bind_le_combo_scaled _ _ _ _ _ _ _ fun a ha => ?_
    have h := c.fixed_bound_with_nonce sim α Γ θ ε_ρ hα hΓ T Qc H k (hθ H k hk) a (hadv _ a ha)
      (hNonce H k hk a ha)
    simpa only [prEvent_norm] using h
  exact hmain.trans (by gcongr)

/-- **Query-budgeted retry-composition theorem:** combines `unforgeable_uniform` with the
    explicit `H`-query accounting of `simReduction_within` and `botReduction_within`.
    Assumes a base-signature bound `ε_sim` for every base adversary making at most
    `Qh + Qs` queries to `H` (and `ε_bot` for `Qh` queries), discharging the nonce bound to
    `(Qc/θ + 1/θ²)/|R|` uniformly over all finite caps `T ≥ 1`. Meaningful finite bounds
    require `0 < θ` (and `Fintype.card R > 0`), since `θ = 0` yields `⊤` in `ℝ≥0∞`. -/
theorem retry_compose_budgeted (sim : Simulator X V P N S t G W) (α Γ θ ε_sim ε_bot : ℝ≥0∞)
    (hα : c.ForgerBound α) (hΓ : c.Simulatable sim Γ)
    (hθ : ∀ H, ∀ k ∈ support (c.base.keygen H),
      θ ≤ Pr{let w ← $ᵗ W}[(c.search H k w).isSome])
    (T Qc Qh Qs : Nat) (hT : 0 < T) (adv : Adversary X V P M R W G)
    (hQc : ∀ p, ∀ a ∈ support (adv p), a.Within Qc)
    (hQh : ∀ p, ∀ a ∈ support (adv p), a.HashWithin Qh)
    (hQs : ∀ p, ∀ s ∈ support (sim p), s.Within Qs)
    (hBaseSim : ∀ B : Malleable.Adversary X V P N S t,
      (∀ p, ∀ b ∈ support (B p), b.Within (Qh + Qs)) → Malleable.advantage c.base B ≤ ε_sim)
    (hBaseBot : ∀ B : Malleable.Adversary X V P N S t,
      (∀ p, ∀ b ∈ support (B p), b.Within Qh) → Malleable.advantage c.base B ≤ ε_bot) :
    c.advantage T adv ≤
      Γ * ε_sim + (1 - θ) ^ T * ε_bot +
      (Qc * θ⁻¹ + θ⁻¹ * θ⁻¹ : ℝ≥0∞) / Fintype.card R + (Qc + 1) * α := by
  have h1 := c.unforgeable_uniform sim α Γ θ hα hΓ hθ T Qc hT adv hQc
  have hB1 : Malleable.advantage c.base (c.simReduction sim adv) ≤ ε_sim :=
    hBaseSim _ (c.simReduction_within sim adv Qh Qs hQh hQs)
  have hB2 : Malleable.advantage c.base (c.botReduction adv) ≤ ε_bot :=
    hBaseBot _ (c.botReduction_within adv Qh hQh)
  exact h1.trans (by gcongr)

end composed
end Construction
end Introspection.Script
