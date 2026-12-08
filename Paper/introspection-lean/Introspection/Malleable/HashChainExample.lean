import Introspection.Malleable.HashChain
import Introspection.Malleable.CommitRevealExample

/-! Sanity instances for Proposition 1 (`prop:hash`) on hash chains of length `L = d + 1`.

    * `advantage_uniform_le_of_disjoint` and `advantage_uniform_le_add_choose` show that the
      hypotheses of `HashChain.advantage_le_of_injective` and `HashChain.advantage_le_add_choose`
      are satisfiable by independent uniform secrets (`CommitReveal.uniformSecrets`).
    * `guesserRoot_advantage_ge` and `guesserLink_advantage_ge` show non-degeneracy at both depth
      `0` (advantage ≥ `1/|A|`) and intermediate depth `k + 1` (advantage ≥ `1/|V|`).
    * Concrete numerical instances with bounds strictly below `1`:
      - two-link hash chains (`d = 1`, matching the 2-link structure of PQSB-segwit pin tags),
      - three-link hash chains (`d = 2`, matching the 3-link structure of PQSB-legacy auxiliary
        chains). -/
namespace Introspection.Malleable.HashChain
open OracleComp OracleSpec CommitReveal
open scoped ENNReal

section uniform
variable {X A V : Type} {N d t : ℕ} [SampleableType A] [Fintype A]
  [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V] [SampleableType V]

/-- Proposition 1 for hash chains of length `d + 1` with independent uniform secrets on pairwise
    disjoint sets of size `|A|`: for `E = N * (d + 1)` links,
    `advantage ≤ (Q + 1)·E·(2/|V| + 1/|A|) + (E choose 2)/|V|`. -/
theorem advantage_uniform_le_of_disjoint (emb : Fin N → A → X)
    (hemb : ∀ e, Function.Injective (emb e))
    (hdisj : ∀ e e' a a', e ≠ e' → emb e a ≠ emb e' a')
    (allowed : (Fin t → Option (Sel N d)) → Fin t → Sel N d → Bool)
    (adm : (Fin t → Sel N d) → Bool) (ht : 0 < t)
    (adv : Adversary (In X V d) V (Fin N → V) (Sel N d) (Val X V) t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantage (scheme (uniformSecrets emb) allowed adm ht) adv ≤
      (Q + 1) * ((N * (d + 1) : ℕ) : ℝ≥0∞) *
        (2 * (Fintype.card V : ℝ≥0∞)⁻¹ + (Fintype.card A : ℝ≥0∞)⁻¹) +
        (((N * (d + 1)).choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ :=
  advantage_le_of_injective _ allowed adm ht _ (uniformSecrets_guessBound emb hemb)
    (uniformSecrets_injective emb hdisj) adv Q hQ

/-- Proposition 1 for hash chains of length `d + 1` with independent uniform secrets on sets of
    size `|A|` (allowing secret coincidences): for `E = N * (d + 1)` links,
    `advantage ≤ (Q + 1)·E·(2/|V| + 1/|A|) + (E choose 2)/|V| + (N choose 2)/|A|`. -/
theorem advantage_uniform_le_add_choose (emb : Fin N → A → X)
    (hemb : ∀ e, Function.Injective (emb e))
    (allowed : (Fin t → Option (Sel N d)) → Fin t → Sel N d → Bool)
    (adm : (Fin t → Sel N d) → Bool) (ht : 0 < t)
    (adv : Adversary (In X V d) V (Fin N → V) (Sel N d) (Val X V) t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantage (scheme (uniformSecrets emb) allowed adm ht) adv ≤
      (Q + 1) * ((N * (d + 1) : ℕ) : ℝ≥0∞) *
        (2 * (Fintype.card V : ℝ≥0∞)⁻¹ + (Fintype.card A : ℝ≥0∞)⁻¹) +
        (((N * (d + 1)).choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ +
        ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card A : ℝ≥0∞)⁻¹ :=
  advantage_le_add_choose _ allowed adm ht _ (uniformSecrets_guessBound emb hemb) adv Q hQ

/-- Adversary that makes no query and no request and outputs a fixed depth-0 root guess `y`
    for entry `e₀` in every component. -/
def guesserRoot (e₀ : Fin N) (y : X) :
    Adversary (In X V d) V (Fin N → V) (Sel N d) (Val X V) t :=
  fun _ => pure (.done (fun _ => (e₀, ⟨0, Nat.zero_lt_succ d⟩)) (fun _ => .inl y))

omit [SampleableType A] [Fintype A] [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
  [SampleableType V] in
theorem guesserRoot_within (e₀ : Fin N) (y : X) (p : Fin N → V) :
    ∀ a ∈ support (guesserRoot (V := V) (d := d) (t := t) e₀ y p), a.Within 0 := by
  intro a ha
  simp only [guesserRoot, support_pure, Set.mem_singleton_iff] at ha
  subst ha
  exact .done _ _ 0

/-- Guessing a root secret succeeds with probability at least `1/|A|`, so the `ε` term is needed. -/
theorem guesserRoot_advantage_ge (emb : Fin N → A → X)
    (allowed : (Fin t → Option (Sel N d)) → Fin t → Sel N d → Bool)
    (adm : (Fin t → Sel N d) → Bool) (ht : 0 < t) (e₀ : Fin N) (a₀ : A)
    (hadm : adm (fun _ => (e₀, ⟨0, Nat.zero_lt_succ d⟩)) = true) :
    (Fintype.card A : ℝ≥0∞)⁻¹ ≤
      advantage (scheme (V := V) (d := d) (uniformSecrets emb) allowed adm ht)
        (guesserRoot e₀ (emb e₀ a₀)) := by
  rw [advantage_eq]
  have hwin : ∀ (H : In X V d → V) (x : Fin N → X), x e₀ = emb e₀ a₀ →
      wins (scheme (uniformSecrets emb) allowed adm ht) H (x, commit H x)
        (.done (fun _ => (e₀, ⟨0, Nat.zero_lt_succ d⟩)) (fun _ => .inl (emb e₀ a₀))) := by
    intro H x hx
    refine ⟨_, _, Requests.empty, rfl, ?_, ?_⟩
    · rw [verify_iff, pk_eq]
      refine ⟨hadm, fun _ => ?_⟩
      have h1 : Val.toIn (d := d) ⟨0, Nat.zero_lt_succ d⟩ (.inl (emb e₀ a₀)) =
          some (honestIn H x e₀ ⟨0, Nat.zero_lt_succ d⟩) := by
        rw [← hx]; exact toIn_honestVal H x e₀ ⟨0, Nat.zero_lt_succ d⟩
      dsimp only
      rw [checkOpening, h1]
      dsimp only
      rw [evalIn_honestIn]
      simp
    · rw [(scheme (uniformSecrets emb) allowed adm ht).mall_empty]
      exact Set.notMem_empty _
  calc (Fintype.card A : ℝ≥0∞)⁻¹
      = Pr{let g ← $ᵗ (Fin N → A)}[g e₀ = a₀] := by
        rw [prEvent_uniformTable_update (R := fun _ : Fin N => A) e₀]
        simp only [Function.update_self]
        rw [prEvent_bind_map_swap, OracleComp.prEvent_bind_const]
        exact (SampleableType.prEvent_uniformSample_eq_singleton a₀).symm
    _ ≤ Pr{let x ← uniformSecrets emb}[x e₀ = emb e₀ a₀] := by
        simp only [uniformSecrets, prEvent_map]
        exact prEvent_mono _ _ _ fun g hg => by rw [hg]
    _ = Pr{let H ← $ᵗ (In X V d → V); let x ← uniformSecrets emb}[x e₀ = emb e₀ a₀] :=
        (OracleComp.prEvent_bind_const _ _).symm
    _ ≤ _ := by
        simp only [guesserRoot, prEvent_norm]
        exact prEvent_bind_mono _ _ _ fun H _ => prEvent_mono _ _ _ fun x hx => hwin H x hx

/-- Adversary that makes no query and no request and outputs a fixed depth-`k.succ` intermediate
    link guess `v₀` for entry `e₀` in every component. -/
def guesserLink (e₀ : Fin N) (k : Fin d) (v₀ : V) :
    Adversary (In X V d) V (Fin N → V) (Sel N d) (Val X V) t :=
  fun _ => pure (.done (fun _ => (e₀, k.succ)) (fun _ => .inr v₀))

omit [SampleableType A] [Fintype A] [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
  [SampleableType V] in
theorem guesserLink_within (e₀ : Fin N) (k : Fin d) (v₀ : V) (p : Fin N → V) :
    ∀ a ∈ support (guesserLink (X := X) (t := t) e₀ k v₀ p), a.Within 0 := by
  intro a ha
  simp only [guesserLink, support_pure, Set.mem_singleton_iff] at ha
  subst ha
  exact .done _ _ 0

/-- Guessing an intermediate link value succeeds with probability at least `1/|V|`, showing that
    the `1/|V|` term is needed even without oracle queries. -/
theorem guesserLink_advantage_ge (secrets : ProbComp (Fin N → X))
    (allowed : (Fin t → Option (Sel N d)) → Fin t → Sel N d → Bool)
    (adm : (Fin t → Sel N d) → Bool) (ht : 0 < t) (e₀ : Fin N) (k : Fin d) (v₀ : V)
    (hadm : adm (fun _ => (e₀, k.succ)) = true) :
    (Fintype.card V : ℝ≥0∞)⁻¹ ≤
      advantage (scheme (V := V) (d := d) secrets allowed adm ht)
        (guesserLink e₀ k v₀) := by
  rw [advantage_eq]
  have hwin : ∀ (H : In X V d → V) (x : Fin N → X), chainOut H x e₀ k.castSucc = v₀ →
      wins (scheme secrets allowed adm ht) H (x, commit H x)
        (.done (fun _ => (e₀, k.succ)) (fun _ => .inr v₀)) := by
    intro H x hv
    refine ⟨_, _, Requests.empty, rfl, ?_, ?_⟩
    · rw [verify_iff, pk_eq]
      refine ⟨hadm, fun _ => ?_⟩
      have h1 : Val.toIn (d := d) k.succ (.inr v₀) = some (honestIn H x e₀ k.succ) := by
        rw [← hv]; exact toIn_honestVal H x e₀ k.succ
      dsimp only
      rw [checkOpening, h1]
      dsimp only
      rw [evalIn_honestIn]
      simp
    · rw [(scheme secrets allowed adm ht).mall_empty]
      exact Set.notMem_empty _
  have hfixed : ∀ x : Fin N → X,
      (Fintype.card V : ℝ≥0∞)⁻¹ ≤
        Pr{let H ← $ᵗ (In X V d → V)}[chainOut H x e₀ k.castSucc = v₀] := by
    intro x
    rw [← bind_pure_comp, prEvent_mix (inputsLt k.val)]
    have hlow : ∀ H_pre : In X V d → V,
        prEvent ($ᵗ (In X V d → V) >>= fun H_rest =>
          pure (chainOut (mix (inputsLt k.val) H_pre H_rest) x e₀ k.castSucc = v₀)) =
          Pr{let u ← $ᵗ V}[u = v₀] := by
      intro H_pre
      let p_in := honestIn H_pre x e₀ k.castSucc
      have hp : ∀ H_rest : In X V d → V,
          chainOut (mix (inputsLt k.val) H_pre H_rest) x e₀ k.castSucc = H_rest p_in := by
        intro H_rest
        rw [← apply_honestIn]
        have hin : honestIn (mix (inputsLt k.val) H_pre H_rest) x e₀ k.castSucc = p_in :=
          honestIn_congr x e₀ k.castSucc fun q hq => by
            have hqv : q.level.val < k.val := hq
            simp only [mix, mem_inputsLt, hqv, ↓reduceIte]
        rw [hin]
        have hnl : p_in ∉ inputsLt (X := X) (V := V) (d := d) k.val := by
          rw [mem_inputsLt, honestIn_level]; exact Nat.lt_irrefl _
        simp only [mix, hnl, ↓reduceIte]
      simp only [hp]
      rw [prEvent_resample p_in]
      simp only [Function.update_self]
      rw [prEvent_bind_bind_swap, OracleComp.prEvent_bind_const]
      simp [bind_pure_comp]
    rw [prEvent_bind_congr' ($ᵗ (In X V d → V)) _
      (fun _ => (fun u => u = v₀) <$> ($ᵗ V)) hlow,
      OracleComp.prEvent_bind_const, SampleableType.prEvent_uniformSample_eq_singleton]
  calc (Fintype.card V : ℝ≥0∞)⁻¹
      = Pr{let _x ← secrets; let u ← $ᵗ V}[u = v₀] := by
        rw [OracleComp.prEvent_bind_const, SampleableType.prEvent_uniformSample_eq_singleton]
    _ ≤ Pr{let x ← secrets; let H ← $ᵗ (In X V d → V)}[chainOut H x e₀ k.castSucc = v₀] := by
        refine prEvent_bind_mono secrets _ _ fun x _ => ?_
        rw [SampleableType.prEvent_uniformSample_eq_singleton]
        exact hfixed x
    _ = Pr{let H ← $ᵗ (In X V d → V); let x ← secrets}[chainOut H x e₀ k.castSucc = v₀] :=
        prEvent_bind_map_swap _ _ _
    _ ≤ _ := by
        simp only [guesserLink, prEvent_norm]
        exact prEvent_bind_mono _ _ _ fun H _ => prEvent_mono _ _ _ fun x hx => hwin H x hx

end uniform

/-! ## Concrete numerical instances (2-link and 3-link chains) -/

/-- Two-link chains (`d = 1`, `N = 2`, so `E = 4` links), matching the structure of PQSB-segwit
    pin tags (`RIPEMD160 ∘ SHA256`), with 10-bit secrets and 10-bit hash values and `Q = 0`:
    advantage is at most `19 / 1024 < 1`. -/
theorem example_twoLink_le
    (adv : Adversary (In (Fin 1024) (Fin 1024) 1) (Fin 1024) (Fin 2 → Fin 1024)
      (Sel 2 1) (Val (Fin 1024) (Fin 1024)) 1)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within 0) :
    advantage (scheme (d := 1)
      (uniformSecrets (fun _ : Fin 2 => (id : Fin 1024 → Fin 1024)))
      (fun _ _ _ => true) (fun _ => true) Nat.one_pos) adv ≤ 19 / 1024 := by
  have h := advantage_uniform_le_add_choose (d := 1)
    (fun _ : Fin 2 => (id : Fin 1024 → Fin 1024)) (fun _ => Function.injective_id)
    (fun _ _ _ => true) (fun _ => true) Nat.one_pos adv 0 hQ
  refine h.trans (le_of_eq ?_)
  have hc4 : (2 * (1 + 1)).choose 2 = 6 := by decide
  have hc2 : (2 : ℕ).choose 2 = 1 := by decide
  simp only [hc4, hc2, Fintype.card_fin, Nat.cast_zero, zero_add, one_mul, Nat.cast_one,
    Nat.cast_ofNat, div_eq_mul_inv]
  ring

theorem example_twoLink_lt_one : (19 : ℝ≥0∞) / 1024 < 1 :=
  (ENNReal.div_lt_iff (by norm_num) (by norm_num)).mpr (by norm_num)

/-- In the 2-link numerical instance, guessing the intermediate link at depth `1` achieves
    advantage between `1/1024` and `19/1024`. -/
theorem example_twoLink_guesser :
    (1024 : ℝ≥0∞)⁻¹ ≤ advantage (scheme (d := 1)
        (uniformSecrets (fun _ : Fin 2 => (id : Fin 1024 → Fin 1024)))
        (fun _ _ _ => true) (fun _ => true) Nat.one_pos)
        (guesserLink (X := Fin 1024) (V := Fin 1024) (N := 2) (d := 1) (t := 1) 0 0 0) ∧
      advantage (scheme (d := 1)
        (uniformSecrets (fun _ : Fin 2 => (id : Fin 1024 → Fin 1024)))
        (fun _ _ _ => true) (fun _ => true) Nat.one_pos)
        (guesserLink (X := Fin 1024) (V := Fin 1024) (N := 2) (d := 1) (t := 1) 0 0 0) ≤
        19 / 1024 := by
  refine ⟨?_, example_twoLink_le _ (guesserLink_within 0 0 0)⟩
  have h := guesserLink_advantage_ge (X := Fin 1024) (V := Fin 1024) (N := 2) (d := 1) (t := 1)
    (uniformSecrets (fun _ : Fin 2 => (id : Fin 1024 → Fin 1024)))
    (fun _ _ _ => true) (fun _ => true) Nat.one_pos 0 0 0 rfl
  simpa using h

/-- Three-link chains (`d = 2`, `N = 2`, so `E = 6` links), matching the 3-link structure of
    PQSB-legacy auxiliary chains, with 10-bit secrets and 10-bit hash values and `Q = 0`:
    advantage is at most `34 / 1024 < 1`. -/
theorem example_threeLink_le
    (adv : Adversary (In (Fin 1024) (Fin 1024) 2) (Fin 1024) (Fin 2 → Fin 1024)
      (Sel 2 2) (Val (Fin 1024) (Fin 1024)) 1)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within 0) :
    advantage (scheme (d := 2)
      (uniformSecrets (fun _ : Fin 2 => (id : Fin 1024 → Fin 1024)))
      (fun _ _ _ => true) (fun _ => true) Nat.one_pos) adv ≤ 34 / 1024 := by
  have h := advantage_uniform_le_add_choose (d := 2)
    (fun _ : Fin 2 => (id : Fin 1024 → Fin 1024)) (fun _ => Function.injective_id)
    (fun _ _ _ => true) (fun _ => true) Nat.one_pos adv 0 hQ
  refine h.trans (le_of_eq ?_)
  have hc6 : (2 * (2 + 1)).choose 2 = 15 := by decide
  have hc2 : (2 : ℕ).choose 2 = 1 := by decide
  simp only [hc6, hc2, Fintype.card_fin, Nat.cast_zero, zero_add, one_mul, Nat.cast_one,
    Nat.cast_ofNat, div_eq_mul_inv]
  ring

theorem example_threeLink_lt_one : (34 : ℝ≥0∞) / 1024 < 1 :=
  (ENNReal.div_lt_iff (by norm_num) (by norm_num)).mpr (by norm_num)

end Introspection.Malleable.HashChain
