import Introspection.Malleable.Basic
import Introspection.Malleable.Guess
import Introspection.Malleable.Uniform

/-! Proposition 1 of the paper (`prop:hash`) for hash chains of arbitrary length `L = d + 1`.

    There are `N` entries, each a hash chain of `d + 1` links (`E = N * (d + 1)` links total):
    * level `0` hashes a secret `x e : X` via `H (.inl (x e)) : V`,
    * levels `1, …, d` hash the previous link value `v : V` via `H (.inr (j, v)) : V`,
    * the public commitment of entry `e` is the final link output `commit H x e : V`.

    A selection `(e, r) : Fin N × Fin (d + 1)` opens entry `e` at depth `r`, revealing `x e` when
    `r = 0` and the `r`-th link value when `r > 0`. Verification hashes the supplied opening
    forward `d + 1 - r` steps and compares with `p e`. The variants of answered requests `τ` are
    the valid pairs all of whose openings are contained in `τ` or follow from openings in `τ` by
    hashing forward.

    Setting `d = 0` recovers plain commitments (`L = 1`); `d = 1` models two-link chains such as
    the PQSB-segwit pin tags (`RIPEMD160 ∘ SHA256`); `d = 2` models three-link chains such as the
    PQSB-legacy auxiliary chain (with each chain step modeled as an independent random oracle).

    Main bounds, for `E = N * (d + 1)` links and secrets with guessing bound `ε` (`GuessBound`):
    * `advantage_distinct_le`: on distinct secrets and distinct chain outputs,
        `Pr[wins ∧ Injective x ∧ ChainDistinct H x] ≤ (Q + 1) * E * (2 / |V| + ε)`.
    * `advantage_le_add_collision`: unconditionally,
        `advantage ≤ (Q + 1) * E * (2 / |V| + ε) + (E.choose 2) / |V| + Pr[¬ Injective x]`.
    * `advantage_le_of_injective`: when secrets are always distinct,
        `advantage ≤ (Q + 1) * E * (2 / |V| + ε) + (E.choose 2) / |V|`. -/
namespace Introspection.Malleable.HashChain
open OracleComp OracleSpec CommitReveal
open scoped ENNReal

/-! ## Types, chains, and forward hashing -/

/-- Level-separated oracle inputs for hash chains of length `d + 1`:
    level `0` takes a root secret in `X`, and level `j + 1` (`j : Fin d`) takes a link value
    in `V`. -/
abbrev In (X V : Type) (d : ℕ) := X ⊕ (Fin d × V)

/-- Openings revealed by a hash-chain signature: root secrets (`Sum.inl`) at depth `0` and
    intermediate link values (`Sum.inr`) at depths `1, …, d`. -/
abbrev Val (X V : Type) := X ⊕ V

/-- A selection names an entry `e : Fin N` and an opening depth `r : Fin (d + 1)`. -/
abbrev Sel (N d : ℕ) := Fin N × Fin (d + 1)

/-- The chain level `0, …, d` of an oracle input. -/
def In.level {X V : Type} {d : ℕ} : In X V d → Fin (d + 1)
  | .inl _ => ⟨0, Nat.zero_lt_succ d⟩
  | .inr (j, _) => j.succ

/-- Underlying opening value of an oracle input. -/
def In.toVal {X V : Type} {d : ℕ} : In X V d → Val X V
  | .inl x => .inl x
  | .inr (_, v) => .inr v

/-- Interpret an opening `s` at depth `r` as an oracle input of level `r`, failing if the
    opening's variant (`X` vs `V`) does not match whether `r = 0`. -/
def Val.toIn {X V : Type} {d : ℕ} : Fin (d + 1) → Val X V → Option (In X V d)
  | ⟨0, _⟩, .inl x => some (.inl x)
  | ⟨k + 1, hk⟩, .inr v => some (.inr (⟨k, Nat.lt_of_succ_lt_succ hk⟩, v))
  | _, _ => none

theorem Val.toIn_eq_some_iff {X V : Type} {d : ℕ} {r : Fin (d + 1)} {s : Val X V}
    {q : In X V d} :
    Val.toIn r s = some q ↔ q.level = r ∧ q.toVal = s := by
  cases r with
  | mk rv hrv =>
    cases rv with
    | zero =>
      cases s <;> cases q with
      | inl x => simp [Val.toIn, In.level, In.toVal, eq_comm]
      | inr p => simp [Val.toIn, In.level, In.toVal]
    | succ k =>
      cases s <;> cases q with
      | inl x => simp [Val.toIn, In.level, In.toVal]
      | inr p =>
        rcases p with ⟨j, v⟩
        simp only [Val.toIn, In.level, In.toVal, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq,
          Fin.ext_iff, Fin.val_succ, Nat.succ.injEq]
        tauto

theorem Val.toIn_toVal {X V : Type} {d : ℕ} (q : In X V d) :
    Val.toIn q.level q.toVal = some q :=
  Val.toIn_eq_some_iff.mpr ⟨rfl, rfl⟩

/-- Helper for computing the output of step `k` (`0 ≤ k ≤ d`) of chain `e`. -/
def chainOutAux {X V : Type} {N d : ℕ} (H : In X V d → V) (x : Fin N → X) (e : Fin N) :
    (k : ℕ) → k ≤ d → V
  | 0, _ => H (.inl (x e))
  | k + 1, hk => H (.inr (⟨k, hk⟩, chainOutAux H x e k (Nat.le_of_succ_le hk)))

/-- Output of link `k : Fin (d + 1)` of chain `e` (so `k = 0` is `H₀(x e)` and `k = d` is the
    public commitment). -/
def chainOut {X V : Type} {N d : ℕ} (H : In X V d → V) (x : Fin N → X) (e : Fin N)
    (k : Fin (d + 1)) : V :=
  chainOutAux H x e k.val (Nat.le_of_lt_succ k.isLt)

/-- Public commitment of entry `e` (the final link output at level `d`). -/
def commit {X V : Type} {N d : ℕ} (H : In X V d → V) (x : Fin N → X) (e : Fin N) : V :=
  chainOut H x e ⟨d, Nat.lt_succ_self d⟩

/-- The honest oracle input at level `k` for entry `e`. -/
def honestIn {X V : Type} {N d : ℕ} (H : In X V d → V) (x : Fin N → X) (e : Fin N) :
    Fin (d + 1) → In X V d
  | ⟨0, _⟩ => .inl (x e)
  | ⟨k + 1, hk⟩ => .inr (⟨k, Nat.lt_of_succ_lt_succ hk⟩,
      chainOut H x e ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩)

/-- The honest opening at depth `r` for entry `e`. -/
def honestVal {X V : Type} {N d : ℕ} (H : In X V d → V) (x : Fin N → X) (e : Fin N)
    (r : Fin (d + 1)) : Val X V :=
  (honestIn H x e r).toVal

theorem honestIn_level {X V : Type} {N d : ℕ} (H : In X V d → V) (x : Fin N → X) (e : Fin N)
    (k : Fin (d + 1)) : (honestIn H x e k).level = k := by
  cases k with
  | mk kv hkv =>
    cases kv <;> rfl

theorem apply_honestIn {X V : Type} {N d : ℕ} (H : In X V d → V) (x : Fin N → X) (e : Fin N)
    (k : Fin (d + 1)) : H (honestIn H x e k) = chainOut H x e k := by
  cases k with
  | mk kv hkv =>
    cases kv <;> rfl

theorem toIn_honestVal {X V : Type} {N d : ℕ} (H : In X V d → V) (x : Fin N → X) (e : Fin N)
    (r : Fin (d + 1)) : Val.toIn r (honestVal H x e r) = some (honestIn H x e r) := by
  rw [Val.toIn_eq_some_iff]
  exact ⟨honestIn_level H x e r, rfl⟩

/-- Given value `v` at output level `j`, hash forward through steps `j + 1, …, k` (`k ≤ d`). -/
def hashTo {X V : Type} {d : ℕ} (H : In X V d → V) (j : ℕ) (v : V) : (k : ℕ) → k ≤ d → V
  | 0, _ => v
  | k + 1, hk =>
    if k < j then v
    else H (.inr (⟨k, hk⟩, hashTo H j v k (Nat.le_of_succ_le hk)))

theorem hashTo_self {X V : Type} {d : ℕ} (H : In X V d → V) (j : ℕ) (v : V) (hj : j ≤ d) :
    hashTo H j v j hj = v := by
  cases j with
  | zero => rfl
  | succ k => simp [hashTo]

theorem hashTo_succ {X V : Type} {d : ℕ} (H : In X V d → V) (j : ℕ) (v : V) (k : ℕ)
    (hjk : j ≤ k) (hk : k + 1 ≤ d) :
    hashTo H j v (k + 1) hk = H (.inr (⟨k, hk⟩, hashTo H j v k (Nat.le_of_succ_le hk))) := by
  simp [hashTo, Nat.not_lt.mpr hjk]

theorem hashTo_chainOut {X V : Type} {N d : ℕ} (H : In X V d → V) (x : Fin N → X) (e : Fin N)
    (j k : ℕ) (hjk : j ≤ k) (hk : k ≤ d) :
    hashTo H j (chainOut H x e ⟨j, Nat.lt_succ_of_le (le_trans hjk hk)⟩) k hk =
      chainOut H x e ⟨k, Nat.lt_succ_of_le hk⟩ := by
  induction k with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero hjk
    subst hj; rfl
  | succ k ih =>
    by_cases heq : j = k + 1
    · subst heq
      exact hashTo_self H (k + 1) _ hk
    · have hjk' : j ≤ k := by omega
      rw [hashTo_succ H j _ k hjk' hk, ih hjk' (Nat.le_of_succ_le hk)]
      rfl

/-- Evaluate an oracle input `q` all the way forward to the commitment level `d`. -/
def evalIn {X V : Type} {d : ℕ} (H : In X V d → V) (q : In X V d) : V :=
  hashTo H q.level.val (H q) d (le_refl d)

theorem evalIn_honestIn {X V : Type} {N d : ℕ} (H : In X V d → V) (x : Fin N → X) (e : Fin N)
    (r : Fin (d + 1)) : evalIn H (honestIn H x e r) = commit H x e := by
  unfold evalIn commit
  rw [honestIn_level, apply_honestIn H x e r]
  exact hashTo_chainOut H x e r.val d (Nat.le_of_lt_succ r.isLt) (le_refl d)

/-- Advance an oracle input `q` forward to level `k` (`q.level ≤ k`). -/
def walkIn {X V : Type} {d : ℕ} (H : In X V d → V) (q : In X V d) (k : Fin (d + 1))
    (h : q.level ≤ k) : In X V d :=
  if heq : q.level = k then q
  else
    have hlt : q.level.val < k.val := lt_of_le_of_ne h (fun hv => heq (Fin.ext hv))
    .inr (⟨k.val - 1, by omega⟩, hashTo H q.level.val (H q) (k.val - 1) (by omega))

theorem walkIn_level {X V : Type} {d : ℕ} (H : In X V d → V) (q : In X V d) (k : Fin (d + 1))
    (h : q.level ≤ k) : (walkIn H q k h).level = k := by
  unfold walkIn
  split_ifs with heq
  · exact heq
  · have hlt : q.level.val < k.val := lt_of_le_of_ne h (fun hv => heq (Fin.ext hv))
    ext
    simp only [In.level, Fin.val_succ]
    omega

theorem walkIn_self {X V : Type} {d : ℕ} (H : In X V d → V) (q : In X V d) :
    walkIn H q q.level le_rfl = q := by
  simp [walkIn]

theorem apply_walkIn {X V : Type} {d : ℕ} (H : In X V d → V) (q : In X V d) (k : Fin (d + 1))
    (h : q.level ≤ k) :
    H (walkIn H q k h) = hashTo H q.level.val (H q) k.val (Nat.le_of_lt_succ k.isLt) := by
  unfold walkIn
  split_ifs with heq
  · subst heq
    exact (hashTo_self H q.level.val (H q) _).symm
  · cases k with
    | mk kv hkv =>
      have hlt : q.level.val < kv := lt_of_le_of_ne h (fun hv => heq (Fin.ext hv))
      cases kv with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel]
        exact (hashTo_succ H q.level.val (H q) m (by omega) (Nat.le_of_lt_succ hkv)).symm

theorem walkIn_honestIn {X V : Type} {N d : ℕ} (H : In X V d → V) (x : Fin N → X) (e : Fin N)
    (r k : Fin (d + 1)) (h : r ≤ k) :
    walkIn H (honestIn H x e r) k (by rw [honestIn_level]; exact h) = honestIn H x e k := by
  unfold walkIn
  split_ifs with heq
  · have hrk : r = k := by rwa [honestIn_level] at heq
    subst hrk; rfl
  · cases k with
    | mk kv hkv =>
      have hne : r.val ≠ kv := fun hrk => heq (by rw [honestIn_level]; exact Fin.ext hrk)
      have hlt : r.val < kv := lt_of_le_of_ne h hne
      cases kv with
      | zero => omega
      | succ m =>
        dsimp only
        have hval : hashTo H (honestIn H x e r).level.val (H (honestIn H x e r)) m
            (Nat.le_of_succ_le (Nat.le_of_lt_succ hkv)) =
            chainOut H x e ⟨m, Nat.lt_trans (Nat.lt_succ_self m) hkv⟩ := by
          rw [honestIn_level, apply_honestIn H x e r]
          exact hashTo_chainOut H x e r.val m (by omega) (by omega)
        exact congrArg (fun v => (Sum.inr (⟨m, Nat.le_of_lt_succ hkv⟩, v) : In X V d)) hval

theorem walkIn_congr_arg {X V : Type} {d : ℕ} (H : In X V d → V) {q₁ q₂ : In X V d}
    (heq : q₁ = q₂) (k : Fin (d + 1)) (h : q₁.level ≤ k) :
    walkIn H q₁ k h = walkIn H q₂ k (heq ▸ h) := by
  subst heq; rfl

theorem hashTo_congr {X V : Type} {d : ℕ} {H H' : In X V d → V} (j : ℕ) (v : V)
    (k : ℕ) (hk : k ≤ d)
    (hH : ∀ q : In X V d, j < q.level.val → q.level.val ≤ k → H q = H' q) :
    hashTo H j v k hk = hashTo H' j v k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold hashTo
    split_ifs with hlt
    · rfl
    · rw [ih (Nat.le_of_succ_le hk) (fun q h1 h2 => hH q h1 (Nat.le_succ_of_le h2))]
      exact hH (.inr (⟨k, hk⟩, _)) (by simp [In.level]; omega) (by simp [In.level])

theorem chainOut_congr {X V : Type} {N d : ℕ} {H H' : In X V d → V} (x : Fin N → X) (e : Fin N)
    (k : Fin (d + 1)) (hH : ∀ q : In X V d, q.level ≤ k → H q = H' q) :
    chainOut H x e k = chainOut H' x e k := by
  cases k with
  | mk kv hkv =>
    unfold chainOut
    induction kv with
    | zero => exact hH (.inl (x e)) (by simp [In.level])
    | succ m ih =>
      simp only [chainOutAux]
      rw [ih (Nat.lt_of_succ_lt hkv) (fun q hq => hH q (le_trans hq (Fin.mk_le_mk.mpr (Nat.le_succ m))))]
      exact hH (.inr (⟨m, Nat.le_of_lt_succ hkv⟩, _)) (by simp [In.level])

theorem honestIn_congr {X V : Type} {N d : ℕ} {H H' : In X V d → V} (x : Fin N → X) (e : Fin N)
    (k : Fin (d + 1)) (hH : ∀ q : In X V d, q.level < k → H q = H' q) :
    honestIn H x e k = honestIn H' x e k := by
  cases k with
  | mk kv hkv =>
    cases kv with
    | zero => rfl
    | succ m =>
      simp only [honestIn]
      congr 2
      exact chainOut_congr x e ⟨m, by omega⟩
        (fun q hq => hH q (lt_of_le_of_lt hq (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))))

theorem walkIn_congr {X V : Type} {d : ℕ} {H H' : In X V d → V} (q : In X V d) (k : Fin (d + 1))
    (h : q.level ≤ k) (hH : ∀ z : In X V d, z.level < k → H z = H' z) :
    walkIn H q k h = walkIn H' q k h := by
  unfold walkIn
  split_ifs with heq
  · rfl
  · have hlt : q.level < k := lt_of_le_of_ne h heq
    have h1 : H q = H' q := hH q hlt
    have h2 : hashTo H q.level.val (H' q) (k.val - 1) (by omega) =
        hashTo H' q.level.val (H' q) (k.val - 1) (by omega) :=
      hashTo_congr q.level.val (H' q) (k.val - 1) (by omega)
        (fun z _ hz => hH z (by
          change z.level.val < k.val
          have : 0 < k.val := lt_of_le_of_lt (Nat.zero_le _) hlt
          omega))
    dsimp only
    rw [h1, h2]

/-- **Second-preimage step along a forward walk.** If `q` at level `r` differs from `honestIn H x e r`
    yet hashes to `commit H x e`, then there is a level `k` (`r ≤ k`) where `walkIn H q k` differs
    from `honestIn H x e k` while hashing to `chainOut H x e k`. -/
theorem exists_second_preimage_step {X V : Type} {N d : ℕ} (H : In X V d → V) (x : Fin N → X)
    (e : Fin N) (q : In X V d) (hne : q ≠ honestIn H x e q.level)
    (hcom : evalIn H q = commit H x e) :
    ∃ (k : Fin (d + 1)) (h : q.level ≤ k),
      walkIn H q k h ≠ honestIn H x e k ∧ H (walkIn H q k h) = chainOut H x e k := by
  suffices ∀ (m : ℕ) (hm : m ≤ d) (hr : q.level.val ≤ m),
      hashTo H q.level.val (H q) m hm = chainOut H x e ⟨m, Nat.lt_succ_of_le hm⟩ →
      ∃ (k : Fin (d + 1)) (h : q.level ≤ k),
        walkIn H q k h ≠ honestIn H x e k ∧ H (walkIn H q k h) = chainOut H x e k by
    exact this d (le_refl d) (Nat.le_of_lt_succ q.level.isLt) hcom
  intro m
  induction m with
  | zero =>
    intro hm hr hhit
    have hq0 : q.level = ⟨0, Nat.zero_lt_succ d⟩ := Fin.ext (Nat.eq_zero_of_le_zero hr)
    refine ⟨⟨0, Nat.zero_lt_succ d⟩, by rw [hq0], ?_, ?_⟩
    · have hw : walkIn H q ⟨0, Nat.zero_lt_succ d⟩ (by rw [hq0]) = q := by simp [walkIn, hq0]
      rw [hw, ← hq0]; exact hne
    · rw [apply_walkIn H q]; exact hhit
  | succ m ih =>
    intro hm hr hhit
    by_cases hqm : q.level.val = m + 1
    · have hqk : q.level = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := Fin.ext hqm
      refine ⟨⟨m + 1, Nat.lt_succ_of_le hm⟩, by rw [hqk], ?_, ?_⟩
      · have hw : walkIn H q ⟨m + 1, Nat.lt_succ_of_le hm⟩ (by rw [hqk]) = q := by
          simp [walkIn, hqk]
        rw [hw, ← hqk]; exact hne
      · rw [apply_walkIn H q]; exact hhit
    · have hrm : q.level.val ≤ m := by omega
      by_cases hprev : hashTo H q.level.val (H q) m (Nat.le_of_succ_le hm) =
          chainOut H x e ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩
      · exact ih (Nat.le_of_succ_le hm) hrm hprev
      · refine ⟨⟨m + 1, Nat.lt_succ_of_le hm⟩, Fin.mk_le_mk.mpr hr, ?_, ?_⟩
        · intro heq
          have hne_lvl : q.level ≠ ⟨m + 1, Nat.lt_succ_of_le hm⟩ :=
            fun h => hqm (congrArg Fin.val h)
          have h1 : walkIn H q ⟨m + 1, Nat.lt_succ_of_le hm⟩ (Fin.mk_le_mk.mpr hr) =
              .inr (⟨m, hm⟩, hashTo H q.level.val (H q) m (Nat.le_of_succ_le hm)) := by
            simp [walkIn, hne_lvl]
          rw [h1, honestIn] at heq
          simp only [Sum.inr.injEq, Prod.mk.injEq] at heq
          exact hprev heq.2
        · exact (apply_walkIn H q ⟨m + 1, Nat.lt_succ_of_le hm⟩ (Fin.mk_le_mk.mpr hr)).trans hhit

/-! ## The malleable multi-time signature scheme -/

section scheme
variable {X V : Type} {N d t : ℕ}

/-- An opening `y` at depth `r` is derivable from the answered requests `τ` if some reply
    `((e', r'), v')` in `τ` hashes forward to `y` at depth `r`. -/
def Derivable' (H : In X V d → V) (τ : Requests (Sel N d) (Val X V) t)
    (r : Fin (d + 1)) (y : Val X V) : Prop :=
  ∃ j m v, τ j = some (m, v) ∧
    ∃ (q' q : In X V d) (h : q'.level ≤ r),
      Val.toIn m.2 v = some q' ∧ Val.toIn r y = some q ∧ walkIn H q' r h = q

theorem Derivable'.mono {H : In X V d → V} {τ τ' : Requests (Sel N d) (Val X V) t}
    (hle : τ.le τ') {r : Fin (d + 1)} {y : Val X V} (h : Derivable' H τ r y) :
    Derivable' H τ' r y := by
  obtain ⟨j, m, v, hj, rest⟩ := h
  exact ⟨j, m, v, hle j (m, v) hj, rest⟩

theorem Derivable'_of_honest {H : In X V d → V} {x : Fin N → X}
    {τ : Requests (Sel N d) (Val X V) t} {j : Fin t} {e : Fin N} {r' r : Fin (d + 1)}
    (hj : τ j = some ((e, r'), honestVal H x e r')) (hr : r' ≤ r) :
    Derivable' H τ r (honestVal H x e r) := by
  refine ⟨j, (e, r'), honestVal H x e r', hj, honestIn H x e r', honestIn H x e r,
    by rw [honestIn_level]; exact hr, toIn_honestVal H x e r', toIn_honestVal H x e r, ?_⟩
  exact walkIn_honestIn H x e r' r hr

/-- Check that a single opening `s` matches commitment `p m.1` from depth `m.2`. -/
def checkOpening [DecidableEq V] (H : In X V d → V) (p : Fin N → V) (m : Sel N d)
    (s : Val X V) : Bool :=
  match Val.toIn m.2 s with
  | some q => decide (evalIn H q = p m.1)
  | none => false

/-- The hash-chain commit-and-reveal scheme as a malleable `t`-time signature
    (Definition 4, Proposition 1 for hash chains of length `d + 1`). -/
def scheme [DecidableEq V] (secrets : ProbComp (Fin N → X))
    (allowed : (Fin t → Option (Sel N d)) → Fin t → Sel N d → Bool)
    (adm : (Fin t → Sel N d) → Bool) (ht : 0 < t) :
    Scheme (In X V d) V ((Fin N → X) × (Fin N → V)) (Fin N → V) (Sel N d) (Val X V) t where
  keygen H := do
    let x ← secrets
    return (x, commit H x)
  pk k := k.2
  sign H k _ m := honestVal H k.1 m.1 m.2
  allowed := allowed
  verify H p n s := adm n && decide (∀ i, checkOpening H p (n i) (s i) = true)
  mall H p τ := {z | (adm z.1 && decide (∀ i, checkOpening H p (z.1 i) (z.2 i) = true)) = true ∧
    ∀ i, Derivable' H τ (z.1 i).2 (z.2 i)}
  mall_mono := by
    intro H p τ τ' hle z hz
    exact ⟨hz.1, fun i => (hz.2 i).mono hle⟩
  mall_empty := by
    intro H p
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_forall]
    intro _
    refine ⟨⟨0, ht⟩, fun ⟨j, m, v, hj, _⟩ => ?_⟩
    simp [Requests.empty] at hj
  mall_self := by
    intro H k n hv
    refine ⟨hv, fun i => ?_⟩
    have hq := toIn_honestVal H k.1 (n i).1 (n i).2
    refine ⟨i, n i, honestVal H k.1 (n i).1 (n i).2, rfl,
      honestIn H k.1 (n i).1 (n i).2, honestIn H k.1 (n i).1 (n i).2,
      by rw [honestIn_level], hq, hq, walkIn_honestIn H k.1 (n i).1 (n i).2 (n i).2 le_rfl⟩

section spec
variable [DecidableEq V] (secrets : ProbComp (Fin N → X))
  (allowed : (Fin t → Option (Sel N d)) → Fin t → Sel N d → Bool)
  (adm : (Fin t → Sel N d) → Bool) (ht : 0 < t)

/-- Key generation draws the secrets and computes each entry's chain commitment. -/
theorem keygen_eq (H : In X V d → V) : (scheme secrets allowed adm ht).keygen H =
    (do let x ← secrets; return (x, commit H x)) := rfl

/-- The public key is the vector of chain commitments. -/
theorem pk_eq (k : (Fin N → X) × (Fin N → V)) : (scheme secrets allowed adm ht).pk k = k.2 := rfl

/-- The signature component for selection `(e, r)` is the honest opening of entry `e` at depth `r`. -/
theorem sign_eq (H : In X V d → V) (k : (Fin N → X) × (Fin N → V)) (i : Fin t) (m : Sel N d) :
    (scheme secrets allowed adm ht).sign H k i m = honestVal H k.1 m.1 m.2 := rfl

/-- Verification accepts exactly admissible selection tuples whose openings hash forward to the
    selected commitments. -/
theorem verify_iff (H : In X V d → V) (p : Fin N → V) (n : Fin t → Sel N d) (s : Fin t → Val X V) :
    (scheme secrets allowed adm ht).verify H p n s = true ↔
      adm n = true ∧ ∀ i, checkOpening H p (n i) (s i) = true := by
  simp [scheme]

/-- The variants of `τ` are the valid pairs all of whose openings are contained in `τ` or follow
    from openings in `τ` by hashing forward. -/
theorem mem_mall_iff (H : In X V d → V) (p : Fin N → V) (τ : Requests (Sel N d) (Val X V) t)
    (n : Fin t → Sel N d) (s : Fin t → Val X V) :
    (n, s) ∈ (scheme secrets allowed adm ht).mall H p τ ↔
      (scheme secrets allowed adm ht).verify H p n s = true ∧
        ∀ i, Derivable' H τ (n i).2 (s i) :=
  Iff.rfl

/-- Honest forward hashing is allowed as a variant: if every target component `(n i).1` has been
    opened in `τ` at some depth `r' ≤ (n i).2`, then the honest openings at `n` belong to `mall`. -/
theorem mem_mall_of_honest_forward (H : In X V d → V) (x : Fin N → X)
    (τ : Requests (Sel N d) (Val X V) t) (n : Fin t → Sel N d) (hadm : adm n = true)
    (hcov : ∀ i, ∃ j r', r' ≤ (n i).2 ∧ τ j = some (((n i).1, r'), honestVal H x (n i).1 r')) :
    (n, fun i => honestVal H x (n i).1 (n i).2) ∈
      (scheme secrets allowed adm ht).mall H (commit H x) τ := by
  refine ⟨?_, fun i => ?_⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hadm, fun i => ?_⟩
    simp only [checkOpening, toIn_honestVal, evalIn_honestIn, decide_true]
  · obtain ⟨j, r', hle, hj⟩ := hcov i
    exact Derivable'_of_honest hj hle

end spec

end scheme

/-! ## Chain distinctness and keygen collision bound -/

section distinct
variable {X V : Type} {N d : ℕ}

/-- All `N` chain outputs are pairwise distinct at every level `0, …, d` (including all
    intermediate link outputs and all public commitments). -/
def ChainDistinct (H : In X V d → V) (x : Fin N → X) : Prop :=
  ∀ k : Fin (d + 1), Function.Injective (fun e => chainOut H x e k)

/-- All `N` honest inputs are pairwise distinct at every level `0, …, d` when secrets and chain
    outputs are distinct. -/
theorem honestIn_injective {H : In X V d → V} {x : Fin N → X}
    (hx : Function.Injective x) (hd : ChainDistinct H x) (k : Fin (d + 1)) :
    Function.Injective (fun e => honestIn H x e k) := by
  cases k with
  | mk kv hkv =>
    cases kv with
    | zero =>
      intro e₁ e₂ h
      exact hx (Sum.inl.inj h)
    | succ m =>
      intro e₁ e₂ h
      have h' : chainOut H x e₁ ⟨m, by omega⟩ = chainOut H x e₂ ⟨m, by omega⟩ :=
        (Prod.mk.inj (Sum.inr.inj h)).2
      exact hd ⟨m, by omega⟩ h'

/-- Partial distinctness up to level `m`: outputs at all levels `< m` are injective. -/
def ChainDistinctLt (H : In X V d → V) (x : Fin N → X) (m : ℕ) : Prop :=
  ∀ k : Fin (d + 1), k.val < m → Function.Injective (fun e => chainOut H x e k)

theorem chainDistinct_iff (H : In X V d → V) (x : Fin N → X) :
    ChainDistinct H x ↔ ChainDistinctLt H x (d + 1) :=
  ⟨fun h k _ => h k, fun h k => h k k.isLt⟩

variable [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V] [SampleableType V]

/-- For fixed distinct inputs at level `k`, the probability that two entries collide at level `k`
    is at most `(N choose 2) / |V|`. -/
theorem level_collision_le (L_pre : List (In X V d)) (H_pre : In X V d → V)
    (inp : Fin N → In X V d) (hinj : Function.Injective inp) (hfresh : ∀ e, inp e ∉ L_pre) :
    Pr{let H_rest ← $ᵗ (In X V d → V)}[
        ¬ Function.Injective (fun e => mix L_pre H_pre H_rest (inp e))] ≤
      ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
  classical
  have hcard : (Finset.powersetCard 2 (Finset.univ : Finset (Fin N))).card = N.choose 2 := by simp
  rw [← hcard]
  refine le_trans (prEvent_mono _ _ (fun H_rest =>
      ∃ S ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin N)),
        ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ H_rest (inp a) = H_rest (inp b)) ?_)
    (prEvent_exists_finset_le_card_mul _ _ _ ?_)
  · intro H_rest hni
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨a, b, hab, hne⟩ := hni
    simp only [mix, hfresh a, hfresh b, ↓reduceIte] at hab
    exact ⟨{a, b}, by simp [Finset.mem_powersetCard, Finset.card_pair hne], a, by simp, b,
      by simp, hne, hab⟩
  · intro S hS
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
    refine le_trans (prEvent_mono _ _ (fun H_rest : In X V d → V => H_rest (inp a) = H_rest (inp b)) ?_) ?_
    · rintro H_rest ⟨c, hc, d', hd', hcd, heq⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd'
      rcases hc with rfl | rfl <;> rcases hd' with rfl | rfl
      · exact (hcd rfl).elim
      · exact heq
      · exact heq.symm
      · exact (hcd rfl).elim
    · rw [← bind_pure_comp, prEvent_resample (inp a)]
      have hne : inp b ≠ inp a := fun h => hab (hinj h).symm
      simp only [Function.update_self, Function.update_of_ne hne]
      rw [prEvent_bind_bind_swap]
      refine prEvent_bind_le _ _ fun g _ => ?_
      have h1 : prEvent ($ᵗ V >>= fun u => pure (u = g (inp b))) =
          Pr{let u ← $ᵗ V}[u = g (inp b)] := by simp [bind_pure_comp]
      rw [h1]
      exact (SampleableType.prEvent_uniformSample_eq_singleton (g (inp b))).le

/-- List of all oracle inputs strictly below level `m`. -/
noncomputable def inputsLt (m : ℕ) : List (In X V d) :=
  (Finset.univ.filter fun q : In X V d => q.level.val < m).toList

omit [DecidableEq X] [DecidableEq V] [SampleableType V] in
theorem mem_inputsLt {m : ℕ} {q : In X V d} : q ∈ inputsLt (X := X) (V := V) (d := d) m ↔ q.level.val < m := by
  simp [inputsLt]

/-- Inductive collision bound across levels `0, …, m - 1`. -/
theorem not_chainDistinctLt_le (x : Fin N → X) (hx : Function.Injective x) :
    ∀ m ≤ d + 1, Pr{let H ← $ᵗ (In X V d → V)}[¬ ChainDistinctLt H x m] ≤
      (m : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
  intro m
  induction m with
  | zero =>
    intro _
    refine le_trans (le_of_eq ?_) zero_le
    exact prEvent_eq_zero_of_forall_not _ _ fun H h => h fun k hk => (Nat.not_lt_zero _ hk).elim
  | succ m ih =>
    intro hm
    let km : Fin (d + 1) := ⟨m, hm⟩
    have hsplit : Pr{let H ← $ᵗ (In X V d → V)}[¬ ChainDistinctLt H x (m + 1)] ≤
        Pr{let H ← $ᵗ (In X V d → V)}[¬ ChainDistinctLt H x m] +
          Pr{let H ← $ᵗ (In X V d → V)}[
            ChainDistinctLt H x m ∧ ¬ Function.Injective (fun e => chainOut H x e km)] := by
      refine (prEvent_mono _ _ _ ?_).trans (prEvent_or_le _ _ _)
      intro H h
      by_cases hlt : ChainDistinctLt H x m
      · refine Or.inr ⟨hlt, fun hinj => h fun k hk => ?_⟩
        by_cases hkm : k.val < m
        · exact hlt k hkm
        · have heq : k = km := Fin.ext (show k.val = m by omega)
          subst heq; exact hinj
      · exact Or.inl hlt
    have hstep : Pr{let H ← $ᵗ (In X V d → V)}[
        ChainDistinctLt H x m ∧ ¬ Function.Injective (fun e => chainOut H x e km)] ≤
        ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
      rw [← bind_pure_comp, prEvent_mix (inputsLt m)]
      refine prEvent_bind_le _ _ fun H_pre _ => ?_
      have h1 : prEvent ($ᵗ (In X V d → V) >>= fun H_rest => pure (
          ChainDistinctLt (mix (inputsLt m) H_pre H_rest) x m ∧
          ¬ Function.Injective (fun e => chainOut (mix (inputsLt m) H_pre H_rest) x e km))) =
          Pr{let H_rest ← $ᵗ (In X V d → V)}[
            ChainDistinctLt (mix (inputsLt m) H_pre H_rest) x m ∧
            ¬ Function.Injective (fun e => chainOut (mix (inputsLt m) H_pre H_rest) x e km)] := by
        simp [bind_pure_comp]
      rw [h1]
      have hpre_eq : ∀ (H_rest : In X V d → V),
          ChainDistinctLt (mix (inputsLt m) H_pre H_rest) x m ↔ ChainDistinctLt H_pre x m := by
        intro H_rest
        refine forall₂_congr fun k hk => ?_
        have hfun : (fun e => chainOut (mix (inputsLt m) H_pre H_rest) x e k) =
            fun e => chainOut H_pre x e k := by
          funext e
          exact chainOut_congr x e k fun q hq => by
            have hlt : q.level.val < m := lt_of_le_of_lt hq hk
            simp only [mix, mem_inputsLt, hlt, ↓reduceIte]
        rw [hfun]
      by_cases hdpre : ChainDistinctLt H_pre x m
      · have hinp_eq : ∀ (H_rest : In X V d → V) (e : Fin N),
            chainOut (mix (inputsLt m) H_pre H_rest) x e km =
              mix (inputsLt m) H_pre H_rest (honestIn H_pre x e km) := by
          intro H_rest e
          rw [← apply_honestIn]
          congr 1
          exact honestIn_congr x e km fun q hq => by
            have hlt : q.level.val < m := hq
            simp only [mix, mem_inputsLt, hlt, ↓reduceIte]
        have hinj_inp : Function.Injective (fun e => honestIn H_pre x e km) := by
          cases m with
          | zero => intro e₁ e₂ h; exact hx (Sum.inl.inj h)
          | succ m' =>
            intro e₁ e₂ h
            exact hdpre ⟨m', by omega⟩ (Nat.lt_succ_self m') (Prod.mk.inj (Sum.inr.inj h)).2
        have hfresh : ∀ e, honestIn H_pre x e km ∉ inputsLt (X := X) (V := V) (d := d) m := by
          intro e hmem
          rw [mem_inputsLt, honestIn_level] at hmem
          exact Nat.lt_irrefl m hmem
        refine le_trans (prEvent_mono _ _ (fun H_rest =>
            ¬ Function.Injective (fun e => mix (inputsLt m) H_pre H_rest (honestIn H_pre x e km))) ?_)
          (level_collision_le (inputsLt m) H_pre (fun e => honestIn H_pre x e km) hinj_inp hfresh)
        intro H_rest h
        have hf : (fun e => chainOut (mix (inputsLt m) H_pre H_rest) x e km) =
            fun e => mix (inputsLt m) H_pre H_rest (honestIn H_pre x e km) :=
          funext (hinp_eq H_rest)
        rw [← hf]; exact h.2
      · refine le_trans (le_of_eq ?_) zero_le
        exact prEvent_eq_zero_of_forall_not _ _ fun H_rest h => hdpre ((hpre_eq H_rest).mp h.1)
    calc _ ≤ (m : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ +
              ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ :=
            hsplit.trans (add_le_add (ih (Nat.le_of_succ_le hm)) hstep)
      _ = ((m + 1 : ℕ) : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
            push_cast; ring

/-- **Keygen chain-collision bound.** For distinct secrets `x`, the probability that any two
    chains collide at any level (intermediate link or commitment) is at most
    `(d + 1) · (N choose 2) / |V|`. -/
theorem not_chainDistinct_le (x : Fin N → X) (hx : Function.Injective x) :
    Pr{let H ← $ᵗ (In X V d → V)}[¬ ChainDistinct H x] ≤
      ((d + 1 : ℕ) : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
  simp only [chainDistinct_iff]
  exact not_chainDistinctLt_le x hx (d + 1) (le_refl _)

omit [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V] [SampleableType V] in
/-- Elementary bound: `(d + 1) · (N choose 2) ≤ (N * (d + 1)) choose 2`. -/
theorem mul_choose_two_le (N d : ℕ) : (d + 1) * N.choose 2 ≤ (N * (d + 1)).choose 2 := by
  rw [Nat.choose_two_right, Nat.choose_two_right]
  have h1 : (d + 1) * (N * (N - 1) / 2) ≤ (d + 1) * (N * (N - 1)) / 2 :=
    Nat.mul_div_le_mul_div_assoc (d + 1) (N * (N - 1)) 2
  refine h1.trans (Nat.div_le_div_right ?_)
  cases N with
  | zero => simp
  | succ n =>
    have hle : n ≤ (n + 1) * (d + 1) - 1 := by
      have : n + 1 ≤ (n + 1) * (d + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos d)
      omega
    calc (d + 1) * ((n + 1) * (n + 1 - 1)) = ((n + 1) * (d + 1)) * n := by simp; ring
      _ ≤ ((n + 1) * (d + 1)) * ((n + 1) * (d + 1) - 1) := Nat.mul_le_mul_left _ hle

end distinct

/-! ## Decisive opening, trace, and exhaustive case split -/

section trace
variable {X V : Type} {N d t : ℕ} [DecidableEq X] [DecidableEq V]

/-- Whether an opening `y` at depth `r` is derivable from honest replies in `τ` (decidable). -/
def isDerivable (H : In X V d → V) (τ : Requests (Sel N d) (Val X V) t)
    (r : Fin (d + 1)) (y : Val X V) : Bool :=
  (List.finRange t).any fun j =>
    match τ j with
    | none => false
    | some (m, v) =>
      match Val.toIn m.2 v, Val.toIn r y with
      | some q', some q =>
        if h : q'.level ≤ r then decide (walkIn H q' r h = q) else false
      | _, _ => false

theorem isDerivable_eq_true_iff (H : In X V d → V) (τ : Requests (Sel N d) (Val X V) t)
    (r : Fin (d + 1)) (y : Val X V) :
    isDerivable H τ r y = true ↔ Derivable' H τ r y := by
  unfold isDerivable Derivable'
  simp only [List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, hj⟩
    cases hτ : τ j with
    | none => simp [hτ] at hj
    | some mv =>
      rcases mv with ⟨m, v⟩
      simp only [hτ] at hj
      cases hq' : Val.toIn m.2 v with
      | none => simp [hq'] at hj
      | some q' =>
        cases hq : Val.toIn r y with
        | none => simp [hq', hq] at hj
        | some q =>
          simp only [hq', hq] at hj
          split_ifs at hj with hle
          exact ⟨j, m, v, hτ, q', q, hle, hq', rfl, of_decide_eq_true hj⟩
  · rintro ⟨j, m, v, hτ, q', q, hle, hq', hq, hw⟩
    refine ⟨j, ?_⟩
    simp [hτ, hq', hq, hle, hw]

/-- First output component `(n i, s i)` whose opening is not derivable from `τ`. -/
def target (H : In X V d → V) (n : Fin t → Sel N d) (s : Fin t → Val X V)
    (τ : Requests (Sel N d) (Val X V) t) : Option (Sel N d × Val X V) :=
  ((List.finRange t).find? (fun i => !(isDerivable H τ (n i).2 (s i)))).map
    fun i => (n i, s i)

theorem target_spec {H : In X V d → V} {n : Fin t → Sel N d} {s : Fin t → Val X V}
    {τ : Requests (Sel N d) (Val X V) t} {m : Sel N d} {y : Val X V}
    (h : target H n s τ = some (m, y)) :
    ¬ Derivable' H τ m.2 y ∧ ∃ i, n i = m ∧ s i = y := by
  unfold target at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨i, hi, heq⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  have h1 := List.find?_some hi
  simp only [Bool.not_eq_true'] at h1
  refine ⟨fun hd => ?_, i, rfl, rfl⟩
  rw [(isDerivable_eq_true_iff H τ (n i).2 (s i)).mpr hd] at h1
  cases h1

theorem target_exists {H : In X V d → V} {n : Fin t → Sel N d} {s : Fin t → Val X V}
    {τ : Requests (Sel N d) (Val X V) t} (h : ∃ i, ¬ Derivable' H τ (n i).2 (s i)) :
    ∃ m y, target H n s τ = some (m, y) := by
  obtain ⟨i, hi⟩ := h
  unfold target
  cases hf : (List.finRange t).find? (fun j => !(isDerivable H τ (n j).2 (s j))) with
  | some j => exact ⟨n j, s j, rfl⟩
  | none =>
    rw [List.find?_eq_none] at hf
    have := hf i (List.mem_finRange i)
    simp only [Bool.not_eq_true', Bool.not_eq_false] at this
    exact (hi ((isDerivable_eq_true_iff H τ (n i).2 (s i)).mp this)).elim

variable (allowed : (Fin t → Option (Sel N d)) → Fin t → Sel N d → Bool)

/-- The decisive `(selection, opening)` of a run of `a` from `τ`, together with the final
    answered requests `τ'`. -/
def runProbe (H : In X V d → V) (x : Fin N → X) :
    Tree (In X V d) V (Sel N d) (Val X V) t → Requests (Sel N d) (Val X V) t →
      Option ((Sel N d × Val X V) × Requests (Sel N d) (Val X V) t)
  | .done n s, τ => (target H n s τ).map fun p => (p, τ)
  | .query q next, τ => runProbe H x (next (H q)) τ
  | .request i m next, τ =>
    if (τ i).isNone && allowed τ.asked i m then
      let v := honestVal H x m.1 m.2
      runProbe H x (next v) (Function.update τ i (some (m, v)))
    else none

/-- The decisive `(selection, opening)` alone. -/
def probe (H : In X V d → V) (x : Fin N → X) (a : Tree (In X V d) V (Sel N d) (Val X V) t)
    (τ : Requests (Sel N d) (Val X V) t) : Option (Sel N d × Val X V) :=
  (runProbe allowed H x a τ).map Prod.fst

/-- All oracle queries made during a run of `a`. -/
def queryList (H : In X V d → V) (x : Fin N → X) :
    Tree (In X V d) V (Sel N d) (Val X V) t → Requests (Sel N d) (Val X V) t → List (In X V d)
  | .done _ _, _ => []
  | .query q next, τ => q :: queryList H x (next (H q)) τ
  | .request i m next, τ =>
    if (τ i).isNone && allowed τ.asked i m then
      let v := honestVal H x m.1 m.2
      queryList H x (next v) (Function.update τ i (some (m, v)))
    else []

/-- All oracle inputs named during the run: the queries followed by the decisive opening (when
    validly typed). -/
def trace (H : In X V d → V) (x : Fin N → X) :
    Tree (In X V d) V (Sel N d) (Val X V) t → Requests (Sel N d) (Val X V) t → List (In X V d)
  | .done n s, τ =>
    match target H n s τ with
    | some (m, y) => (Val.toIn m.2 y).toList
    | none => []
  | .query q next, τ => q :: trace H x (next (H q)) τ
  | .request i m next, τ =>
    if (τ i).isNone && allowed τ.asked i m then
      let v := honestVal H x m.1 m.2
      trace H x (next v) (Function.update τ i (some (m, v)))
    else []

theorem queryList_sub_trace (H : In X V d → V) (x : Fin N → X)
    (a : Tree (In X V d) V (Sel N d) (Val X V) t) (τ : Requests (Sel N d) (Val X V) t)
    {q : In X V d} (hq : q ∈ queryList allowed H x a τ) :
    q ∈ trace allowed H x a τ := by
  induction a generalizing τ with
  | done n s => simp [queryList] at hq
  | query z next ih =>
    simp only [queryList, List.mem_cons] at hq
    simp only [trace, List.mem_cons]
    exact hq.imp id (ih _ _)
  | request i m next ih =>
    rw [queryList] at hq
    rw [trace]
    split at hq
    · rename_i hc; simp only [hc, ↓reduceIte]; exact ih _ _ hq
    · cases hq

theorem probe_mem_trace (H : In X V d → V) (x : Fin N → X)
    (a : Tree (In X V d) V (Sel N d) (Val X V) t) (τ : Requests (Sel N d) (Val X V) t)
    {m : Sel N d} {y : Val X V} {q : In X V d}
    (hp : probe allowed H x a τ = some (m, y)) (hq : Val.toIn m.2 y = some q) :
    q ∈ trace allowed H x a τ := by
  induction a generalizing τ with
  | done n s =>
    simp only [probe, runProbe, Option.map_map, Option.map_eq_some_iff] at hp
    obtain ⟨p, ht, rfl⟩ := hp
    simp [trace, ht, hq]
  | query z next ih =>
    simp only [probe, runProbe] at hp
    exact List.mem_cons_of_mem _ (ih _ _ hp)
  | request i m' next ih =>
    simp only [probe, runProbe] at hp
    rw [trace]
    split at hp
    · rename_i hc; simp only [hc, ↓reduceIte]; exact ih _ _ hp
    · simp at hp

/-- Entry `e₀` is never requested at any depth `≤ r₀` during the run of `a` from `τ`. -/
def NotReqLe (H : In X V d → V) (x : Fin N → X) (e₀ : Fin N) (r₀ : Fin (d + 1)) :
    Tree (In X V d) V (Sel N d) (Val X V) t → Requests (Sel N d) (Val X V) t → Prop
  | .done _ _, _ => True
  | .query q next, τ => NotReqLe H x e₀ r₀ (next (H q)) τ
  | .request i m next, τ =>
    if (τ i).isNone && allowed τ.asked i m then
      (m.1 = e₀ → r₀ < m.2) ∧
        NotReqLe H x e₀ r₀ (next (honestVal H x m.1 m.2))
          (Function.update τ i (some (m, honestVal H x m.1 m.2)))
    else True

omit [DecidableEq X] [DecidableEq V] in
theorem notReqLe_mono (H : In X V d → V) (x : Fin N → X) (e₀ : Fin N)
    {r₁ r₂ : Fin (d + 1)} (hle : r₁ ≤ r₂)
    (a : Tree (In X V d) V (Sel N d) (Val X V) t) (τ : Requests (Sel N d) (Val X V) t)
    (h : NotReqLe allowed H x e₀ r₂ a τ) : NotReqLe allowed H x e₀ r₁ a τ := by
  induction a generalizing τ with
  | done n s => trivial
  | query q next ih => exact ih _ _ h
  | request i m next ih =>
    rw [NotReqLe] at h ⊢
    split at h
    · rename_i hc
      simp only [hc, ↓reduceIte]
      exact ⟨fun hm => lt_of_le_of_lt hle (h.1 hm), ih _ _ h.2⟩
    · rename_i hc; simp [hc]

theorem runProbe_tau_mono (H : In X V d → V) (x : Fin N → X)
    (a : Tree (In X V d) V (Sel N d) (Val X V) t) (τ : Requests (Sel N d) (Val X V) t)
    {p : Sel N d × Val X V} {τ' : Requests (Sel N d) (Val X V) t}
    (hr : runProbe allowed H x a τ = some (p, τ')) : τ.le τ' := by
  induction a generalizing τ with
  | done n s =>
    simp only [runProbe, Option.map_eq_some_iff, Prod.mk.injEq] at hr
    obtain ⟨_, _, _, rfl⟩ := hr
    exact fun j z hj => hj
  | query q next ih => exact ih _ _ hr
  | request i m next ih =>
    rw [runProbe] at hr
    split at hr
    · rename_i hc
      intro j z hj
      have hi : τ i = none := by
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
        exact hc.1
      have hji : j ≠ i := fun h => by rw [h, hi] at hj; cases hj
      exact ih _ _ hr j z (by rw [Function.update_of_ne hji, hj])
    · cases hr

theorem notReqLe_of_runProbe (H : In X V d → V) (x : Fin N → X) (e₀ : Fin N) (r₀ : Fin (d + 1))
    (a : Tree (In X V d) V (Sel N d) (Val X V) t) (τ : Requests (Sel N d) (Val X V) t)
    {p : Sel N d × Val X V} {τ' : Requests (Sel N d) (Val X V) t}
    (hr : runProbe allowed H x a τ = some (p, τ'))
    (hτ' : ∀ j m v, τ' j = some (m, v) → m.1 = e₀ → r₀ < m.2) :
    NotReqLe allowed H x e₀ r₀ a τ := by
  induction a generalizing τ with
  | done n s => trivial
  | query q next ih => exact ih _ _ hr
  | request i m next ih =>
    rw [runProbe] at hr
    rw [NotReqLe]
    split at hr
    · rename_i hc
      simp only [hc, ↓reduceIte]
      have hsub := runProbe_tau_mono allowed H x _ _ hr
      exact ⟨fun hm => hτ' i m _ (hsub i _ (Function.update_self _ _ _)) hm, ih _ _ hr⟩
    · cases hr

theorem runProbe_of_run (secrets : ProbComp (Fin N → X)) (adm : (Fin t → Sel N d) → Bool)
    (ht : 0 < t) (H : In X V d → V) (k : (Fin N → X) × (Fin N → V))
    (a : Tree (In X V d) V (Sel N d) (Val X V) t) (τ : Requests (Sel N d) (Val X V) t)
    {n : Fin t → Sel N d} {s : Fin t → Val X V} {τ' : Requests (Sel N d) (Val X V) t}
    (h : run (scheme secrets allowed adm ht) H k a τ = some (n, s, τ')) :
    runProbe allowed H k.1 a τ = (target H n s τ').map fun p => (p, τ') := by
  induction a generalizing τ with
  | done n' s' =>
    simp only [run, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  | query q next ih => exact ih _ _ h
  | request i m next ih =>
    rw [run] at h
    rw [runProbe]
    split at h
    · rename_i hc
      simp only [scheme] at hc
      simp only [hc, ↓reduceIte]
      exact ih _ _ h
    · cases h

omit [DecidableEq X] in
/-- Every reply recorded in `τ'` during a run is an honest opening. -/
theorem replies_honest (secrets : ProbComp (Fin N → X)) (adm : (Fin t → Sel N d) → Bool)
    (ht : 0 < t) (H : In X V d → V) (k : (Fin N → X) × (Fin N → V))
    (a : Tree (In X V d) V (Sel N d) (Val X V) t) (τ : Requests (Sel N d) (Val X V) t)
    (hτ : ∀ j m v, τ j = some (m, v) → v = honestVal H k.1 m.1 m.2)
    {n : Fin t → Sel N d} {s : Fin t → Val X V} {τ' : Requests (Sel N d) (Val X V) t}
    (h : run (scheme secrets allowed adm ht) H k a τ = some (n, s, τ')) :
    ∀ j m v, τ' j = some (m, v) → v = honestVal H k.1 m.1 m.2 := by
  induction a generalizing τ with
  | done n' s' =>
    simp only [run, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    exact hτ
  | query q next ih => exact ih _ _ hτ h
  | request i m' next ih =>
    rw [run] at h
    split at h
    · refine ih _ _ ?_ h
      intro j m v hj
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj; rfl
      · rw [Function.update_of_ne hji] at hj
        exact hτ j m v hj
    · cases h

/-- **Exhaustive case split on a winning run** (given distinct secrets and distinct chain outputs):
    either a second preimage occurs at some level `k`, or a hidden root secret is hit, or a
    hidden intermediate link is hit without querying its predecessor. -/
theorem win_cases (secrets : ProbComp (Fin N → X)) (adm : (Fin t → Sel N d) → Bool) (ht : 0 < t)
    (H : In X V d → V) (x : Fin N → X) (a : Tree (In X V d) V (Sel N d) (Val X V) t)
    (hd : ChainDistinct H x)
    (hw : wins (scheme secrets allowed adm ht) H (x, commit H x) a) :
    (∃ (k : Fin (d + 1)) (e₀ : Fin N) (r₀ : Fin (d + 1)) (y₀ : Val X V) (q₀ : In X V d)
        (hle : q₀.level ≤ k),
      probe allowed H x a Requests.empty = some ((e₀, r₀), y₀) ∧
        Val.toIn r₀ y₀ = some q₀ ∧
        walkIn H q₀ k hle ∉ Set.range (fun e => honestIn H x e k) ∧
        H (walkIn H q₀ k hle) = chainOut H x e₀ k) ∨
    (∃ e₀ : Fin N,
      NotReqLe allowed H x e₀ ⟨0, Nat.zero_lt_succ d⟩ a Requests.empty ∧
        honestIn H x e₀ ⟨0, Nat.zero_lt_succ d⟩ ∈ trace allowed H x a Requests.empty) ∨
    (∃ (e₀ : Fin N) (k : Fin d),
      NotReqLe allowed H x e₀ k.succ a Requests.empty ∧
        honestIn H x e₀ k.castSucc ∉ queryList allowed H x a Requests.empty ∧
        honestIn H x e₀ k.succ ∈ trace allowed H x a Requests.empty) := by
  classical
  obtain ⟨n, s, τ', hrun, hver, hmall⟩ := hw
  have hhon := replies_honest allowed secrets adm ht H (x, commit H x) a Requests.empty
    (fun j m v hj => by simp [Requests.empty] at hj) hrun
  have hrp := runProbe_of_run allowed secrets adm ht H (x, commit H x) a _ hrun
  have hver' : adm n = true ∧ ∀ i, checkOpening H (commit H x) (n i) (s i) = true := by
    simpa [scheme] using hver
  have hex : ∃ i, ¬ Derivable' H τ' (n i).2 (s i) := by
    by_contra hall
    push Not at hall
    exact hmall ⟨hver, hall⟩
  obtain ⟨m, y₀, htar⟩ := target_exists hex
  obtain ⟨hnder, i₀, rfl, rfl⟩ := target_spec htar
  have hvi := hver'.2 i₀
  unfold checkOpening at hvi
  cases hq₀ : Val.toIn (n i₀).2 (s i₀) with
  | none => simp [hq₀] at hvi
  | some q₀ =>
    simp only [hq₀, decide_eq_true_eq] at hvi
    have hq₀lvl : q₀.level = (n i₀).2 := (Val.toIn_eq_some_iff.mp hq₀).1
    have hpr : probe allowed H x a Requests.empty = some (n i₀, s i₀) := by
      simp [probe, hrp, htar]
    by_cases heq : q₀ = honestIn H x (n i₀).1 q₀.level
    · -- `s i₀` is the honest node at `(e₀, r₀)`, so `e₀` was never requested at depth `≤ r₀`.
      have hnotreq_r : ∀ j m' v', τ' j = some (m', v') → m'.1 = (n i₀).1 → (n i₀).2 < m'.2 := by
        rintro j ⟨e', r'⟩ v' hj hm1
        dsimp only at hm1
        subst hm1
        by_contra hle
        rw [not_lt] at hle
        have hv' := hhon j ((n i₀).1, r') v' hj
        subst hv'
        have hsy : s i₀ = honestVal H x (n i₀).1 (n i₀).2 := by
          have := (Val.toIn_eq_some_iff.mp hq₀).2
          rw [← this, heq, hq₀lvl]; rfl
        exact hnder (hsy ▸ Derivable'_of_honest hj hle)
      have hnotreq : NotReqLe allowed H x (n i₀).1 (n i₀).2 a Requests.empty :=
        notReqLe_of_runProbe allowed H x (n i₀).1 (n i₀).2 a _ (by rw [hrp, htar]; rfl) hnotreq_r
      have hmem_r : honestIn H x (n i₀).1 (n i₀).2 ∈ trace allowed H x a Requests.empty := by
        have := probe_mem_trace allowed H x a _ hpr hq₀
        rwa [heq, hq₀lvl] at this
      -- Take the minimum depth `j ≤ (n i₀).2` touched in `trace`.
      have hexj : ∃ j : ℕ, ∃ hj : j < d + 1, j ≤ (n i₀).2.val ∧
          honestIn H x (n i₀).1 ⟨j, hj⟩ ∈ trace allowed H x a Requests.empty :=
        ⟨(n i₀).2.val, (n i₀).2.isLt, le_rfl, hmem_r⟩
      obtain ⟨hj₀lt, hj₀le, hj₀mem⟩ := Nat.find_spec hexj
      generalize hj₀eq : Nat.find hexj = j₀ at hj₀lt hj₀le hj₀mem
      cases j₀ with
      | zero =>
        refine Or.inr (Or.inl ⟨(n i₀).1, ?_, hj₀mem⟩)
        exact notReqLe_mono allowed H x (n i₀).1 (Fin.mk_le_mk.mpr (Nat.zero_le _)) a _ hnotreq
      | succ k =>
        have hklt : k < d := by omega
        have hmin : honestIn H x (n i₀).1 ⟨k, Nat.lt_succ_of_lt hklt⟩ ∉
            trace allowed H x a Requests.empty := by
          intro hmem
          have hlt : k < Nat.find hexj := by omega
          exact Nat.find_min hexj hlt ⟨Nat.lt_succ_of_lt hklt, by omega, hmem⟩
        refine Or.inr (Or.inr ⟨(n i₀).1, ⟨k, hklt⟩, ?_, ?_, hj₀mem⟩)
        · exact notReqLe_mono allowed H x (n i₀).1 (Fin.mk_le_mk.mpr hj₀le) a _ hnotreq
        · intro hqmem
          exact hmin (queryList_sub_trace allowed H x a _ hqmem)
    · -- Second preimage along the forward walk from `q₀` to `commit H x (n i₀).1`.
      obtain ⟨k, hle, hne_k, hhit_k⟩ := exists_second_preimage_step H x (n i₀).1 q₀ heq hvi
      refine Or.inl ⟨k, (n i₀).1, (n i₀).2, s i₀, q₀, hle, hpr, hq₀, ?_, hhit_k⟩
      rintro ⟨e', he'⟩
      dsimp only at he'
      have hceq : chainOut H x e' k = chainOut H x (n i₀).1 k := by
        rw [← apply_honestIn H x e' k, he', hhit_k]
      have hee : e' = (n i₀).1 := hd k hceq
      subst hee
      exact hne_k he'.symm

end trace

/-! ## Case 3: Second preimage at a fixed level `k` -/

section secondPreimage
variable {X V : Type} {N d t : ℕ} [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
  [SampleableType V] (allowed : (Fin t → Option (Sel N d)) → Fin t → Sel N d → Bool)

/-- The oracle interface of a table `H : A → B`. -/
abbrev Spec (A B : Type) := A →ₒ B

/-- All oracle inputs at levels different from `k`, together with the `N` honest inputs at level
    `k` (computed from `H_pre`, which determines levels `< k`). -/
noncomputable def fixedAtLevel (H_pre : In X V d → V) (x : Fin N → X) (k : Fin (d + 1)) :
    List (In X V d) :=
  (Finset.univ.filter fun q : In X V d => q.level ≠ k).toList ++
    List.ofFn (fun e : Fin N => honestIn H_pre x e k)

omit [DecidableEq X] [DecidableEq V] [SampleableType V] in
theorem mem_fixedAtLevel {H_pre : In X V d → V} {x : Fin N → X} {k : Fin (d + 1)}
    {q : In X V d} :
    q ∈ fixedAtLevel H_pre x k ↔ q.level ≠ k ∨ q ∈ Set.range (fun e => honestIn H_pre x e k) := by
  simp [fixedAtLevel, List.mem_ofFn, Set.mem_range]

/-- Oracle program for level `k`: runs the adversary against the oracle, answering requests from
    the fixed table `H_fix`, and at `.done` performs at most one additional query at the single
    walk input at level `k` (if the decisive opening has depth `≤ k`). -/
def progLevel (H_fix : In X V d → V) (x : Fin N → X) (k : Fin (d + 1)) :
    Tree (In X V d) V (Sel N d) (Val X V) t → Requests (Sel N d) (Val X V) t →
      OracleComp (Spec (In X V d) V) Unit
  | .done n s, τ =>
    match target H_fix n s τ with
    | some (m, y) =>
      match Val.toIn m.2 y with
      | some q₀ =>
        if hle : q₀.level ≤ k then do
          let _ ← (Spec (In X V d) V).query (walkIn H_fix q₀ k hle)
          return ()
        else pure ()
      | none => pure ()
    | none => pure ()
  | .query q next, τ => do
    let v ← (Spec (In X V d) V).query q
    progLevel H_fix x k (next v) τ
  | .request i m next, τ =>
    if (τ i).isNone && allowed τ.asked i m then
      let v := honestVal H_fix x m.1 m.2
      progLevel H_fix x k (next v) (Function.update τ i (some (m, v)))
    else pure ()

omit [Fintype X] [Fintype V] [SampleableType V] in
theorem progLevel_budget (H_fix : In X V d → V) (x : Fin N → X) (k : Fin (d + 1))
    (a : Tree (In X V d) V (Sel N d) (Val X V) t) (τ : Requests (Sel N d) (Val X V) t)
    (q : ℕ) (hq : a.Within q) : IsTotalQueryBound (progLevel allowed H_fix x k a τ) (q + 1) := by
  induction a generalizing τ q with
  | done n s =>
    rw [progLevel]
    split
    · split
      · split
        · simp only [isTotalQueryBound_query_bind_iff]
          exact ⟨by omega, fun _ => trivial⟩
        · trivial
      · trivial
    · trivial
  | query z next ih =>
    cases hq with
    | query _ _ q hq =>
      simp only [progLevel, isTotalQueryBound_query_bind_iff]
      exact ⟨by omega, fun v => ih v τ q (hq v)⟩
  | request i m next ih =>
    cases hq with
    | request _ _ _ _ hq =>
      rw [progLevel]
      split
      · exact ih _ _ _ (hq _)
      · trivial

omit [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V] [SampleableType V] in
/-- If `H` agrees with `H_fix` on all levels `≠ k` and on all honest inputs at level `k`, then
    every chain node and every forward hash of an honest reply agrees between `H` and `H_fix`. -/
theorem chainOut_eq_of_agree_fixed {H H_fix : In X V d → V} {x : Fin N → X} {k : Fin (d + 1)}
    (h1 : ∀ q, q.level ≠ k → H q = H_fix q)
    (h2 : ∀ e, H (honestIn H_fix x e k) = H_fix (honestIn H_fix x e k)) :
    ∀ (e : Fin N) (j : Fin (d + 1)), chainOut H x e j = chainOut H_fix x e j := by
  intro e j
  cases j with
  | mk jv hjv =>
    unfold chainOut
    induction jv with
    | zero =>
      by_cases hk : (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) = k
      · rw [← hk] at h2; exact h2 e
      · exact h1 (.inl (x e)) (by simp only [In.level]; exact hk)
    | succ m ih =>
      simp only [chainOutAux]
      rw [ih (Nat.lt_of_succ_lt hjv)]
      have hq : (.inr (⟨m, Nat.le_of_lt_succ hjv⟩, chainOutAux H_fix x e m _) : In X V d) =
          honestIn H_fix x e ⟨m + 1, hjv⟩ := rfl
      by_cases hk : (⟨m + 1, hjv⟩ : Fin (d + 1)) = k
      · rw [hq, hk]; exact h2 e
      · exact h1 _ (by simp [In.level, hk])

omit [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V] [SampleableType V] in
theorem honestIn_eq_of_agree_fixed {H H_fix : In X V d → V} {x : Fin N → X} {k : Fin (d + 1)}
    (h1 : ∀ q, q.level ≠ k → H q = H_fix q)
    (h2 : ∀ e, H (honestIn H_fix x e k) = H_fix (honestIn H_fix x e k)) :
    ∀ (e : Fin N) (j : Fin (d + 1)), honestIn H x e j = honestIn H_fix x e j := by
  intro e j
  cases j with
  | mk jv hjv =>
    cases jv with
    | zero => rfl
    | succ m =>
      simp only [honestIn]
      congr 2
      exact chainOut_eq_of_agree_fixed h1 h2 e ⟨m, by omega⟩

omit [Fintype X] [Fintype V] [SampleableType V] in
theorem isDerivable_eq_of_agree_fixed {H H_fix : In X V d → V} {x : Fin N → X} {k : Fin (d + 1)}
    (h1 : ∀ q, q.level ≠ k → H q = H_fix q)
    (h2 : ∀ e, H (honestIn H_fix x e k) = H_fix (honestIn H_fix x e k))
    {τ : Requests (Sel N d) (Val X V) t}
    (hhon : ∀ j m v, τ j = some (m, v) → v = honestVal H_fix x m.1 m.2)
    (r : Fin (d + 1)) (y : Val X V) :
    isDerivable H τ r y = isDerivable H_fix τ r y := by
  unfold isDerivable
  congr 1
  funext j
  cases hτ : τ j with
  | none => rfl
  | some mv =>
    rcases mv with ⟨m, v⟩
    have hv := hhon j m v hτ
    subst hv
    dsimp only
    have hq' : Val.toIn m.2 (honestVal H_fix x m.1 m.2) = some (honestIn H_fix x m.1 m.2) :=
      toIn_honestVal H_fix x m.1 m.2
    rw [hq']
    cases hq : Val.toIn r y with
    | none => rfl
    | some q =>
      dsimp only
      split_ifs with hle
      · have hle' : m.2 ≤ r := by rwa [honestIn_level] at hle
        have heq1 := walkIn_honestIn H_fix x m.1 m.2 r hle'
        have heq2 : walkIn H (honestIn H_fix x m.1 m.2) r hle = honestIn H x m.1 r := by
          have hin := (honestIn_eq_of_agree_fixed h1 h2 m.1 m.2).symm
          exact (walkIn_congr_arg H hin r hle).trans (walkIn_honestIn H x m.1 m.2 r hle')
        rw [heq1, heq2, honestIn_eq_of_agree_fixed h1 h2 m.1 r]
      · rfl

omit [Fintype X] [Fintype V] [SampleableType V] in
theorem walkIn_mem_progLevel_log {H H_fix : In X V d → V} {x : Fin N → X} {k : Fin (d + 1)}
    (h1 : ∀ q, q.level ≠ k → H q = H_fix q)
    (h2 : ∀ e, H (honestIn H_fix x e k) = H_fix (honestIn H_fix x e k))
    (a : Tree (In X V d) V (Sel N d) (Val X V) t) (τ : Requests (Sel N d) (Val X V) t)
    (hhon : ∀ j m v, τ j = some (m, v) → v = honestVal H_fix x m.1 m.2)
    {m : Sel N d} {y : Val X V} {q₀ : In X V d} (hle : q₀.level ≤ k)
    (hp : probe allowed H x a τ = some (m, y)) (hq₀ : Val.toIn m.2 y = some q₀) :
    ⟨walkIn H q₀ k hle, H (walkIn H q₀ k hle)⟩ ∈
      tableQueryLog (progLevel allowed H_fix x k a τ) H := by
  induction a generalizing τ with
  | done n s =>
    have htar : target H n s τ = target H_fix n s τ := by
      unfold target
      congr 1
      refine List.find?_congr fun i _ => ?_
      rw [isDerivable_eq_of_agree_fixed h1 h2 hhon]
    simp only [probe, runProbe, Option.map_map, Option.map_eq_some_iff] at hp
    obtain ⟨p, ht, rfl⟩ := hp
    rw [htar] at ht
    have hw : walkIn H q₀ k hle = walkIn H_fix q₀ k hle :=
      walkIn_congr q₀ k hle fun z hz => h1 z (ne_of_lt hz)
    rw [hw]
    simp only [progLevel, ht, hq₀, hle, ↓reduceDIte, tableQueryLog_query_bind, tableQueryLog_pure,
      List.mem_cons_self]
  | query z next ih =>
    simp only [probe, runProbe] at hp
    simp only [progLevel, tableQueryLog_query_bind]
    exact List.mem_cons_of_mem _ (ih _ _ hhon hp)
  | request i m' next ih =>
    simp only [probe, runProbe] at hp
    rw [progLevel]
    have hval : honestVal H x m'.1 m'.2 = honestVal H_fix x m'.1 m'.2 := by
      unfold honestVal; rw [honestIn_eq_of_agree_fixed h1 h2]
    split at hp
    · rename_i hc
      simp only [hc, ↓reduceIte]
      rw [hval] at hp
      refine ih _ _ (fun j m'' v'' hj => ?_) hp
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj; rfl
      · rw [Function.update_of_ne hji] at hj
        exact hhon j m'' v'' hj
    · simp at hp

/-- **Second-preimage bound at level `k`:** at most `(Q + 1) · N / |V|`. -/
theorem secondPreimage_level_le (x : Fin N → X)
    (adv : Adversary (In X V d) V (Fin N → V) (Sel N d) (Val X V) t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) (k : Fin (d + 1)) :
    Pr{let H ← $ᵗ (In X V d → V); let a ← adv (commit H x)}[
        ∃ (e₀ : Fin N) (r₀ : Fin (d + 1)) (y₀ : Val X V) (q₀ : In X V d) (hle : q₀.level ≤ k),
          probe allowed H x a Requests.empty = some ((e₀, r₀), y₀) ∧
          Val.toIn r₀ y₀ = some q₀ ∧
          walkIn H q₀ k hle ∉ Set.range (fun e => honestIn H x e k) ∧
          H (walkIn H q₀ k hle) = chainOut H x e₀ k] ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * ((N : ℝ≥0∞) / Fintype.card V) := by
  classical
  -- Step 1: split levels `< k` (`H_pre`) from levels `≥ k`.
  rw [prEvent_mix (inputsLt k.val)]
  refine prEvent_bind_le _ _ fun H_pre _ => ?_
  -- Step 2: now `honestIn H_pre x e k` is constant! Split `fixedAtLevel H_pre x k` (`w`) from `g`.
  rw [prEvent_mix (fixedAtLevel H_pre x k)]
  refine prEvent_bind_le _ _ fun w _ => ?_
  let H_fix : In X V d → V := mix (inputsLt k.val) H_pre w
  have hinp_pre : ∀ e, honestIn H_fix x e k = honestIn H_pre x e k := fun e =>
    honestIn_congr x e k fun q hq => by simp [H_fix, mix, mem_inputsLt, hq]
  have hcomb : ∀ (g : In X V d → V),
      (∀ q, q.level ≠ k → mix (inputsLt k.val) H_pre (mix (fixedAtLevel H_pre x k) w g) q = H_fix q) ∧
      (∀ e, mix (inputsLt k.val) H_pre (mix (fixedAtLevel H_pre x k) w g) (honestIn H_fix x e k) =
        H_fix (honestIn H_fix x e k)) := by
    intro g
    refine ⟨fun q hq => ?_, fun e => ?_⟩
    · by_cases hlt : q ∈ inputsLt (X := X) (V := V) (d := d) k.val
      · simp only [H_fix, mix, hlt, ↓reduceIte]
      · simp [H_fix, mix, hlt, mem_fixedAtLevel, hq]
    · rw [hinp_pre e]
      have hnl : honestIn H_pre x e k ∉ inputsLt (X := X) (V := V) (d := d) k.val := by
        rw [mem_inputsLt, honestIn_level]; exact Nat.lt_irrefl _
      simp only [H_fix, mix, hnl, ↓reduceIte, mem_fixedAtLevel, Set.mem_range, exists_apply_eq_apply,
        or_true]
  have hcom_eq : ∀ g, commit (mix (inputsLt k.val) H_pre (mix (fixedAtLevel H_pre x k) w g)) x =
      commit H_fix x := fun g => by
    funext e
    exact chainOut_eq_of_agree_fixed (hcomb g).1 (hcomb g).2 e ⟨d, Nat.lt_succ_self d⟩
  simp only [hcom_eq]
  rw [prEvent_bind_map_swap]
  refine prEvent_bind_le _ _ fun a ha => ?_
  let c : (Spec (In X V d) V).QueryCache :=
    QueryCache.ofFn fun q => if q ∈ fixedAtLevel H_pre x k then some (H_fix q) else none
  have hc : ∀ g, completeTable c g =
      mix (inputsLt k.val) H_pre (mix (fixedAtLevel H_pre x k) w g) := by
    intro g
    funext q
    by_cases hlt : q.level.val < k.val
    · have hne : q.level ≠ k := fun h => by rw [h] at hlt; exact Nat.lt_irrefl _ hlt
      have hf : q ∈ fixedAtLevel H_pre x k := mem_fixedAtLevel.mpr (Or.inl hne)
      simp only [completeTable, c, QueryCache.ofFn, hf, ↓reduceIte, Option.getD_some, H_fix, mix,
        mem_inputsLt, hlt]
    · by_cases hf : q ∈ fixedAtLevel H_pre x k
      · simp only [completeTable, c, QueryCache.ofFn, hf, ↓reduceIte, Option.getD_some, H_fix, mix,
          mem_inputsLt, hlt]
      · simp only [completeTable, c, QueryCache.ofFn, hf, ↓reduceIte, Option.getD_none, mix,
          mem_inputsLt, hlt]
  let bad : In X V d → (In X V d → V) → Prop := fun q T =>
    q ∉ Set.range (fun e => honestIn H_pre x e k) ∧ ∃ e, T q = chainOut H_fix x e k
  have hbad : ∀ (q : In X V d) (g : In X V d → V),
      Pr{let u ← $ᵗ V}[bad q (Function.update g q u)] ≤ (N : ℝ≥0∞) / Fintype.card V := by
    intro q g
    refine le_trans (prEvent_mono _ _ (fun u => ∃ e, chainOut H_fix x e k = u) ?_)
      (SampleableType.prEvent_uniformSample_exists_eq_le (fun e => chainOut H_fix x e k))
    rintro u ⟨_, e, he⟩
    rw [Function.update_self] at he
    exact ⟨e, he.symm⟩
  refine le_trans (prEvent_mono _ _ _ ?_)
    (prEvent_freshBadQuery_le (progLevel allowed H_fix x k a Requests.empty) (Q + 1)
      (progLevel_budget allowed H_fix x k a _ Q (hQ _ a ha)) c bad _ hbad)
  rintro g ⟨e₀, r₀, y₀, q₀, hle, hp, hq₀, hnr, hhit⟩
  let H := mix (inputsLt k.val) H_pre (mix (fixedAtLevel H_pre x k) w g)
  have hnr' : walkIn H q₀ k hle ∉ Set.range (fun e => honestIn H_pre x e k) := by
    intro hmem
    obtain ⟨e, he⟩ := hmem
    refine hnr ⟨e, ?_⟩
    dsimp only
    rw [honestIn_eq_of_agree_fixed (hcomb g).1 (hcomb g).2 e k, hinp_pre e]
    exact he
  have hnc : c (walkIn H q₀ k hle) = none := by
    simp only [c, QueryCache.ofFn, mem_fixedAtLevel, walkIn_level, ne_eq, not_true_eq_false,
      false_or, hnr', ↓reduceIte]
  refine ⟨⟨walkIn H q₀ k hle, H (walkIn H q₀ k hle)⟩, ?_, hnc, ?_⟩
  · rw [hc]
    exact walkIn_mem_progLevel_log allowed (hcomb g).1 (hcomb g).2 a Requests.empty
      (fun j m v hj => by simp [Requests.empty] at hj) hle hp hq₀
  · rw [hc]
    refine ⟨hnr', e₀, ?_⟩
    rw [hhit]
    exact chainOut_eq_of_agree_fixed (hcomb g).1 (hcomb g).2 e₀ k

end secondPreimage

/-! ## Case 1: Guessing a hidden root secret (`j = 0`) -/

section hitRoot
variable {X V : Type} {N d t : ℕ} [DecidableEq X] [DecidableEq V]
  (allowed : (Fin t → Option (Sel N d)) → Fin t → Sel N d → Bool)

/-- Value at level `j` of a suffix starting from `u₁ : V` at output level `0` (i.e. `H₀(x e₀) := u₁`). -/
def rootSuffixOut (H : In X V d → V) (u₁ : V) (j : Fin (d + 1)) : V :=
  hashTo H 0 u₁ j.val (Nat.le_of_lt_succ j.isLt)

/-- Opening at depth `r` (`r > 0`) of entry `e₀` computed from `u₁` without reading `x e₀`. -/
def rootSuffixVal (H : In X V d → V) (u₁ : V) : Fin (d + 1) → Val X V
  | ⟨0, _⟩ => .inr u₁ -- unused when `e₀` is not requested at depth `0`
  | ⟨k + 1, hk⟩ => .inr (rootSuffixOut H u₁ ⟨k, by omega⟩)

/-- Simulated commitment vector with entry `e₀` replaced by `rootSuffixOut H u₁ d`. -/
def simRootPk (H : In X V d → V) (x : Fin N → X) (e₀ : Fin N) (u₁ : V) : Fin N → V :=
  fun e => if e = e₀ then rootSuffixOut H u₁ ⟨d, Nat.lt_succ_self d⟩ else commit H x e

/-- Simulated run that never reads `x e₀` (stopping if `e₀` is requested at depth `0`), collecting
    all level-0 values in `X` named by the adversary. -/
def simRootProbes (e₀ : Fin N) (u₁ : V) (H : In X V d → V) (x : Fin N → X) :
    Tree (In X V d) V (Sel N d) (Val X V) t → Requests (Sel N d) (Val X V) t → List X
  | .done n s, τ =>
    match target H n s τ with
    | some (m, .inl y) => if m.2.val = 0 then [y] else []
    | _ => []
  | .query q next, τ =>
    match q with
    | .inl y => y :: simRootProbes e₀ u₁ H x (next (H (.inl y))) τ
    | .inr p => simRootProbes e₀ u₁ H x (next (H (.inr p))) τ
  | .request i m next, τ =>
    if (τ i).isNone && allowed τ.asked i m then
      if m.1 = e₀ ∧ m.2.val = 0 then []
      else
        let v := if m.1 = e₀ then rootSuffixVal H u₁ m.2 else honestVal H x m.1 m.2
        simRootProbes e₀ u₁ H x (next v) (Function.update τ i (some (m, v)))
    else []

theorem simRootProbes_update (e₀ : Fin N) (u₁ : V) (H : In X V d → V) (x : Fin N → X) (w : X)
    (a : Tree (In X V d) V (Sel N d) (Val X V) t) (τ : Requests (Sel N d) (Val X V) t) :
    simRootProbes allowed e₀ u₁ H (Function.update x e₀ w) a τ =
      simRootProbes allowed e₀ u₁ H x a τ := by
  induction a generalizing τ with
  | done n s => rfl
  | query q next ih => cases q <;> simp only [simRootProbes, ih]
  | request i m next ih =>
    simp only [simRootProbes]
    split
    · split
      · rfl
      · by_cases he : m.1 = e₀
        · simp only [he, ↓reduceIte]; exact ih _ _
        · have hv : honestVal H (Function.update x e₀ w) m.1 m.2 = honestVal H x m.1 m.2 := by
            have hc : ∀ k, chainOut H (Function.update x e₀ w) m.1 k = chainOut H x m.1 k := by
              intro k; cases k with | mk kv hkv =>
                unfold chainOut
                induction kv with
                | zero => simp [chainOutAux, Function.update_of_ne he]
                | succ j ihj => simp [chainOutAux, ihj (Nat.lt_of_succ_lt hkv)]
            unfold honestVal
            cases m.2 with | mk rv hrv =>
              cases rv with
              | zero => simp [honestIn, Function.update_of_ne he]
              | succ j => simp [honestIn, hc]
          simp only [he, ↓reduceIte, hv]
          exact ih _ _
    · rfl

theorem simRootProbes_length (e₀ : Fin N) (u₁ : V) (H : In X V d → V) (x : Fin N → X)
    (a : Tree (In X V d) V (Sel N d) (Val X V) t) (τ : Requests (Sel N d) (Val X V) t)
    (q : ℕ) (hq : a.Within q) :
    (simRootProbes allowed e₀ u₁ H x a τ).length ≤ q + 1 := by
  induction a generalizing τ q with
  | done n s =>
    rw [simRootProbes]
    cases target H n s τ with
    | none => simp
    | some p =>
      rcases p with ⟨m, y⟩
      cases y with
      | inl y => dsimp only; split_ifs <;> simp
      | inr v => simp
  | query z next ih =>
    cases hq with
    | query _ _ q hq =>
      cases z with
      | inl y =>
        simp only [simRootProbes, List.length_cons]
        exact Nat.succ_le_succ (ih _ τ q (hq _))
      | inr p =>
        simp only [simRootProbes]
        exact (ih _ τ q (hq _)).trans (Nat.le_succ _)
  | request i m next ih =>
    cases hq with
    | request _ _ _ _ hq =>
      rw [simRootProbes]
      split
      · split
        · simp
        · exact ih _ _ _ (hq _)
      · simp

theorem chainOut_update_root_eq_other {H : In X V d → V} {x : Fin N → X} {e₀ e : Fin N}
    (hne : e ≠ e₀) (hx : Function.Injective x) (u₁ : V) (j : Fin (d + 1)) :
    chainOut (Function.update H (.inl (x e₀)) u₁) x e j = chainOut H x e j := by
  cases j with
  | mk jv hjv =>
    unfold chainOut
    induction jv with
    | zero =>
      simp only [chainOutAux]
      exact Function.update_of_ne (fun h => hne (hx (Sum.inl.inj h))) u₁ H
    | succ m ih =>
      simp only [chainOutAux, ih (Nat.lt_of_succ_lt hjv)]
      exact Function.update_of_ne Sum.inr_ne_inl u₁ H

theorem chainOut_update_root_eq_self {H : In X V d → V} {x : Fin N → X} {e₀ : Fin N}
    (u₁ : V) (j : Fin (d + 1)) :
    chainOut (Function.update H (.inl (x e₀)) u₁) x e₀ j = rootSuffixOut H u₁ j := by
  cases j with
  | mk jv hjv =>
    unfold chainOut rootSuffixOut
    induction jv with
    | zero => simp [chainOutAux, hashTo]
    | succ m ih =>
      simp only [chainOutAux, ih (Nat.lt_of_succ_lt hjv)]
      rw [hashTo_succ H 0 u₁ m (Nat.zero_le m) (Nat.le_of_lt_succ hjv)]
      exact Function.update_of_ne Sum.inr_ne_inl u₁ H

theorem honestVal_update_root {H : In X V d → V} {x : Fin N → X} {e₀ : Fin N}
    (hx : Function.Injective x) (u₁ : V) (m : Sel N d) (hm : ¬ (m.1 = e₀ ∧ m.2.val = 0)) :
    honestVal (Function.update H (.inl (x e₀)) u₁) x m.1 m.2 =
      if m.1 = e₀ then rootSuffixVal H u₁ m.2 else honestVal H x m.1 m.2 := by
  by_cases he : m.1 = e₀
  · subst he
    simp only [↓reduceIte]
    cases h : m.2 with
    | mk rv hrv =>
      cases rv with
      | zero => exact (hm ⟨rfl, h ▸ rfl⟩).elim
      | succ k =>
        simp only [honestVal, honestIn, In.toVal, rootSuffixVal]
        congr 1
        exact chainOut_update_root_eq_self u₁ ⟨k, by omega⟩
  · simp only [he, ↓reduceIte]
    cases m.2 with
    | mk rv hrv =>
      cases rv with
      | zero => rfl
      | succ k =>
        simp only [honestVal, honestIn, In.toVal]
        congr 1
        exact chainOut_update_root_eq_other he hx u₁ ⟨k, by omega⟩

omit [DecidableEq X] [DecidableEq V] in
theorem simRootPk_update (H : In X V d → V) (x : Fin N → X) (e₀ : Fin N) (u₁ : V) (w : X) :
    simRootPk H (Function.update x e₀ w) e₀ u₁ = simRootPk H x e₀ u₁ := by
  funext e
  by_cases he : e = e₀
  · simp [simRootPk, he]
  · simp only [simRootPk, he, ↓reduceIte]
    unfold commit chainOut
    suffices ∀ (m : ℕ) (hm : m ≤ d),
        chainOutAux H (Function.update x e₀ w) e m hm = chainOutAux H x e m hm from
      this d (le_refl d)
    intro m
    induction m with
    | zero => intro _; simp [chainOutAux, Function.update_of_ne he]
    | succ m ih => intro hm; simp [chainOutAux, ih (Nat.le_of_succ_le hm)]

theorem commit_update_root (H : In X V d → V) (x : Fin N → X) (e₀ : Fin N)
    (hx : Function.Injective x) (u₁ : V) :
    commit (Function.update H (.inl (x e₀)) u₁) x = simRootPk H x e₀ u₁ := by
  funext e
  by_cases he : e = e₀
  · subst he
    simp only [simRootPk, ↓reduceIte]
    exact chainOut_update_root_eq_self u₁ ⟨d, Nat.lt_succ_self d⟩
  · simp only [simRootPk, he, ↓reduceIte]
    exact chainOut_update_root_eq_other he hx u₁ ⟨d, Nat.lt_succ_self d⟩

theorem mem_simRootProbes (e₀ : Fin N) (u₁ : V) (H : In X V d → V) (x : Fin N → X)
    (hx : Function.Injective x) (a : Tree (In X V d) V (Sel N d) (Val X V) t)
    (τ : Requests (Sel N d) (Val X V) t)
    (hτ : ∀ j m v, τ j = some (m, v) →
      v = honestVal (Function.update H (.inl (x e₀)) u₁) x m.1 m.2 ∧
        ¬ (m.1 = e₀ ∧ m.2.val = 0))
    (hnr : NotReqLe allowed (Function.update H (.inl (x e₀)) u₁) x e₀ ⟨0, Nat.zero_lt_succ d⟩ a τ)
    (hmem : .inl (x e₀) ∈ trace allowed (Function.update H (.inl (x e₀)) u₁) x a τ) :
    x e₀ ∈ simRootProbes allowed e₀ u₁ H x a τ := by
  set H' := Function.update H (.inl (x e₀)) u₁
  induction a generalizing τ with
  | done n s =>
    have hisd : ∀ r y, isDerivable H' τ r y = isDerivable H τ r y := by
      intro r y
      unfold isDerivable
      congr 1; funext j
      cases hτj : τ j with
      | none => rfl
      | some mv =>
        rcases mv with ⟨m, v⟩
        obtain ⟨hv, hnm⟩ := hτ j m v hτj
        subst hv
        dsimp only
        have hq' : Val.toIn m.2 (honestVal H' x m.1 m.2) = some (honestIn H' x m.1 m.2) :=
          toIn_honestVal H' x m.1 m.2
        rw [hq']
        cases hq : Val.toIn r y with
        | none => rfl
        | some q =>
          dsimp only
          split_ifs with hle
          · have hwalk : walkIn H' (honestIn H' x m.1 m.2) r hle =
                walkIn H (honestIn H' x m.1 m.2) r hle := by
              unfold walkIn
              split_ifs with heq
              · rfl
              · have hne_q' : honestIn H' x m.1 m.2 ≠ .inl (x e₀) := by
                  cases hm2 : m.2 with
                  | mk rv hrv =>
                    cases rv with
                    | zero =>
                      intro hqeq
                      have heq1 : m.1 = e₀ := hx (Sum.inl.inj hqeq)
                      exact hnm ⟨heq1, by rw [hm2]⟩
                    | succ k => simp [honestIn]
                dsimp only
                congr 2
                rw [show H' (honestIn H' x m.1 m.2) = H (honestIn H' x m.1 m.2) from
                  Function.update_of_ne hne_q' u₁ H]
                exact hashTo_congr _ _ _ _ fun z hz _ =>
                  show H' z = H z from Function.update_of_ne
                    (fun h => by rw [h] at hz; simp [In.level] at hz) u₁ H
            rw [hwalk]
          · rfl
    have htar : target H' n s τ = target H n s τ := by
      unfold target
      congr 1
      refine List.find?_congr fun i _ => ?_
      rw [hisd]
    simp only [trace, htar] at hmem
    rw [simRootProbes]
    cases ht : target H n s τ with
    | none => simp [ht] at hmem
    | some p =>
      rcases p with ⟨m, y⟩
      simp only [ht] at hmem
      cases hto : Val.toIn m.2 y with
      | none => simp [hto] at hmem
      | some q =>
        simp only [hto, Option.toList_some, List.mem_singleton] at hmem
        subst hmem
        obtain ⟨hlvl, hval⟩ := Val.toIn_eq_some_iff.mp hto
        subst hval
        simp only [In.toVal, In.level] at hlvl ⊢
        rw [← hlvl]
        simp
  | query q next ih =>
    cases q with
    | inl y =>
      simp only [trace, List.mem_cons] at hmem
      simp only [simRootProbes, List.mem_cons]
      by_cases hy : y = x e₀
      · exact Or.inl hy.symm
      · rcases hmem with hhead | htail
        · exact Or.inl (Sum.inl.inj hhead)
        · have hHq : H' (.inl y) = H (.inl y) :=
            Function.update_of_ne (fun h => hy (Sum.inl.inj h)) u₁ H
          rw [NotReqLe, hHq] at hnr
          rw [hHq] at htail
          exact Or.inr (ih (H (.inl y)) τ hτ hnr htail)
    | inr p =>
      simp only [trace, List.mem_cons, reduceCtorEq, false_or] at hmem
      have hHq : H' (.inr p) = H (.inr p) := Function.update_of_ne (by intro h; cases h) u₁ H
      rw [NotReqLe, hHq] at hnr
      rw [hHq] at hmem
      exact ih (H (.inr p)) τ hτ hnr hmem
  | request i m next ih =>
    rw [trace] at hmem
    rw [simRootProbes]
    split at hmem
    · rename_i hc
      rw [NotReqLe] at hnr
      simp only [hc, ↓reduceIte] at hnr ⊢
      have hnm : ¬ (m.1 = e₀ ∧ m.2.val = 0) := by
        rintro ⟨he, hm0⟩
        have hlt := hnr.1 he
        change (0 : ℕ) < m.2.val at hlt
        omega
      simp only [hnm, ↓reduceIte]
      have hv := honestVal_update_root (H := H) hx u₁ m hnm
      rw [← hv]
      refine ih (honestVal H' x m.1 m.2) (Function.update τ i (some (m, honestVal H' x m.1 m.2)))
        ?_ hnr.2 hmem
      intro j m' v' hj
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        exact ⟨rfl, hnm⟩
      · rw [Function.update_of_ne hji] at hj
        exact hτ j m' v' hj
    · cases hmem

/-- **Hidden-root guessing bound (Case 1):** for a fixed entry `e₀`, the probability that the
    adversary names `x e₀` without requesting `(e₀, 0)` (on distinct secrets) is at most
    `(Q + 1) · ε`. -/
theorem hitRoot_le [Fintype X] [Fintype V] [SampleableType V]
    (secrets : ProbComp (Fin N → X)) (ε : ℝ≥0∞) (hε : GuessBound secrets ε)
    (adv : Adversary (In X V d) V (Fin N → V) (Sel N d) (Val X V) t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) (e₀ : Fin N) :
    Pr{let H ← $ᵗ (In X V d → V); let x ← secrets; let a ← adv (commit H x)}[
        Function.Injective x ∧
        NotReqLe allowed H x e₀ ⟨0, Nat.zero_lt_succ d⟩ a Requests.empty ∧
        honestIn H x e₀ ⟨0, Nat.zero_lt_succ d⟩ ∈ trace allowed H x a Requests.empty] ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * ε := by
  let G : (Fin N → X) → ProbComp (List X) := fun x => do
    let u₁ ← $ᵗ V
    let H ← $ᵗ (In X V d → V)
    let a ← adv (simRootPk H x e₀ u₁)
    return simRootProbes allowed e₀ u₁ H x a Requests.empty
  have hinv : ∀ e, e = e₀ ∨ e ∈ (∅ : Finset (Fin N)) → ∀ f w, G (Function.update f e w) = G f := by
    intro e he f w
    rcases he with rfl | hmem
    · simp only [G, simRootPk_update, simRootProbes_update]
    · exact (Finset.notMem_empty e hmem).elim
  have hlen : ∀ f, ∀ L ∈ support (G f), L.length ≤ Q + 1 := by
    intro f L hL
    simp only [G, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hL
    obtain ⟨u₁, _, H, _, a, ha, rfl⟩ := hL
    exact simRootProbes_length allowed e₀ u₁ H f a Requests.empty Q (hQ _ a ha)
  have hguess := guess_class_le secrets ε hε e₀ ∅ (Finset.notMem_empty e₀) G (Q + 1) hinv hlen
  simp only [Finset.card_empty, zero_add, pow_one, Finset.notMem_empty, false_implies,
    implies_true, true_and] at hguess
  refine le_trans ?_ hguess
  rw [prEvent_bind_bind_swap]
  refine prEvent_bind_mono secrets _ _ fun x _ => ?_
  by_cases hx : Function.Injective x
  · rw [prEvent_resample (.inl (x e₀))]
    simp only [G, prEvent_norm]
    refine prEvent_bind_mono ($ᵗ V) _ _ fun u₁ _ =>
      prEvent_bind_mono ($ᵗ (In X V d → V)) _ _ fun H _ => ?_
    rw [commit_update_root H x e₀ hx u₁]
    refine prEvent_mono _ _ _ fun a ha => ?_
    exact mem_simRootProbes allowed e₀ u₁ H x hx a Requests.empty
      (fun j m v hj => by simp [Requests.empty] at hj) ha.2.1 ha.2.2
  · refine prEvent_bind_le _ _ fun H _ => ?_
    refine le_trans (le_of_eq ?_) zero_le
    exact prEvent_eq_zero_of_forall_not _ _ fun a h => hx h.1

end hitRoot

/-! ## Case 2: Guessing a hidden intermediate link (`j = k + 1`) -/

section hitLink
variable {X V : Type} {N d t : ℕ} [DecidableEq X] [DecidableEq V]
  (allowed : (Fin t → Option (Sel N d)) → Fin t → Sel N d → Bool)

/-- Value at level `j` of a suffix starting from `w : V` at output level `k + 1`
    (i.e. `H_{k+1}(u) := w`). -/
def linkSuffixOut (H : In X V d → V) (k : Fin d) (w : V) (j : Fin (d + 1)) : V :=
  hashTo H (k.val + 1) w j.val (Nat.le_of_lt_succ j.isLt)

/-- Opening at depth `r` (`r > k.succ`) of entry `e₀` computed from `w` without reading `u`. -/
def linkSuffixVal (H : In X V d → V) (k : Fin d) (w : V) : Fin (d + 1) → Val X V
  | ⟨0, _⟩ => .inr w -- unused when `m.2 > k.succ`
  | ⟨m + 1, hm⟩ => .inr (linkSuffixOut H k w ⟨m, by omega⟩)

/-- Simulated commitment vector with entry `e₀` replaced by `linkSuffixOut H k w d`. -/
def simLinkPk (H : In X V d → V) (x : Fin N → X) (e₀ : Fin N) (k : Fin d) (w : V) : Fin N → V :=
  fun e => if e = e₀ then linkSuffixOut H k w ⟨d, Nat.lt_succ_self d⟩ else commit H x e

/-- Simulated run that never reads `p_in` or `u` (stopping if `p_in` is queried or if `e₀` is
    requested at depth `≤ k.succ`), collecting all level-`k.succ` values in `V` named by the
    adversary. -/
def simLinkProbes (e₀ : Fin N) (k : Fin d) (p_in : In X V d) (w : V)
    (H_base : In X V d → V) (x : Fin N → X) :
    Tree (In X V d) V (Sel N d) (Val X V) t → Requests (Sel N d) (Val X V) t → List V
  | .done n s, τ =>
    match target H_base n s τ with
    | some (m, .inr y) => if m.2 = k.succ then [y] else []
    | _ => []
  | .query q next, τ =>
    if q = p_in then []
    else
      match q with
      | .inr (j, y) =>
        if j = k then y :: simLinkProbes e₀ k p_in w H_base x (next (H_base q)) τ
        else simLinkProbes e₀ k p_in w H_base x (next (H_base q)) τ
      | .inl _ => simLinkProbes e₀ k p_in w H_base x (next (H_base q)) τ
  | .request i m next, τ =>
    if (τ i).isNone && allowed τ.asked i m then
      if m.1 = e₀ ∧ m.2 ≤ k.succ then []
      else
        let v := if m.1 = e₀ then linkSuffixVal H_base k w m.2 else honestVal H_base x m.1 m.2
        simLinkProbes e₀ k p_in w H_base x (next v) (Function.update τ i (some (m, v)))
    else []

theorem simLinkProbes_length (e₀ : Fin N) (k : Fin d) (p_in : In X V d) (w : V)
    (H_base : In X V d → V) (x : Fin N → X)
    (a : Tree (In X V d) V (Sel N d) (Val X V) t) (τ : Requests (Sel N d) (Val X V) t)
    (q : ℕ) (hq : a.Within q) :
    (simLinkProbes allowed e₀ k p_in w H_base x a τ).length ≤ q + 1 := by
  induction a generalizing τ q with
  | done n s =>
    rw [simLinkProbes]
    cases target H_base n s τ with
    | none => simp
    | some p =>
      rcases p with ⟨m, y⟩
      cases y with
      | inl _ => simp
      | inr y => dsimp only; split_ifs <;> simp
  | query z next ih =>
    cases hq with
    | query _ _ q hq =>
      simp only [simLinkProbes]
      split
      · simp
      · cases z with
        | inl _ => exact (ih _ τ q (hq _)).trans (Nat.le_succ _)
        | inr jp =>
          rcases jp with ⟨j, y⟩
          dsimp only
          split_ifs
          · simp only [List.length_cons]
            exact Nat.succ_le_succ (ih _ τ q (hq _))
          · exact (ih _ τ q (hq _)).trans (Nat.le_succ _)
  | request i m next ih =>
    cases hq with
    | request _ _ _ _ hq =>
      rw [simLinkProbes]
      split
      · split
        · simp
        · exact ih _ _ _ (hq _)
      · simp

/-- The perturbed oracle at fixed `(H_base, p_in, k, w, u)`: sets `H p_in = u` and
    `H (.inr (k, u)) = w`. -/
def linkOracle (H_base : In X V d → V) (p_in : In X V d) (k : Fin d) (w u : V) : In X V d → V :=
  Function.update (Function.update H_base (.inr (k, u)) w) p_in u

theorem linkOracle_ne_p_in_u {H_base : In X V d → V} {p_in : In X V d} {k : Fin d} {w u : V}
    {q : In X V d} (h1 : q ≠ p_in) (h2 : q ≠ .inr (k, u)) :
    linkOracle H_base p_in k w u q = H_base q := by
  simp [linkOracle, Function.update_of_ne h1, Function.update_of_ne h2]

theorem linkOracle_at_p_in {H_base : In X V d → V} {p_in : In X V d} {k : Fin d} {w u : V} :
    linkOracle H_base p_in k w u p_in = u := by
  simp [linkOracle]

theorem linkOracle_at_u_in {H_base : In X V d → V} {p_in : In X V d} {k : Fin d} {w u : V}
    (hlvl : p_in.level = k.castSucc) :
    linkOracle H_base p_in k w u (.inr (k, u)) = w := by
  have hne : (.inr (k, u) : In X V d) ≠ p_in := by
    intro h
    have := congrArg In.level h
    rw [hlvl] at this
    simp [In.level, Fin.ext_iff] at this
  simp [linkOracle, Function.update_of_ne hne]

theorem linkOracle_honestIn_p_in {H_base : In X V d → V} {x : Fin N → X} {e₀ : Fin N}
    {k : Fin d} {w u : V} :
    honestIn (linkOracle H_base (honestIn H_base x e₀ k.castSucc) k w u) x e₀ k.castSucc =
      honestIn H_base x e₀ k.castSucc := by
  refine honestIn_congr x e₀ k.castSucc fun q hq => ?_
  refine linkOracle_ne_p_in_u ?_ ?_
  · intro h; rw [h, honestIn_level] at hq; exact lt_irrefl _ hq
  · intro h; rw [h] at hq; simp [In.level, Fin.lt_def] at hq

theorem linkOracle_chainOut_self_k {H_base : In X V d → V} {x : Fin N → X} {e₀ : Fin N}
    {k : Fin d} {w u : V} :
    chainOut (linkOracle H_base (honestIn H_base x e₀ k.castSucc) k w u) x e₀ k.castSucc = u := by
  rw [← apply_honestIn, linkOracle_honestIn_p_in, linkOracle_at_p_in]

theorem linkOracle_honestIn_self_succ {H_base : In X V d → V} {x : Fin N → X} {e₀ : Fin N}
    {k : Fin d} {w u : V} :
    honestIn (linkOracle H_base (honestIn H_base x e₀ k.castSucc) k w u) x e₀ k.succ =
      .inr (k, u) := by
  exact congrArg (fun v => Sum.inr (k, v)) linkOracle_chainOut_self_k

theorem linkOracle_chainOut_self_ge {H_base : In X V d → V} {x : Fin N → X} {e₀ : Fin N}
    {k : Fin d} {w u : V} (j : Fin (d + 1)) (hjk : k.succ ≤ j) :
    chainOut (linkOracle H_base (honestIn H_base x e₀ k.castSucc) k w u) x e₀ j =
      linkSuffixOut H_base k w j := by
  cases j with
  | mk jv hjv =>
    unfold chainOut linkSuffixOut
    induction jv with
    | zero =>
      change k.val + 1 ≤ 0 at hjk
      omega
    | succ m ih =>
      by_cases hm : m = k.val
      · subst hm
        have hjeq : (⟨k.val + 1, hjv⟩ : Fin (d + 1)) = k.succ := rfl
        have hc : chainOutAux (linkOracle H_base (honestIn H_base x e₀ k.castSucc) k w u)
            x e₀ (k.val + 1) (Nat.le_of_lt_succ hjv) =
            chainOut (linkOracle H_base (honestIn H_base x e₀ k.castSucc) k w u) x e₀ k.succ := rfl
        rw [hc, ← apply_honestIn, linkOracle_honestIn_self_succ,
          linkOracle_at_u_in (honestIn_level H_base x e₀ k.castSucc),
          hashTo_self H_base (k.val + 1) w (Nat.le_of_lt_succ hjv)]
      · have hmk : k.val + 1 ≤ m := by
          change k.val + 1 ≤ m + 1 at hjk
          omega
        simp only [chainOutAux]
        rw [ih (Nat.lt_of_succ_lt hjv) hmk,
          hashTo_succ H_base (k.val + 1) w m hmk (Nat.le_of_lt_succ hjv)]
        refine linkOracle_ne_p_in_u ?_ ?_
        · intro h
          have := congrArg In.level h
          rw [honestIn_level] at this
          simp [In.level, Fin.ext_iff] at this
          omega
        · intro h
          have := congrArg In.level h
          simp [In.level, Fin.ext_iff] at this
          omega

theorem linkOracle_chainOut_other {H_base : In X V d → V} {x : Fin N → X} {e₀ e : Fin N}
    {k : Fin d} {w u : V} (hne : e ≠ e₀) (hx : Function.Injective x)
    (hd : ChainDistinct (linkOracle H_base (honestIn H_base x e₀ k.castSucc) k w u) x)
    (j : Fin (d + 1)) :
    chainOut (linkOracle H_base (honestIn H_base x e₀ k.castSucc) k w u) x e j =
      chainOut H_base x e j := by
  set p_in := honestIn H_base x e₀ k.castSucc
  set Hu := linkOracle H_base p_in k w u
  cases j with
  | mk jv hjv =>
    unfold chainOut
    induction jv with
    | zero =>
      simp only [chainOutAux]
      refine linkOracle_ne_p_in_u ?_ (by intro h; cases h)
      intro h
      have hlv : (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) = k.castSucc := by
        have := congrArg In.level h
        rw [honestIn_level] at this
        exact this
      have h1 : honestIn Hu x e k.castSucc = .inl (x e) := by rw [← hlv]; rfl
      have hin : honestIn Hu x e k.castSucc = honestIn Hu x e₀ k.castSucc := by
        rw [h1, linkOracle_honestIn_p_in]
        exact h
      exact hne (honestIn_injective hx hd k.castSucc hin)
    | succ m ih =>
      simp only [chainOutAux]
      have hm := ih (Nat.lt_of_succ_lt hjv)
      rw [hm]
      have hq_eq : (.inr (⟨m, Nat.le_of_lt_succ hjv⟩,
          chainOutAux H_base x e m (Nat.le_of_lt_succ (Nat.lt_of_succ_lt hjv))) : In X V d) =
          honestIn Hu x e ⟨m + 1, hjv⟩ := by
        simp only [honestIn, chainOut]
        exact congrArg (fun v => (Sum.inr (⟨m, Nat.le_of_lt_succ hjv⟩, v) : In X V d)) hm.symm
      refine linkOracle_ne_p_in_u ?_ ?_
      · intro h
        have hlv : (⟨m + 1, hjv⟩ : Fin (d + 1)) = k.castSucc := by
          have := congrArg In.level h
          rw [honestIn_level] at this
          simpa [In.level] using this
        have h1 : honestIn Hu x e k.castSucc = honestIn Hu x e ⟨m + 1, hjv⟩ := by rw [hlv]
        have hin : honestIn Hu x e k.castSucc = honestIn Hu x e₀ k.castSucc := by
          rw [h1, ← hq_eq, linkOracle_honestIn_p_in]
          exact h
        exact hne (honestIn_injective hx hd k.castSucc hin)
      · intro h
        have hlv : (⟨m + 1, hjv⟩ : Fin (d + 1)) = k.succ := by
          have := congrArg In.level h
          simpa [In.level] using this
        have h1 : honestIn Hu x e k.succ = honestIn Hu x e ⟨m + 1, hjv⟩ := by rw [hlv]
        have hin : honestIn Hu x e k.succ = honestIn Hu x e₀ k.succ := by
          rw [h1, ← hq_eq, linkOracle_honestIn_self_succ]
          exact h
        exact hne (honestIn_injective hx hd k.succ hin)

theorem linkOracle_honestIn_other {H_base : In X V d → V} {x : Fin N → X} {e₀ e : Fin N}
    {k : Fin d} {w u : V} (hne : e ≠ e₀) (hx : Function.Injective x)
    (hd : ChainDistinct (linkOracle H_base (honestIn H_base x e₀ k.castSucc) k w u) x)
    (j : Fin (d + 1)) :
    honestIn (linkOracle H_base (honestIn H_base x e₀ k.castSucc) k w u) x e j =
      honestIn H_base x e j := by
  cases j with
  | mk jv hjv =>
    cases jv with
    | zero => rfl
    | succ m =>
      simp only [honestIn]
      congr 2
      exact linkOracle_chainOut_other hne hx hd ⟨m, by omega⟩

theorem linkOracle_commit {H_base : In X V d → V} {x : Fin N → X} {e₀ : Fin N}
    {k : Fin d} {w u : V} (hx : Function.Injective x)
    (hd : ChainDistinct (linkOracle H_base (honestIn H_base x e₀ k.castSucc) k w u) x) :
    commit (linkOracle H_base (honestIn H_base x e₀ k.castSucc) k w u) x =
      simLinkPk H_base x e₀ k w := by
  funext e
  by_cases he : e = e₀
  · subst he
    simp only [simLinkPk, ↓reduceIte]
    exact linkOracle_chainOut_self_ge ⟨d, Nat.lt_succ_self d⟩ (Fin.mk_le_mk.mpr k.isLt)
  · simp only [simLinkPk, he, ↓reduceIte]
    exact linkOracle_chainOut_other he hx hd ⟨d, Nat.lt_succ_self d⟩

theorem linkOracle_honestVal {H_base : In X V d → V} {x : Fin N → X} {e₀ : Fin N}
    {k : Fin d} {w u : V} (hx : Function.Injective x)
    (hd : ChainDistinct (linkOracle H_base (honestIn H_base x e₀ k.castSucc) k w u) x)
    (m : Sel N d) (hm : ¬ (m.1 = e₀ ∧ m.2 ≤ k.succ)) :
    honestVal (linkOracle H_base (honestIn H_base x e₀ k.castSucc) k w u) x m.1 m.2 =
      if m.1 = e₀ then linkSuffixVal H_base k w m.2 else honestVal H_base x m.1 m.2 := by
  by_cases he : m.1 = e₀
  · subst he
    simp only [↓reduceIte]
    have hgt : k.succ < m.2 := lt_of_not_ge fun hle => hm ⟨rfl, hle⟩
    cases hm2 : m.2 with
    | mk rv hrv =>
      cases rv with
      | zero => rw [hm2] at hgt; exact (Nat.not_lt_zero _ hgt).elim
      | succ j =>
        simp only [honestVal, honestIn, In.toVal, linkSuffixVal]
        congr 1
        refine linkOracle_chainOut_self_ge ⟨j, by omega⟩ ?_
        rw [hm2] at hgt
        exact Fin.mk_le_mk.mpr (Nat.le_of_lt_succ hgt)
  · simp only [he, ↓reduceIte]
    unfold honestVal
    rw [linkOracle_honestIn_other he hx hd]

theorem mem_simLinkProbes (e₀ : Fin N) (k : Fin d) (w u : V) (H_base : In X V d → V)
    (x : Fin N → X) (hx : Function.Injective x)
    (hd : ChainDistinct (linkOracle H_base (honestIn H_base x e₀ k.castSucc) k w u) x)
    (a : Tree (In X V d) V (Sel N d) (Val X V) t) (τ : Requests (Sel N d) (Val X V) t)
    (hτ : ∀ j m v, τ j = some (m, v) →
      v = honestVal (linkOracle H_base (honestIn H_base x e₀ k.castSucc) k w u) x m.1 m.2 ∧
        ¬ (m.1 = e₀ ∧ m.2 ≤ k.succ))
    (hnr : NotReqLe allowed (linkOracle H_base (honestIn H_base x e₀ k.castSucc) k w u)
      x e₀ k.succ a τ)
    (hnq : honestIn H_base x e₀ k.castSucc ∉
      queryList allowed (linkOracle H_base (honestIn H_base x e₀ k.castSucc) k w u) x a τ)
    (hmem : .inr (k, u) ∈
      trace allowed (linkOracle H_base (honestIn H_base x e₀ k.castSucc) k w u) x a τ) :
    u ∈ simLinkProbes allowed e₀ k (honestIn H_base x e₀ k.castSucc) w H_base x a τ := by
  set p_in := honestIn H_base x e₀ k.castSucc
  set Hu := linkOracle H_base p_in k w u
  induction a generalizing τ with
  | done n s =>
    have hisd : ∀ r y, isDerivable Hu τ r y = isDerivable H_base τ r y := by
      intro r y
      unfold isDerivable
      congr 1; funext j
      cases hτj : τ j with
      | none => rfl
      | some mv =>
        rcases mv with ⟨m, v⟩
        obtain ⟨hv, hnm⟩ := hτ j m v hτj
        subst hv
        dsimp only
        have hq' : Val.toIn m.2 (honestVal Hu x m.1 m.2) = some (honestIn Hu x m.1 m.2) :=
          toIn_honestVal Hu x m.1 m.2
        rw [hq']
        cases hq : Val.toIn r y with
        | none => rfl
        | some q =>
          dsimp only
          split_ifs with hle
          · have hwalk : walkIn Hu (honestIn Hu x m.1 m.2) r hle =
                walkIn H_base (honestIn Hu x m.1 m.2) r hle := by
              by_cases he : m.1 = e₀
              · have hgt : k.succ < m.2 := lt_of_not_ge fun hle' => hnm ⟨he, hle'⟩
                unfold walkIn
                split_ifs with heq
                · rfl
                · have hne1 : honestIn Hu x m.1 m.2 ≠ p_in := by
                    intro h
                    have := congrArg In.level h
                    simp only [p_in, honestIn_level] at this
                    rw [this] at hgt
                    exact (lt_irrefl _ (lt_trans Fin.castSucc_lt_succ hgt)).elim
                  have hne2 : honestIn Hu x m.1 m.2 ≠ .inr (k, u) := by
                    intro h
                    have := congrArg In.level h
                    rw [honestIn_level] at this
                    simp only [In.level] at this
                    rw [this] at hgt
                    exact lt_irrefl _ hgt
                  dsimp only
                  have hval : Hu (honestIn Hu x m.1 m.2) = H_base (honestIn Hu x m.1 m.2) :=
                    linkOracle_ne_p_in_u hne1 hne2
                  rw [hval]
                  congr 2
                  refine hashTo_congr _ _ _ _ fun z hz _ =>
                    show Hu z = H_base z from linkOracle_ne_p_in_u ?_ ?_
                  · intro h
                    rw [honestIn_level] at hz
                    rw [h] at hz
                    simp only [p_in, honestIn_level, Fin.val_castSucc] at hz
                    change k.val + 1 < m.2.val at hgt
                    omega
                  · intro h
                    rw [honestIn_level] at hz
                    rw [h] at hz
                    simp only [In.level, Fin.val_succ] at hz
                    change k.val + 1 < m.2.val at hgt
                    omega
              · have hle' : m.2 ≤ r := by rwa [honestIn_level] at hle
                have h1 := walkIn_honestIn Hu x m.1 m.2 r hle'
                have hin2 := linkOracle_honestIn_other he hx hd m.2
                have hinr := linkOracle_honestIn_other he hx hd r
                have h2 : walkIn H_base (honestIn Hu x m.1 m.2) r hle = honestIn H_base x m.1 r :=
                  (walkIn_congr_arg H_base hin2 r hle).trans (walkIn_honestIn H_base x m.1 m.2 r hle')
                rw [h1, h2, hinr]
            rw [hwalk]
          · rfl
    have htar : target Hu n s τ = target H_base n s τ := by
      unfold target
      congr 1
      refine List.find?_congr fun i _ => ?_
      rw [hisd]
    simp only [trace, htar] at hmem
    rw [simLinkProbes]
    cases ht : target H_base n s τ with
    | none => simp [ht] at hmem
    | some p =>
      rcases p with ⟨m, y⟩
      simp only [ht] at hmem
      cases hto : Val.toIn m.2 y with
      | none => simp [hto] at hmem
      | some q =>
        simp only [hto, Option.toList_some, List.mem_singleton] at hmem
        subst hmem
        obtain ⟨hlvl, hval⟩ := Val.toIn_eq_some_iff.mp hto
        subst hval
        simp only [In.toVal, In.level] at hlvl ⊢
        rw [← hlvl]
        simp
  | query q next ih =>
    simp only [queryList, List.mem_cons, not_or] at hnq
    obtain ⟨hqne, hnq'⟩ := hnq
    have hqne' : q ≠ p_in := Ne.symm hqne
    simp only [simLinkProbes, hqne', ↓reduceIte]
    by_cases hqu : q = .inr (k, u)
    · subst hqu
      simp
    · have hHq : Hu q = H_base q := linkOracle_ne_p_in_u hqne' hqu
      simp only [trace, List.mem_cons] at hmem
      have hmem' : .inr (k, u) ∈ trace allowed Hu x (next (H_base q)) τ := by
        rcases hmem with hhead | htail
        · exact (hqu hhead.symm).elim
        · rwa [hHq] at htail
      rw [NotReqLe, hHq] at hnr
      rw [hHq] at hnq'
      have hrec := ih (H_base q) τ hτ hnr hnq' hmem'
      cases q with
      | inl _ => exact hrec
      | inr jp =>
        rcases jp with ⟨j, y⟩
        dsimp only
        split_ifs
        · exact List.mem_cons_of_mem _ hrec
        · exact hrec
  | request i m next ih =>
    rw [trace] at hmem
    rw [simLinkProbes]
    split at hmem
    · rename_i hc
      rw [NotReqLe] at hnr
      rw [queryList] at hnq
      simp only [hc, ↓reduceIte] at hnr hnq ⊢
      have hnm : ¬ (m.1 = e₀ ∧ m.2 ≤ k.succ) := by
        rintro ⟨he, hmle⟩
        exact not_lt_of_ge hmle (hnr.1 he)
      simp only [hnm, ↓reduceIte]
      have hv := linkOracle_honestVal hx hd m hnm
      rw [← hv]
      refine ih (honestVal Hu x m.1 m.2) (Function.update τ i (some (m, honestVal Hu x m.1 m.2)))
        ?_ hnr.2 hnq hmem
      intro j m' v' hj
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        exact ⟨rfl, hnm⟩
      · rw [Function.update_of_ne hji] at hj
        exact hτ j m' v' hj
    · cases hmem

omit [DecidableEq V] in
/-- A uniform draw in `V` lands in a fixed list of length at most `m` with probability at most
    `m / |V|`. -/
theorem prEvent_uniform_mem_list_le [Fintype V] [SampleableType V] (L : List V) (m : ℕ)
    (hlen : L.length ≤ m) :
    Pr{let u ← $ᵗ V}[u ∈ L] ≤ (m : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
  calc Pr{let u ← $ᵗ V}[u ∈ L]
      ≤ Pr{let u ← $ᵗ V}[∃ j : Fin m, L[j.val]? = some u] := by
        refine prEvent_mono _ _ _ fun u hu => ?_
        obtain ⟨j, hj, hju⟩ := List.mem_iff_getElem.mp hu
        exact ⟨⟨j, lt_of_lt_of_le hj hlen⟩, by simp [hj, hju]⟩
    _ ≤ ∑ j : Fin m, Pr{let u ← $ᵗ V}[L[j.val]? = some u] := prEvent_exists_le _ _
    _ ≤ ∑ _j : Fin m, (Fintype.card V : ℝ≥0∞)⁻¹ := by
        refine Finset.sum_le_sum fun j _ => ?_
        cases h : L[j.val]? with
        | none =>
          refine le_trans (le_of_eq ?_) zero_le
          exact prEvent_eq_zero_of_forall_not _ _ fun u hu => by cases hu
        | some v =>
          have hcongr : Pr{let u ← $ᵗ V}[some v = some u] = Pr{let u ← $ᵗ V}[u = v] :=
            prEvent_congr _ _ _ fun u => by simp [eq_comm]
          rw [hcongr]
          exact (SampleableType.prEvent_uniformSample_eq_singleton v).le
    _ = (m : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by simp

/-- **Hidden-link guessing bound (Case 2):** for fixed injective `x`, entry `e₀`, and depth
    `k : Fin d`, the probability that the adversary names link `k + 1` of `e₀` without querying
    its predecessor link `k` and without requesting `e₀` at depth `≤ k + 1` (on distinct chains)
    is at most `(Q + 1) / |V|`. -/
theorem hitLink_le [Fintype X] [Fintype V] [SampleableType V] (x : Fin N → X)
    (hx : Function.Injective x)
    (adv : Adversary (In X V d) V (Fin N → V) (Sel N d) (Val X V) t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) (e₀ : Fin N) (k : Fin d) :
    Pr{let H ← $ᵗ (In X V d → V); let a ← adv (commit H x)}[
        ChainDistinct H x ∧
        NotReqLe allowed H x e₀ k.succ a Requests.empty ∧
        honestIn H x e₀ k.castSucc ∉ queryList allowed H x a Requests.empty ∧
        honestIn H x e₀ k.succ ∈ trace allowed H x a Requests.empty] ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
  classical
  -- Step 1: split levels `< k` (`H_pre`) from levels `≥ k`.
  rw [prEvent_mix (inputsLt k.val)]
  refine prEvent_bind_le _ _ fun H_pre _ => ?_
  let p_in : In X V d := honestIn H_pre x e₀ k.castSucc
  -- Step 2: resample `p_in` (drawing `u ← $ᵗ V`).
  rw [prEvent_resample p_in]
  -- Step 3: for fixed `u`, resample `.inr (k, u)` (drawing `w ← $ᵗ V`).
  rw [prEvent_bind_congr' ($ᵗ V) _ _ fun u => prEvent_resample (.inr (k, u)) _]
  -- Step 4: swap `u` inside `w` and `H_rest2`.
  rw [prEvent_bind_bind_swap]
  refine prEvent_bind_le _ _ fun w _ => ?_
  rw [prEvent_bind_bind_swap]
  refine prEvent_bind_le _ _ fun H_rest2 _ => ?_
  let H_base : In X V d → V := mix (inputsLt k.val) H_pre H_rest2
  have hp_eq : p_in = honestIn H_base x e₀ k.castSucc :=
    honestIn_congr x e₀ k.castSucc fun q hq => by
      have hqv : q.level.val < k.val := hq
      simp only [H_base, mix, mem_inputsLt, hqv, ↓reduceIte]
  have hmix_eq : ∀ u : V,
      mix (inputsLt k.val) H_pre
        (Function.update (Function.update H_rest2 (.inr (k, u)) w) p_in u) =
      linkOracle H_base (honestIn H_base x e₀ k.castSucc) k w u := by
    intro u
    rw [← hp_eq]
    funext q
    by_cases hlt : q.level.val < k.val
    · have hne1 : q ≠ p_in := by
        intro h; rw [h] at hlt; simp [p_in, honestIn_level] at hlt
      have hne2 : q ≠ .inr (k, u) := by
        intro h; rw [h] at hlt; simp [In.level] at hlt
      simp only [mix, mem_inputsLt, hlt, ↓reduceIte, linkOracle_ne_p_in_u hne1 hne2, H_base]
    · simp only [mix, mem_inputsLt, hlt, ↓reduceIte, linkOracle, H_base]
      by_cases h1 : q = p_in
      · subst h1; simp
      · by_cases h2 : q = .inr (k, u)
        · subst h2; simp [h1]
        · simp [Function.update_of_ne h1, Function.update_of_ne h2, mix, mem_inputsLt, hlt]
  simp only [hmix_eq]
  -- Step 5: pass from `adv (commit (linkOracle ... u) x)` to `adv (simLinkPk ...)` using `ChainDistinct`.
  have hmono : Pr{let u ← $ᵗ V; let a ← adv (commit (linkOracle H_base (honestIn H_base x e₀ k.castSucc) k w u) x)}[
        ChainDistinct (linkOracle H_base (honestIn H_base x e₀ k.castSucc) k w u) x ∧
        NotReqLe allowed (linkOracle H_base (honestIn H_base x e₀ k.castSucc) k w u)
          x e₀ k.succ a Requests.empty ∧
        honestIn (linkOracle H_base (honestIn H_base x e₀ k.castSucc) k w u) x e₀ k.castSucc ∉
          queryList allowed (linkOracle H_base (honestIn H_base x e₀ k.castSucc) k w u)
            x a Requests.empty ∧
        honestIn (linkOracle H_base (honestIn H_base x e₀ k.castSucc) k w u) x e₀ k.succ ∈
          trace allowed (linkOracle H_base (honestIn H_base x e₀ k.castSucc) k w u)
            x a Requests.empty] ≤
      Pr{let u ← $ᵗ V; let a ← adv (simLinkPk H_base x e₀ k w)}[
        u ∈ simLinkProbes allowed e₀ k (honestIn H_base x e₀ k.castSucc) w H_base x a
          Requests.empty] := by
    refine prEvent_bind_mono ($ᵗ V) _ _ fun u _ => ?_
    by_cases hd : ChainDistinct (linkOracle H_base (honestIn H_base x e₀ k.castSucc) k w u) x
    · rw [linkOracle_commit hx hd]
      refine prEvent_mono _ _ _ fun a ha => ?_
      have hnq' : honestIn H_base x e₀ k.castSucc ∉
          queryList allowed (linkOracle H_base (honestIn H_base x e₀ k.castSucc) k w u)
            x a Requests.empty := by
        simpa only [linkOracle_honestIn_p_in] using ha.2.2.1
      have hmem' : .inr (k, u) ∈
          trace allowed (linkOracle H_base (honestIn H_base x e₀ k.castSucc) k w u)
            x a Requests.empty := by
        simpa only [linkOracle_honestIn_self_succ] using ha.2.2.2
      exact mem_simLinkProbes allowed e₀ k w u H_base x hx hd a Requests.empty
        (fun j m v hj => by simp [Requests.empty] at hj) ha.2.1 hnq' hmem'
    · refine le_trans (le_of_eq ?_) zero_le
      exact prEvent_eq_zero_of_forall_not _ _ fun a ha => hd ha.1
  refine hmono.trans ?_
  -- Step 6: swap `u` and `a`, then apply the uniform-membership bound on the fixed list.
  rw [prEvent_bind_map_swap]
  refine prEvent_bind_le _ _ fun a ha => ?_
  exact prEvent_uniform_mem_list_le _ (Q + 1)
    (simLinkProbes_length allowed e₀ k (honestIn H_base x e₀ k.castSucc) w H_base x a
      Requests.empty Q (hQ _ a ha))

end hitLink

/-! ## Proposition 1 for hash chains -/

section main
variable {X V : Type} {N d t : ℕ} [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
  [SampleableType V] (secrets : ProbComp (Fin N → X))
  (allowed : (Fin t → Option (Sel N d)) → Fin t → Sel N d → Bool)
  (adm : (Fin t → Sel N d) → Bool) (ht : 0 < t)

theorem advantage_eq (adv : Adversary (In X V d) V (Fin N → V) (Sel N d) (Val X V) t) :
    advantage (scheme secrets allowed adm ht) adv =
      Pr{let H ← $ᵗ (In X V d → V); let x ← secrets; let a ← adv (commit H x)}[
        wins (scheme secrets allowed adm ht) H (x, commit H x) a] := by
  have hk : ∀ H : In X V d → V, (scheme secrets allowed adm ht).keygen H =
      (do let x ← secrets; return (x, commit H x)) := fun _ => rfl
  have hpk : ∀ k : (Fin N → X) × (Fin N → V), (scheme secrets allowed adm ht).pk k = k.2 :=
    fun _ => rfl
  simp only [advantage, experiment, hk, hpk, prEvent_norm]

/-- The game as a single computation: oracle, secrets, and adversary tree. -/
noncomputable def game (adv : Adversary (In X V d) V (Fin N → V) (Sel N d) (Val X V) t) :
    ProbComp ((In X V d → V) × (Fin N → X) × Tree (In X V d) V (Sel N d) (Val X V) t) := do
  let H ← $ᵗ (In X V d → V)
  let x ← secrets
  let a ← adv (commit H x)
  return (H, x, a)

omit [DecidableEq X] [DecidableEq V] in
theorem prEvent_game (adv : Adversary (In X V d) V (Fin N → V) (Sel N d) (Val X V) t)
    (ev : (In X V d → V) → (Fin N → X) → Tree (In X V d) V (Sel N d) (Val X V) t → Prop) :
    Pr{let w ← game secrets adv}[ev w.1 w.2.1 w.2.2] =
      Pr{let H ← $ᵗ (In X V d → V); let x ← secrets; let a ← adv (commit H x)}[ev H x a] := by
  simp only [game, prEvent_norm]

/-- **Tight Proposition 1 bound on distinct secrets and distinct chains:**
    `(Q + 1) · N · ε + (Q + 1) · N · (2d + 1) / |V|`. -/
theorem advantage_distinct_tight_le (ε : ℝ≥0∞) (hε : GuessBound secrets ε)
    (adv : Adversary (In X V d) V (Fin N → V) (Sel N d) (Val X V) t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    Pr{let w ← game secrets adv}[
        wins (scheme secrets allowed adm ht) w.1 (w.2.1, commit w.1 w.2.1) w.2.2 ∧
        Function.Injective w.2.1 ∧ ChainDistinct w.1 w.2.1] ≤
      (Q + 1) * N * ε + (Q + 1) * N * (2 * d + 1) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
  classical
  let E3 : Fin (d + 1) → (In X V d → V) → (Fin N → X) →
      Tree (In X V d) V (Sel N d) (Val X V) t → Prop :=
    fun k H x a =>
      ∃ (e₀ : Fin N) (r₀ : Fin (d + 1)) (y₀ : Val X V) (q₀ : In X V d) (hle : q₀.level ≤ k),
        probe allowed H x a Requests.empty = some ((e₀, r₀), y₀) ∧
        Val.toIn r₀ y₀ = some q₀ ∧
        walkIn H q₀ k hle ∉ Set.range (fun e => honestIn H x e k) ∧
        H (walkIn H q₀ k hle) = chainOut H x e₀ k
  let E1 : Fin N → (In X V d → V) → (Fin N → X) →
      Tree (In X V d) V (Sel N d) (Val X V) t → Prop :=
    fun e₀ H x a =>
      Function.Injective x ∧
      NotReqLe allowed H x e₀ ⟨0, Nat.zero_lt_succ d⟩ a Requests.empty ∧
      honestIn H x e₀ ⟨0, Nat.zero_lt_succ d⟩ ∈ trace allowed H x a Requests.empty
  let E2 : Fin N → Fin d → (In X V d → V) → (Fin N → X) →
      Tree (In X V d) V (Sel N d) (Val X V) t → Prop :=
    fun e₀ k H x a =>
      Function.Injective x ∧ ChainDistinct H x ∧
      NotReqLe allowed H x e₀ k.succ a Requests.empty ∧
      honestIn H x e₀ k.castSucc ∉ queryList allowed H x a Requests.empty ∧
      honestIn H x e₀ k.succ ∈ trace allowed H x a Requests.empty
  have hE3 : ∀ k, Pr{let w ← game secrets adv}[E3 k w.1 w.2.1 w.2.2] ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * ((N : ℝ≥0∞) / Fintype.card V) := by
    intro k
    rw [prEvent_game secrets adv (E3 k), prEvent_bind_bind_swap]
    exact prEvent_bind_le _ _ fun x _ => secondPreimage_level_le allowed x adv Q hQ k
  have hE1 : ∀ e₀, Pr{let w ← game secrets adv}[E1 e₀ w.1 w.2.1 w.2.2] ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * ε := by
    intro e₀
    rw [prEvent_game secrets adv (E1 e₀)]
    exact hitRoot_le allowed secrets ε hε adv Q hQ e₀
  have hE2 : ∀ e₀ k, Pr{let w ← game secrets adv}[E2 e₀ k w.1 w.2.1 w.2.2] ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
    intro e₀ k
    rw [prEvent_game secrets adv (E2 e₀ k), prEvent_bind_bind_swap]
    refine prEvent_bind_le _ _ fun x _ => ?_
    by_cases hx : Function.Injective x
    · refine le_trans (prEvent_bind_mono _ _ _ fun H _ =>
        prEvent_mono _ _ _ fun a ha => ha.2) (hitLink_le allowed x hx adv Q hQ e₀ k)
    · refine prEvent_bind_le _ _ fun H _ => le_trans (le_of_eq ?_) zero_le
      exact prEvent_eq_zero_of_forall_not _ _ fun a ha => hx ha.1
  calc Pr{let w ← game secrets adv}[
          wins (scheme secrets allowed adm ht) w.1 (w.2.1, commit w.1 w.2.1) w.2.2 ∧
          Function.Injective w.2.1 ∧ ChainDistinct w.1 w.2.1]
      ≤ Pr{let w ← game secrets adv}[
          (∃ k, E3 k w.1 w.2.1 w.2.2) ∨
          (∃ e₀, E1 e₀ w.1 w.2.1 w.2.2) ∨
          (∃ p : Fin N × Fin d, E2 p.1 p.2 w.1 w.2.1 w.2.2)] := by
        refine prEvent_mono _ _ _ fun w ⟨hw, hx, hd⟩ => ?_
        rcases win_cases allowed secrets adm ht w.1 w.2.1 w.2.2 hd hw with
          ⟨k, rest⟩ | ⟨e₀, h1, h2⟩ | ⟨e₀, k, h1, h2, h3⟩
        · exact Or.inl ⟨k, rest⟩
        · exact Or.inr (Or.inl ⟨e₀, hx, h1, h2⟩)
        · exact Or.inr (Or.inr ⟨(e₀, k), hx, hd, h1, h2, h3⟩)
    _ ≤ (∑ k : Fin (d + 1), Pr{let w ← game secrets adv}[E3 k w.1 w.2.1 w.2.2]) +
          ((∑ e₀ : Fin N, Pr{let w ← game secrets adv}[E1 e₀ w.1 w.2.1 w.2.2]) +
           (∑ p : Fin N × Fin d, Pr{let w ← game secrets adv}[E2 p.1 p.2 w.1 w.2.1 w.2.2])) :=
        (prEvent_or_le _ _ _).trans
          (add_le_add (prEvent_exists_le _ _)
            ((prEvent_or_le _ _ _).trans (add_le_add (prEvent_exists_le _ _) (prEvent_exists_le _ _))))
    _ ≤ (∑ _k : Fin (d + 1), ((Q + 1 : ℕ) : ℝ≥0∞) * ((N : ℝ≥0∞) / Fintype.card V)) +
          ((∑ _e₀ : Fin N, ((Q + 1 : ℕ) : ℝ≥0∞) * ε) +
           (∑ _p : Fin N × Fin d, ((Q + 1 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹)) :=
        add_le_add (Finset.sum_le_sum fun k _ => hE3 k)
          (add_le_add (Finset.sum_le_sum fun e₀ _ => hE1 e₀)
            (Finset.sum_le_sum fun p _ => hE2 p.1 p.2))
    _ = (Q + 1) * N * ε + (Q + 1) * N * (2 * d + 1) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_prod,
          nsmul_eq_mul, div_eq_mul_inv, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        ring

/-- **Proposition 1 (`prop:hash`) for hash chains on distinct secrets and distinct chains:**
    for `E = N * (d + 1)` total links,
    `Pr[wins ∧ Injective x ∧ ChainDistinct H x] ≤ (Q + 1) · E · (2 / |V| + ε)`. -/
theorem advantage_distinct_le (ε : ℝ≥0∞) (hε : GuessBound secrets ε)
    (adv : Adversary (In X V d) V (Fin N → V) (Sel N d) (Val X V) t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    Pr{let w ← game secrets adv}[
        wins (scheme secrets allowed adm ht) w.1 (w.2.1, commit w.1 w.2.1) w.2.2 ∧
        Function.Injective w.2.1 ∧ ChainDistinct w.1 w.2.1] ≤
      (Q + 1) * ((N * (d + 1) : ℕ) : ℝ≥0∞) * (2 * (Fintype.card V : ℝ≥0∞)⁻¹ + ε) := by
  refine (advantage_distinct_tight_le secrets allowed adm ht ε hε adv Q hQ).trans ?_
  have h1 : (N : ℝ≥0∞) ≤ ((N * (d + 1) : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.le_mul_of_pos_right N (Nat.succ_pos d)
  have h2 : (2 * (d : ℝ≥0∞) + 1) ≤ 2 * ((d : ℝ≥0∞) + 1) := by
    have : (1 : ℝ≥0∞) ≤ 2 := by norm_num
    calc 2 * (d : ℝ≥0∞) + 1 ≤ 2 * (d : ℝ≥0∞) + 2 := add_le_add le_rfl this
      _ = 2 * ((d : ℝ≥0∞) + 1) := by ring
  calc (Q + 1 : ℝ≥0∞) * N * ε + (Q + 1) * N * (2 * d + 1) * (Fintype.card V : ℝ≥0∞)⁻¹
      ≤ (Q + 1) * ((N * (d + 1) : ℕ) : ℝ≥0∞) * ε +
          (Q + 1) * N * (2 * (d + 1)) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
        gcongr
    _ = (Q + 1) * ((N * (d + 1) : ℕ) : ℝ≥0∞) * (2 * (Fintype.card V : ℝ≥0∞)⁻¹ + ε) := by
        push_cast; ring

/-- **Tight unconditional Proposition 1 bound for hash chains** (when key generation does not
    reject chain collisions):
    `advantage ≤ (Q + 1)·N·ε + (Q + 1)·N·(2d + 1)/|V| + (d + 1)·(N choose 2)/|V| + Pr[¬ Injective x]`. -/
theorem advantage_le_tight (ε : ℝ≥0∞) (hε : GuessBound secrets ε)
    (adv : Adversary (In X V d) V (Fin N → V) (Sel N d) (Val X V) t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantage (scheme secrets allowed adm ht) adv ≤
      (Q + 1) * N * ε + (Q + 1) * N * (2 * d + 1) * (Fintype.card V : ℝ≥0∞)⁻¹ +
        ((d + 1 : ℕ) : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ +
        Pr{let x ← secrets}[¬ Function.Injective x] := by
  have hInj : Pr{let w ← game secrets adv}[¬ Function.Injective w.2.1] ≤
      Pr{let x ← secrets}[¬ Function.Injective x] := by
    rw [prEvent_game secrets adv (fun _ x _ => ¬ Function.Injective x)]
    refine prEvent_bind_le _ _ fun H _ => ?_
    have hr : (fun x : Fin N → X => ¬ Function.Injective x) <$> secrets =
        secrets >>= fun x => pure (¬ Function.Injective x) := (bind_pure_comp _ _).symm
    rw [hr]
    refine prEvent_bind_mono _ _ _ fun x _ => ?_
    by_cases hx : Function.Injective x
    · exact (prEvent_const_of_not _ (not_not.mpr hx)).le.trans zero_le
    · simp [hx]
  have hColl : Pr{let w ← game secrets adv}[
      Function.Injective w.2.1 ∧ ¬ ChainDistinct w.1 w.2.1] ≤
      ((d + 1 : ℕ) : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
    rw [prEvent_game secrets adv (fun H x _ => Function.Injective x ∧ ¬ ChainDistinct H x),
      prEvent_bind_bind_swap]
    refine prEvent_bind_le _ _ fun x _ => ?_
    by_cases hx : Function.Injective x
    · refine le_trans ?_ (not_chainDistinct_le x hx)
      have hr : (fun H : In X V d → V => ¬ ChainDistinct H x) <$> ($ᵗ (In X V d → V)) =
          ($ᵗ (In X V d → V)) >>= fun H => pure (¬ ChainDistinct H x) := (bind_pure_comp _ _).symm
      rw [hr]
      refine prEvent_bind_mono _ _ _ fun H _ => ?_
      by_cases hd : ChainDistinct H x
      · exact (prEvent_const_of_not _ (fun h => h.2 hd)).le.trans zero_le
      · simp [hd]
    · refine prEvent_bind_le _ _ fun H _ => le_trans (le_of_eq ?_) zero_le
      exact prEvent_eq_zero_of_forall_not _ _ fun a h => hx h.1
  calc advantage (scheme secrets allowed adm ht) adv
      = Pr{let w ← game secrets adv}[
          wins (scheme secrets allowed adm ht) w.1 (w.2.1, commit w.1 w.2.1) w.2.2] := by
        rw [advantage_eq, prEvent_game secrets adv
          (fun H x a => wins (scheme secrets allowed adm ht) H (x, commit H x) a)]
    _ ≤ Pr{let w ← game secrets adv}[
          ((wins (scheme secrets allowed adm ht) w.1 (w.2.1, commit w.1 w.2.1) w.2.2 ∧
            Function.Injective w.2.1 ∧ ChainDistinct w.1 w.2.1) ∨
           (Function.Injective w.2.1 ∧ ¬ ChainDistinct w.1 w.2.1)) ∨
          ¬ Function.Injective w.2.1] := by
        refine prEvent_mono _ _ _ fun w hw => ?_
        by_cases hx : Function.Injective w.2.1
        · by_cases hd : ChainDistinct w.1 w.2.1
          · exact Or.inl (Or.inl ⟨hw, hx, hd⟩)
          · exact Or.inl (Or.inr ⟨hx, hd⟩)
        · exact Or.inr hx
    _ ≤ (Pr{let w ← game secrets adv}[
            wins (scheme secrets allowed adm ht) w.1 (w.2.1, commit w.1 w.2.1) w.2.2 ∧
            Function.Injective w.2.1 ∧ ChainDistinct w.1 w.2.1] +
          Pr{let w ← game secrets adv}[
            Function.Injective w.2.1 ∧ ¬ ChainDistinct w.1 w.2.1]) +
          Pr{let w ← game secrets adv}[¬ Function.Injective w.2.1] :=
        (prEvent_or_le _ _ _).trans (add_le_add (prEvent_or_le _ _ _) le_rfl)
    _ ≤ ((Q + 1) * N * ε + (Q + 1) * N * (2 * d + 1) * (Fintype.card V : ℝ≥0∞)⁻¹ +
          ((d + 1 : ℕ) : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹) +
          Pr{let x ← secrets}[¬ Function.Injective x] :=
        add_le_add (add_le_add (advantage_distinct_tight_le secrets allowed adm ht ε hε adv Q hQ)
          hColl) hInj
    _ = _ := by ring

/-- **Proposition 1 (`prop:hash`) for hash chains** (without collision rejection at key generation):
    for `E = N * (d + 1)` total links,
    `advantage ≤ (Q + 1)·E·(2/|V| + ε) + (E choose 2)/|V| + Pr[¬ Injective x]`. -/
theorem advantage_le_add_collision (ε : ℝ≥0∞) (hε : GuessBound secrets ε)
    (adv : Adversary (In X V d) V (Fin N → V) (Sel N d) (Val X V) t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantage (scheme secrets allowed adm ht) adv ≤
      (Q + 1) * ((N * (d + 1) : ℕ) : ℝ≥0∞) * (2 * (Fintype.card V : ℝ≥0∞)⁻¹ + ε) +
        (((N * (d + 1)).choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ +
        Pr{let x ← secrets}[¬ Function.Injective x] := by
  refine (advantage_le_tight secrets allowed adm ht ε hε adv Q hQ).trans ?_
  have h1 : (N : ℝ≥0∞) ≤ ((N * (d + 1) : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.le_mul_of_pos_right N (Nat.succ_pos d)
  have h2 : (2 * (d : ℝ≥0∞) + 1) ≤ 2 * ((d : ℝ≥0∞) + 1) := by
    have : (1 : ℝ≥0∞) ≤ 2 := by norm_num
    calc 2 * (d : ℝ≥0∞) + 1 ≤ 2 * (d : ℝ≥0∞) + 2 := add_le_add le_rfl this
      _ = 2 * ((d : ℝ≥0∞) + 1) := by ring
  have h3 : ((d + 1 : ℕ) : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) ≤
      (((N * (d + 1)).choose 2 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast mul_choose_two_le N d
  calc (Q + 1 : ℝ≥0∞) * N * ε + (Q + 1) * N * (2 * d + 1) * (Fintype.card V : ℝ≥0∞)⁻¹ +
          ((d + 1 : ℕ) : ℝ≥0∞) * ((N.choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ +
          Pr{let x ← secrets}[¬ Function.Injective x]
      ≤ (Q + 1) * ((N * (d + 1) : ℕ) : ℝ≥0∞) * ε +
          (Q + 1) * N * (2 * (d + 1)) * (Fintype.card V : ℝ≥0∞)⁻¹ +
          (((N * (d + 1)).choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ +
          Pr{let x ← secrets}[¬ Function.Injective x] := by
        gcongr
    _ = _ := by push_cast; ring

/-- **Proposition 1 (`prop:hash`) for hash chains with distinct secrets** (without collision
    rejection at key generation): for `E = N * (d + 1)` total links,
    `advantage ≤ (Q + 1)·E·(2/|V| + ε) + (E choose 2)/|V|`. -/
theorem advantage_le_of_injective (ε : ℝ≥0∞) (hε : GuessBound secrets ε)
    (hinj : ∀ x ∈ support secrets, Function.Injective x)
    (adv : Adversary (In X V d) V (Fin N → V) (Sel N d) (Val X V) t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantage (scheme secrets allowed adm ht) adv ≤
      (Q + 1) * ((N * (d + 1) : ℕ) : ℝ≥0∞) * (2 * (Fintype.card V : ℝ≥0∞)⁻¹ + ε) +
        (((N * (d + 1)).choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
  have h := advantage_le_add_collision secrets allowed adm ht ε hε adv Q hQ
  rwa [prEvent_eq_zero_of_forall_mem_support secrets _ (fun x hx h => h (hinj x hx)),
    add_zero] at h

/-- **Proposition 1 (`prop:hash`) for hash chains with secret-coincidence bounded by `ε`:**
    `advantage ≤ (Q + 1)·E·(2/|V| + ε) + (E choose 2)/|V| + (N choose 2)·ε`. -/
theorem advantage_le_add_choose (ε : ℝ≥0∞) (hε : GuessBound secrets ε)
    (adv : Adversary (In X V d) V (Fin N → V) (Sel N d) (Val X V) t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantage (scheme secrets allowed adm ht) adv ≤
      (Q + 1) * ((N * (d + 1) : ℕ) : ℝ≥0∞) * (2 * (Fintype.card V : ℝ≥0∞)⁻¹ + ε) +
        (((N * (d + 1)).choose 2 : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ +
        ((N.choose 2 : ℕ) : ℝ≥0∞) * ε :=
  (advantage_le_add_collision secrets allowed adm ht ε hε adv Q hQ).trans
    (add_le_add le_rfl (not_injective_le secrets ε hε))

end main

end Introspection.Malleable.HashChain
