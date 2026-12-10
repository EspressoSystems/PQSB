/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

PQSB-segwit with multi-position pins (PPT lock): paper Section 7 (`sec:pqsb-segwit`,
`sec:pins`, `sec:segwit-params`, `sec:segwit-inst`, Table 1), Section 8.2 (`sec:fees`), and
Appendix D (`app:script`).

The lock uses `N = 105` commitments, `h = 8` positions, and `c = 3` multi-position pins:
* Pin 1 (after position 2): removes pool depth `j_2 - j_1 + 51`;
* Pin 2 (after position 4): removes pool depth `|j_4 - j_3|`;
* Pin 3 (after position 7): removes pool depth `j_5 + j_6 - j_7`;
* Position 8 is unpinned.

This file formalizes:
1. The multi-position pool rule (`multiPoolRun`, `multiPicks`), its equivalence to the
   witness-depth `OP_ROLL` rule (`multiPoolRunDepth`), and its permutation / distinctness
   properties (`multiPoolRun_perm`, `injective_of_multiPicks`, `disjoint_of_multiPicks`,
   `card_gates_of_multiPicks`, `card_tags_of_multiPicks`, `card_used_of_multiPicks`).
2. Arrangements (`IsMultiArrangement`, `multiArrangementCount`), invariance under exposing
   the tags of opened gate entries (`isMultiArrangement_iff_union`), and a concrete released
   disclosure with `μ = 1` unique arrangement (`multiArrangementCount_pptExample`).
3. The chained-digest forgery bound (`relaxed_alpha_multipinned`, `multipinned_secp`) and
   exact secp256k1 numerical certificates for all four rows of Table 1: 80.00, 88.00, 95.00
   (`μ = 2`), and 96.00 (`μ = 1`) bits, together with the packing condition and the raw nonce
   counts before the empirical factor `p_tot`.
4. Resource counts, script bytes (2,526 B), operation counts (201 ops, maximal `N = 105`),
   witness/weight/vsize/fee bounds, and symbolic verification of all 26 fixed stack depths
   and pool-isolation margins of Appendix D.
-/
module

public import PQSB.PinsParams
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

@[expose] public section

set_option exponentiation.threshold 600

-- Primality of the secp256k1 group order is a hypothesis of the model, as in `Params.lean`.
set_option linter.concreteInstances false

namespace PQSB

open Finset

/-! ### The multi-position pool rule (Section 7.2, Appendix D) -/

section MultiPoolRule

variable {α : Type*} [DecidableEq α]

/-- Remove an entry `e` from `pool`, returning its 0-based depth and the shortened pool. -/
def takeEntry (pool : List α) (e : α) : Option (ℕ × List α) :=
  if e ∈ pool then some (pool.idxOf e, pool.erase e) else none

/-- Remove the entry at signed integer depth `idx` from `pool`, failing if `idx < 0` or
`idx ≥ pool.length`. -/
def takeAtIdx (pool : List α) (idx : ℤ) : Option (α × List α) :=
  if _ : 0 ≤ idx then
    let k := idx.toNat
    match pool[k]? with
    | none => none
    | some t => some (t, pool.eraseIdx k)
  else none

/-- Remove the entry at natural depth `d` from `pool` (one `OP_ROLL` on the pool). -/
def takeAtDepth (pool : List α) (d : ℕ) : Option (α × List α) :=
  match pool[d]? with
  | none => none
  | some e => some (e, pool.eraseIdx d)

/-- Stage 1 (positions 1–2 and Pin 1): remove `e0`, `e1` from `pool`, then remove the pin at
depth `j1 - j0 + shift` (for `N = 105`, `shift = 51`). -/
def multiStage1 (shift : ℤ) (pool : List α) (e0 e1 : α) : Option (α × List α) :=
  (takeEntry pool e0).bind fun r0 =>
  (takeEntry r0.2 e1).bind fun r1 =>
  takeAtIdx r1.2 ((r1.1 : ℤ) - (r0.1 : ℤ) + shift)

/-- Stage 2 (positions 3–4 and Pin 2): remove `e2`, `e3` from `pool`, then remove the pin at
depth `|j3 - j2|`. -/
def multiStage2 (pool : List α) (e2 e3 : α) : Option (α × List α) :=
  (takeEntry pool e2).bind fun r2 =>
  (takeEntry r2.2 e3).bind fun r3 =>
  takeAtIdx r3.2 ((((r3.1 : ℤ) - (r2.1 : ℤ)).natAbs : ℕ) : ℤ)

/-- Stage 3 (positions 5–7 and Pin 3): remove `e4`, `e5`, `e6` from `pool`, then remove the
pin at depth `j4 + j5 - j6`. -/
def multiStage3 (pool : List α) (e4 e5 e6 : α) : Option (α × List α) :=
  (takeEntry pool e4).bind fun r4 =>
  (takeEntry r4.2 e5).bind fun r5 =>
  (takeEntry r5.2 e6).bind fun r6 =>
  takeAtIdx r6.2 ((r4.1 : ℤ) + (r5.1 : ℤ) - (r6.1 : ℤ))

/-- **The multi-position pool rule** (Section 7.2, Appendix D). Given a pool and eight gate
entries `es : Fin 8 → α`, executes positions 1–2 + Pin 1, positions 3–4 + Pin 2,
positions 5–7 + Pin 3, and position 8. Returns `(tags, rest)` with `tags = [t1, t2, t3]`. -/
def multiPoolRun (shift : ℤ) (pool : List α) (es : Fin 8 → α) :
    Option (List α × List α) :=
  (multiStage1 shift pool (es 0) (es 1)).bind fun r1 =>
  (multiStage2 r1.2 (es 2) (es 3)).bind fun r2 =>
  (multiStage3 r2.2 (es 4) (es 5) (es 6)).bind fun r3 =>
  (takeEntry r3.2 (es 7)).map fun r4 =>
  ([r1.1, r2.1, r3.1], r4.2)

/-- The pin entries selected by the multi-position pool rule on a pool of `N` commitments. -/
def multiPicks (N : ℕ) (shift : ℤ) (es : Fin 8 → Fin N) : Option (List (Fin N)) :=
  (multiPoolRun shift (List.finRange N) es).map Prod.fst

/-- **The depth-driven pool rule of Bitcoin Script** (Appendix D). Given eight 0-based pool
depths `js : Fin 8 → ℕ`, executes the exact sequence of eight selection `OP_ROLL`s and three
pin `OP_ROLL`s, returning `(es, tags, rest)`. -/
def multiPoolRunDepth (shift : ℤ) (pool : List α) (js : Fin 8 → ℕ) :
    Option ((Fin 8 → α) × List α × List α) :=
  (takeAtDepth pool (js 0)).bind fun r0 =>
  (takeAtDepth r0.2 (js 1)).bind fun r1 =>
  (takeAtIdx r1.2 ((js 1 : ℤ) - (js 0 : ℤ) + shift)).bind fun rt1 =>
  (takeAtDepth rt1.2 (js 2)).bind fun r2 =>
  (takeAtDepth r2.2 (js 3)).bind fun r3 =>
  (takeAtIdx r3.2 ((((js 3 : ℤ) - (js 2 : ℤ)).natAbs : ℕ) : ℤ)).bind fun rt2 =>
  (takeAtDepth rt2.2 (js 4)).bind fun r4 =>
  (takeAtDepth r4.2 (js 5)).bind fun r5 =>
  (takeAtDepth r5.2 (js 6)).bind fun r6 =>
  (takeAtIdx r6.2 ((js 4 : ℤ) + (js 5 : ℤ) - (js 6 : ℤ))).bind fun rt3 =>
  (takeAtDepth rt3.2 (js 7)).map fun r7 =>
  (![r0.1, r1.1, r2.1, r3.1, r4.1, r5.1, r6.1, r7.1], [rt1.1, rt2.1, rt3.1], r7.2)

theorem takeEntry_perm {pool : List α} {e : α} {j : ℕ} {rest : List α}
    (h : takeEntry pool e = some (j, rest)) :
    (e :: rest).Perm pool := by
  unfold takeEntry at h
  split_ifs at h with he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact (List.perm_cons_erase he).symm

omit [DecidableEq α] in
theorem takeAtIdx_perm {pool : List α} {idx : ℤ} {t : α} {rest : List α}
    (h : takeAtIdx pool idx = some (t, rest)) :
    (t :: rest).Perm pool := by
  unfold takeAtIdx at h
  split_ifs at h with hnn
  cases hk : pool[idx.toNat]? with
  | none => simp [hk] at h
  | some x =>
    simp only [hk, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    exact List.getElem_cons_eraseIdx_perm hlt

omit [DecidableEq α] in
theorem takeAtDepth_perm {pool : List α} {d : ℕ} {e : α} {rest : List α}
    (h : takeAtDepth pool d = some (e, rest)) :
    (e :: rest).Perm pool := by
  unfold takeAtDepth at h
  cases hk : pool[d]? with
  | none => simp [hk] at h
  | some x =>
    simp only [hk, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    exact List.getElem_cons_eraseIdx_perm hlt

theorem takeEntry_of_takeAtDepth {pool : List α} {d : ℕ} {e : α} {rest : List α}
    (hnd : pool.Nodup) (h : takeAtDepth pool d = some (e, rest)) :
    takeEntry pool e = some (d, rest) ∧ rest.Nodup := by
  unfold takeAtDepth at h
  cases hk : pool[d]? with
  | none => simp [hk] at h
  | some x =>
    simp only [hk, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    have hmem : pool[d] ∈ pool := List.getElem_mem hlt
    have hidx : pool.idxOf pool[d] = d := List.Nodup.idxOf_getElem hnd d hlt
    have herase : pool.erase pool[d] = pool.eraseIdx d := by
      rw [List.erase_eq_eraseIdx_of_idxOf hidx]
    refine ⟨?_, hnd.eraseIdx d⟩
    unfold takeEntry
    rw [ite_eq_left hmem, hidx, herase]

theorem takeAtDepth_of_takeEntry {pool : List α} {e : α} {j : ℕ} {rest : List α}
    (h : takeEntry pool e = some (j, rest)) :
    takeAtDepth pool j = some (e, rest) := by
  unfold takeEntry at h
  split_ifs at h with he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  have hlt : pool.idxOf e < pool.length := List.idxOf_lt_length_of_mem he
  unfold takeAtDepth
  rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt,
    List.erase_eq_eraseIdx_of_idxOf rfl]

omit [DecidableEq α] in
theorem nodup_of_takeAtIdx {pool : List α} {idx : ℤ} {t : α} {rest : List α}
    (hnd : pool.Nodup) (h : takeAtIdx pool idx = some (t, rest)) : rest.Nodup :=
  (List.nodup_cons.mp ((takeAtIdx_perm h).nodup_iff.mpr hnd)).2

theorem nodup_of_takeEntry {pool : List α} {e : α} {j : ℕ} {rest : List α}
    (hnd : pool.Nodup) (h : takeEntry pool e = some (j, rest)) : rest.Nodup :=
  (List.nodup_cons.mp ((takeEntry_perm h).nodup_iff.mpr hnd)).2

theorem multiStage1_perm {shift : ℤ} {pool : List α} {e0 e1 t1 : α} {rest : List α}
    (h : multiStage1 shift pool e0 e1 = some (t1, rest)) :
    (e0 :: e1 :: t1 :: rest).Perm pool := by
  unfold multiStage1 at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨j0, p1⟩, h0, ⟨j1, p2⟩, h1, ht1⟩ := h
  exact (List.Perm.cons e0 ((List.Perm.cons e1 (takeAtIdx_perm ht1)).trans
    (takeEntry_perm h1))).trans (takeEntry_perm h0)

theorem multiStage2_perm {pool : List α} {e2 e3 t2 : α} {rest : List α}
    (h : multiStage2 pool e2 e3 = some (t2, rest)) :
    (e2 :: e3 :: t2 :: rest).Perm pool := by
  unfold multiStage2 at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨j2, p1⟩, h2, ⟨j3, p2⟩, h3, ht2⟩ := h
  exact (List.Perm.cons e2 ((List.Perm.cons e3 (takeAtIdx_perm ht2)).trans
    (takeEntry_perm h3))).trans (takeEntry_perm h2)

theorem multiStage3_perm {pool : List α} {e4 e5 e6 t3 : α} {rest : List α}
    (h : multiStage3 pool e4 e5 e6 = some (t3, rest)) :
    (e4 :: e5 :: e6 :: t3 :: rest).Perm pool := by
  unfold multiStage3 at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨j4, p1⟩, h4, ⟨j5, p2⟩, h5, ⟨j6, p3⟩, h6, ht3⟩ := h
  exact (List.Perm.cons e4 ((List.Perm.cons e5 ((List.Perm.cons e6
    (takeAtIdx_perm ht3)).trans (takeEntry_perm h6))).trans
    (takeEntry_perm h5))).trans (takeEntry_perm h4)

/-- **Permutation invariant of the multi-position pool rule.** The eight opened gate entries,
the three pin entries, and the surviving pool form a permutation of the initial pool.
Consequently no commitment is ever used twice. -/
theorem multiPoolRun_perm {shift : ℤ} {pool : List α} {es : Fin 8 → α} {tags rest : List α}
    (h : multiPoolRun shift pool es = some (tags, rest)) :
    (List.ofFn es ++ tags ++ rest).Perm pool := by
  unfold multiPoolRun at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨t1, p1⟩, hs1, ⟨t2, p2⟩, hs2, ⟨t3, p3⟩, hs3, ⟨j7, r⟩, h7, rfl, rfl⟩ := h
  have h1 := multiStage1_perm hs1
  have h2 := multiStage2_perm hs2
  have h3 := multiStage3_perm hs3
  have h4 := takeEntry_perm h7
  have hcomb : (es 0 :: es 1 :: t1 :: es 2 :: es 3 :: t2 :: es 4 :: es 5 :: es 6 :: t3 ::
      es 7 :: r).Perm pool := by
    refine ((List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ ?_))).trans h1)
    refine ((List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ ?_))).trans h2)
    refine ((List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ h4)))).trans
      h3)
  have hof : List.ofFn es = [es 0, es 1, es 2, es 3, es 4, es 5, es 6, es 7] := by
    simp [List.ofFn_succ]
  rw [hof]
  have hreord : ([es 0, es 1, es 2, es 3, es 4, es 5, es 6, es 7] ++ [t1, t2, t3] ++ r).Perm
      (es 0 :: es 1 :: t1 :: es 2 :: es 3 :: t2 :: es 4 :: es 5 :: es 6 :: t3 :: es 7 :: r) := by
    simp only [List.cons_append, List.nil_append]
    refine List.Perm.cons _ (List.Perm.cons _ ?_)
    have pA : (es 2 :: es 3 :: es 4 :: es 5 :: es 6 :: es 7 :: t1 :: t2 :: t3 :: r).Perm
        (t1 :: es 2 :: es 3 :: es 4 :: es 5 :: es 6 :: es 7 :: t2 :: t3 :: r) :=
      List.perm_middle (l₁ := [es 2, es 3, es 4, es 5, es 6, es 7])
    refine pA.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ ?_)))
    have pB : (es 4 :: es 5 :: es 6 :: es 7 :: t2 :: t3 :: r).Perm
        (t2 :: es 4 :: es 5 :: es 6 :: es 7 :: t3 :: r) :=
      List.perm_middle (l₁ := [es 4, es 5, es 6, es 7])
    refine pB.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ ?_))))
    exact List.perm_middle (l₁ := [es 7])
  exact hreord.trans hcomb

/-- A successful multi-position pool run returns exactly 3 pin entries and leaves
`pool.length - 11` commitments in the pool. -/
theorem multiPoolRun_lengths {shift : ℤ} {pool : List α} {es : Fin 8 → α} {tags rest : List α}
    (h : multiPoolRun shift pool es = some (tags, rest)) :
    tags.length = 3 ∧ rest.length = pool.length - 11 := by
  have hlen := (multiPoolRun_perm h).length_eq
  unfold multiPoolRun at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨t1, p1⟩, -, ⟨t2, p2⟩, -, ⟨t3, p3⟩, -, ⟨j7, r⟩, -, rfl, rfl⟩ := h
  simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil] at hlen ⊢
  exact ⟨trivial, by omega⟩

/-- **Equivalence with the Script depth-driven rule (forward direction).** Any valid execution
of the Script `OP_ROLL` sequence on a pool without duplicates yields an entry sequence `es`
accepted by `multiPoolRun` with the exact same pin entries and surviving pool. -/
theorem multiPoolRun_of_depth {shift : ℤ} {pool : List α} (hnd : pool.Nodup)
    {js : Fin 8 → ℕ} {es : Fin 8 → α} {tags rest : List α}
    (h : multiPoolRunDepth shift pool js = some (es, tags, rest)) :
    multiPoolRun shift pool es = some (tags, rest) := by
  unfold multiPoolRunDepth at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨e0, p1⟩, h0, ⟨e1, p2⟩, h1, ⟨t1, p3⟩, ht1, ⟨e2, p4⟩, h2, ⟨e3, p5⟩, h3,
    ⟨t2, p6⟩, ht2, ⟨e4, p7⟩, h4, ⟨e5, p8⟩, h5, ⟨e6, p9⟩, h6, ⟨t3, p10⟩, ht3,
    ⟨e7, r⟩, h7, rfl, rfl, rfl⟩ := h
  obtain ⟨he0, hnd1⟩ := takeEntry_of_takeAtDepth hnd h0
  obtain ⟨he1, hnd2⟩ := takeEntry_of_takeAtDepth hnd1 h1
  have hnd3 := nodup_of_takeAtIdx hnd2 ht1
  obtain ⟨he2, hnd4⟩ := takeEntry_of_takeAtDepth hnd3 h2
  obtain ⟨he3, hnd5⟩ := takeEntry_of_takeAtDepth hnd4 h3
  have hnd6 := nodup_of_takeAtIdx hnd5 ht2
  obtain ⟨he4, hnd7⟩ := takeEntry_of_takeAtDepth hnd6 h4
  obtain ⟨he5, hnd8⟩ := takeEntry_of_takeAtDepth hnd7 h5
  obtain ⟨he6, hnd9⟩ := takeEntry_of_takeAtDepth hnd8 h6
  have hnd10 := nodup_of_takeAtIdx hnd9 ht3
  obtain ⟨he7, -⟩ := takeEntry_of_takeAtDepth hnd10 h7
  simp only [multiPoolRun, multiStage1, multiStage2, multiStage3,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, he0, he1, ht1,
    he2, he3, ht2, he4, he5, he6, ht3, he7, Option.bind_some, Option.map_some]

/-- **Equivalence with the Script depth-driven rule (converse).** Any accepted entry sequence
`es` has witness depths `js` for which the Script `OP_ROLL` sequence yields `(es, tags, rest)`. -/
theorem exists_depth_of_multiPoolRun {shift : ℤ} {pool : List α} {es : Fin 8 → α}
    {tags rest : List α} (h : multiPoolRun shift pool es = some (tags, rest)) :
    ∃ js : Fin 8 → ℕ, multiPoolRunDepth shift pool js = some (es, tags, rest) := by
  unfold multiPoolRun multiStage1 multiStage2 multiStage3 at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨t1, p3⟩, ⟨⟨j0, p1⟩, h0, ⟨j1, p2⟩, h1, ht1⟩,
    ⟨t2, p6⟩, ⟨⟨j2, p4⟩, h2, ⟨j3, p5⟩, h3, ht2⟩,
    ⟨t3, p10⟩, ⟨⟨j4, p7⟩, h4, ⟨j5, p8⟩, h5, ⟨j6, p9⟩, h6, ht3⟩,
    ⟨j7, r⟩, h7, rfl, rfl⟩ := h
  refine ⟨![j0, j1, j2, j3, j4, j5, j6, j7], ?_⟩
  have heq : ![es 0, es 1, es 2, es 3, es 4, es 5, es 6, es 7] = es := by
    funext i; fin_cases i <;> rfl
  simp only [multiPoolRunDepth, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    takeAtDepth_of_takeEntry h0, takeAtDepth_of_takeEntry h1, ht1,
    takeAtDepth_of_takeEntry h2, takeAtDepth_of_takeEntry h3, ht2,
    takeAtDepth_of_takeEntry h4, takeAtDepth_of_takeEntry h5, takeAtDepth_of_takeEntry h6, ht3,
    takeAtDepth_of_takeEntry h7, Option.bind_some, Option.map_some, heq]

end MultiPoolRule

/-! ### Disclosure properties and arrangements (Section 7.2) -/

section MultiDisclosure

variable {N : ℕ} {shift : ℤ} {es : Fin 8 → Fin N} {tags : List (Fin N)}

theorem multiPicks_eq_some_iff :
    multiPicks N shift es = some tags ↔
      ∃ rest, multiPoolRun shift (List.finRange N) es = some (tags, rest) := by
  simp [multiPicks, Option.map_eq_some_iff]

/-- Every accepted run selects 8 pairwise distinct gate entries. -/
theorem injective_of_multiPicks (hes : multiPicks N shift es = some tags) :
    Function.Injective es := by
  obtain ⟨rest, hrun⟩ := multiPicks_eq_some_iff.mp hes
  have hnd := (multiPoolRun_perm hrun).nodup_iff.mpr (List.nodup_finRange N)
  rw [List.nodup_append, List.nodup_append] at hnd
  exact List.nodup_ofFn.mp hnd.1.1

/-- No pin takes an entry that is opened at a puzzle position. -/
theorem disjoint_of_multiPicks (hes : multiPicks N shift es = some tags) :
    Disjoint (univ.image es) tags.toFinset := by
  obtain ⟨rest, hrun⟩ := multiPicks_eq_some_iff.mp hes
  have hnd := (multiPoolRun_perm hrun).nodup_iff.mpr (List.nodup_finRange N)
  rw [List.nodup_append, List.nodup_append] at hnd
  rw [disjoint_left]
  intro a ha ht
  obtain ⟨i, -, rfl⟩ := mem_image.mp ha
  exact hnd.1.2.2 (es i) (List.mem_ofFn.mpr ⟨i, rfl⟩) (es i) (List.mem_toFinset.mp ht) rfl

/-- The 8 opened gate entries form a set of cardinality 8. -/
theorem card_gates_of_multiPicks (hes : multiPicks N shift es = some tags) :
    (univ.image es).card = 8 := by
  rw [card_image_of_injective _ (injective_of_multiPicks hes), card_univ, Fintype.card_fin]

/-- The 3 pin entries are pairwise distinct and form a set of cardinality 3. -/
theorem card_tags_of_multiPicks (hes : multiPicks N shift es = some tags) :
    tags.toFinset.card = 3 := by
  obtain ⟨rest, hrun⟩ := multiPicks_eq_some_iff.mp hes
  have hnd := (multiPoolRun_perm hrun).nodup_iff.mpr (List.nodup_finRange N)
  rw [List.nodup_append, List.nodup_append] at hnd
  rw [List.toFinset_card_of_nodup hnd.1.2.1, (multiPoolRun_lengths hrun).1]

/-- Together, a valid run removes 11 distinct commitments from the pool (leaving `N - 11`,
which is 94 for `N = 105`). -/
theorem card_used_of_multiPicks (hes : multiPicks N shift es = some tags) :
    (univ.image es ∪ tags.toFinset).card = 11 := by
  rw [card_union_of_disjoint (disjoint_of_multiPicks hes),
    card_gates_of_multiPicks hes, card_tags_of_multiPicks hes]

/-- The multi-position pool rule accepts `es` and every pin lands in `Tg`. -/
def MultiPinsWithin (N : ℕ) (shift : ℤ) (Tg : Finset (Fin N)) (es : Fin 8 → Fin N) : Prop :=
  ∃ tags ∈ multiPicks N shift es, ∀ t ∈ tags, t ∈ Tg

instance (N : ℕ) (shift : ℤ) (Tg : Finset (Fin N)) :
    DecidablePred (MultiPinsWithin N shift Tg) := fun es => by
  unfold MultiPinsWithin; infer_instance

/-- **An arrangement of a multi-position pin disclosure** (Section 7.2): an ordering `es` of
the disclosed gate set `G` that satisfies the pool rule using only tags in `Tg`. -/
def IsMultiArrangement (N : ℕ) (shift : ℤ) (G Tg : Finset (Fin N)) (es : Fin 8 → Fin N) : Prop :=
  Function.Injective es ∧ univ.image es = G ∧ MultiPinsWithin N shift Tg es

instance (N : ℕ) (shift : ℤ) (G Tg : Finset (Fin N)) :
    DecidablePred (IsMultiArrangement N shift G Tg) := fun es => by
  unfold IsMultiArrangement; infer_instance

/-- The number of arrangements of a disclosure `(G, Tg)` under the multi-position pool rule. -/
def multiArrangementCount (N : ℕ) (shift : ℤ) (G Tg : Finset (Fin N)) : ℕ :=
  (univ.filter fun es : Fin 8 → Fin N => IsMultiArrangement N shift G Tg es).card

/-- The released order is always an arrangement of its own disclosure. -/
theorem isMultiArrangement_self (hes : multiPicks N shift es = some tags) :
    IsMultiArrangement N shift (univ.image es) tags.toFinset es :=
  ⟨injective_of_multiPicks hes, rfl, tags, hes, fun _ ht => List.mem_toFinset.mpr ht⟩

/-- Every valid signature has at least 1 arrangement. -/
theorem one_le_multiArrangementCount (hes : multiPicks N shift es = some tags) :
    1 ≤ multiArrangementCount N shift (univ.image es) tags.toFinset :=
  card_pos.mpr ⟨es, mem_filter.mpr ⟨mem_univ _, isMultiArrangement_self hes⟩⟩

/-- **Hashing opened scalars forward creates no extra arrangements** (Section 7.2): although a
forger can compute the SHA-256 tag of every opened gate entry in `G`, each commitment leaves
the pool once, so allowing pins to land in `G ∪ Tg` admits the exact same arrangements. -/
theorem isMultiArrangement_iff_union {G Tg : Finset (Fin N)} (f : Fin 8 → Fin N) :
    IsMultiArrangement N shift G Tg f ↔
      Function.Injective f ∧ univ.image f = G ∧ MultiPinsWithin N shift (G ∪ Tg) f := by
  constructor
  · rintro ⟨hinj, himg, ts, hts, hTg⟩
    exact ⟨hinj, himg, ts, hts, fun t ht => mem_union_right _ (hTg t ht)⟩
  · rintro ⟨hinj, himg, ts, hts, hTg⟩
    refine ⟨hinj, himg, ts, hts, fun t ht => ?_⟩
    rcases mem_union.mp (hTg t ht) with hG | hT
    · exact absurd (List.mem_toFinset.mpr ht)
        (disjoint_left.mp (disjoint_of_multiPicks hts) (himg ▸ hG))
    · exact hT

end MultiDisclosure

/-! ### Concrete witness with unique arrangement `μ = 1` (Section 7.2) -/

section ConcreteUnique

/-- A concrete valid 8-tuple of gate entries for the 105-commitment multi-position pin lock. -/
def pptExample : Fin 8 → Fin 105 := ![58, 68, 15, 48, 10, 70, 37, 80]

/-- The gate set of `pptExample`. -/
def pptExampleGates : Finset (Fin 105) := {58, 68, 15, 48, 10, 70, 37, 80}

/-- The pin tag set of `pptExample`. -/
def pptExampleTags : Finset (Fin 105) := {61, 33, 43}

theorem image_pptExample : univ.image pptExample = pptExampleGates := by decide +kernel

theorem tags_pptExample_toFinset :
    ([61, 33, 43] : List (Fin 105)).toFinset = pptExampleTags := by decide +kernel

set_option maxRecDepth 100000 in
/-- The multi-position pool rule accepts `pptExample` with pin entries `[61, 33, 43]`. -/
theorem multiPicks_pptExample :
    multiPicks 105 51 pptExample = some [61, 33, 43] := by decide +kernel

/-- Boolean check that a pin stage succeeds and its pin entry lies in `Tg`. -/
def stageHits {α : Type*} [DecidableEq α] (Tg : Finset α) (res : Option (α × List α)) : Bool :=
  match res with
  | none => false
  | some (t, _) => decide (t ∈ Tg)

/-- Pool after Stage 1 of `pptExample` (`58`, `68`, and Pin 1 entry `61` removed). -/
def pptPool1 : List (Fin 105) :=
  match multiStage1 51 (List.finRange 105) 58 68 with
  | some (_, p) => p
  | none => []

/-- Pool after Stage 2 of `pptExample` (`15`, `48`, and Pin 2 entry `33` removed). -/
def pptPool2 : List (Fin 105) :=
  match multiStage2 pptPool1 15 48 with
  | some (_, p) => p
  | none => []

set_option maxRecDepth 100000 in
private theorem ppt_stage1_unique :
    ∀ a ∈ pptExampleGates, ∀ b ∈ pptExampleGates,
      stageHits pptExampleTags (multiStage1 51 (List.finRange 105) a b) = true →
        a = 58 ∧ b = 68 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem ppt_stage1_eval :
    multiStage1 51 (List.finRange 105) 58 68 = some (61, pptPool1) := by decide +kernel

set_option maxRecDepth 100000 in
private theorem ppt_stage2_unique :
    ∀ c ∈ pptExampleGates, ∀ d ∈ pptExampleGates,
      stageHits pptExampleTags (multiStage2 pptPool1 c d) = true →
        c = 15 ∧ d = 48 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem ppt_stage2_eval :
    multiStage2 pptPool1 15 48 = some (33, pptPool2) := by decide +kernel

set_option maxRecDepth 100000 in
private theorem ppt_stage3_unique :
    ∀ e ∈ pptExampleGates, ∀ g ∈ pptExampleGates, ∀ k ∈ pptExampleGates,
      stageHits pptExampleTags (multiStage3 pptPool2 e g k) = true →
        e = 10 ∧ g = 70 ∧ k = 37 := by decide +kernel

private theorem ppt_last_unique {x : Fin 105} (hx : x ∈ pptExampleGates)
    (h0 : x ≠ 58) (h1 : x ≠ 68) (h2 : x ≠ 15) (h3 : x ≠ 48)
    (h4 : x ≠ 10) (h5 : x ≠ 70) (h6 : x ≠ 37) : x = 80 := by
  simp only [pptExampleGates, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h0
  · exact absurd rfl h1
  · exact absurd rfl h2
  · exact absurd rfl h3
  · exact absurd rfl h4
  · exact absurd rfl h5
  · exact absurd rfl h6
  · rfl

set_option maxRecDepth 100000 in
/-- **A released signature with unique arrangement (`μ = 1`) exists.** For the disclosure of
`pptExample`, the released ordering is the sole permutation of the 8 disclosed openings that
satisfies the multi-position pool rule using only the 3 disclosed tags. Thus the `μ = 1`
filter of Section 7.2 (and therefore also `μ ≤ 2`) is realizable. -/
theorem multiArrangementCount_pptExample :
    multiArrangementCount 105 51 (univ.image pptExample)
      ([61, 33, 43] : List (Fin 105)).toFinset = 1 := by
  have hge := one_le_multiArrangementCount multiPicks_pptExample
  rw [image_pptExample, tags_pptExample_toFinset] at hge ⊢
  have huniq : ∀ f : Fin 8 → Fin 105,
      IsMultiArrangement 105 51 pptExampleGates pptExampleTags f → f = pptExample := by
    rintro f ⟨hinj, himg, tags, htags, hTg⟩
    have hfG : ∀ i : Fin 8, f i ∈ pptExampleGates := fun i =>
      himg ▸ mem_image_of_mem f (mem_univ i)
    obtain ⟨rest, hrun⟩ := multiPicks_eq_some_iff.mp htags
    unfold multiPoolRun at hrun
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hrun
    obtain ⟨⟨t1, p1⟩, hs1, ⟨t2, p2⟩, hs2, ⟨t3, p3⟩, hs3, ⟨j7, r⟩, -, rfl, rfl⟩ := hrun
    have ht1 : t1 ∈ pptExampleTags := hTg t1 (by simp)
    have ht2 : t2 ∈ pptExampleTags := hTg t2 (by simp)
    have ht3 : t3 ∈ pptExampleTags := hTg t3 (by simp)
    have ⟨e0, e1⟩ := ppt_stage1_unique (f 0) (hfG 0) (f 1) (hfG 1)
      (by simp [stageHits, hs1, ht1])
    rw [e0, e1, ppt_stage1_eval, Option.some.injEq, Prod.mk.injEq] at hs1
    obtain ⟨-, rfl⟩ := hs1
    have ⟨e2, e3⟩ := ppt_stage2_unique (f 2) (hfG 2) (f 3) (hfG 3)
      (by simp [stageHits, hs2, ht2])
    rw [e2, e3, ppt_stage2_eval, Option.some.injEq, Prod.mk.injEq] at hs2
    obtain ⟨-, rfl⟩ := hs2
    have ⟨e4, e5, e6⟩ := ppt_stage3_unique (f 4) (hfG 4) (f 5) (hfG 5) (f 6) (hfG 6)
      (by simp [stageHits, hs3, ht3])
    have e7 : f 7 = 80 := ppt_last_unique (hfG 7)
      (fun h => absurd (hinj (h.trans e0.symm)) (by decide))
      (fun h => absurd (hinj (h.trans e1.symm)) (by decide))
      (fun h => absurd (hinj (h.trans e2.symm)) (by decide))
      (fun h => absurd (hinj (h.trans e3.symm)) (by decide))
      (fun h => absurd (hinj (h.trans e4.symm)) (by decide))
      (fun h => absurd (hinj (h.trans e5.symm)) (by decide))
      (fun h => absurd (hinj (h.trans e6.symm)) (by decide))
    funext i
    fin_cases i <;> assumption
  have hle : multiArrangementCount 105 51 pptExampleGates pptExampleTags ≤ 1 := by
    unfold multiArrangementCount
    refine card_le_one.mpr fun a ha b hb => ?_
    rw [huniq a (mem_filter.mp ha).2, huniq b (mem_filter.mp hb).2]
  omega

end ConcreteUnique

/-! ### Chained-digest forgery bound for multi-position pins (Section 7.3) -/

section ForgeryBound

variable {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
variable (C : CurveData q E)

open scoped Classical in
/-- **Chained-digest forgery bound of the multi-position pin lock** (Section 7.3, Appendix B):
for any disclosure `(G, Tg)` with `μ = multiArrangementCount N shift G Tg` arrangements, the
accepted digest vectors out of `q^9` number at most
`μ (∏ 4 L_i) q + ∑_i (8)_{i+1} (∏_{j<i} 4 L_j) (excCount (D i)) q^(7 - i)`. -/
theorem relaxed_alpha_multipinned (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) {N : ℕ} {shift : ℤ} (D : Fin 8 → ℕ)
    (hL : ∀ i, 2 * Lmax (D i - 7 - derLen C.r.val) < q)
    (s : Fin N → ZMod q) (y0 y1 : Fin 8 → Fin 256 → ZMod q) (G Tg : Finset (Fin N)) :
    (univ.filter fun z : Fin (8 + 1) → ZMod q =>
        ∃ f : Fin 8 → Fin N, IsMultiArrangement N shift G Tg f ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)).card
      ≤ multiArrangementCount N shift G Tg * (∏ i, 4 * Lmax (D i - 7 - derLen C.r.val)) * q
        + ∑ i : Fin 8, Nat.descFactorial 8 ((i : ℕ) + 1)
            * (∏ j : Fin 8, if j < i then 4 * Lmax (D j - 7 - derLen C.r.val) else 1)
            * excCount C (D i) * q ^ (8 - 1 - (i : ℕ)) := by
  by_cases hG : G.card = 8
  · have h1 := relaxed_alpha_assign C hq hfr hneg D hL s y0 y1 G
      (univ.filter fun f : Fin 8 → Fin N => IsMultiArrangement N shift G Tg f)
      (fun f hf => by
        obtain ⟨hinj, himg, -⟩ := (mem_filter.mp hf).2
        exact ⟨hinj, fun i => himg ▸ mem_image_of_mem _ (mem_univ i)⟩)
    rw [hG] at h1
    refine le_trans (card_le_card ?_) h1
    intro z hz
    rw [mem_filter] at hz ⊢
    obtain ⟨f, hf, hacc⟩ := hz.2
    exact ⟨mem_univ _, f, mem_filter.mpr ⟨mem_univ _, hf⟩, hacc⟩
  · have hempty : (univ.filter fun z : Fin (8 + 1) → ZMod q =>
        ∃ f : Fin 8 → Fin N, IsMultiArrangement N shift G Tg f ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)) = ∅ := by
      refine filter_eq_empty_iff.mpr fun z _ => ?_
      rintro ⟨f, ⟨hinj, himg, -⟩, -⟩
      exact hG (by rw [← himg, card_image_of_injective _ hinj, card_univ, Fintype.card_fin])
    rw [hempty, card_empty]
    exact Nat.zero_le _

open scoped Classical in
/-- Probability form of `relaxed_alpha_multipinned`:
`α ≤ μ ∏ p_i + ∑_i (8)_{i+1} (∏_{j<i} p_j) Δ_i`. -/
theorem relaxed_alpha_multipinned_prob (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) {N : ℕ} {shift : ℤ} (D : Fin 8 → ℕ)
    (hL : ∀ i, 2 * Lmax (D i - 7 - derLen C.r.val) < q)
    (s : Fin N → ZMod q) (y0 y1 : Fin 8 → Fin 256 → ZMod q) (G Tg : Finset (Fin N)) :
    ((univ.filter fun z : Fin (8 + 1) → ZMod q =>
        ∃ f : Fin 8 → Fin N, IsMultiArrangement N shift G Tg f ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)).card : ℚ)
        / (q : ℚ) ^ 9
      ≤ multiArrangementCount N shift G Tg * ∏ i, pD C (D i)
        + ∑ i : Fin 8, (Nat.descFactorial 8 ((i : ℕ) + 1) : ℚ)
            * (∏ j : Fin 8, if j < i then pD C (D j) else 1) * DeltaD C (D i) := by
  rw [← arranged_count_div]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast relaxed_alpha_multipinned C hq hfr hneg D hL s y0 y1 G Tg) (by positivity)

end ForgeryBound

/-! ### secp256k1 forgery targets for Table 1 (Section 7.4) -/

/-- The 80-bit lengths of Table 1: `D = (56, 59, …, 59)` (`h = 8`). -/
def pptD80 : Fin 8 → ℕ := ![56, 59, 59, 59, 59, 59, 59, 59]

/-- The 88-bit lengths of Table 1: `D = (55, 59, …, 59)` (`h = 8`). -/
def pptD88 : Fin 8 → ℕ := ![55, 59, 59, 59, 59, 59, 59, 59]

/-- The 95- and 96-bit lengths of Table 1: `D = (54, 59, …, 59)` (`h = 8`). -/
def pptD96 : Fin 8 → ℕ := ![54, 59, 59, 59, 59, 59, 59, 59]

set_option maxRecDepth 100000 in
/-- **The 80.00-bit forgery target** (Table 1, row 1; Section 7.4). With `μ = 1` and
`D = (56, 59, …, 59)`, `α ≈ 2^(-79.99999982)`, certified as `2^(-80.000) < α-bound < 2^(-79.999)`. -/
theorem ppt_target_80 :
    arrNum 1 pptD80 ^ 1000 * 2 ^ 79999 < (secpQ ^ 9) ^ 1000
    ∧ (secpQ ^ 9) ^ 1000 < arrNum 1 pptD80 ^ 1000 * 2 ^ 80000 := by decide +kernel

set_option maxRecDepth 100000 in
/-- **The 88.00-bit forgery target** (Table 1, row 2; Section 7.4). With `μ = 1` and
`D = (55, 59, …, 59)`, `α ≈ 2^(-87.99999978)`, certified as `2^(-88.000) < α-bound < 2^(-87.999)`. -/
theorem ppt_target_88 :
    arrNum 1 pptD88 ^ 1000 * 2 ^ 87999 < (secpQ ^ 9) ^ 1000
    ∧ (secpQ ^ 9) ^ 1000 < arrNum 1 pptD88 ^ 1000 * 2 ^ 88000 := by decide +kernel

set_option maxRecDepth 100000 in
/-- **The 95.00-bit forgery target** (Table 1, row 3; Section 7.4). With `μ = 2` and
`D = (54, 59, …, 59)`, `α ≈ 2^(-94.99999987)`, certified as `2^(-95.000) < α-bound < 2^(-94.999)`. -/
theorem ppt_target_95 :
    arrNum 2 pptD96 ^ 1000 * 2 ^ 94999 < (secpQ ^ 9) ^ 1000
    ∧ (secpQ ^ 9) ^ 1000 < arrNum 2 pptD96 ^ 1000 * 2 ^ 95000 := by decide +kernel

set_option maxRecDepth 100000 in
/-- **The 96.00-bit forgery target** (Table 1, row 4; Section 7.4). With `μ = 1` and
`D = (54, 59, …, 59)`, `α ≈ 2^(-95.99999973)`, certified as `2^(-96.000) < α-bound < 2^(-95.999)`. -/
theorem ppt_target_96 :
    arrNum 1 pptD96 ^ 1000 * 2 ^ 95999 < (secpQ ^ 9) ^ 1000
    ∧ (secpQ ^ 9) ^ 1000 < arrNum 1 pptD96 ^ 1000 * 2 ^ 96000 := by decide +kernel

set_option maxRecDepth 100000 in
/-- **The exceptional-term bounds of Section 7.4:**
`2^(-102.936) < exc(D80) < 2^(-102.935)` (`≈ 2^(-102.94)`),
`2^(-110.628) < exc(D88) < 2^(-110.627)` (`≈ 2^(-110.63)`), and
`2^(-118.374) < exc(D96) < 2^(-118.373)` (`≈ 2^(-118.37)`). -/
theorem ppt_exc_terms :
    (arrExc pptD80 ^ 1000 * 2 ^ 102935 < (secpQ ^ 9) ^ 1000
      ∧ (secpQ ^ 9) ^ 1000 < arrExc pptD80 ^ 1000 * 2 ^ 102936)
    ∧ (arrExc pptD88 ^ 1000 * 2 ^ 110627 < (secpQ ^ 9) ^ 1000
      ∧ (secpQ ^ 9) ^ 1000 < arrExc pptD88 ^ 1000 * 2 ^ 110628)
    ∧ (arrExc pptD96 ^ 1000 * 2 ^ 118373 < (secpQ ^ 9) ^ 1000
      ∧ (secpQ ^ 9) ^ 1000 < arrExc pptD96 ^ 1000 * 2 ^ 118374) := by decide +kernel

section Model

variable [Fact secpQ.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod secpQ) E]

open scoped Classical in
/-- secp256k1 forgery bound for the multi-position pin lock. -/
theorem multipinned_secp (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) {N : ℕ} {shift : ℤ} (D : Fin 8 → ℕ) (hD : ∀ i, D i ≤ 59)
    (s : Fin N → ZMod secpQ) (y0 y1 : Fin 8 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin N)) :
    (univ.filter fun z : Fin (8 + 1) → ZMod secpQ =>
        ∃ f : Fin 8 → Fin N, IsMultiArrangement N shift G Tg f ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)).card
      ≤ arrNum (multiArrangementCount N shift G Tg) D := by
  have he : ∀ d : ℕ, d - 7 - 21 = d - 28 := fun d => by omega
  have hL : ∀ i, 2 * Lmax (D i - 7 - derLen C.r.val) < secpQ := by
    intro i
    rw [hr, derLen_secpR, he]; exact two_Lmax_lt_secpQ (hD i)
  have hfr := C.fiber_r secpQ_ne_two (by rw [hc, hr]; exact secpR_ge.1)
  have hneg : C.c ≤ (-C.r).val := by rw [hc, neg_r_val C hr]; exact secpR_ge.2
  have h := relaxed_alpha_multipinned (shift := shift) C secpQ_ne_two hfr hneg D hL s y0 y1 G Tg
  simp only [hr, derLen_secpR, he, excCount_secp C hr hc] at h
  exact h

open scoped Classical in
theorem multipinned_forgery_lt (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) {N : ℕ} {shift : ℤ} (D : Fin 8 → ℕ) (hD : ∀ i, D i ≤ 59)
    (s : Fin N → ZMod secpQ) (y0 y1 : Fin 8 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin N))
    (A : ℕ) (hA : multiArrangementCount N shift G Tg ≤ A) (k e : ℕ)
    (hnum : arrNum A D ^ k * 2 ^ e < (secpQ ^ 9) ^ k) :
    (((univ.filter fun z : Fin (8 + 1) → ZMod secpQ =>
        ∃ f : Fin 8 → Fin N, IsMultiArrangement N shift G Tg f ∧
          ∀ i, RelaxedAccepts C (D i) (s (f i)) (y0 i) (y1 i) (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 9) ^ k * 2 ^ e < 1 := by
  have hb : 0 < secpQ ^ 9 := pow_pos secpQ_pos _
  have e' : ((secpQ ^ 9 : ℕ) : ℚ) = (secpQ : ℚ) ^ 9 := by push_cast; rfl
  rw [← e']
  refine ratio_pow_lt_one hb (lt_of_le_of_lt ?_ hnum)
  have h1 := multipinned_secp (shift := shift) C hr hc D hD s y0 y1 G Tg
  have h2 : arrNum (multiArrangementCount N shift G Tg) D ≤ arrNum A D := by
    unfold arrNum arrMain
    gcongr
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (h1.trans h2) k)

open scoped Classical in
/-- **Table 1, row 1 (80.00 bits):** any `μ = 1` disclosure of the 105-commitment PPT lock at
`D = (56, 59, …, 59)` has per-trial forgery probability `α < 2^(-79.999)`. -/
theorem ppt_forgery_80 (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) (s : Fin 105 → ZMod secpQ)
    (y0 y1 : Fin 8 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin 105))
    (hA : multiArrangementCount 105 51 G Tg ≤ 1) :
    (((univ.filter fun z : Fin (8 + 1) → ZMod secpQ =>
        ∃ f : Fin 8 → Fin 105, IsMultiArrangement 105 51 G Tg f ∧
          ∀ i, RelaxedAccepts C (pptD80 i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 79999 < 1 :=
  multipinned_forgery_lt C hr hc pptD80 (by decide) s y0 y1 G Tg 1 hA 1000 79999 ppt_target_80.1

open scoped Classical in
/-- **Table 1, row 2 (88.00 bits):** any `μ = 1` disclosure of the 105-commitment PPT lock at
`D = (55, 59, …, 59)` has per-trial forgery probability `α < 2^(-87.999)`. -/
theorem ppt_forgery_88 (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) (s : Fin 105 → ZMod secpQ)
    (y0 y1 : Fin 8 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin 105))
    (hA : multiArrangementCount 105 51 G Tg ≤ 1) :
    (((univ.filter fun z : Fin (8 + 1) → ZMod secpQ =>
        ∃ f : Fin 8 → Fin 105, IsMultiArrangement 105 51 G Tg f ∧
          ∀ i, RelaxedAccepts C (pptD88 i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 87999 < 1 :=
  multipinned_forgery_lt C hr hc pptD88 (by decide) s y0 y1 G Tg 1 hA 1000 87999 ppt_target_88.1

open scoped Classical in
/-- **Table 1, row 3 (95.00 bits):** any `μ ≤ 2` disclosure of the 105-commitment PPT lock at
`D = (54, 59, …, 59)` has per-trial forgery probability `α < 2^(-94.999)`. -/
theorem ppt_forgery_95 (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) (s : Fin 105 → ZMod secpQ)
    (y0 y1 : Fin 8 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin 105))
    (hA : multiArrangementCount 105 51 G Tg ≤ 2) :
    (((univ.filter fun z : Fin (8 + 1) → ZMod secpQ =>
        ∃ f : Fin 8 → Fin 105, IsMultiArrangement 105 51 G Tg f ∧
          ∀ i, RelaxedAccepts C (pptD96 i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 94999 < 1 :=
  multipinned_forgery_lt C hr hc pptD96 (by decide) s y0 y1 G Tg 2 hA 1000 94999 ppt_target_95.1

open scoped Classical in
/-- **Table 1, row 4 (96.00 bits):** any `μ = 1` disclosure of the 105-commitment PPT lock at
`D = (54, 59, …, 59)` has per-trial forgery probability `α < 2^(-95.999)`. -/
theorem ppt_forgery_96 (C : CurveData secpQ E) (hr : C.r.val = secpR)
    (hc : C.c = secpP - secpQ) (s : Fin 105 → ZMod secpQ)
    (y0 y1 : Fin 8 → Fin 256 → ZMod secpQ) (G Tg : Finset (Fin 105))
    (hA : multiArrangementCount 105 51 G Tg ≤ 1) :
    (((univ.filter fun z : Fin (8 + 1) → ZMod secpQ =>
        ∃ f : Fin 8 → Fin 105, IsMultiArrangement 105 51 G Tg f ∧
          ∀ i, RelaxedAccepts C (pptD96 i) (s (f i)) (y0 i) (y1 i)
            (z i.succ) (z i.castSucc)).card : ℚ)
        / (secpQ : ℚ) ^ 9) ^ 1000 * 2 ^ 95999 < 1 :=
  multipinned_forgery_lt C hr hc pptD96 (by decide) s y0 y1 G Tg 1 hA 1000 95999 ppt_target_96.1

end Model

/-! ### Packing condition, `(105)_8`, and raw nonce counts (Section 7.3) -/

/-- The sufficient packing condition `4 N (L + 1) < q` holds for `N = 105` and `L = L_31`. -/
theorem ppt_packing_condition :
    4 * 105 * (Lmax 31 + 1) < secpQ ∧ 4 * 105 * (Lmax 31 + 1) = 4 * 105 * 2 ^ 247 := by
  decide +kernel

/-- `(105)_8 = 11241976649904000 ≈ 2^53.32` (`2^53.31 < (105)_8 < 2^53.32`). -/
theorem ppt_falling_factorial :
    Nat.descFactorial 105 8 = 11241976649904000
    ∧ 2 ^ 5331 < Nat.descFactorial 105 8 ^ 100
    ∧ Nat.descFactorial 105 8 ^ 100 < 2 ^ 5332 := by decide +kernel

/-- `(105)_8 ∏_i a_i`, times `q^8`, before the empirical pool/arrangement filter `p_tot`. -/
def pptRawThetaNum (D : Fin 8 → ℕ) : ℕ :=
  Nat.descFactorial 105 8 * ∏ i, 4 * (Lmax (D i - 28) - Lmax (D i - 29))

set_option maxRecDepth 100000 in
/-- **Raw nonce counts before the empirical factor `p_tot`:** `1 / ((105)_8 ∏ a_i)` equals
`2^26.725`, `2^34.725`, and `2^42.725` at `D_1 = 56, 55, 54`. Dividing by the 100,000-trial
estimate `p_tot ≈ 0.2490` (`μ = 1`) or `0.3719` (`μ = 2`) yields Table 1's `Q_nonce`. -/
theorem ppt_raw_nonce_counts :
    (pptRawThetaNum pptD80 ^ 1000 * 2 ^ 26725 < (secpQ ^ 8) ^ 1000
      ∧ (secpQ ^ 8) ^ 1000 < pptRawThetaNum pptD80 ^ 1000 * 2 ^ 26726)
    ∧ (pptRawThetaNum pptD88 ^ 1000 * 2 ^ 34725 < (secpQ ^ 8) ^ 1000
      ∧ (secpQ ^ 8) ^ 1000 < pptRawThetaNum pptD88 ^ 1000 * 2 ^ 34726)
    ∧ (pptRawThetaNum pptD96 ^ 1000 * 2 ^ 42725 < (secpQ ^ 8) ^ 1000
      ∧ (secpQ ^ 8) ^ 1000 < pptRawThetaNum pptD96 ^ 1000 * 2 ^ 42726) := by decide +kernel

/-! ### Resource counts, sizes, and fees (Section 7.3, Section 8.2, Appendix D) -/

/-- Counted Script operations for `h = 8` positions, 3 multi-position pins (25 ops), and a
pool of `N` commitments: `16·8 + 25 + ⌈(N - 11)/2⌉ + 1`. -/
def pptOps (N : ℕ) : ℕ := 16 * 8 + 25 + (N - 11 + 1) / 2 + 1

/-- Operation breakdown of Appendix D: 8 selections (40 ops), 3 pins (`8 + 8 + 9 = 25`),
47 `OP_2DROP`s for the `105 - 11 = 94` remaining commitments, 8 ECDSA blocks (88 ops), and
the final `OP_CHECKSIG` (1 op), totaling 201. -/
theorem ppt_ops_table :
    8 * 5 = 40
    ∧ 8 + 8 + 9 = 25
    ∧ 40 + 25 = 65
    ∧ 105 - 8 - 3 = 94 ∧ (94 + 1) / 2 = 47
    ∧ 8 * 11 = 88
    ∧ 0 + 65 + 47 + 88 + 1 = 201 := by norm_num

/-- `N = 105` is the largest pool within the 201-operation limit for `h = 8` and the 25-op
multi-position pin block, hitting 201 exactly. -/
theorem ppt_max_commitments (N : ℕ) (hN : 11 ≤ N) :
    (pptOps N ≤ 201 ↔ N ≤ 105) ∧ pptOps 105 = 201 := by
  unfold pptOps
  omega

/-- Without pins at `h = 8`, the 201-operation limit allows at most `N = 152` commitments
(Section 7.3, "The signer's advantage"). -/
theorem ppt_nopins_max_eight (N : ℕ) (hN : 8 ≤ N) :
    16 * 8 + (N - 8 + 1) / 2 + 1 ≤ 201 ↔ N ≤ 152 := by omega

/-- Script bytes (Appendix D, Resource counts table): 105 pushes of 21 bytes (2,205),
8 selections (72) + 3 pins (16 + 14 + 17 = 47) = 119, 47 `OP_2DROP`s (47), 8 ECDSA blocks of
15 bytes (120), and the ordinary pubkey + final check (35), totaling 2,526 bytes. -/
theorem ppt_bytes :
    105 * 21 = 2205
    ∧ 8 * 9 = 72
    ∧ 16 + 14 + 17 = 47
    ∧ 72 + 47 = 119
    ∧ 8 * 15 = 120
    ∧ 2205 + 119 + 47 + 120 + 35 = 2526 := by norm_num

/-- Witness items (`5h + c + 1 = 44`) and ECDSA signature checks (`4h + 1 = 33`). -/
theorem ppt_witness_items :
    5 * 8 + 3 + 1 = 44 ∧ 4 * 8 + 1 = 33 := by norm_num

/-- **Transaction sizes** (Appendix D, "Transaction size") at 96/95, 88, and 80 bits
(`D_1 = 54, 55, 56`), and without the 43-byte `OP_RETURN` output at 96 bits. -/
theorem ppt_witness_sizes :
    -- 96/95-bit (D_1 = 54): witness ≤ 4225, weight ≤ 4727, vsize ≤ 1182
    (54 + 7 * 59 + 8 * 132 + 3 * 33 = 1622
      ∧ 1 + 73 + 1622 + (3 + 2526) = 4225
      ∧ 4 * 125 + 2 + 4225 = 4727
      ∧ (4727 + 3) / 4 = 1182)
    -- 88-bit (D_1 = 55): witness ≤ 4226, weight ≤ 4728, vsize ≤ 1182
    ∧ (55 + 7 * 59 + 8 * 132 + 3 * 33 = 1623
      ∧ 1 + 73 + 1623 + (3 + 2526) = 4226
      ∧ 4 * 125 + 2 + 4226 = 4728
      ∧ (4728 + 3) / 4 = 1182)
    -- 80-bit (D_1 = 56): witness ≤ 4227, weight ≤ 4729, vsize ≤ 1183
    ∧ (56 + 7 * 59 + 8 * 132 + 3 * 33 = 1624
      ∧ 1 + 73 + 1624 + (3 + 2526) = 4227
      ∧ 4 * 125 + 2 + 4227 = 4729
      ∧ (4729 + 3) / 4 = 1183)
    -- 96-bit without the 43-byte OP_RETURN output: weight ≤ 4555, vsize ≤ 1139
    ∧ (4 * (125 - 43) + 2 + 4225 = 4555
      ∧ (4555 + 3) / 4 = 1139) := by norm_num

/-- **Fees at 2.3 sat/vbyte, rounded up** (Section 8.2): 99 satoshis for the 43-byte P2WSH
funding output, 2,719 satoshis for 1,182 vbytes (88/95/96-bit), and 2,721 satoshis for
1,183 vbytes (80-bit). -/
theorem ppt_fees :
    (23 * 43 + 9) / 10 = 99
    ∧ (23 * 1182 + 9) / 10 = 2719
    ∧ (23 * 1183 + 9) / 10 = 2721 := by norm_num

/-! ### Fixed stack-depth table and pool-isolation margins (Appendix D) -/

section StackLayout

/-- Symbolic stack item tags for checking the fixed witness depths of Appendix D. -/
inductive StackItem : Type
  | sigOrd
  | orig (i : ℕ)
  | idx (pos : ℕ)
  | shortSig (pos : ℕ)
  | pubA (pos : ℕ)
  | opening (pos : ℕ)
  | pubB (pos : ℕ)
  | tag (pin : ℕ)
  | pinComputed (pin : ℕ)
  deriving DecidableEq

/-- The 44-item initial witness (top of stack = head of list), from Appendix D. -/
def pptInitWitness : List StackItem :=
  let grp (ℓ : ℕ) : List StackItem :=
    [.pubB ℓ, .opening ℓ, .pubA ℓ, .shortSig ℓ, .idx ℓ]
  grp 1 ++ grp 2 ++ [.tag 1] ++ grp 3 ++ grp 4 ++ [.tag 2] ++
  grp 5 ++ grp 6 ++ grp 7 ++ [.tag 3] ++ grp 8 ++ [.sigOrd]

/-- Initial stack after pushing the 105 commitments `C_105, …, C_1` (`C_1` at depth 0). -/
def pptInitStack : List StackItem :=
  (List.range 105).map StackItem.orig ++ pptInitWitness

/-- Expected 33-item stack entering the eight ECDSA blocks after 47 `OP_2DROP`s. -/
def pptExpectedEcdsaStack : List StackItem :=
  let egrp (ℓ : ℕ) : List StackItem :=
    [.pubB ℓ, .opening ℓ, .pubA ℓ, .shortSig ℓ]
  egrp 1 ++ egrp 2 ++ egrp 3 ++ egrp 4 ++ egrp 5 ++ egrp 6 ++ egrp 7 ++ egrp 8 ++ [.sigOrd]

def stackPick (st : List StackItem) (d : ℕ) : Option (StackItem × List StackItem) :=
  match st[d]? with
  | none => none
  | some x => some (x, x :: st)

def stackRoll (st : List StackItem) (d : ℕ) : Option (StackItem × List StackItem) :=
  match st[d]? with
  | none => none
  | some x => some (x, x :: st.eraseIdx d)

/-- Execute one selection block symbolically, checking that the fixed index fetch hits
`idx ℓ`, the variable roll removes an original from the pool, and the fixed opening fetch
hits `opening ℓ`. -/
def symSelect (st : List StackItem) (ℓ dIdx dSig : ℕ) (consumeIdx : Bool) :
    Option (List StackItem) := do
  let (vIdx, st1) ← if consumeIdx then stackRoll st dIdx else stackPick st dIdx
  if vIdx ≠ .idx ℓ then none
  -- variable OP_ROLL consumes top index and rolls a pool item (depth 0) to top
  let st2 := st1.tail
  let (c, st3) ← stackRoll st2 0
  match c with
  | .orig _ =>
    let (vSig, st4) ← stackPick st3 dSig
    if vSig ≠ .opening ℓ then none
    -- OP_HASH160 OP_EQUALVERIFY pops top two items
    some st4.tail.tail
  | _ => none

/-- Symbolically execute all 8 selections, all 3 multi-position pins, and 47 `OP_2DROP`s
using the exact fixed depths of Appendix D. -/
def symRunAppendixD : Option (List StackItem) := do
  let st ← symSelect pptInitStack 1 109 106 false
  let st ← symSelect st 2 113 110 false
  -- Pin 1: <112> OP_ROLL <108> OP_ROLL OP_SUB 51 OP_ADD OP_ROLL <111> OP_ROLL OP_RIPEMD160 OP_EQUALVERIFY
  let (a1, st) ← stackRoll st 112
  let (b1, st) ← stackRoll st 108
  if a1 ≠ .idx 2 ∨ b1 ≠ .idx 1 then none
  let (c1, st) ← stackRoll st.tail.tail 0
  match c1 with
  | .orig _ =>
    let (t1, st) ← stackRoll st 111
    if t1 ≠ .tag 1 then none
    let st := st.tail.tail
    let st ← symSelect st 3 114 111 false
    let st ← symSelect st 4 118 115 false
    -- Pin 2: <117> OP_ROLL <113> OP_ROLL OP_SUB OP_ABS OP_ROLL <116> OP_ROLL OP_RIPEMD160 OP_EQUALVERIFY
    let (a2, st) ← stackRoll st 117
    let (b2, st) ← stackRoll st 113
    if a2 ≠ .idx 4 ∨ b2 ≠ .idx 3 then none
    let (c2, st) ← stackRoll st.tail.tail 0
    match c2 with
    | .orig _ =>
      let (t2, st) ← stackRoll st 116
      if t2 ≠ .tag 2 then none
      let st := st.tail.tail
      let st ← symSelect st 5 119 116 false
      let st ← symSelect st 6 123 120 false
      let st ← symSelect st 7 127 124 false
      -- Pin 3: <116> OP_ROLL <121> OP_ROLL OP_ADD <125> OP_ROLL OP_SUB OP_ROLL <124> OP_ROLL OP_RIPEMD160 OP_EQUALVERIFY
      let (a3, st) ← stackRoll st 116
      let (b3, st) ← stackRoll st 121
      if a3 ≠ .idx 5 ∨ b3 ≠ .idx 6 then none
      let st := .pinComputed 3 :: st.tail.tail
      let (d3, st) ← stackRoll st 125
      if d3 ≠ .idx 7 then none
      let (c3, st) ← stackRoll st.tail.tail 0
      match c3 with
      | .orig _ =>
        let (t3, st) ← stackRoll st 124
        if t3 ≠ .tag 3 then none
        let st := st.tail.tail
        let st ← symSelect st 8 127 124 true
        -- 47 OP_2DROP instructions drop 94 originals
        if (st.take 94).all (fun x => match x with | .orig _ => true | _ => false) then
          some (st.drop 94)
        else none
      | _ => none
    | _ => none
  | _ => none

/-- **All 26 fixed fetch depths of Appendix D match the 44-item witness layout** and leave the
exact 33-item stack expected by the eight ECDSA blocks and final `OP_CHECKSIG`. -/
theorem ppt_symbolic_depths :
    pptInitWitness.length = 44
    ∧ symRunAppendixD = some pptExpectedEcdsaStack := by decide +kernel

/-- **Pool-isolation margins and 2-byte `CScriptNum` bounds** (Appendix D, "Stack soundness"
item 1): every fixed fetch `(d, t_top)` satisfies `105 + t_top ≤ d ≤ 127`, with the tightest
depth `d_sig = 106 = 105 + 1` at position 1 and margin at least `+2` at every other fixed
fetch. Also checks item 2's cleanup arithmetic (`105 - 10 = 95 > 94 = 2 · 47`) and item 3's
`CLEANSTACK` witness-count equation (`w₀ - (5·8 + 3) = 1 ↔ w₀ = 44`). -/
theorem ppt_stack_soundness_arith :
    let fixedDepths : List (ℕ × ℕ) :=
      [(109, 0), (106, 1), (113, 0), (110, 1),
       (112, 0), (108, 1), (111, 1),
       (114, 0), (111, 1), (118, 0), (115, 1),
       (117, 0), (113, 1), (116, 1),
       (119, 0), (116, 1), (123, 0), (120, 1), (127, 0), (124, 1),
       (116, 0), (121, 1), (125, 1), (124, 1),
       (127, 0), (124, 1)]
    fixedDepths.length = 26
    ∧ fixedDepths.all (fun p => decide (105 + p.2 ≤ p.1 ∧ p.1 ≤ 127)) = true
    ∧ (fixedDepths.erase (106, 1)).all (fun p => decide (105 + p.2 + 2 ≤ p.1)) = true
    ∧ 105 - 10 = 95 ∧ 2 * 47 = 94 ∧ 94 < 95
    ∧ (∀ w0 : ℕ, w0 - (5 * 8 + 3) = 1 ↔ w0 = 44) := by
  refine ⟨by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, fun w0 => by omega⟩

end StackLayout

end PQSB
