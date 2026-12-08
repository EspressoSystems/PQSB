/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

PQSB-segwit, earlier single-position-pin lock (`N = 79`, `h = 9`, `p = 4`; see Section 8.1
and Appendix G; the current paper's 105-commitment multi-position pin lock is in `MultiPins.lean`).

The script keeps the commitments that have not been used in a pool. Position `i` (from 0) takes
one entry out of the pool. A pinned position (`i < p`) then takes out a second entry, the one
that is now `i` places below the first; it is opened by its tag only. This file defines that
pool rule (`poolRun`, `picks`, following `picks` of the reference implementation
`qsb2/p2wsh_pins.py`; `poolRunStrict_eq` shows that the additional test of that function is
redundant), counts the sequences of entries that the rule accepts (`card_picks_isSome`), and
counts the arrangements of a disclosure (`arrangementCount_eq`,
`factorial_dvd_arrangementCount`, `factorial_le_arrangementCount`). `pin_window` bounds where a
pin's entry lies, and `arrangementCount_segwitExample` exhibits a sequence for the lock of the
paper whose disclosure has exactly 120 arrangements.

Entries are indices `Fin N` into the list of commitments. Hashes, openings and tags are not
modelled: the statements are about which entries the script takes out of the pool.
-/
module

public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace PQSB

open Finset

/-! ### The pool rule -/

section PoolRule

variable {α : Type*} [DecidableEq α]

/-- **The pool rule** (Section `sec:pins`, "The mechanism"; Appendix `app:script`, "Pins").

`poolRun p i pool es` runs the positions `i, i + 1, …` on the gate entries `es`, starting from
the pool `pool` (an ordered list; rank 0 is the top). The position with entry `e` fails if `e`
is not in the pool. Otherwise `e` has a rank `d` in the pool and is taken out. If the position
is pinned (`i < p`), the entry that is now at rank `d + i` is taken out as well: this is the
pin's entry, and the position fails if the shortened pool has no rank `d + i`. Later positions
see the shortened pool.

The result is `none` if some position fails, and otherwise the pins' entries in the order of the
positions together with the pool that is left. -/
def poolRun (p : ℕ) : ℕ → List α → List α → Option (List α × List α)
  | _, pool, [] => some ([], pool)
  | i, pool, e :: es =>
    if e ∈ pool then
      if i < p then
        match (pool.eraseIdx (pool.idxOf e))[pool.idxOf e + i]? with
        | none => none
        | some t =>
          (poolRun p (i + 1) ((pool.eraseIdx (pool.idxOf e)).eraseIdx (pool.idxOf e + i)) es).map
            fun r => (t :: r.1, r.2)
      else poolRun p (i + 1) (pool.eraseIdx (pool.idxOf e)) es
    else none

/-- **The picks of the lock** (`picks` of the reference implementation). The pool holds the `N`
commitments in order, the first `p` positions are pinned, and `es` lists the gate entries by
position. The result is the list of the pins' entries, or `none` if a pick or a pin is not
valid. -/
def picks (N p : ℕ) (es : List (Fin N)) : Option (List (Fin N)) :=
  (poolRun p 0 (List.finRange N) es).map Prod.fst

theorem poolRun_nil (p i : ℕ) (pool : List α) : poolRun p i pool [] = some ([], pool) := by
  cases pool <;> rfl

theorem poolRun_cons_pinned {p i : ℕ} (hi : i < p) (pool : List α) (e : α) (es : List α) :
    poolRun p i pool (e :: es) =
      if e ∈ pool then
        match (pool.erase e)[pool.idxOf e + i]? with
        | none => none
        | some t =>
          (poolRun p (i + 1) ((pool.erase e).eraseIdx (pool.idxOf e + i)) es).map
            fun r => (t :: r.1, r.2)
      else none := by
  rw [poolRun, ite_eq_left hi, List.erase_eq_eraseIdx_of_idxOf rfl]

theorem poolRun_cons_free {p i : ℕ} (hi : p ≤ i) (pool : List α) (e : α) (es : List α) :
    poolRun p i pool (e :: es) =
      if e ∈ pool then poolRun p (i + 1) (pool.erase e) es else none := by
  rw [poolRun, ite_eq_right (not_lt.mpr hi), List.erase_eq_eraseIdx_of_idxOf rfl]

/-- What a successful run takes out of the pool: the gate entries, the pins' entries and the
pool that is left are together a rearrangement of the pool. So no entry is used twice. -/
theorem poolRun_perm (p : ℕ) : ∀ (es : List α) (i : ℕ) (pool tags rest : List α),
    poolRun p i pool es = some (tags, rest) → (es ++ tags ++ rest).Perm pool := by
  intro es
  induction es with
  | nil =>
    intro i pool tags rest h
    rw [poolRun_nil] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp
  | cons e es ih =>
    intro i pool tags rest h
    by_cases he : e ∈ pool
    · by_cases hi : i < p
      · rw [poolRun_cons_pinned hi, ite_eq_left he] at h
        cases hk : (pool.erase e)[pool.idxOf e + i]? with
        | none => rw [hk] at h; exact absurd h (by simp)
        | some t =>
          rw [hk] at h
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨⟨tags', rest'⟩, hrun, heq⟩ := h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          have h1 := ih _ _ _ _ hrun
          obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
          have h2 := List.getElem_cons_eraseIdx_perm hlt
          have h3 := List.perm_cons_erase he
          refine List.Perm.trans ?_ h3.symm
          simp only [List.cons_append]
          refine List.Perm.cons e ?_
          refine List.Perm.trans ?_ h2
          have h4 : (es ++ (pool.erase e)[pool.idxOf e + i] :: tags' ++ rest').Perm
              ((pool.erase e)[pool.idxOf e + i] :: (es ++ tags' ++ rest')) := by
            simp only [List.append_assoc, List.cons_append]
            exact List.perm_middle
          exact h4.trans (List.Perm.cons _ h1)
      · rw [poolRun_cons_free (not_lt.mp hi), ite_eq_left he] at h
        have h1 := ih _ _ _ _ h
        have h3 := List.perm_cons_erase he
        refine List.Perm.trans ?_ h3.symm
        simp only [List.cons_append]
        exact List.Perm.cons e h1
    · rw [poolRun, ite_eq_right he] at h
      exact absurd h (by simp)

theorem poolRun_cons_not_mem (p i : ℕ) {pool : List α} {e : α} (he : e ∉ pool) (es : List α) :
    poolRun p i pool (e :: es) = none := by
  rw [poolRun, ite_eq_right he]

/-- Running the positions of `xs ++ ys` is running those of `xs` and then those of `ys` on the
pool that is left. -/
theorem poolRun_append (p : ℕ) : ∀ (xs ys : List α) (i : ℕ) (pool : List α),
    poolRun p i pool (xs ++ ys) =
      (poolRun p i pool xs).bind fun r =>
        (poolRun p (i + xs.length) r.2 ys).map fun r' => (r.1 ++ r'.1, r'.2) := by
  intro xs
  induction xs with
  | nil =>
    intro ys i pool
    rw [poolRun_nil]
    simp
  | cons e xs ih =>
    intro ys i pool
    have hlen : i + (e :: xs).length = i + 1 + xs.length := by simp; omega
    rw [hlen, List.cons_append]
    by_cases he : e ∈ pool
    · by_cases hi : i < p
      · rw [poolRun_cons_pinned hi, poolRun_cons_pinned hi, ite_eq_left he, ite_eq_left he]
        cases hk : (pool.erase e)[pool.idxOf e + i]? with
        | none => simp
        | some t =>
          simp only [ih]
          cases hr : poolRun p (i + 1) ((pool.erase e).eraseIdx (pool.idxOf e + i)) xs with
          | none => simp
          | some r =>
            simp only [Option.map_some, Option.bind_some]
            cases hr' : poolRun p (i + 1 + xs.length) r.2 ys with
            | none => simp
            | some r' => simp
      · rw [poolRun_cons_free (not_lt.mp hi), poolRun_cons_free (not_lt.mp hi), ite_eq_left he,
          ite_eq_left he, ih]
    · rw [poolRun_cons_not_mem p i he, poolRun_cons_not_mem p i he]
      rfl

/-- After the pinned positions (`p ≤ i`) no pin is taken. -/
theorem poolRun_free_tags {p : ℕ} : ∀ (ys : List α) (i : ℕ), p ≤ i → ∀ (pool tags rest : List α),
    poolRun p i pool ys = some (tags, rest) → tags = [] := by
  intro ys
  induction ys with
  | nil =>
    intro i _ pool tags rest h
    rw [poolRun_nil] at h
    exact (Prod.mk.inj (Option.some.inj h)).1.symm
  | cons y ys ih =>
    intro i hi pool tags rest h
    rw [poolRun_cons_free hi] at h
    by_cases hy : y ∈ pool
    · rw [ite_eq_left hy] at h
      exact ih (i + 1) (by omega) _ _ _ h
    · rw [ite_eq_right hy] at h
      exact absurd h (by simp)

/-- After the pinned positions (`p ≤ i`) the rule accepts exactly the sequences of distinct
entries of the pool. -/
theorem poolRun_free_isSome {p : ℕ} : ∀ (ys : List α) (i : ℕ), p ≤ i → ∀ pool : List α,
    pool.Nodup → ((poolRun p i pool ys).isSome ↔ ys.Nodup ∧ ∀ y ∈ ys, y ∈ pool) := by
  intro ys
  induction ys with
  | nil =>
    intro i _ pool _
    rw [poolRun_nil]
    simp
  | cons y ys ih =>
    intro i hi pool hnd
    rw [poolRun_cons_free hi]
    by_cases hy : y ∈ pool
    · rw [ite_eq_left hy, ih (i + 1) (by omega) _ (hnd.erase y)]
      simp only [hnd.mem_erase_iff, List.nodup_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨hys, hmem⟩
        exact ⟨⟨fun hin => (hmem y hin).1 rfl, hys⟩, hy, fun a ha => (hmem a ha).2⟩
      · rintro ⟨⟨hnin, hys⟩, -, hmem⟩
        exact ⟨hys, fun a ha => ⟨fun hay => hnin (hay ▸ ha), hmem a ha⟩⟩
    · rw [ite_eq_right hy]
      simp [hy]

end PoolRule

/-! ### Counting the accepted sequences -/

/-- The number of ways to fill `h` further positions, starting at position `i` with `m` entries
in the pool. A pinned position can take any entry that has `i` further ones below it once it is
removed (`m - 1 - i` choices) and leaves `m - 2` entries; a position without a pin can take any
entry and leaves `m - 1`. This is the loop of `PinLock.owner_tries` in the reference
implementation. Subtraction is truncated, so the value is `0` when a position has no choice. -/
def poolWays (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, _, 0 => 1
  | i, m, h + 1 =>
    if i < p then (m - 1 - i) * poolWays p (i + 1) (m - 2) h
    else m * poolWays p (i + 1) (m - 1) h

/-- The number `e_i` of entries that position `i` can take, for a pool of `N` commitments with
the first `p` positions pinned: `N - 3 i - 1` at a pinned position (`2 i` entries are gone, and
`i + 1` of the rest have too few entries below them), and `N - p - i` at a later one.
Subtraction is truncated. -/
def pinChoices (N p i : ℕ) : ℕ := if i < p then N - 3 * i - 1 else N - p - i

/-- `W = ∏_{i<h} e_i`, the number of ways to fill the `h` positions (Section
`sec:segwit-params`, "Signing and forging probabilities"). -/
def pinWays (N h p : ℕ) : ℕ := ∏ i ∈ range h, pinChoices N p i

theorem poolWays_eq_prod (p : ℕ) : ∀ h i m : ℕ,
    poolWays p i m h
      = ∏ j ∈ range h, if i + j < p then m - 3 * j - 1 - i else m - (p - i) - j := by
  intro h
  induction h with
  | zero => intro i m; simp [poolWays]
  | succ h ih =>
    intro i m
    rw [poolWays, prod_range_succ']
    by_cases hi : i < p
    · have h0 : (if i + 0 < p then m - 3 * 0 - 1 - i else m - (p - i) - 0) = m - 1 - i := by
        simp [hi]
      rw [ite_eq_left hi, h0, ih, mul_comm]
      congr 1
      refine prod_congr rfl fun j _ => ?_
      have e1 : i + 1 + j = i + (j + 1) := by omega
      rw [e1]
      split_ifs <;> omega
    · have h0 : (if i + 0 < p then m - 3 * 0 - 1 - i else m - (p - i) - 0) = m := by
        simp only [add_zero, ite_eq_right hi]
        omega
      rw [ite_eq_right hi, h0, ih, mul_comm]
      congr 1
      refine prod_congr rfl fun j _ => ?_
      have h1 : ¬ i + 1 + j < p := by omega
      have h2 : ¬ i + (j + 1) < p := by omega
      rw [ite_eq_right h1, ite_eq_right h2]
      omega

theorem poolWays_zero_eq_pinWays (N h p : ℕ) : poolWays p 0 N h = pinWays N h p := by
  rw [poolWays_eq_prod, pinWays]
  refine prod_congr rfl fun j _ => ?_
  simp [pinChoices]

section Count

variable {α : Type*} [DecidableEq α] [Fintype α]

omit [DecidableEq α] in
/-- Splitting a sequence into its first entry and the rest. -/
theorem card_filter_cons {h : ℕ} (P : α → (Fin h → α) → Prop) [∀ e, DecidablePred (P e)] :
    (univ.filter fun es : Fin (h + 1) → α => P (es 0) (Fin.tail es)).card
      = ∑ e : α, (univ.filter fun es' : Fin h → α => P e es').card := by
  simp only [card_filter]
  rw [Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (h + 1) => α).symm
    (fun es : Fin (h + 1) → α => if P (es 0) (Fin.tail es) then 1 else 0)
    (fun x : α × (Fin h → α) => if P x.1 x.2 then 1 else 0) (fun es => rfl),
    Fintype.sum_prod_type]

omit [DecidableEq α] [Fintype α] in
theorem isSome_getElem?_iff (l : List α) (k : ℕ) : (l[k]?).isSome ↔ k < l.length := by simp

/-- The entries that a pinned position `i` can take from a pool without repetitions: those that
have `i` further entries below them. There are `|pool| - 1 - i`. -/
theorem card_pinned_choices (pool : List α) (hnd : pool.Nodup) (i : ℕ) :
    (univ.filter fun e : α =>
        e ∈ pool ∧ ((pool.erase e)[pool.idxOf e + i]?).isSome).card = pool.length - 1 - i := by
  have hset : (univ.filter fun e : α =>
      e ∈ pool ∧ ((pool.erase e)[pool.idxOf e + i]?).isSome)
      = (pool.take (pool.length - 1 - i)).toFinset := by
    ext e
    simp only [mem_filter, mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨he, hk⟩
      rw [List.mem_take_iff_idxOf_lt he]
      rw [isSome_getElem?_iff, List.length_erase_of_mem he] at hk
      omega
    · intro he
      have he' : e ∈ pool := List.mem_of_mem_take he
      refine ⟨he', ?_⟩
      rw [List.mem_take_iff_idxOf_lt he'] at he
      rw [isSome_getElem?_iff, List.length_erase_of_mem he']
      omega
  rw [hset, List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist _ _)), List.length_take]
  omega

/-- **The count of accepted sequences, for any pool and starting position.** For a pool without
repetitions, the sequences of `h` gate entries that the pool rule accepts from position `i` on
number `poolWays p i |pool| h`. -/
theorem card_poolRun_isSome (p : ℕ) : ∀ (h i : ℕ) (pool : List α), pool.Nodup →
    (univ.filter fun es : Fin h → α => (poolRun p i pool (List.ofFn es)).isSome).card
      = poolWays p i pool.length h := by
  intro h
  induction h with
  | zero =>
    intro i pool _
    simp [poolWays, poolRun_nil]
  | succ h ih =>
    intro i pool hnd
    have hsplit : (univ.filter fun es : Fin (h + 1) → α =>
        (poolRun p i pool (List.ofFn es)).isSome)
        = univ.filter fun es : Fin (h + 1) → α =>
          (poolRun p i pool (es 0 :: List.ofFn (Fin.tail es))).isSome := by
      refine filter_congr fun es _ => ?_
      rw [List.ofFn_succ]
      rfl
    rw [hsplit, card_filter_cons fun e es' => (poolRun p i pool (e :: List.ofFn es')).isSome,
      poolWays]
    by_cases hi : i < p
    · have key : ∀ e : α, (univ.filter fun es' : Fin h → α =>
          (poolRun p i pool (e :: List.ofFn es')).isSome).card
          = if e ∈ pool ∧ ((pool.erase e)[pool.idxOf e + i]?).isSome
            then poolWays p (i + 1) (pool.length - 2) h else 0 := by
        intro e
        simp only [poolRun_cons_pinned hi]
        by_cases he : e ∈ pool
        · cases hk : (pool.erase e)[pool.idxOf e + i]? with
          | none => simp [he]
          | some t =>
            have hlen : ((pool.erase e).eraseIdx (pool.idxOf e + i)).length
                = pool.length - 2 := by
              have hlt := (List.getElem?_eq_some_iff.mp hk).1
              rw [List.length_eraseIdx_of_lt hlt, List.length_erase_of_mem he]
              omega
            have := ih (i + 1) _ ((hnd.erase e).eraseIdx (pool.idxOf e + i))
            rw [hlen] at this
            simp [he, this]
        · simp [he]
      simp only [key]
      rw [ite_eq_left hi, ← sum_filter, sum_const, smul_eq_mul, card_pinned_choices pool hnd i]
    · have key : ∀ e : α, (univ.filter fun es' : Fin h → α =>
          (poolRun p i pool (e :: List.ofFn es')).isSome).card
          = if e ∈ pool then poolWays p (i + 1) (pool.length - 1) h else 0 := by
        intro e
        simp only [poolRun_cons_free (not_lt.mp hi)]
        by_cases he : e ∈ pool
        · have := ih (i + 1) _ (hnd.erase e)
          rw [List.length_erase_of_mem he] at this
          simp [he, this]
        · simp [he]
      have hpool : (univ.filter fun e : α => e ∈ pool).card = pool.length := by
        rw [← List.toFinset_card_of_nodup hnd]
        congr 1
        ext e
        simp
      simp only [key]
      rw [ite_eq_right hi, ← sum_filter, sum_const, smul_eq_mul, hpool]

end Count

/-- **The number of ways to fill the positions** (Section `sec:segwit-params`: "The number of
ways to fill the nine positions is therefore `W = 78·75·72·69·71·70·69·68·67`").

For every pool size `N`, number of positions `h` and number of pins `p`, the sequences of `h`
gate entries for which every pick and every pin is valid number `∏_{i<h} e_i`, with
`e_i = N - 3 i - 1` for `i < p` and `e_i = N - p - i` for `i ≥ p`. The subtractions are
truncated at zero. No condition on `N, h, p` is needed for this form: if some `e_i` is zero then
no sequence is valid. `card_picks_isSome_int` gives the conditions under which the differences
are the integer ones. -/
theorem card_picks_isSome (N h p : ℕ) :
    (univ.filter fun es : Fin h → Fin N => (picks N p (List.ofFn es)).isSome).card
      = ∏ i ∈ range h, (if i < p then N - 3 * i - 1 else N - p - i) := by
  have h1 := card_poolRun_isSome p h 0 (List.finRange N) (List.nodup_finRange N)
  rw [List.length_finRange, poolWays_zero_eq_pinWays] at h1
  simp only [picks, Option.isSome_map]
  exact h1

/-- The integer form of `card_picks_isSome`. If `3 p ≤ N + 2` and `p + h ≤ N + 1`, every factor
`N - 3 i - 1` (`i < p`) and `N - p - i` (`p ≤ i < h`) is a nonnegative integer, and the number of
accepted sequences is their product. -/
theorem card_picks_isSome_int {N h p : ℕ} (h1 : 3 * p ≤ N + 2) (h2 : p + h ≤ N + 1) :
    ((univ.filter fun es : Fin h → Fin N => (picks N p (List.ofFn es)).isSome).card : ℤ)
      = ∏ i ∈ range h, (if i < p then (N : ℤ) - 3 * i - 1 else (N : ℤ) - p - i) := by
  rw [card_picks_isSome, Nat.cast_prod]
  refine prod_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  split_ifs with hip
  · omega
  · omega

/-- The lock of the paper: `N = 79`, `h = 9`, `p = 4` gives
`W = 78·75·72·69·71·70·69·68·67 = 45407401354224000`. -/
theorem pinWays_segwit :
    pinWays 79 9 4 = 78 * 75 * 72 * 69 * 71 * 70 * 69 * 68 * 67
    ∧ pinWays 79 9 4 = 45407401354224000 := by
  simp [pinWays, pinChoices, prod_range_succ]

/-- **`W` for the lock of the paper.** Of the sequences of nine gate entries from the pool of 79
commitments, with the first four positions pinned, exactly `45407401354224000` have every pick
and every pin valid. -/
theorem card_picks_segwit :
    (univ.filter fun es : Fin 9 → Fin 79 => (picks 79 4 (List.ofFn es)).isSome).card
      = 45407401354224000 := by
  rw [card_picks_isSome]
  exact pinWays_segwit.2

/-! ### Arrangements

Section `sec:pins`, "Arrangements": "The variants of a signature are the orders of its nine
openings that the script accepts when only its four tags can be shown. We call them its
arrangements. Their number depends on the signature. It is `5! = 120` times the number of ways
to fill the four pinned positions, since the five positions without a pin can always be
permuted. The released order is one such way, so there are at least `120` arrangements." -/

section PoolLemmas

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
/-- The pool that a successful run leaves holds the entries of the pool that were neither
opened at a position nor taken by a pin. -/
theorem mem_rest_iff {pool xs tags rest : List α} (hperm : (xs ++ tags ++ rest).Perm pool)
    (hnd : pool.Nodup) (y : α) : y ∈ rest ↔ y ∈ pool ∧ y ∉ xs ∧ y ∉ tags := by
  have hnd' := hperm.nodup_iff.mpr hnd
  have hmem := hperm.mem_iff (a := y)
  rw [List.nodup_append] at hnd'
  obtain ⟨h1, -, h3⟩ := hnd'
  rw [List.nodup_append] at h1
  obtain ⟨-, -, h4⟩ := h1
  simp only [List.mem_append] at hmem h3
  constructor
  · intro hy
    refine ⟨hmem.mp (Or.inr hy), fun hx => h3 y (Or.inl hx) y hy rfl,
      fun ht => h3 y (Or.inr ht) y hy rfl⟩
  · rintro ⟨hp, hx, ht⟩
    rcases hmem.mpr hp with (hx' | ht') | hr
    · exact absurd hx' hx
    · exact absurd ht' ht
    · exact hr

/-- The entries opened at the positions are distinct, and no pin takes one of them. -/
theorem nodup_of_poolRun {p i : ℕ} {pool xs tags rest : List α}
    (h : poolRun p i pool xs = some (tags, rest)) (hnd : pool.Nodup) :
    xs.Nodup ∧ ∀ x ∈ xs, x ∉ tags := by
  have hnd' := (poolRun_perm p xs i pool tags rest h).nodup_iff.mpr hnd
  rw [List.nodup_append] at hnd'
  obtain ⟨h1, -, -⟩ := hnd'
  rw [List.nodup_append] at h1
  obtain ⟨h2, -, h4⟩ := h1
  exact ⟨h2, fun x hx ht => h4 x hx x ht rfl⟩

/-- **The positions without a pin can always be permuted.** Let the pinned positions be exactly
those of `xs`. The rule accepts `xs ++ ys` with the pins' entries `tags` if and only if it
accepts `xs` with these pins' entries and `ys` consists of distinct entries of the pool that
were neither opened in `xs` nor taken by a pin. -/
theorem poolRun_append_free {p : ℕ} (xs ys : List α) (hx : xs.length = p) (pool : List α)
    (hnd : pool.Nodup) (tags : List α) :
    (∃ rest, poolRun p 0 pool (xs ++ ys) = some (tags, rest)) ↔
      (∃ rest, poolRun p 0 pool xs = some (tags, rest))
        ∧ ys.Nodup ∧ ∀ y ∈ ys, y ∈ pool ∧ y ∉ xs ∧ y ∉ tags := by
  rw [poolRun_append, hx, zero_add]
  constructor
  · rintro ⟨rest, h⟩
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨⟨t1, r1⟩, hxs, h⟩ := h
    rw [Option.map_eq_some_iff] at h
    obtain ⟨⟨t2, r2⟩, hys, heq⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have ht2 : t2 = [] := poolRun_free_tags ys p le_rfl _ _ _ hys
    subst ht2
    have hperm := poolRun_perm p xs 0 pool t1 r1 hxs
    have hr1 : r1.Nodup := by
      have := hperm.nodup_iff.mpr hnd
      exact (List.nodup_append.mp this).2.1
    have hsome := (poolRun_free_isSome ys p le_rfl r1 hr1).mp (by rw [hys]; rfl)
    refine ⟨⟨r1, by simpa using hxs⟩, hsome.1, fun y hy => ?_⟩
    have := (mem_rest_iff hperm hnd y).mp (hsome.2 y hy)
    simpa using this
  · rintro ⟨⟨r1, hxs⟩, hys, hmem⟩
    have hperm := poolRun_perm p xs 0 pool tags r1 hxs
    have hr1 : r1.Nodup := by
      have := hperm.nodup_iff.mpr hnd
      exact (List.nodup_append.mp this).2.1
    have hsome : (poolRun p p r1 ys).isSome :=
      (poolRun_free_isSome ys p le_rfl r1 hr1).mpr
        ⟨hys, fun y hy => (mem_rest_iff hperm hnd y).mpr (hmem y hy)⟩
    obtain ⟨⟨t2, r2⟩, hrun⟩ := Option.isSome_iff_exists.mp hsome
    have ht2 : t2 = [] := poolRun_free_tags ys p le_rfl _ _ _ hrun
    subst ht2
    exact ⟨r2, by simp [hxs, hrun]⟩

end PoolLemmas

section Arrangements

/-- The pool rule accepts the gate entries `es`, and every pin's entry is in `Tg`: the script
accepts `es` "when only the tags of `Tg` can be shown". A pin's entry leaves the pool, so each
member of `Tg` serves at most one pin. -/
def PinsWithin (N p : ℕ) (Tg : Finset (Fin N)) (es : List (Fin N)) : Prop :=
  ∃ tags ∈ picks N p es, ∀ t ∈ tags, t ∈ Tg

instance (N p : ℕ) (Tg : Finset (Fin N)) : DecidablePred (PinsWithin N p Tg) := fun es => by
  unfold PinsWithin; infer_instance

/-- **An arrangement of a disclosure.** A disclosure consists of the gate entries `G` (the
entries opened at the `h` positions) and the tag entries `Tg` (the entries taken by the pins,
of which only the tags are shown). An arrangement is an order `es` of the entries of `G` at the
`h` positions, each entry at one position, that the pool rule accepts with every pin's entry in
`Tg`. -/
def IsArrangement (N p : ℕ) {h : ℕ} (G Tg : Finset (Fin N)) (es : Fin h → Fin N) : Prop :=
  Function.Injective es ∧ univ.image es = G ∧ PinsWithin N p Tg (List.ofFn es)

instance (N p h : ℕ) (G Tg : Finset (Fin N)) :
    DecidablePred (IsArrangement N p (h := h) G Tg) := fun es => by
  unfold IsArrangement; infer_instance

/-- `A(G, Tg)`: the number of arrangements of the disclosure `(G, Tg)` at `h` positions, the
first `p` of them pinned. -/
def arrangementCount (N p h : ℕ) (G Tg : Finset (Fin N)) : ℕ :=
  (univ.filter fun es : Fin h → Fin N => IsArrangement N p G Tg es).card

/-- **A way to fill the pinned positions**: distinct entries `fs` of `G` at the `p` pinned
positions that the pool rule accepts with every pin's entry in `Tg`. -/
def IsFill (N p : ℕ) (G Tg : Finset (Fin N)) (fs : Fin p → Fin N) : Prop :=
  Function.Injective fs ∧ (∀ i, fs i ∈ G) ∧ PinsWithin N p Tg (List.ofFn fs)

instance (N p : ℕ) (G Tg : Finset (Fin N)) : DecidablePred (IsFill N p G Tg) := fun fs => by
  unfold IsFill; infer_instance

/-- `F(G, Tg)`: the number of ways to fill the pinned positions. -/
def fillCount (N p : ℕ) (G Tg : Finset (Fin N)) : ℕ :=
  (univ.filter fun fs : Fin p → Fin N => IsFill N p G Tg fs).card

theorem picks_eq_some_iff {N p : ℕ} {es tags : List (Fin N)} :
    picks N p es = some tags ↔ ∃ rest, poolRun p 0 (List.finRange N) es = some (tags, rest) := by
  simp [picks, Option.map_eq_some_iff]

/-- The injective functions from `m` positions into a set `S` number `(|S|)_m`. -/
theorem card_injective_into {β : Type*} [Fintype β] [DecidableEq β] (m : ℕ) (S : Finset β) :
    (univ.filter fun ys : Fin m → β => Function.Injective ys ∧ ∀ j, ys j ∈ S).card
      = S.card.descFactorial m := by
  have hset : (univ.filter fun ys : Fin m → β => Function.Injective ys ∧ ∀ j, ys j ∈ S)
      = (univ : Finset (Fin m ↪ S)).image (fun f => fun j => (f j : β)) := by
    ext ys
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨hinj, hmem⟩
      exact ⟨⟨fun j => ⟨ys j, hmem j⟩, fun a b hab => hinj (Subtype.mk.inj hab)⟩, rfl⟩
    · rintro ⟨f, rfl⟩
      exact ⟨fun a b hab => f.injective (Subtype.ext hab), fun j => (f j).2⟩
  rw [hset, card_image_of_injective, card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_coe]
  intro f g hfg
  ext j
  exact congrFun hfg j

/-- Counting pairs whose second component is constrained through the first. -/
theorem card_filter_prod_dep {β γ : Type*} [Fintype β] [Fintype γ] (P : β → Prop)
    (Q : β → γ → Prop) [DecidablePred P] [∀ b, DecidablePred (Q b)] :
    (univ.filter fun x : β × γ => P x.1 ∧ Q x.1 x.2).card
      = ∑ b ∈ univ.filter P, (univ.filter (Q b)).card := by
  simp only [card_filter]
  rw [Fintype.sum_prod_type, sum_filter]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : P b <;> simp [hb]

/-- An order of the entries of `G` is an arrangement if and only if its pinned part is a way to
fill the pinned positions and its other part lists the remaining entries of `G` without
repetition. This needs that no tag entry is a gate entry. -/
theorem isArrangement_append_iff {N p m : ℕ} (G Tg : Finset (Fin N)) (hG : G.card = p + m)
    (hdisj : Disjoint G Tg) (xs : Fin p → Fin N) (ys : Fin m → Fin N) :
    IsArrangement N p G Tg (Fin.append xs ys) ↔
      IsFill N p G Tg xs ∧ (Function.Injective ys ∧ ∀ j, ys j ∈ G \ univ.image xs) := by
  have hof : List.ofFn (Fin.append xs ys) = List.ofFn xs ++ List.ofFn ys :=
    List.ofFn_fin_append xs ys
  have hinj : Function.Injective (Fin.append xs ys) ↔
      Function.Injective xs ∧ Function.Injective ys ∧ ∀ i j, xs i ≠ ys j := by
    rw [← List.nodup_ofFn, hof, List.nodup_append, List.nodup_ofFn, List.nodup_ofFn]
    simp only [List.mem_ofFn]
    constructor
    · rintro ⟨hx, hy, hxy⟩
      exact ⟨hx, hy, fun i j => hxy _ ⟨i, rfl⟩ _ ⟨j, rfl⟩⟩
    · rintro ⟨hx, hy, hxy⟩
      refine ⟨hx, hy, ?_⟩
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact hxy i j
  have hpk : ∀ tags, picks N p (List.ofFn xs ++ List.ofFn ys) = some tags ↔
      picks N p (List.ofFn xs) = some tags ∧ (List.ofFn ys).Nodup
        ∧ ∀ y ∈ List.ofFn ys, y ∉ List.ofFn xs ∧ y ∉ tags := by
    intro tags
    have := poolRun_append_free (p := p) (List.ofFn xs) (List.ofFn ys) (by simp) (List.finRange N)
      (List.nodup_finRange N) tags
    rw [picks_eq_some_iff, picks_eq_some_iff, this]
    simp
  unfold IsArrangement IsFill PinsWithin
  rw [hof]
  constructor
  · rintro ⟨hinj', himg, tags, hpicks, htg⟩
    have hmemG : ∀ k, Fin.append xs ys k ∈ G := fun k => himg ▸ mem_image_of_mem _ (mem_univ k)
    obtain ⟨hx, hy, hxy⟩ := hinj.mp hinj'
    obtain ⟨hp1, -, -⟩ := (hpk tags).mp hpicks
    refine ⟨⟨hx, fun i => ?_, tags, hp1, htg⟩, hy, fun j => ?_⟩
    · have := hmemG (Fin.castAdd m i)
      rwa [Fin.append_left] at this
    · have := hmemG (Fin.natAdd p j)
      rw [Fin.append_right] at this
      rw [mem_sdiff, mem_image]
      refine ⟨this, ?_⟩
      rintro ⟨i, -, hi⟩
      exact hxy i j hi
  · rintro ⟨⟨hx, hxG, tags, hp1, htg⟩, hy, hyG⟩
    have hxy : ∀ i j, xs i ≠ ys j := fun i j hij =>
      (mem_sdiff.mp (hyG j)).2 (mem_image.mpr ⟨i, mem_univ _, hij⟩)
    have hinj' := hinj.mpr ⟨hx, hy, hxy⟩
    refine ⟨hinj', ?_, tags, (hpk tags).mpr ⟨hp1, List.nodup_ofFn.mpr hy, ?_⟩, htg⟩
    · apply eq_of_subset_of_card_le
      · intro a ha
        obtain ⟨k, -, rfl⟩ := mem_image.mp ha
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k
        · rw [Fin.append_left]; exact hxG i
        · rw [Fin.append_right]; exact (mem_sdiff.mp (hyG j)).1
      · rw [card_image_of_injective _ hinj', card_univ, Fintype.card_fin, hG]
    · intro y hy'
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy'
      refine ⟨fun hin => ?_, fun ht => ?_⟩
      · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hin
        exact hxy i j hi
      · exact (disjoint_left.mp hdisj (mem_sdiff.mp (hyG j)).1) (htg _ ht)

/-- **The number of arrangements** (Section `sec:pins`, "Arrangements": "It is `5! = 120` times
the number of ways to fill the four pinned positions, since the five positions without a pin
can always be permuted").

For a disclosure with `h` gate entries `G` and tag entries `Tg`, none of which is a gate entry,
and `p ≤ h` pinned positions: `A(G, Tg) = (h - p)! · F(G, Tg)`. -/
theorem arrangementCount_eq {N p h : ℕ} (hp : p ≤ h) (G Tg : Finset (Fin N)) (hG : G.card = h)
    (hdisj : Disjoint G Tg) :
    arrangementCount N p h G Tg = (h - p).factorial * fillCount N p G Tg := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [Nat.add_sub_cancel_left]
  unfold arrangementCount fillCount
  have h1 : (univ.filter fun es : Fin (p + m) → Fin N => IsArrangement N p G Tg es).card
      = (univ.filter fun xy : (Fin p → Fin N) × (Fin m → Fin N) =>
          IsFill N p G Tg xy.1
            ∧ (Function.Injective xy.2 ∧ ∀ j, xy.2 j ∈ G \ univ.image xy.1)).card := by
    symm
    refine card_bijective (Fin.appendEquiv p m) (Fin.appendEquiv p m).bijective ?_
    intro xy
    simp only [mem_filter, mem_univ, true_and]
    exact (isArrangement_append_iff G Tg hG hdisj xy.1 xy.2).symm
  rw [h1, card_filter_prod_dep (fun xs : Fin p → Fin N => IsFill N p G Tg xs)
    (fun xs (ys : Fin m → Fin N) => Function.Injective ys ∧ ∀ j, ys j ∈ G \ univ.image xs),
    mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun xs hxs => ?_
  obtain ⟨hinj, hmem, -⟩ := (mem_filter.mp hxs).2
  have hsub : univ.image xs ⊆ G := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := mem_image.mp ha
    exact hmem i
  rw [card_injective_into, card_sdiff_of_subset hsub, card_image_of_injective _ hinj, card_univ,
    Fintype.card_fin, hG, Nat.add_sub_cancel_left, Nat.descFactorial_self]

/-- "`(h - p)!` divides the number of arrangements." -/
theorem factorial_dvd_arrangementCount {N p h : ℕ} (hp : p ≤ h) (G Tg : Finset (Fin N))
    (hG : G.card = h) (hdisj : Disjoint G Tg) :
    (h - p).factorial ∣ arrangementCount N p h G Tg :=
  ⟨_, arrangementCount_eq hp G Tg hG hdisj⟩

end Arrangements

/-! ### The disclosure of a valid sequence -/

section PoolLemmas

variable {α : Type*} [DecidableEq α]

/-- A successful run takes one pin's entry for each pinned position that it passes. -/
theorem length_tags_of_poolRun {p : ℕ} : ∀ (es : List α) (i : ℕ) (pool tags rest : List α),
    poolRun p i pool es = some (tags, rest) → tags.length = min es.length (p - i) := by
  intro es
  induction es with
  | nil =>
    intro i pool tags rest h
    rw [poolRun_nil] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp
  | cons e es ih =>
    intro i pool tags rest h
    by_cases he : e ∈ pool
    · by_cases hi : i < p
      · rw [poolRun_cons_pinned hi, ite_eq_left he] at h
        cases hk : (pool.erase e)[pool.idxOf e + i]? with
        | none => rw [hk] at h; exact absurd h (by simp)
        | some t =>
          rw [hk] at h
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨⟨tags', rest'⟩, hrun, heq⟩ := h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          have := ih _ _ _ _ hrun
          simp only [List.length_cons, this]
          omega
      · rw [poolRun_cons_free (not_lt.mp hi), ite_eq_left he] at h
        have := ih _ _ _ _ h
        simp only [List.length_cons, this]
        omega
    · rw [poolRun_cons_not_mem p i he] at h
      exact absurd h (by simp)

end PoolLemmas

section Disclosure

variable {N p h : ℕ} {es : Fin h → Fin N} {tags : List (Fin N)}

/-- The pool rule accepts only sequences of distinct entries: "a commitment leaves the pool
once, so the selected commitments are distinct". -/
theorem injective_of_picks (hes : picks N p (List.ofFn es) = some tags) :
    Function.Injective es := by
  obtain ⟨rest, hrun⟩ := picks_eq_some_iff.mp hes
  exact List.nodup_ofFn.mp (nodup_of_poolRun hrun (List.nodup_finRange N)).1

/-- No pin takes an entry that is opened at a position. -/
theorem disjoint_of_picks (hes : picks N p (List.ofFn es) = some tags) :
    Disjoint (univ.image es) tags.toFinset := by
  obtain ⟨rest, hrun⟩ := picks_eq_some_iff.mp hes
  rw [disjoint_left]
  intro a ha ht
  obtain ⟨i, -, rfl⟩ := mem_image.mp ha
  exact (nodup_of_poolRun hrun (List.nodup_finRange N)).2 (es i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    (List.mem_toFinset.mp ht)

/-- A valid sequence opens `h` distinct entries. -/
theorem card_gates_of_picks (hes : picks N p (List.ofFn es) = some tags) :
    (univ.image es).card = h := by
  rw [card_image_of_injective _ (injective_of_picks hes), card_univ, Fintype.card_fin]

/-- A valid sequence with `p ≤ h` pinned positions has `p` tag entries. -/
theorem card_tags_of_picks (hp : p ≤ h) (hes : picks N p (List.ofFn es) = some tags) :
    tags.toFinset.card = p := by
  obtain ⟨rest, hrun⟩ := picks_eq_some_iff.mp hes
  have hnd : tags.Nodup := by
    have := (poolRun_perm p _ 0 _ tags rest hrun).nodup_iff.mpr (List.nodup_finRange N)
    exact (List.nodup_append.mp (List.nodup_append.mp this).1).2.1
  rw [List.toFinset_card_of_nodup hnd, length_tags_of_poolRun _ _ _ _ _ hrun, List.length_ofFn]
  omega

/-- "The released order is one such way": the order in which a valid sequence was released is
an arrangement of its own disclosure. -/
theorem isArrangement_self (hes : picks N p (List.ofFn es) = some tags) :
    IsArrangement N p (univ.image es) tags.toFinset es :=
  ⟨injective_of_picks hes, rfl, tags, hes, fun _ ht => List.mem_toFinset.mpr ht⟩

/-- "It can also compute the tag of every opening that it holds, but each of the nine openings
is needed at a position, and a commitment leaves the pool once" (Section `sec:pins`): letting
the pins also take gate entries, whose tags the forger can compute, gives no further
arrangement. -/
theorem isArrangement_iff_union {G Tg : Finset (Fin N)} (es : Fin h → Fin N) :
    IsArrangement N p G Tg es ↔
      Function.Injective es ∧ univ.image es = G ∧ PinsWithin N p (G ∪ Tg) (List.ofFn es) := by
  constructor
  · rintro ⟨hinj, himg, tags, htags, hTg⟩
    exact ⟨hinj, himg, tags, htags, fun t ht => mem_union_right _ (hTg t ht)⟩
  · rintro ⟨hinj, himg, tags, htags, hTg⟩
    refine ⟨hinj, himg, tags, htags, fun t ht => ?_⟩
    rcases mem_union.mp (hTg t ht) with hG | hT
    · exact absurd (List.mem_toFinset.mpr ht)
        (disjoint_left.mp (disjoint_of_picks htags) (himg ▸ hG))
    · exact hT

/-- **At least `(h - p)!` arrangements** (Section `sec:pins`, "Arrangements": "The released
order is one such way, so there are at least `120` arrangements").

Let `es` be a sequence of `h` gate entries that the pool rule accepts, with pins' entries
`tags`, and let `p ≤ h`. The disclosure with gate entries `{es i}` and tag entries `tags` has at
least `(h - p)!` arrangements. -/
theorem factorial_le_arrangementCount (hp : p ≤ h)
    (hes : picks N p (List.ofFn es) = some tags) :
    (h - p).factorial ≤ arrangementCount N p h (univ.image es) tags.toFinset := by
  have hA := arrangementCount_eq hp _ _ (card_gates_of_picks hes) (disjoint_of_picks hes)
  have hpos : 0 < arrangementCount N p h (univ.image es) tags.toFinset :=
    card_pos.mpr ⟨es, mem_filter.mpr ⟨mem_univ _, isArrangement_self hes⟩⟩
  rw [hA] at hpos ⊢
  have hF : 0 < fillCount N p (univ.image es) tags.toFinset :=
    Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hpos; exact lt_irrefl _ hpos
  exact Nat.le_mul_of_pos_right _ hF

/-- The lock of the paper: a released signature has at least `5! = 120` arrangements, and their
number is a multiple of `120`. -/
theorem arrangementCount_segwit {es : Fin 9 → Fin 79} {tags : List (Fin 79)}
    (hes : picks 79 4 (List.ofFn es) = some tags) :
    120 ≤ arrangementCount 79 4 9 (univ.image es) tags.toFinset
    ∧ 120 ∣ arrangementCount 79 4 9 (univ.image es) tags.toFinset :=
  ⟨factorial_le_arrangementCount (by norm_num) hes,
    factorial_dvd_arrangementCount (by norm_num) _ _ (card_gates_of_picks hes)
      (disjoint_of_picks hes)⟩

/-- **Arrangements as orders of the disclosed openings.** Number the disclosed entries by an
injective `ι` with image `G` (for instance in the released order). The orders `σ` of the `h`
openings (position `i` receives opening `σ i`) for which `ι ∘ σ` is an arrangement are as many as
the arrangements. This is the set of orders that the forgery bound `relaxed_alpha_arranged`
takes. -/
theorem card_orders_eq_arrangementCount (G Tg : Finset (Fin N)) (ι : Fin h → Fin N)
    (hι : Function.Injective ι) (hG : univ.image ι = G) :
    (univ.filter fun σ : Fin h ↪ Fin h => IsArrangement N p G Tg (ι ∘ σ)).card
      = arrangementCount N p h G Tg := by
  unfold arrangementCount
  refine card_bij (fun σ _ => ι ∘ σ) (fun σ hσ => ?_) (fun σ _ σ' _ hσσ' => ?_) (fun f hf => ?_)
  · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hσ).2⟩
  · ext i
    exact congrArg Fin.val (hι (congrFun hσσ' i))
  · have hf' := (mem_filter.mp hf).2
    have hex : ∀ i, ∃ j, ι j = f i := by
      intro i
      have : f i ∈ univ.image ι := by rw [hG, ← hf'.2.1]; exact mem_image_of_mem _ (mem_univ i)
      obtain ⟨j, -, hj⟩ := mem_image.mp this
      exact ⟨j, hj⟩
    choose σ hσ using hex
    have hσinj : Function.Injective σ := fun a b hab =>
      hf'.1 (by rw [← hσ a, ← hσ b, hab])
    have hcomp : ι ∘ (⟨σ, hσinj⟩ : Fin h ↪ Fin h) = f := funext hσ
    exact ⟨⟨σ, hσinj⟩, mem_filter.mpr ⟨mem_univ _, by rw [hcomp]; exact hf'⟩, hcomp⟩

end Disclosure

/-! ### Agreement with the reference implementation

`picks` of `qsb2/p2wsh_pins.py` has one more test than `poolRun`: it returns `None` when a pin
would take the gate entry of a later position. The test is redundant, because that later
position then finds its entry gone from the pool. -/

section Reference

variable {α : Type*} [DecidableEq α]

/-- The pool rule exactly as `picks` of the reference implementation states it: as `poolRun`,
and a pin whose entry is the gate entry of a later position fails at once. -/
def poolRunStrict (p : ℕ) : ℕ → List α → List α → Option (List α × List α)
  | _, pool, [] => some ([], pool)
  | i, pool, e :: es =>
    if e ∈ pool then
      if i < p then
        match (pool.eraseIdx (pool.idxOf e))[pool.idxOf e + i]? with
        | none => none
        | some t =>
          if t ∈ es then none
          else
            (poolRunStrict p (i + 1)
              ((pool.eraseIdx (pool.idxOf e)).eraseIdx (pool.idxOf e + i)) es).map
              fun r => (t :: r.1, r.2)
      else poolRunStrict p (i + 1) (pool.eraseIdx (pool.idxOf e)) es
    else none

/-- A sequence with an entry that is not in the pool is rejected. -/
theorem poolRun_eq_none_of_not_mem (p : ℕ) : ∀ (es : List α) (i : ℕ) (pool : List α) (e : α),
    e ∈ es → e ∉ pool → poolRun p i pool es = none := by
  intro es
  induction es with
  | nil => intro i pool e he; exact absurd he (by simp)
  | cons e' es ih =>
    intro i pool e he hne
    rcases List.mem_cons.mp he with rfl | he'
    · exact poolRun_cons_not_mem p i hne es
    · by_cases hin : e' ∈ pool
      · by_cases hi : i < p
        · rw [poolRun_cons_pinned hi, ite_eq_left hin]
          cases hk : (pool.erase e')[pool.idxOf e' + i]? with
          | none => rfl
          | some t =>
            have hne' : e ∉ (pool.erase e').eraseIdx (pool.idxOf e' + i) := fun hm =>
              hne (List.mem_of_mem_erase ((List.eraseIdx_sublist _ _).subset hm))
            simp only [ih _ _ e he' hne']
            rfl
        · rw [poolRun_cons_free (not_lt.mp hi), ite_eq_left hin]
          exact ih _ _ e he' fun hm => hne (List.mem_of_mem_erase hm)
      · exact poolRun_cons_not_mem p i hin es

/-- **The pool rule is that of the reference implementation.** On a pool without repetitions
the additional test of `picks` changes nothing. -/
theorem poolRunStrict_eq (p : ℕ) : ∀ (es : List α) (i : ℕ) (pool : List α), pool.Nodup →
    poolRunStrict p i pool es = poolRun p i pool es := by
  intro es
  induction es with
  | nil => intro i pool _; rw [poolRun_nil]; cases pool <;> rfl
  | cons e es ih =>
    intro i pool hnd
    rw [poolRunStrict, poolRun]
    by_cases hin : e ∈ pool
    · by_cases hi : i < p
      · rw [ite_eq_left hin, ite_eq_left hin, ite_eq_left hi, ite_eq_left hi]
        cases hk : (pool.eraseIdx (pool.idxOf e))[pool.idxOf e + i]? with
        | none => rfl
        | some t =>
          have hnd1 : (pool.eraseIdx (pool.idxOf e)).Nodup := hnd.eraseIdx _
          by_cases ht : t ∈ es
          · obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
            have hperm := List.getElem_cons_eraseIdx_perm hlt
            have hnotin := (List.nodup_cons.mp (hperm.nodup_iff.mpr hnd1)).1
            simp only [ht, ite_true, poolRun_eq_none_of_not_mem p es _ _ _ ht hnotin]
            rfl
          · simp only [ht, ite_false, ih _ _ (hnd1.eraseIdx _)]
      · rw [ite_eq_left hin, ite_eq_left hin, ite_eq_right hi, ite_eq_right hi]
        exact ih _ _ (hnd.eraseIdx _)
    · rw [ite_eq_right hin, ite_eq_right hin]

/-- `picks` is `picks` of the reference implementation, with its additional test. -/
theorem picks_eq_strict (N p : ℕ) (es : List (Fin N)) :
    picks N p es = (poolRunStrict p 0 (List.finRange N) es).map Prod.fst := by
  rw [poolRunStrict_eq p es 0 _ (List.nodup_finRange N)]
  rfl

end Reference

/-! ### Checks on a small pool

The values below are those of `picks` and `arrangements` of the reference implementation for a
pool of 7 commitments, 3 positions and 2 pins. The second disclosure has `2 = 2 · (3 - 2)!`
arrangements: the count can exceed `(h - p)!`. -/

example : picks 7 2 [0, 2, 5] = some [1, 4] := by decide
example : picks 7 2 [1, 0, 3] = some [2, 4] := by decide
example : picks 7 2 [3, 0, 1] = some [4, 2] := by decide
example : picks 7 2 [0, 1, 3] = none := by decide

set_option maxRecDepth 100000 in
example : arrangementCount 7 2 3 {0, 2, 5} {1, 4} = 1 ∧ fillCount 7 2 {0, 2, 5} {1, 4} = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
example : arrangementCount 7 2 3 {1, 0, 3} {2, 4} = 2 ∧ fillCount 7 2 {1, 0, 3} {2, 4} = 2 := by
  decide +kernel

/-! ### Where a pin's entry lies, and a signature with exactly `(h - p)!` arrangements -/

section Window

variable {N : ℕ}

/-- In an increasing list of indices, the entry `k` ranks further is at least `k` larger. -/
theorem getElem_add_le_of_pairwise {l : List (Fin N)} (hl : l.Pairwise (· < ·)) :
    ∀ (k a : ℕ) (h : a + k < l.length), (l[a]'(by omega) : ℕ) + k ≤ l[a + k] := by
  intro k
  induction k with
  | zero => intro a h; exact le_rfl
  | succ k ih =>
    intro a h
    have h1 := ih a (by omega)
    have h2 : l[a + k]'(by omega) < l[a + (k + 1)] :=
      List.pairwise_iff_getElem.mp hl (a + k) (a + (k + 1)) (by omega) h (by omega)
    have h3 : (l[a + k]'(by omega) : ℕ) < l[a + (k + 1)] := h2
    omega

/-- **The window of a pin.** Run the pool rule from the full pool of `N` commitments. At the
pinned position `j` (from 0), with gate entry `e`, the pin's entry `t` satisfies
`e + j + 1 ≤ t ≤ e + 3 j + 1`: it is the `(j+1)`st entry left below `e`, and `2 j` entries have
been taken out before. (Stated for a run from position `i` on an increasing pool that has lost
at most `2 i` entries.) -/
theorem pin_window {p : ℕ} : ∀ (es : List (Fin N)) (i : ℕ) (pool tags rest : List (Fin N)),
    pool.Pairwise (· < ·) → N ≤ pool.length + 2 * i →
    poolRun p i pool es = some (tags, rest) →
    ∀ (j : ℕ) (e t : Fin N), es[j]? = some e → tags[j]? = some t →
      (e : ℕ) + (i + j) + 1 ≤ t ∧ (t : ℕ) ≤ e + 3 * (i + j) + 1 := by
  intro es
  induction es with
  | nil => intro i pool tags rest _ _ _ j e t he; exact absurd he (by simp)
  | cons e₀ es ih =>
    intro i pool tags rest hsort hlen h j e t he ht
    by_cases hin : e₀ ∈ pool
    · by_cases hi : i < p
      · rw [poolRun_cons_pinned hi, ite_eq_left hin] at h
        cases hk : (pool.erase e₀)[pool.idxOf e₀ + i]? with
        | none => rw [hk] at h; exact absurd h (by simp)
        | some t₀ =>
          rw [hk] at h
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨⟨tags', rest'⟩, hrun, heq⟩ := h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          have hd : pool.idxOf e₀ < pool.length := List.idxOf_lt_length_of_mem hin
          have hk' := hk
          rw [List.erase_eq_eraseIdx_of_idxOf rfl, List.getElem?_eraseIdx_of_ge (by omega)] at hk'
          obtain ⟨hlt, ht₀⟩ := List.getElem?_eq_some_iff.mp hk'
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at he ht
            subst he ht
            have hA := getElem_add_le_of_pairwise hsort (i + 1) (pool.idxOf e₀) (by omega)
            have hB := getElem_add_le_of_pairwise hsort (pool.length - 1 - (pool.idxOf e₀ + i + 1))
              (pool.idxOf e₀ + i + 1) (by omega)
            have hC := getElem_add_le_of_pairwise hsort (pool.idxOf e₀) 0 (by omega)
            have hlast := (pool[pool.idxOf e₀ + i + 1 +
              (pool.length - 1 - (pool.idxOf e₀ + i + 1))]'(by omega)).2
            have hd0 : pool[pool.idxOf e₀]'hd = e₀ := List.getElem_idxOf hd
            simp only [Nat.zero_add] at hC
            rw [hd0] at hA hC
            have hidx : pool.idxOf e₀ + (i + 1) = pool.idxOf e₀ + i + 1 := by omega
            simp only [hidx] at hA
            rw [ht₀] at hA hB
            omega
          | succ j =>
            simp only [List.getElem?_cons_succ] at he ht
            have hlen1 : (pool.erase e₀).length = pool.length - 1 := List.length_erase_of_mem hin
            have hlt1 := (List.getElem?_eq_some_iff.mp hk).1
            have hlen2 : ((pool.erase e₀).eraseIdx (pool.idxOf e₀ + i)).length
                = pool.length - 2 := by
              rw [List.length_eraseIdx_of_lt hlt1, hlen1]; omega
            have hsort2 : ((pool.erase e₀).eraseIdx (pool.idxOf e₀ + i)).Pairwise (· < ·) :=
              (hsort.sublist List.erase_sublist).sublist (List.eraseIdx_sublist _ _)
            have := ih (i + 1) _ _ _ hsort2 (by rw [hlen2]; omega) hrun j e t he ht
            omega
      · have htags := poolRun_free_tags (e₀ :: es) i (not_lt.mp hi) pool tags rest h
        subst htags
        exact absurd ht (by simp)
    · rw [poolRun_cons_not_mem p i hin] at h
      exact absurd h (by simp)

end Window

/-- A sequence of gate entries for the lock of the paper (`N = 79`, `h = 9`, four pins). -/
def segwitExample : Fin 9 → Fin 79 := ![0, 10, 20, 30, 70, 71, 72, 73, 74]

set_option maxRecDepth 100000 in
/-- The pool rule accepts `segwitExample`; its pins take the entries `1, 12, 23, 34`. -/
theorem picks_segwitExample :
    picks 79 4 (List.ofFn segwitExample) = some [1, 12, 23, 34] := by decide +kernel

set_option maxRecDepth 100000 in
/-- **A released signature with exactly 120 arrangements exists.** The disclosure of
`segwitExample` has exactly `5! = 120` arrangements, the least possible number. So the
condition "at most 120 arrangements" of `segwit_forgery_88` can be met. (In the paper's samples
about 95% of the candidates have 120 arrangements; that fraction is not proved here.) -/
theorem arrangementCount_segwitExample :
    arrangementCount 79 4 9 (univ.image segwitExample)
      ([1, 12, 23, 34] : List (Fin 79)).toFinset = 120 := by
  have hpk := picks_segwitExample
  have hA := arrangementCount_eq (by norm_num : 4 ≤ 9) _ _ (card_gates_of_picks hpk)
    (disjoint_of_picks hpk)
  -- the only way to fill the pinned positions is the released one
  have hF : fillCount 79 4 (univ.image segwitExample)
      ([1, 12, 23, 34] : List (Fin 79)).toFinset ≤ 1 := by
    have key : ∀ fs : Fin 4 → Fin 79, IsFill 79 4 (univ.image segwitExample)
        ([1, 12, 23, 34] : List (Fin 79)).toFinset fs → fs = ![0, 10, 20, 30] := by
      rintro fs ⟨hinj, hG, tags, htags, hTg⟩
      obtain ⟨rest, hrun⟩ := picks_eq_some_iff.mp htags
      have hlen : tags.length = 4 := by
        rw [length_tags_of_poolRun _ _ _ _ _ hrun]; simp
      have hwin := pin_window (List.ofFn fs) 0 (List.finRange 79) tags rest
        (List.pairwise_lt_finRange 79) (by simp) hrun
      have hw : ∀ j : Fin 4, (fs j : ℕ) + j + 1 ≤ (tags[(j : ℕ)]'(by omega) : ℕ)
          ∧ (tags[(j : ℕ)]'(by omega) : ℕ) ≤ fs j + 3 * j + 1 := by
        intro j
        have := hwin j (fs j) (tags[(j : ℕ)]'(by omega))
          (by rw [List.getElem?_ofFn]; exact dite_eq_left j.2)
          (List.getElem?_eq_getElem (by omega))
        omega
      have hmem : ∀ j : Fin 4,
          tags[(j : ℕ)]'(by omega) ∈ ([1, 12, 23, 34] : List (Fin 79)).toFinset :=
        fun j => hTg _ (List.getElem_mem _)
      have F0 : ∀ g ∈ univ.image segwitExample,
          ∀ t ∈ ([1, 12, 23, 34] : List (Fin 79)).toFinset,
          (g : ℕ) + 0 + 1 ≤ t → (t : ℕ) ≤ g + 3 * 0 + 1 → g = 0 := by decide +kernel
      have F1 : ∀ g ∈ univ.image segwitExample,
          ∀ t ∈ ([1, 12, 23, 34] : List (Fin 79)).toFinset,
          (g : ℕ) + 1 + 1 ≤ t → (t : ℕ) ≤ g + 3 * 1 + 1 → g = 10 ∨ g = 20 ∨ g = 30 := by
        decide +kernel
      have F2 : ∀ g ∈ univ.image segwitExample,
          ∀ t ∈ ([1, 12, 23, 34] : List (Fin 79)).toFinset,
          (g : ℕ) + 2 + 1 ≤ t → (t : ℕ) ≤ g + 3 * 2 + 1 → g = 20 ∨ g = 30 := by decide +kernel
      have F3 : ∀ g ∈ univ.image segwitExample,
          ∀ t ∈ ([1, 12, 23, 34] : List (Fin 79)).toFinset,
          (g : ℕ) + 3 + 1 ≤ t → (t : ℕ) ≤ g + 3 * 3 + 1 → g = 30 := by decide +kernel
      have e0 : fs 0 = 0 := F0 _ (hG 0) _ (hmem 0) (hw 0).1 (hw 0).2
      have e3 : fs 3 = 30 := F3 _ (hG 3) _ (hmem 3) (hw 3).1 (hw 3).2
      have e2 : fs 2 = 20 := by
        rcases F2 _ (hG 2) _ (hmem 2) (hw 2).1 (hw 2).2 with h2 | h2
        · exact h2
        · exact absurd (hinj (h2.trans e3.symm)) (by decide)
      have e1 : fs 1 = 10 := by
        rcases F1 _ (hG 1) _ (hmem 1) (hw 1).1 (hw 1).2 with h1 | h1 | h1
        · exact h1
        · exact absurd (hinj (h1.trans e2.symm)) (by decide)
        · exact absurd (hinj (h1.trans e3.symm)) (by decide)
      funext j
      fin_cases j
      · exact e0
      · exact e1
      · exact e2
      · exact e3
    refine card_le_one.mpr fun a ha b hb => ?_
    rw [key a (mem_filter.mp ha).2, key b (mem_filter.mp hb).2]
  have hge := factorial_le_arrangementCount (by norm_num : 4 ≤ 9) hpk
  have h120 : (9 - 4).factorial = 120 := by decide
  rw [h120] at hA hge
  have : arrangementCount 79 4 9 (univ.image segwitExample)
      ([1, 12, 23, 34] : List (Fin 79)).toFinset ≤ 120 * 1 := by
    rw [hA]; exact Nat.mul_le_mul_left _ hF
  omega

end PQSB
