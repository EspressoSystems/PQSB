/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Exact SegWit PQSB bytecode emitter (byte-for-byte identical to `qsb2/p2wsh_pins.py:script_of`),
post-`OP_CODESEPARATOR` script slices (`segwitCodeAfterSep`), and deterministic witness-stack
layout accessors (`witIdx`, `witB`, `witH`, `witA`, `witT`, `witTag`, `witOrdSig`).
-/
module

public import PQSB.Script.Core

@[expose] public section

namespace PQSB.Script

/-! ### Bytecode segments (matching `qsb2/p2wsh_pins.py:41-72`) -/

/-- Helper concatenating a list of `ByteArray` segments left-to-right. -/
def concatBytes (xs : List ByteArray) : ByteArray :=
  xs.foldl (· ++ ·) ByteArray.empty

theorem concatBytes_nil : concatBytes [] = ByteArray.empty := rfl

theorem concatBytes_foldl_acc (acc : ByteArray) (xs : List ByteArray) :
    xs.foldl (· ++ ·) acc = acc ++ concatBytes xs := by
  induction xs generalizing acc with
  | nil =>
    apply byteArray_eq_of_data_eq
    simp [concatBytes]
  | cons x xs ih =>
    unfold concatBytes
    simp only [List.foldl_cons]
    rw [ih (acc ++ x), ih (ByteArray.empty ++ x)]
    apply byteArray_eq_of_data_eq
    simp

theorem concatBytes_cons (x : ByteArray) (xs : List ByteArray) :
    concatBytes (x :: xs) = x ++ concatBytes xs := by
  unfold concatBytes
  simp only [List.foldl_cons]
  rw [concatBytes_foldl_acc, concatBytes_foldl_acc]
  apply byteArray_eq_of_data_eq
  simp

theorem concatBytes_append (xs ys : List ByteArray) :
    concatBytes (xs ++ ys) = concatBytes xs ++ concatBytes ys := by
  induction xs with
  | nil =>
    apply byteArray_eq_of_data_eq
    simp [concatBytes]
  | cons x xs ih =>
    simp only [List.cons_append, concatBytes_cons, ih]
    apply byteArray_eq_of_data_eq
    simp

/-- Push commitments `C_{N-1}, ..., C_0` so that `C_0` sits at the top of the stack (depth `0`). -/
def segwitPushComs {N : ℕ} (coms : Fin N → ByteArray) : ByteArray :=
  concatBytes ((List.finRange N).reverse.map fun j => encodePush (coms j))

/-- Pool-selection & commitment-verification instructions for position `i` (`0 ≤ i < h`). -/
def segwitPickStep (N p i : ℕ) : ByteArray :=
  let pool := N - i - min i p
  let base := pool + 4 * i
  if i < p then
    let s1 := encodeSmallInt base ++ ByteArray.mk #[OP_PICK, OP_ROLL]
    let s2 := encodeSmallInt (base + 2) ++ ByteArray.mk #[OP_PICK, OP_HASH160, OP_EQUALVERIFY]
    let s3 := encodeSmallInt ((pool - 1) + 4 * i) ++ ByteArray.mk #[OP_ROLL]
    let s4 := if i == 0 then ByteArray.empty else encodeSmallInt i ++ ByteArray.mk #[OP_ADD]
    let s5 := ByteArray.mk #[OP_ROLL] ++ encodeSmallInt ((pool - 1) + 4 * i + 4) ++
              ByteArray.mk #[OP_ROLL, OP_RIPEMD160, OP_EQUALVERIFY]
    s1 ++ s2 ++ s3 ++ s4 ++ s5
  else
    let s1 := encodeSmallInt base ++ ByteArray.mk #[OP_ROLL, OP_ROLL]
    let s2 := encodeSmallInt (base + 1) ++ ByteArray.mk #[OP_PICK, OP_HASH160, OP_EQUALVERIFY]
    s1 ++ s2

/-- Complete pool-selection phase for positions `0 .. h - 1`. -/
def segwitPickPhase (N h p : ℕ) : ByteArray :=
  concatBytes ((List.range h).map (segwitPickStep N p))

/-- Drop the `rem` remaining pool commitments using `rem / 2` `OP_2DROP`s and `rem % 2` `OP_DROP`s. -/
def segwitDropPool (rem : ℕ) : ByteArray :=
  ByteArray.mk (Array.replicate (rem / 2) OP_2DROP ++ Array.replicate (rem % 2) OP_DROP)

/-- Gate `i` instructions strictly before its `OP_CODESEPARATOR`:
checks `(H_i, A_i)` at `code_i`, checks `|T_i| = limit`, and checks `(T_i, B_i)` at `code_i`. -/
def segwitGateBeforeSep (limit : ℕ) : ByteArray :=
  ByteArray.mk #[OP_OVER] ++ encodeSmallInt 3 ++ ByteArray.mk #[OP_PICK, OP_CHECKSIGVERIFY] ++
  encodeSmallInt 3 ++ ByteArray.mk #[OP_PICK, OP_SIZE] ++ encodeSmallInt limit ++
  ByteArray.mk #[OP_EQUALVERIFY, OP_OVER, OP_CHECKSIGVERIFY]

/-- Gate `i` instructions immediately after its `OP_CODESEPARATOR`:
checks `(H_i, B_i)` and `(T_i, A_i)` at `code_{i+1}`. -/
def segwitGateAfterSep : ByteArray :=
  ByteArray.mk #[OP_CHECKSIGVERIFY, OP_CHECKSIGVERIFY]

/-- Complete gate `i` bytecode (`segwitGateBeforeSep ++ OP_CODESEPARATOR ++ segwitGateAfterSep`). -/
def segwitGate (limit : ℕ) : ByteArray :=
  segwitGateBeforeSep limit ++ ByteArray.mk #[OP_CODESEPARATOR] ++ segwitGateAfterSep

/-- Concatenation of gates `i` with `start ≤ i < stop` (clamped at `h`). -/
def segwitGatesRange {h : ℕ} (limits : Fin h → ℕ) (start stop : ℕ) : ByteArray :=
  concatBytes ((List.finRange h).filter (fun i => start ≤ i.val && i.val < stop) |>.map fun i => segwitGate (limits i))

/-- Concatenation of gates `start .. h - 1`. -/
def segwitGatesFrom {h : ℕ} (limits : Fin h → ℕ) (start : ℕ) : ByteArray :=
  segwitGatesRange limits start h

/-- Final ordinary co-signature check `<pub> OP_CHECKSIG`. -/
def segwitOrdTail (pub : ByteArray) : ByteArray :=
  encodePush pub ++ ByteArray.mk #[OP_CHECKSIG]

/-- Prefix of `segwitPinScript` strictly before gate `0` (pushes, picks/pins, and pool drops). -/
def segwitPrefix {N h : ℕ} (coms : Fin N → ByteArray) (p : ℕ) : ByteArray :=
  segwitPushComs coms ++ segwitPickPhase N h p ++ segwitDropPool (N - h - min h p)

/-- Exact SegWit PQSB witness script (byte-for-byte identical to `qsb2/p2wsh_pins.py:script_of`). -/
def segwitPinScript {N h : ℕ} (coms : Fin N → ByteArray) (pub : ByteArray)
    (limits : Fin h → ℕ) (p : ℕ) : ByteArray :=
  segwitPrefix (h := h) coms p ++ segwitGatesFrom limits 0 ++ segwitOrdTail pub

/-! ### Post-`OP_CODESEPARATOR` script slices (`segwitCodeAfterSep`) -/

/-- The exact BIP 143 `scriptCode` slice of `segwitPinScript` after the `k`-th `OP_CODESEPARATOR`:
* `k = 0`: the entire `segwitPinScript` (before gate `0`'s separator).
* `k = i.succ` (`i : Fin h`): the tail immediately following gate `i`'s `OP_CODESEPARATOR`,
  namely `segwitGateAfterSep ++ segwitGatesFrom limits (i + 1) ++ segwitOrdTail pub`. -/
def segwitCodeAfterSep {N h : ℕ} (coms : Fin N → ByteArray) (pub : ByteArray)
    (limits : Fin h → ℕ) (p : ℕ) (k : Fin (h + 1)) : ByteArray :=
  if k.val = 0 then
    segwitPinScript coms pub limits p
  else
    segwitGateAfterSep ++ segwitGatesFrom limits k.val ++ segwitOrdTail pub

theorem segwitCodeAfterSep_zero {N h : ℕ} (coms : Fin N → ByteArray) (pub : ByteArray)
    (limits : Fin h → ℕ) (p : ℕ) :
    segwitCodeAfterSep coms pub limits p 0 = segwitPinScript coms pub limits p := by
  simp [segwitCodeAfterSep]

theorem segwitCodeAfterSep_succ {N h : ℕ} (coms : Fin N → ByteArray) (pub : ByteArray)
    (limits : Fin h → ℕ) (p : ℕ) (i : Fin h) :
    segwitCodeAfterSep coms pub limits p i.succ =
      segwitGateAfterSep ++ segwitGatesFrom limits (i.val + 1) ++ segwitOrdTail pub := by
  simp [segwitCodeAfterSep]

/-- Byte offset of the first byte immediately after the `k`-th `OP_CODESEPARATOR`
(`0` for `k = 0`; end of gate `i`'s `OP_CODESEPARATOR` for `k = i.succ`). -/
def segwitSepOffset {N h : ℕ} (coms : Fin N → ByteArray) (limits : Fin h → ℕ) (p : ℕ)
    (k : Fin (h + 1)) : ℕ :=
  if h0 : k.val = 0 then 0
  else
    let i : Fin h := ⟨k.val - 1, by omega⟩
    (segwitPrefix (h := h) coms p).size +
    (segwitGatesRange limits 0 i.val).size +
    (segwitGateBeforeSep (limits i)).size + 1

theorem finRange_filter_split (h : ℕ) (i : Fin h) :
    (List.finRange h).filter (fun j => decide (0 ≤ j.val) && decide (j.val < h)) =
      (List.finRange h).filter (fun j => decide (0 ≤ j.val) && decide (j.val < i.val)) ++
      [i] ++
      (List.finRange h).filter (fun j => decide (i.val + 1 ≤ j.val) && decide (j.val < h)) := by
  have hfull : (List.finRange h).filter (fun j => decide (0 ≤ j.val) && decide (j.val < h)) = List.finRange h := by
    apply List.filter_eq_self.mpr
    intro j _; simp [j.isLt]
  rw [hfull]
  have htake : (List.finRange h).filter (fun j => decide (0 ≤ j.val) && decide (j.val < i.val)) =
      (List.finRange h).take i.val := by
    have hsub : List.finRange h = (List.finRange h).take i.val ++ (List.finRange h).drop i.val :=
      (List.take_append_drop i.val _).symm
    conv_lhs => rw [hsub]
    rw [List.filter_append]
    have hleft : ((List.finRange h).take i.val).filter (fun j => decide (0 ≤ j.val) && decide (j.val < i.val)) =
        (List.finRange h).take i.val := by
      apply List.filter_eq_self.mpr
      intro j hj
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hj
      simp only [List.length_take, List.length_finRange] at hk
      simp [List.getElem_take, List.getElem_finRange]
      omega
    have hright : ((List.finRange h).drop i.val).filter (fun j => decide (0 ≤ j.val) && decide (j.val < i.val)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro j hj
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hj
      simp [List.getElem_drop, List.getElem_finRange]
    rw [hleft, hright, List.append_nil]
  have hdrop : (List.finRange h).filter (fun j => decide (i.val + 1 ≤ j.val) && decide (j.val < h)) =
      (List.finRange h).drop (i.val + 1) := by
    have hsub : List.finRange h = (List.finRange h).take (i.val + 1) ++ (List.finRange h).drop (i.val + 1) :=
      (List.take_append_drop (i.val + 1) _).symm
    conv_lhs => rw [hsub]
    rw [List.filter_append]
    have hleft : ((List.finRange h).take (i.val + 1)).filter (fun j => decide (i.val + 1 ≤ j.val) && decide (j.val < h)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro j hj
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hj
      simp only [List.length_take, List.length_finRange] at hm
      simp [List.getElem_take, List.getElem_finRange]
      omega
    have hright : ((List.finRange h).drop (i.val + 1)).filter (fun j => decide (i.val + 1 ≤ j.val) && decide (j.val < h)) =
        (List.finRange h).drop (i.val + 1) := by
      apply List.filter_eq_self.mpr
      intro j hj
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hj
      simp only [List.length_drop, List.length_finRange] at hm
      simp [List.getElem_drop, List.getElem_finRange]
      omega
    rw [hleft, hright, List.nil_append]
  rw [htake, hdrop]
  have hget : (List.finRange h)[i.val]'(by simp [i.isLt]) = i := by
    ext; simp
  have hcons : i :: (List.finRange h).drop (i.val + 1) = (List.finRange h).drop i.val := by
    have := List.getElem_cons_drop (as := List.finRange h) (i := i.val) (by simp [i.isLt])
    simpa [hget] using this
  simp only [List.append_assoc, List.singleton_append, hcons, List.take_append_drop]

theorem segwitGatesFrom_split {h : ℕ} (limits : Fin h → ℕ) (i : Fin h) :
    segwitGatesFrom limits 0 =
      segwitGatesRange limits 0 i.val ++ segwitGate (limits i) ++ segwitGatesFrom limits (i.val + 1) := by
  unfold segwitGatesFrom segwitGatesRange
  rw [finRange_filter_split h i, List.map_append, List.map_append, List.map_singleton,
    concatBytes_append, concatBytes_append, concatBytes_cons, concatBytes_nil]
  apply byteArray_eq_of_data_eq
  simp

/-- Extracting `segwitPinScript` starting at `segwitSepOffset ... k` yields `segwitCodeAfterSep ... k`. -/
theorem segwitPinScript_extract_sep {N h : ℕ} (coms : Fin N → ByteArray) (pub : ByteArray)
    (limits : Fin h → ℕ) (p : ℕ) (k : Fin (h + 1)) :
    (segwitPinScript coms pub limits p).extract (segwitSepOffset coms limits p k)
        (segwitPinScript coms pub limits p).size =
      segwitCodeAfterSep coms pub limits p k := by
  by_cases h0 : k.val = 0
  · simp [segwitSepOffset, segwitCodeAfterSep, h0]
  · set i : Fin h := ⟨k.val - 1, by omega⟩
    have hk_eq : i.val + 1 = k.val := by simp [i]; omega
    have hsplit : segwitPinScript coms pub limits p =
        (segwitPrefix (h := h) coms p ++ segwitGatesRange limits 0 i.val ++
          segwitGateBeforeSep (limits i) ++ ByteArray.mk #[OP_CODESEPARATOR]) ++
        (segwitGateAfterSep ++ segwitGatesFrom limits k.val ++ segwitOrdTail pub) := by
      unfold segwitPinScript
      rw [segwitGatesFrom_split limits i, hk_eq]
      unfold segwitGate
      apply byteArray_eq_of_data_eq
      simp
    have hpref_sz :
        (segwitPrefix (h := h) coms p ++ segwitGatesRange limits 0 i.val ++
          segwitGateBeforeSep (limits i) ++ ByteArray.mk #[OP_CODESEPARATOR]).size =
        segwitSepOffset coms limits p k := by
      have hsep1 : (ByteArray.mk #[OP_CODESEPARATOR]).size = 1 := rfl
      simp only [segwitSepOffset, h0, ↓reduceDIte, ByteArray.size_append, hsep1]
      rfl
    rw [segwitCodeAfterSep, ite_eq_right h0, ← hpref_sz]
    conv_lhs => rw [hsplit]
    exact byteArray_extract_suffix_append _ _

/-! ### Deterministic witness-stack layout accessors (top-first `w : List ByteArray`) -/

/-- Starting index of position `i`'s witness group in the top-first witness stack `w`.
Each pinned position `m < p` contributes 6 items `[idx_m, B_m, H_m, A_m, T_m, tag_m]`;
each unpinned position `m ≥ p` contributes 5 items `[idx_m, B_m, H_m, A_m, T_m]`. -/
def witGroupStart (p i : ℕ) : ℕ :=
  5 * i + min i p

/-- Witness pool-index item `idx_i` for position `i : Fin h`. -/
def witIdx (h p : ℕ) (w : List ByteArray) (i : Fin h) : ByteArray :=
  w.getD (witGroupStart p i.val) ByteArray.empty

/-- Witness second public key `B_i` for position `i : Fin h`. -/
def witB (h p : ℕ) (w : List ByteArray) (i : Fin h) : ByteArray :=
  w.getD (witGroupStart p i.val + 1) ByteArray.empty

/-- Witness opening signature `H_i` (i.e. `Σ_i`) for position `i : Fin h`. -/
def witH (h p : ℕ) (w : List ByteArray) (i : Fin h) : ByteArray :=
  w.getD (witGroupStart p i.val + 2) ByteArray.empty

/-- Witness first public key `A_i` for position `i : Fin h`. -/
def witA (h p : ℕ) (w : List ByteArray) (i : Fin h) : ByteArray :=
  w.getD (witGroupStart p i.val + 3) ByteArray.empty

/-- Witness short signature `T_i` for position `i : Fin h`. -/
def witT (h p : ℕ) (w : List ByteArray) (i : Fin h) : ByteArray :=
  w.getD (witGroupStart p i.val + 4) ByteArray.empty

/-- Witness pin tag `tag_j` for pinned position `j : Fin p`. -/
def witTag (_h p : ℕ) (w : List ByteArray) (j : Fin p) : ByteArray :=
  w.getD (witGroupStart p j.val + 5) ByteArray.empty

/-- Witness ordinary co-signature `sig_ord` at the bottom (last index) of `w`. -/
def witOrdSig (w : List ByteArray) : ByteArray :=
  w.getLastD ByteArray.empty

end PQSB.Script
