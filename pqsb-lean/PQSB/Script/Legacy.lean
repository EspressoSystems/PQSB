/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Soundness of the PQSB-legacy script (paper Lemma `lem:impl`, Appendix `app:legacy-conformance`)
over the consensus semantics of `PQSB.Script.Core` and the exact bytecode of
`PQSB.Script.LegacyBytecode`.
-/
module

public import PQSB.Script.LegacyBytecode
public import PQSB.Script.Segwit
public import PQSB.Legacy

@[expose] public section

namespace PQSB.Script

variable {ops : CryptoOps} {ver : SigVersion} {script : ByteArray}

/-! ### Script numbers -/

theorem decodeNumAux_lt (bs : List UInt8) : decodeNumAux bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [decodeNumAux]
  | cons b bs ih =>
    simp only [decodeNumAux, List.length_cons, pow_succ']
    have hb : b.toNat < 256 := b.toNat_lt
    omega

/-- A script number of at most four bytes lies strictly between `-2^31` and `2^31`. -/
theorem decodeNum_bound {b : ByteArray} {m : ℤ} (h : decodeNum b = some m) :
    -(2 ^ 31 : ℤ) < m ∧ m < 2 ^ 31 := by
  unfold decodeNum at h
  by_cases hgt : b.size > 4
  · simp [hgt] at h
  by_cases hz : b.size = 0
  · simp [hz] at h
    subst h
    norm_num
  simp only [hgt, hz, ↓reduceDIte, Option.some.injEq] at h
  set low := (b.extract 0 (b.size - 1)).data.toList with hlow
  set top := (b[b.size - 1]'(by omega) &&& 0x7f).toNat with htop
  have hlowlen : low.length = b.size - 1 := by
    rw [hlow, byteArray_data_toList_length, byteArray_extract_size]
    omega
  have h1 := decodeNumAux_lt low
  rw [hlowlen] at h1
  have htop128 : top < 128 := by
    have hall : ∀ x : UInt8, (x &&& 0x7f).toNat < 128 := by decide
    exact hall _
  have hpow : (256 : ℕ) ^ (b.size - 1) ≤ 256 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmag : decodeNumAux low + top * 256 ^ (b.size - 1) < 2 ^ 31 := by
    have h2 : top * 256 ^ (b.size - 1) ≤ 127 * 256 ^ (b.size - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : (2 : ℕ) ^ 31 = 128 * 256 ^ 3 := by norm_num
    nlinarith
  have key : ∀ M : ℕ, M < 2 ^ 31 → (-(2 ^ 31 : ℤ) < -(M : ℤ) ∧ -(M : ℤ) < 2 ^ 31) ∧
      (-(2 ^ 31 : ℤ) < (M : ℤ) ∧ (M : ℤ) < 2 ^ 31) := by
    intro M hM
    omega
  obtain ⟨k1, k2⟩ := key _ hmag
  split_ifs at h
  · rw [← h]; exact k1
  · rw [← h]; exact k2

theorem decodeNum_encodeNum_negNat {a : ℕ} (ha0 : 0 < a) (ha : a < 2 ^ 31) :
    decodeNum (encodeNum (-(a : Int))) = some (-(a : Int)) := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hne0 : (-(↑(k + 1) : Int)) ≠ 0 := by omega
  have hneg : (-(↑(k + 1) : Int)) < 0 := by omega
  have habs : (-(↑(k + 1) : Int)).natAbs = k + 1 := by omega
  have hne : natToLEBytes (k + 1) ≠ [] := by
    intro h0
    have := (natToLEBytes_nil_iff (k + 1)).mp h0
    omega
  have hrevne : (natToLEBytes (k + 1)).reverse ≠ [] := by simp [hne]
  obtain ⟨last, revInit, hrev⟩ := List.exists_cons_of_ne_nil hrevne
  have hbytes_eq : natToLEBytes (k + 1) = revInit.reverse ++ [last] := by
    have := congrArg List.reverse hrev
    simpa using this
  have hlen_le4 : (natToLEBytes (k + 1)).length ≤ 4 := by
    apply natToLEBytes_length_le_of_lt
    have : (2 : ℕ) ^ 31 < 256 ^ 4 := by norm_num
    omega
  have hdecode_orig :
      decodeNumAux (revInit.reverse) + last.toNat * 256 ^ revInit.length = k + 1 := by
    have h := decodeNumAux_natToLEBytes (k + 1)
    rw [hbytes_eq, decodeNumAux_append] at h
    simp [decodeNumAux] at h
    linarith
  have hlast_high_len : (last &&& 0x80) != 0 → (natToLEBytes (k + 1)).length ≤ 3 := by
    intro hbit
    have hne0' : (last &&& 0x80) ≠ 0 := by
      intro h0; simp [h0] at hbit
    have hlast_ge : 128 ≤ last.toNat := by
      by_contra hlt
      exact hne0' ((uint8_and_0x80_eq_zero_iff last).mpr (by omega))
    by_contra hgt3
    have hlen4 : (natToLEBytes (k + 1)).length = 4 := by omega
    have hrev3 : revInit.length = 3 := by
      rw [hbytes_eq] at hlen4; simp at hlen4; omega
    rw [hrev3] at hdecode_orig
    have : 128 * 256 ^ 3 ≤ last.toNat * 256 ^ 3 := Nat.mul_le_mul_right _ hlast_ge
    have : (2 : ℕ) ^ 31 = 128 * 256 ^ 3 := by norm_num
    omega
  unfold encodeNum
  simp only [beq_iff_eq, hne0, ↓reduceIte, habs, hrev, hneg]
  by_cases hbit : (last &&& 0x80) != 0
  · simp only [hbit, ↓reduceIte]
    have hle3 := hlast_high_len hbit
    set ba := ByteArray.mk (Array.mk (natToLEBytes (k + 1) ++ [0x80]))
    have hsz : ba.size = (natToLEBytes (k + 1)).length + 1 := by
      simp [ba, ByteArray.size]
    unfold decodeNum
    have hnotgt : ¬ (ba.size > 4) := by omega
    have hnotz : ba.size ≠ 0 := by omega
    simp only [hnotgt, hnotz, ↓reduceDIte]
    have hlast0 : ba[ba.size - 1]'(by omega) = 0x80 := by
      rw [byteArray_getElem_eq_toList]
      simp [ba, hsz]
    have hlow : (ba.extract 0 (ba.size - 1)).data.toList = natToLEBytes (k + 1) := by
      rw [byteArray_extract_data_toList, hsz]
      simp [ba]
    rw [hlast0, hlow, decodeNumAux_natToLEBytes]
    simp
  · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
    set ba := ByteArray.mk (Array.mk (revInit.reverse ++ [last ||| 0x80]))
    have hsz : ba.size = revInit.length + 1 := by
      simp [ba, ByteArray.size]
    have hrl : revInit.length + 1 ≤ 4 := by
      rw [hbytes_eq] at hlen_le4; simpa using hlen_le4
    unfold decodeNum
    have hnotgt : ¬ (ba.size > 4) := by omega
    have hnotz : ba.size ≠ 0 := by omega
    simp only [hnotgt, hnotz, ↓reduceDIte]
    have hlast_eq : ba[ba.size - 1]'(by omega) = last ||| 0x80 := by
      rw [byteArray_getElem_eq_toList]
      simp [ba, hsz]
    have hlow : (ba.extract 0 (ba.size - 1)).data.toList = revInit.reverse := by
      rw [byteArray_extract_data_toList, hsz]
      simp [ba]
    have hlast_zero : (last &&& 0x80) = 0 := by simpa using hbit
    have hlast_lt128 : last.toNat < 128 := (uint8_and_0x80_eq_zero_iff last).mp hlast_zero
    have hmask : ((last ||| 0x80) &&& 0x7f).toNat = last.toNat := by
      have hall : ∀ x : UInt8, x.toNat < 128 → ((x ||| 0x80) &&& 0x7f).toNat = x.toNat := by
        decide
      exact hall last hlast_lt128
    have hhigh : ((last ||| 0x80) &&& 0x80 != 0) = true := by
      have hall : ∀ x : UInt8, ((x ||| 0x80) &&& 0x80 != 0) = true := by decide
      exact hall last
    have hrev_len : ba.size - 1 = revInit.length := by omega
    rw [hlast_eq, hlow, hmask, hrev_len]
    simp only [hhigh, ↓reduceIte, hdecode_orig]

/-- Decoding inverts encoding on every script number that fits four bytes. -/
theorem decodeNum_encodeNum_int {v : ℤ} (hlo : -(2 ^ 31 : ℤ) < v) (hhi : v < 2 ^ 31) :
    decodeNum (encodeNum v) = some v := by
  rcases le_or_gt 0 v with h0 | h0
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    exact decodeNum_encodeNum_nat (by exact_mod_cast hhi)
  · obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -v by omega)
    have hv : v = -(a : ℤ) := by omega
    subst hv
    exact decodeNum_encodeNum_negNat (by omega) (by omega)

/-- The nonnegative number that an index item encodes. -/
def natOf (b : ByteArray) : Option ℕ :=
  (decodeNum b).bind fun z => if 0 ≤ z then some z.toNat else none

theorem natOf_of_decode {b : ByteArray} {n : ℕ} (h : decodeNum b = some (n : ℤ)) :
    natOf b = some n := by
  simp [natOf, h]

/-! ### Signatures and public keys -/

theorem parseStrictDER_props {sig : ByteArray} {x : ℕ × ℕ × Fin 256}
    (h : parseStrictDER sig = some x) : 9 ≤ sig.size ∧ byteAt sig 0 = 0x30 := by
  unfold parseStrictDER at h
  dsimp only at h
  by_cases h1 : sig.size < 9 ∨ sig.size > 73
  · rw [ite_eq_left h1] at h; cases h
  rw [ite_eq_right h1] at h
  by_cases h0 : (byteAt sig 0 != 0x30) = true
  · rw [ite_eq_left h0] at h; cases h
  exact ⟨by omega, by simpa using h0⟩

/-- A consensus-valid public key is not a strict-DER signature. -/
theorem parseStrictDER_of_validPubkey {pub : ByteArray} (h : isValidPubkey pub = true) :
    parseStrictDER pub = none := by
  cases hp : parseStrictDER pub with
  | none => rfl
  | some x =>
    obtain ⟨hsz, h30⟩ := parseStrictDER_props hp
    rw [byteAt_eq (by omega)] at h30
    unfold isValidPubkey at h
    by_cases h33 : pub.size = 33
    · simp [h33, h30] at h
    · by_cases h65 : pub.size = 65
      · simp [h65, h30] at h
      · simp [h33, h65] at h

theorem checkSig_true_der {sc sig pub : ByteArray}
    (h : checkSig ops ver sc sig pub = some true) :
    parseStrictDER sig ≠ none ∧ 9 ≤ sig.size ∧ sig.size ≤ 73 ∧ isValidPubkey pub = true ∧
      parseStrictDER pub = none ∧ (pub.size = 33 ∨ pub.size = 65) := by
  obtain ⟨⟨x, hx⟩, hpub⟩ := checkSig_true_parse h
  exact ⟨by rw [hx]; simp, (parseStrictDER_props hx).1, parseStrictDER_size_le hx, hpub,
    parseStrictDER_of_validPubkey hpub, isValidPubkey_size hpub⟩

/-- In a multisig with as many signatures as keys, every signature passes against the key of the
same position. -/
theorem checkMultisigLoop_all {sc : ByteArray} {sigs keys : List ByteArray}
    (hlen : sigs.length = keys.length)
    (h : checkMultisigLoop ops ver sc sigs keys = some true) :
    ∀ i (hi : i < sigs.length),
      checkSig ops ver sc sigs[i] (keys[i]'(hlen ▸ hi)) = some true := by
  induction sigs generalizing keys with
  | nil => intro i hi; simp at hi
  | cons sig sigs ih =>
    rcases keys with _ | ⟨pub, keys⟩
    · simp at hlen
    have hlen' : sigs.length = keys.length := by simpa using hlen
    unfold checkMultisigLoop at h
    simp only [bind, Option.bind] at h
    cases hc : checkSig ops ver sc sig pub with
    | none => simp [hc] at h
    | some ok =>
      simp only [hc] at h
      cases ok with
      | false => simp [hlen'] at h
      | true =>
        simp only [↓reduceIte, hlen', lt_self_iff_false] at h
        intro i hi
        rcases i with _ | i
        · simpa using hc
        · simpa using ih hlen' h i (by simpa using hi)

/-! ### Single instructions -/

theorem step_depth_iff {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    evalStep ops ver script (mkSt S n pc pb) (opItem OP_DEPTH) = some st' ↔
      n + 1 ≤ MAX_OPS ∧ S.length + 1 ≤ MAX_STACK ∧
        st' = mkSt (encodeNum (S.length : ℤ) :: S) (n + 1) (pc + 1) pb := by
  rw [evalStep_op_iff (by decide) (by decide) (by decide)]
  have hex : evalExecOp ops ver script (mkSt S (n + 1) (pc + 1) pb) OP_DEPTH =
      some (mkSt (encodeNum (S.length : ℤ) :: S) (n + 1) (pc + 1) pb) := rfl
  rw [hex]
  constructor
  · rintro ⟨hn, stN, hev, hlen, rfl⟩
    cases hev
    exact ⟨hn, by simpa using hlen, rfl⟩
  · rintro ⟨hn, hlen, rfl⟩
    exact ⟨hn, _, rfl, by simpa using hlen, rfl⟩

theorem step_dup_iff {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    evalStep ops ver script (mkSt S n pc pb) (opItem OP_DUP) = some st' ↔
      ∃ x R, S = x :: R ∧ n + 1 ≤ MAX_OPS ∧ R.length + 2 ≤ MAX_STACK ∧
        st' = mkSt (x :: x :: R) (n + 1) (pc + 1) pb := by
  rw [evalStep_op_iff (by decide) (by decide) (by decide)]
  have hex : evalExecOp ops ver script (mkSt S (n + 1) (pc + 1) pb) OP_DUP =
      match S with
      | x :: rest => some (mkSt (x :: x :: rest) (n + 1) (pc + 1) pb)
      | _ => none := rfl
  rw [hex]
  constructor
  · rintro ⟨hn, stN, hev, hlen, rfl⟩
    rcases S with _ | ⟨x, R⟩ <;> simp at hev
    subst hev
    exact ⟨x, R, rfl, hn, by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩
  · rintro ⟨x, R, rfl, hn, hlen, rfl⟩
    exact ⟨hn, mkSt (x :: x :: R) (n + 1) (pc + 1) pb, rfl,
      by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩

theorem step_2dup_iff {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    evalStep ops ver script (mkSt S n pc pb) (opItem OP_2DUP) = some st' ↔
      ∃ x0 x1 R, S = x0 :: x1 :: R ∧ n + 1 ≤ MAX_OPS ∧ R.length + 4 ≤ MAX_STACK ∧
        st' = mkSt (x0 :: x1 :: x0 :: x1 :: R) (n + 1) (pc + 1) pb := by
  rw [evalStep_op_iff (by decide) (by decide) (by decide)]
  have hex : evalExecOp ops ver script (mkSt S (n + 1) (pc + 1) pb) OP_2DUP =
      match S with
      | x0 :: x1 :: rest => some (mkSt (x0 :: x1 :: x0 :: x1 :: rest) (n + 1) (pc + 1) pb)
      | _ => none := rfl
  rw [hex]
  constructor
  · rintro ⟨hn, stN, hev, hlen, rfl⟩
    rcases S with _ | ⟨x0, _ | ⟨x1, R⟩⟩ <;> simp at hev
    subst hev
    exact ⟨x0, x1, R, rfl, hn,
      by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩
  · rintro ⟨x0, x1, R, rfl, hn, hlen, rfl⟩
    exact ⟨hn, mkSt (x0 :: x1 :: x0 :: x1 :: R) (n + 1) (pc + 1) pb, rfl,
      by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩

theorem step_sha1_iff {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    evalStep ops ver script (mkSt S n pc pb) (opItem OP_SHA1) = some st' ↔
      ∃ x R, S = x :: R ∧ n + 1 ≤ MAX_OPS ∧ R.length + 1 ≤ MAX_STACK ∧
        st' = mkSt (ops.sha1 x :: R) (n + 1) (pc + 1) pb := by
  rw [evalStep_op_iff (by decide) (by decide) (by decide)]
  have hex : evalExecOp ops ver script (mkSt S (n + 1) (pc + 1) pb) OP_SHA1 =
      match S with
      | x :: rest => some (mkSt (ops.sha1 x :: rest) (n + 1) (pc + 1) pb)
      | _ => none := rfl
  rw [hex]
  constructor
  · rintro ⟨hn, stN, hev, hlen, rfl⟩
    rcases S with _ | ⟨x, R⟩ <;> simp at hev
    subst hev
    exact ⟨x, R, rfl, hn, by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩
  · rintro ⟨x, R, rfl, hn, hlen, rfl⟩
    exact ⟨hn, mkSt (ops.sha1 x :: R) (n + 1) (pc + 1) pb, rfl,
      by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩

theorem step_sha256_iff {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    evalStep ops ver script (mkSt S n pc pb) (opItem OP_SHA256) = some st' ↔
      ∃ x R, S = x :: R ∧ n + 1 ≤ MAX_OPS ∧ R.length + 1 ≤ MAX_STACK ∧
        st' = mkSt (ops.sha256 x :: R) (n + 1) (pc + 1) pb := by
  rw [evalStep_op_iff (by decide) (by decide) (by decide)]
  have hex : evalExecOp ops ver script (mkSt S (n + 1) (pc + 1) pb) OP_SHA256 =
      match S with
      | x :: rest => some (mkSt (ops.sha256 x :: rest) (n + 1) (pc + 1) pb)
      | _ => none := rfl
  rw [hex]
  constructor
  · rintro ⟨hn, stN, hev, hlen, rfl⟩
    rcases S with _ | ⟨x, R⟩ <;> simp at hev
    subst hev
    exact ⟨x, R, rfl, hn, by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩
  · rintro ⟨x, R, rfl, hn, hlen, rfl⟩
    exact ⟨hn, mkSt (ops.sha256 x :: R) (n + 1) (pc + 1) pb, rfl,
      by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩

theorem step_min_iff {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    evalStep ops ver script (mkSt S n pc pb) (opItem OP_MIN) = some st' ↔
      ∃ x0 x1 R a b, S = x0 :: x1 :: R ∧ decodeNum x0 = some a ∧ decodeNum x1 = some b ∧
        n + 1 ≤ MAX_OPS ∧ R.length + 1 ≤ MAX_STACK ∧
        st' = mkSt (encodeNum (min b a) :: R) (n + 1) (pc + 1) pb := by
  rw [evalStep_op_iff (by decide) (by decide) (by decide)]
  have hex : evalExecOp ops ver script (mkSt S (n + 1) (pc + 1) pb) OP_MIN =
      match S with
      | x0 :: x1 :: rest => (decodeNum x0).bind fun bn2 => (decodeNum x1).bind fun bn1 =>
          some (mkSt (encodeNum (min bn1 bn2) :: rest) (n + 1) (pc + 1) pb)
      | _ => none := rfl
  rw [hex]
  constructor
  · rintro ⟨hn, stN, hev, hlen, rfl⟩
    rcases S with _ | ⟨x0, _ | ⟨x1, R⟩⟩
    · simp at hev
    · simp at hev
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at hev
    obtain ⟨a, ha, b, hb, rfl⟩ := hev
    exact ⟨x0, x1, R, a, b, rfl, ha, hb, hn,
      by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩
  · rintro ⟨x0, x1, R, a, b, rfl, ha, hb, hn, hlen, rfl⟩
    exact ⟨hn, mkSt (encodeNum (min b a) :: R) (n + 1) (pc + 1) pb, by simp [ha, hb],
      by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩

theorem popN_eq_some {k : ℕ} {s : Stack} {a b : List ByteArray} :
    popN k s = some (a, b) ↔ s = a ++ b ∧ a.length = k := by
  unfold popN
  constructor
  · intro h
    split_ifs at h with hk
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(List.take_append_drop k s).symm, by simp [hk]⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- `OP_CHECKMULTISIGVERIFY`: the key count, the keys, the signature count, the signatures and
the empty dummy item leave the stack, and the sequential check of the signatures passes. -/
theorem step_cmsv_iff {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    evalStep ops ver script (mkSt S n pc pb) (opItem OP_CHECKMULTISIGVERIFY) = some st' ↔
      ∃ nkB keys nsB sigs dummy rest,
        S = nkB :: (keys ++ nsB :: (sigs ++ dummy :: rest)) ∧
        decodeNum nkB = some (keys.length : ℤ) ∧ keys.length ≤ MAX_MULTISIG_KEYS ∧
        decodeNum nsB = some (sigs.length : ℤ) ∧ sigs.length ≤ keys.length ∧ dummy.size = 0 ∧
        checkMultisigLoop ops ver (multisigScriptCode ver script pb sigs) sigs keys = some true ∧
        n + 1 + keys.length ≤ MAX_OPS ∧ rest.length ≤ MAX_STACK ∧
        st' = mkSt rest (n + 1 + keys.length) (pc + 1) pb := by
  rw [evalStep_op_iff (by decide) (by decide) (by decide)]
  have hex : evalExecOp ops ver script (mkSt S (n + 1) (pc + 1) pb) OP_CHECKMULTISIGVERIFY =
      (match S with
      | [] => none
      | nkBytes :: s1 => do
        let nkInt ← decodeNum nkBytes
        if !(0 ≤ nkInt && nkInt ≤ (MAX_MULTISIG_KEYS : Int)) then none
        let nk := nkInt.toNat
        let nOpCount'' := n + 1 + nk
        if nOpCount'' > MAX_OPS then none
        let (keys, s2) ← popN nk s1
        match s2 with
        | [] => none
        | nsBytes :: s3 => do
          let nsInt ← decodeNum nsBytes
          if !(0 ≤ nsInt && nsInt ≤ nkInt) then none
          let ns := nsInt.toNat
          let (sigs, s4) ← popN ns s3
          match s4 with
          | [] => none
          | dummy :: rest => do
            if dummy.size != 0 then none
            let sc := multisigScriptCode ver script pb sigs
            let ok ← checkMultisigLoop ops ver sc sigs keys
            if ok then some (mkSt rest (n + 1 + nk) (pc + 1) pb) else none) := rfl
  rw [hex]
  constructor
  · rintro ⟨hn, stN, hev, hlen, rfl⟩
    rcases S with _ | ⟨nkB, s1⟩
    · simp at hev
    dsimp only [bind, Option.bind, pure] at hev
    cases hnk : decodeNum nkB with
    | none => simp [hnk] at hev
    | some nkInt =>
      simp only [hnk] at hev
      by_cases hc1 : (!(decide (0 ≤ nkInt) && decide (nkInt ≤ (MAX_MULTISIG_KEYS : Int)))) = true
      · simp [hc1] at hev
      simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hev
      by_cases hc2 : n + 1 + nkInt.toNat > MAX_OPS
      · simp [hc2] at hev
      simp only [hc2, ↓reduceIte] at hev
      cases hp1 : popN nkInt.toNat s1 with
      | none => simp [hp1] at hev
      | some ks =>
        obtain ⟨keys, s2⟩ := ks
        simp only [hp1] at hev
        rcases s2 with _ | ⟨nsB, s3⟩
        · simp at hev
        dsimp only at hev
        cases hns : decodeNum nsB with
        | none => simp [hns] at hev
        | some nsInt =>
          simp only [hns] at hev
          by_cases hc3 : (!(decide (0 ≤ nsInt) && decide (nsInt ≤ nkInt))) = true
          · simp [hc3] at hev
          simp only [hc3, Bool.false_eq_true, ↓reduceIte] at hev
          cases hp2 : popN nsInt.toNat s3 with
          | none => simp [hp2] at hev
          | some ss =>
            obtain ⟨sigs, s4⟩ := ss
            simp only [hp2] at hev
            rcases s4 with _ | ⟨dummy, rest⟩
            · simp at hev
            dsimp only at hev
            by_cases hc4 : (dummy.size != 0) = true
            · simp [hc4] at hev
            simp only [hc4, Bool.false_eq_true, ↓reduceIte] at hev
            cases hcm : checkMultisigLoop ops ver (multisigScriptCode ver script pb sigs) sigs
                keys with
            | none => simp [hcm] at hev
            | some ok =>
              simp only [hcm] at hev
              cases ok with
              | false => simp at hev
              | true =>
                simp only [↓reduceIte, Option.some.injEq] at hev
                subst hev
                obtain ⟨rfl, hkl⟩ := popN_eq_some.mp hp1
                obtain ⟨hs3, hsl⟩ := popN_eq_some.mp hp2
                subst hs3
                simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not,
                  not_or, not_not, Bool.not_eq_eq_eq_not, Bool.not_true] at hc1 hc3
                have hc1' : 0 ≤ nkInt ∧ nkInt ≤ (MAX_MULTISIG_KEYS : ℤ) := by
                  simpa [Bool.and_eq_true] using hc1
                have hc3' : 0 ≤ nsInt ∧ nsInt ≤ nkInt := by
                  simpa [Bool.and_eq_true] using hc3
                have hnkv : nkInt = (keys.length : ℤ) := by omega
                have hnsv : nsInt = (sigs.length : ℤ) := by omega
                refine ⟨nkB, keys, nsB, sigs, dummy, rest, rfl, hnkv ▸ hnk, ?_, hnsv ▸ hns,
                  ?_, by simpa using hc4, hcm, ?_, by simpa using hlen, ?_⟩
                · have : (keys.length : ℤ) ≤ (MAX_MULTISIG_KEYS : ℤ) := by omega
                  exact_mod_cast this
                · omega
                · omega
                · rw [hkl]
  · rintro ⟨nkB, keys, nsB, sigs, dummy, rest, rfl, hnk, hk20, hns, hsk, hd, hcm, hn, hlen, rfl⟩
    refine ⟨by omega, mkSt rest (n + 1 + keys.length) (pc + 1) pb, ?_, by simpa using hlen, rfl⟩
    have hp1 : popN keys.length (keys ++ nsB :: (sigs ++ dummy :: rest)) =
        some (keys, nsB :: (sigs ++ dummy :: rest)) := popN_eq_some.mpr ⟨rfl, rfl⟩
    have hp2 : popN sigs.length (sigs ++ dummy :: rest) = some (sigs, dummy :: rest) :=
      popN_eq_some.mpr ⟨rfl, rfl⟩
    have hn' : ¬ (n + 1 + keys.length > MAX_OPS) := by omega
    simp [bind, Option.bind, hnk, hns, hp1, hp2, hn', hcm]
    exact ⟨hk20, hsk, by simpa using hd⟩

/-- Symbolic execution of an explicit instruction list. -/
local macro "run_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" "at" h:ident : tactic =>
  `(tactic| simp only [evalOps_cons, evalOps_nil, Option.bind_eq_some_iff, Option.some.injEq,
    and_assoc, exists_and_left, exists_eq_left, exists_eq_left', exists_swap_and, List.cons.injEq,
    List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ, Nat.cast_inj,
    step_roll_iff, step_pick_iff, step_hash160_iff, step_ripemd160_iff, step_equalverify_iff,
    step_over_iff, step_size_iff, step_codesep_iff, step_checksigverify_iff, step_checksig_iff,
    step_depth_iff, step_dup_iff, step_2dup_iff, step_sha1_iff, step_sha256_iff, step_min_iff,
    $ts,*] at $h:ident)

/-- Acceptance of a legacy script: the consensus size limits hold, the script runs from the
initial stack, and it ends with a true item on top. -/
theorem evalLegacyScript_true_iff {sc : ByteArray} {w : List ByteArray} :
    evalLegacyScript ops sc w = true ↔
      sc.size ≤ MAX_SCRIPT ∧ w.length ≤ MAX_STACK ∧ (∀ b ∈ w, b.size ≤ MAX_PUSH) ∧
      ∃ st top rest, Runs ops .base sc sc (mkSt w 0 0 0) st ∧ st.ifStack = [] ∧
        st.stack = top :: rest ∧ castToBool top = true := by
  have hall : (w.all fun b => decide (b.size ≤ MAX_PUSH)) = true ↔ ∀ b ∈ w, b.size ≤ MAX_PUSH := by
    simp
  constructor
  · intro h
    unfold evalLegacyScript at h
    cases hes : evalScript ops .base sc w with
    | none => simp [hes] at h
    | some stk =>
      rw [hes] at h
      rcases stk with _ | ⟨top, rest⟩
      · simp at h
      simp only at h
      unfold evalScript at hes
      split_ifs at hes with h1 h2 h3
      cases hp : parseScript sc with
      | none => simp [hp] at hes
      | some items =>
        simp only [hp] at hes
        cases hev : evalOps ops .base sc items (mkSt w 0 0 0) with
        | none => simp [hev] at hes
        | some st =>
          simp only [hev] at hes
          split_ifs at hes with h4
          have hstk : st.stack = top :: rest := Option.some.inj hes
          exact ⟨by omega, by omega, hall.mp (by simpa using h3), st, top, rest, ⟨items, hp, hev⟩,
            by simpa using h4, hstk, h⟩
  · rintro ⟨h1, h2, h3, st, top, rest, ⟨items, hp, hev⟩, h4, h5, h6⟩
    have h1' : ¬ (sc.size > MAX_SCRIPT) := by omega
    have h2' : ¬ (w.length > MAX_STACK) := by omega
    have h3' : (w.all fun b => decide (b.size ≤ MAX_PUSH)) = true := hall.mpr h3
    have hev' : evalOps ops .base sc items
        { stack := w, altStack := [], ifStack := [], nOpCount := 0, pc := 0, pbegincodehash := 0 }
        = some st := hev
    simp [evalLegacyScript, evalScript, h1', h2', h3', hp, hev', h4, h5, h6]

/-! ### The blocks of the script on an arbitrary stack -/

theorem exists_split_of_getElem? {α : Type*} {l : List α} {i : ℕ} {x : α} (h : l[i]? = some x) :
    ∃ A R, l = A ++ x :: R ∧ A.length = i := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  refine ⟨l.take i, l.drop (i + 1), ?_, by rw [List.length_take]; omega⟩
  rw [List.getElem_cons_drop, List.take_append_drop]

theorem parse_legHeadA {L : ℕ} (hL : L < 2 ^ 31) :
    parseScript (ByteArray.mk #[OP_DEPTH] ++ encodeSmallInt L ++ ByteArray.mk #[OP_EQUALVERIFY]) =
      some [opItem OP_DEPTH, numItem L, opItem OP_EQUALVERIFY] :=
  parse_append' (parse_append' (parse_ops [OP_DEPTH] (by decide)) (parse_num hL) rfl)
    (parse_ops [OP_EQUALVERIFY] (by decide)) rfl

theorem parses_legHead {params : LegacyParams} (hL : params.expectedStackLen < 2 ^ 31)
    (hpub : params.pub.size ≤ MAX_PUSH) : Parses (legHead params) :=
  ((Parses.append ⟨_, parse_legHeadA hL⟩ (parses_push hpub))).append
    (parses_ops [OP_CHECKSIGVERIFY] (by decide))

/-- The head of the script: the initial stack has the expected number of items and its top item
is a signature under the co-signing key. -/
theorem head_inv {params : LegacyParams} (hL : params.expectedStackLen < 2 ^ 31)
    (hpub : params.pub.size ≤ MAX_PUSH) {S : Stack} (hS : S.length < 2 ^ 31) {n pc pb : ℕ}
    {st' : ExecState} (hrun : Runs ops ver script (legHead params) (mkSt S n pc pb) st') :
    ∃ sig R n', S = sig :: R ∧ S.length = params.expectedStackLen ∧
      checkSig ops ver (singleSigScriptCode ver script pb sig) sig params.pub = some true ∧
      st' = mkSt R n' (pc + (legHead params).size) pb := by
  have hpc := hrun.pc
  unfold legHead at hrun
  have hP1 : Parses (ByteArray.mk #[OP_DEPTH] ++ encodeSmallInt params.expectedStackLen ++
      ByteArray.mk #[OP_EQUALVERIFY]) := ⟨_, parse_legHeadA hL⟩
  have hP2 := parses_push hpub
  have hP3 : Parses (ByteArray.mk #[OP_CHECKSIGVERIFY]) :=
    parses_ops [OP_CHECKSIGVERIFY] (by decide)
  rw [Runs.append_iff (hP1.append hP2) hP3] at hrun
  obtain ⟨st2, h12, h3⟩ := hrun
  rw [Runs.append_iff hP1 hP2] at h12
  obtain ⟨st1, h1, h2⟩ := h12
  rw [runs_iff_of_parse (parse_legHeadA hL)] at h1
  run_simp [step_num_iff hL] at h1
  obtain ⟨-, -, -, -, heq, -, -, rfl⟩ := h1
  rw [runs_push_iff hpub] at h2
  obtain ⟨-, -, rfl⟩ := h2
  rw [runs_iff_of_parse (parse_ops [OP_CHECKSIGVERIFY] (by decide))] at h3
  simp only [List.map_cons, List.map_nil] at h3
  run_simp [true_and] at h3
  obtain ⟨sig, R, rfl, hc, -, -, rfl⟩ := h3
  exact ⟨sig, R, _, rfl, (encodeNum_injective_nat hL hS heq).symm, hc, mkSt_congr rfl hpc⟩

theorem parse_slot0Before {D0 : ℕ} (hD : D0 < 2 ^ 31) :
    parseScript (legSlot0Before D0) = some
      [numItem 3, opItem OP_PICK, opItem OP_OVER, opItem OP_CHECKSIGVERIFY, opItem OP_OVER,
       opItem OP_SIZE, numItem D0, opItem OP_EQUALVERIFY, numItem 3, opItem OP_PICK,
       opItem OP_CHECKSIGVERIFY] := by
  unfold legSlot0Before
  exact parse_append' (parse_append' (parse_append' (parse_append' (parse_append'
    (parse_num (by norm_num))
    (parse_ops [OP_PICK, OP_OVER, OP_CHECKSIGVERIFY, OP_OVER, OP_SIZE] (by decide)) rfl)
    (parse_num hD) rfl)
    (parse_ops [OP_EQUALVERIFY] (by decide)) rfl)
    (parse_num (by norm_num)) rfl)
    (parse_ops [OP_PICK, OP_CHECKSIGVERIFY] (by decide)) rfl

/-- Slot 0 before its `OP_CODESEPARATOR`: `(Σ₀, A₀)` and `(T₀, B₀)` pass, and `|T₀| = D₀`. -/
theorem slot0Before_inv {D0 : ℕ} (hD : D0 < 2 ^ 31) {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (legSlot0Before D0) (mkSt S n pc pb) st') :
    ∃ A T B Sg R n', S = A :: T :: B :: Sg :: R ∧
      checkSig ops ver (singleSigScriptCode ver script pb Sg) Sg A = some true ∧
      T.size = D0 ∧
      checkSig ops ver (singleSigScriptCode ver script pb T) T B = some true ∧
      st' = mkSt (A :: T :: B :: Sg :: R) n' (pc + (legSlot0Before D0).size) pb := by
  have hpc := hrun.pc
  rw [runs_iff_of_parse (parse_slot0Before hD)] at hrun
  have h3 : (3 : ℕ) < 2 ^ 31 := by norm_num
  have hdec3 := decodeNum_encodeNum_nat h3
  run_simp [step_num_iff h3, step_num_iff hD, hdec3] at hrun
  obtain ⟨-, -, Sg, hSg, -, -, A, R0, rfl, -, -, hc1, -, -, T, R1, rfl, -, -, -, -, -, -, hsz, -, -,
    -, -, B, hB, -, -, hc2, -, -, rfl⟩ := hrun
  rcases R1 with _ | ⟨B', _ | ⟨Sg', R⟩⟩
  · simp at hB
  · simp at hSg
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hSg hB
  subst hSg hB
  have hTsz : T.size = D0 := by
    have hle := (checkSig_true_der hc2).2.2.1
    exact (encodeNum_injective_nat hD (by omega) hsz).symm
  exact ⟨A, T, B', Sg', R, _, rfl, hc1, hTsz, hc2, mkSt_congr rfl hpc⟩

/-- Slot 0 after its `OP_CODESEPARATOR`: `(T₀, A₀)` and `(Σ₀, B₀)` pass; `B₀` and `Σ₀` stay. -/
theorem slot0After_inv {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script legSlot0After (mkSt S n pc pb) st') :
    ∃ A T B Sg R n', S = A :: T :: B :: Sg :: R ∧
      checkSig ops ver (singleSigScriptCode ver script pb T) T A = some true ∧
      checkSig ops ver (singleSigScriptCode ver script pb Sg) Sg B = some true ∧
      st' = mkSt (B :: Sg :: R) n' (pc + legSlot0After.size) pb := by
  have hpc := hrun.pc
  have hafter : legSlot0After =
      ByteArray.mk [OP_CHECKSIGVERIFY, OP_2DUP, OP_CHECKSIGVERIFY].toArray := rfl
  rw [hafter, runs_iff_of_parse
    (parse_ops [OP_CHECKSIGVERIFY, OP_2DUP, OP_CHECKSIGVERIFY] (by decide))] at hrun
  simp only [List.map_cons, List.map_nil] at hrun
  run_simp [true_and] at hrun
  obtain ⟨A, T, R0, rfl, hc1, -, -, B, Sg, R, rfl, -, -, hc2, -, -, rfl⟩ := hrun
  exact ⟨A, T, B, Sg, R, _, rfl, hc1, hc2, mkSt_congr rfl hpc⟩

theorem sep_inv {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (ByteArray.mk #[OP_CODESEPARATOR]) (mkSt S n pc pb) st') :
    st' = mkSt S (n + 1) (pc + 1) (pc + 1) := by
  rw [show ByteArray.mk #[OP_CODESEPARATOR] = ByteArray.mk [OP_CODESEPARATOR].toArray from rfl,
    runs_iff_of_parse (parse_ops [OP_CODESEPARATOR] (by decide))] at hrun
  simp only [List.map_cons, List.map_nil] at hrun
  run_simp [true_and] at hrun
  exact hrun.2.2.symm

theorem parse_selectScalar {a c b : ℕ} (ha : a < 2 ^ 31) (hc : c < 2 ^ 31) (hb : b < 2 ^ 31) :
    parseScript (legSelectScalar a c b) = some
      [numItem a, opItem OP_ROLL, numItem c, opItem OP_MIN, opItem OP_ROLL, numItem b,
       opItem OP_PICK, opItem OP_SHA1, opItem OP_EQUALVERIFY] := by
  unfold legSelectScalar
  exact parse_append' (parse_append' (parse_append' (parse_append' (parse_append'
    (parse_num ha) (parse_ops [OP_ROLL] (by decide)) rfl)
    (parse_num hc) rfl)
    (parse_ops [OP_MIN, OP_ROLL] (by decide)) rfl)
    (parse_num hb) rfl)
    (parse_ops [OP_PICK, OP_SHA1, OP_EQUALVERIFY] (by decide)) rfl

/-- A scalar selector on an arbitrary stack: the index item at depth `a` is clamped to `c`, the
item at the clamped depth is removed, and it is the SHA-1 of the item at depth `b - 1`. -/
theorem selectScalar_inv {a c b : ℕ} (ha : a < 2 ^ 31) (hc : c < 2 ^ 31) (hb : b < 2 ^ 31)
    (hb1 : 1 ≤ b) {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (legSelectScalar a c b) (mkSt S n pc pb) st') :
    ∃ y m, ∃ d : ℕ, ∃ X Y n', S[a]? = some y ∧ decodeNum y = some m ∧ min m (c : ℤ) = (d : ℤ) ∧
      (S.eraseIdx a)[d]? = some X ∧ ((S.eraseIdx a).eraseIdx d)[b - 1]? = some Y ∧
      ops.sha1 Y = X ∧
      st' = mkSt ((S.eraseIdx a).eraseIdx d) n' (pc + (legSelectScalar a c b).size) pb := by
  have hpc := hrun.pc
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  rw [runs_iff_of_parse (parse_selectScalar ha hc hb)] at hrun
  have hdeca := decodeNum_encodeNum_nat ha
  have hdecc := decodeNum_encodeNum_nat hc
  have hdecb := decodeNum_encodeNum_nat hb
  run_simp [step_num_iff ha, step_num_iff hc, step_num_iff hb, hdeca, hdecc, hdecb] at hrun
  obtain ⟨-, -, y, hy, -, -, -, -, m, hm, -, -, d, hd, X, hX, -, -, -, -, Y, hY, -, -, -, -, hH,
    -, -, rfl⟩ := hrun
  have hmb := decodeNum_bound hm
  have hmin : decodeNum (encodeNum (min m (c : ℤ))) = some (min m (c : ℤ)) :=
    decodeNum_encodeNum_int (by omega) (by omega)
  rw [hmin] at hd
  exact ⟨y, m, d, X, Y, _, hy, hm, Option.some.inj hd, hX, by simpa using hY, hH,
    mkSt_congr rfl hpc⟩

theorem parse_slotOpen {v : ℕ} (hv : v < 2 ^ 31) :
    parseScript (ByteArray.mk #[OP_0] ++ encodeSmallInt v ++ ByteArray.mk #[OP_PICK]) =
      some [numItem 0, numItem v, opItem OP_PICK] :=
  parse_append' (parse_append' (parse_num (v := 0) (by norm_num)) (parse_num hv) rfl)
    (parse_ops [OP_PICK] (by decide)) rfl

/-- The empty item and a copy of the item at depth `v` are pushed. -/
theorem slotOpen_inv {params : LegacyParams} {j : Fin 3} {v : ℕ}
    (hv : params.zeta j + 3 * params.t j + 3 = v + 1) (hv31 : v + 1 < 2 ^ 31)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (legSlotOpen params j) (mkSt S n pc pb) st') :
    ∃ Sc n', S[v]? = some Sc ∧
      st' = mkSt (Sc :: encodeNum ((0 : ℕ) : ℤ) :: S) n' (pc + (legSlotOpen params j).size) pb := by
  have hpc := hrun.pc
  unfold legSlotOpen at hrun
  rw [hv, runs_iff_of_parse (parse_slotOpen hv31)] at hrun
  have h0 : (0 : ℕ) < 2 ^ 31 := by norm_num
  have hdec := decodeNum_encodeNum_nat hv31
  run_simp [step_num_iff h0, step_num_iff hv31, hdec] at hrun
  obtain ⟨-, -, -, -, Sc, hSc, -, -, rfl⟩ := hrun
  exact ⟨Sc, _, hSc, mkSt_congr rfl hpc⟩

theorem parses_openOps (j : Fin 3) : Parses (legOpenOps j) := by
  fin_cases j
  · exact parses_ops [OP_SHA256, OP_HASH160] (by decide)
  · exact parses_ops [OP_HASH160] (by decide)
  · exact parses_ops [OP_RIPEMD160] (by decide)

/-- The hash opcodes of slot `j` replace the top item by its `legAuxHash`. -/
theorem openOps_inv {j : Fin 3} {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (legOpenOps j) (mkSt S n pc pb) st') :
    ∃ U R n', S = U :: R ∧
      st' = mkSt (legAuxHash ops j U :: R) n' (pc + (legOpenOps j).size) pb := by
  have hpc := hrun.pc
  fin_cases j
  · change Runs ops ver script (ByteArray.mk [OP_SHA256, OP_HASH160].toArray) _ _ at hrun
    rw [runs_iff_of_parse (parse_ops [OP_SHA256, OP_HASH160] (by decide))] at hrun
    simp only [List.map_cons, List.map_nil] at hrun
    run_simp [true_and] at hrun
    obtain ⟨U, R, rfl, -, -, -, -, rfl⟩ := hrun
    exact ⟨U, R, _, rfl, mkSt_congr rfl hpc⟩
  · change Runs ops ver script (ByteArray.mk [OP_HASH160].toArray) _ _ at hrun
    rw [runs_iff_of_parse (parse_ops [OP_HASH160] (by decide))] at hrun
    simp only [List.map_cons, List.map_nil] at hrun
    run_simp [true_and] at hrun
    obtain ⟨U, R, rfl, -, -, rfl⟩ := hrun
    exact ⟨U, R, _, rfl, mkSt_congr rfl hpc⟩
  · change Runs ops ver script (ByteArray.mk [OP_RIPEMD160].toArray) _ _ at hrun
    rw [runs_iff_of_parse (parse_ops [OP_RIPEMD160] (by decide))] at hrun
    simp only [List.map_cons, List.map_nil] at hrun
    run_simp [true_and] at hrun
    obtain ⟨U, R, rfl, -, -, rfl⟩ := hrun
    exact ⟨U, R, _, rfl, mkSt_congr rfl hpc⟩

theorem parse_auxSelA {d o : ℕ} (hd : d < 2 ^ 31) (ho : o < 2 ^ 31) :
    parseScript (encodeSmallInt d ++ ByteArray.mk #[OP_ROLL, OP_DUP, OP_PICK] ++
        encodeSmallInt o ++ ByteArray.mk #[OP_ROLL]) =
      some [numItem d, opItem OP_ROLL, opItem OP_DUP, opItem OP_PICK, numItem o,
        opItem OP_ROLL] :=
  parse_append' (parse_append' (parse_append' (parse_num hd)
    (parse_ops [OP_ROLL, OP_DUP, OP_PICK] (by decide)) rfl) (parse_num ho) rfl)
    (parse_ops [OP_ROLL] (by decide)) rfl

theorem parses_auxSelector {params : LegacyParams} {j : Fin 3} {k : ℕ}
    (hd31 : params.zeta j + params.t j - k < 2 ^ 31)
    (ho31 : params.zeta j + 2 * params.t j - 2 * k + 1 < 2 ^ 31) :
    Parses (legAuxSelector params j k) :=
  (Parses.append ⟨_, parse_auxSelA hd31 ho31⟩ (parses_openOps j)).append
    (parses_ops [OP_EQUALVERIFY, OP_ROLL] (by decide))

/-- An auxiliary selector on an arbitrary stack `S`: the item `y` at depth `d` is read as a
number `nn`, the item `U` at depth `o` hashes to the item above depth `nn`, and the item at
depth `nn` comes to the top. -/
theorem auxSelector_inv {params : LegacyParams} {j : Fin 3} {k d o : ℕ}
    (hd : params.zeta j + params.t j - k = d)
    (ho : params.zeta j + 2 * params.t j - 2 * k + 1 = o + 2)
    (hd31 : d < 2 ^ 31) (ho31 : o + 2 < 2 ^ 31)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (legAuxSelector params j k) (mkSt S n pc pb) st') :
    ∃ y, ∃ nn : ℕ, ∃ X U x n', S[d]? = some y ∧ decodeNum y = some (nn : ℤ) ∧
      (y :: S.eraseIdx d)[nn]? = some X ∧ (S.eraseIdx d)[o]? = some U ∧
      legAuxHash ops j U = X ∧ ((S.eraseIdx d).eraseIdx o)[nn]? = some x ∧
      st' = mkSt (x :: ((S.eraseIdx d).eraseIdx o).eraseIdx nn) n'
        (pc + (legAuxSelector params j k).size) pb := by
  have hpc := hrun.pc
  unfold legAuxSelector at hrun
  rw [hd, ho] at hrun
  have hPA : Parses (encodeSmallInt d ++ ByteArray.mk #[OP_ROLL, OP_DUP, OP_PICK] ++
      encodeSmallInt (o + 2) ++ ByteArray.mk #[OP_ROLL]) := ⟨_, parse_auxSelA hd31 ho31⟩
  have hPB : Parses (ByteArray.mk #[OP_EQUALVERIFY, OP_ROLL]) :=
    parses_ops [OP_EQUALVERIFY, OP_ROLL] (by decide)
  rw [Runs.append_iff (hPA.append (parses_openOps j)) hPB] at hrun
  obtain ⟨st2, h12, h3⟩ := hrun
  rw [Runs.append_iff hPA (parses_openOps j)] at h12
  obtain ⟨st1, h1, h2⟩ := h12
  rw [runs_iff_of_parse (parse_auxSelA hd31 ho31)] at h1
  have hdecd := decodeNum_encodeNum_nat hd31
  have hdeco := decodeNum_encodeNum_nat ho31
  run_simp [step_num_iff hd31, step_num_iff ho31, hdecd, hdeco] at h1
  obtain ⟨-, -, y, hy, -, -, -, -, nn, hnn, X, hX, -, -, -, -, U, hU, -, -, rfl⟩ := h1
  obtain ⟨U', R', n1, hUR, rfl⟩ := openOps_inv h2
  obtain ⟨rfl, rfl⟩ := List.cons.inj hUR
  rw [show ByteArray.mk #[OP_EQUALVERIFY, OP_ROLL] =
      ByteArray.mk [OP_EQUALVERIFY, OP_ROLL].toArray from rfl,
    runs_iff_of_parse (parse_ops [OP_EQUALVERIFY, OP_ROLL] (by decide))] at h3
  simp only [List.map_cons, List.map_nil] at h3
  run_simp [true_and] at h3
  obtain ⟨hH, -, -, nn2, hnn2, x, hx, -, -, rfl⟩ := h3
  have hnn' : nn2 = nn := by
    rw [hnn] at hnn2
    exact_mod_cast (Option.some.inj hnn2).symm
  subst hnn'
  exact ⟨y, nn2, X, U, x, _, hy, hnn, hX, hU, hH, hx, mkSt_congr rfl hpc⟩

theorem parses_pubRolls {depth : ℕ} (hd : depth < 2 ^ 31) (t : ℕ) :
    Parses (legPubRolls depth t) := by
  apply parses_concatBytes
  intro s hs
  rw [List.eq_of_mem_replicate hs]
  exact (parses_num hd).append (parses_ops [OP_ROLL] (by decide))

/-- The `t` fixed fetches move the `t` items below the `lo` items `P` to the top, in order. -/
theorem pubRolls_inv {depth lo : ℕ} (hd : depth < 2 ^ 31) :
    ∀ (t : ℕ) {H P D : Stack} {n pc pb : ℕ} {st' : ExecState},
      P.length = lo → H.length + lo + t = depth + 1 →
      Runs ops ver script (legPubRolls depth t) (mkSt (H ++ (P ++ D)) n pc pb) st' →
      ∃ Q R n' pc', D = Q ++ R ∧ Q.length = t ∧ st' = mkSt (Q ++ (H ++ (P ++ R))) n' pc' pb := by
  intro t
  induction t with
  | zero =>
    intro H P D n pc pb st' _ _ hrun
    rw [show legPubRolls depth 0 = ByteArray.empty from rfl, runs_empty_iff] at hrun
    exact ⟨[], D, n, pc, rfl, rfl, by simpa using hrun⟩
  | succ t ih =>
    intro H P D n pc pb st' hP hH hrun
    have hP1 : Parses (encodeSmallInt depth ++ ByteArray.mk #[OP_ROLL]) :=
      (parses_num hd).append (parses_ops [OP_ROLL] (by decide))
    rw [show legPubRolls depth (t + 1) =
        (encodeSmallInt depth ++ ByteArray.mk #[OP_ROLL]) ++ legPubRolls depth t by
      unfold legPubRolls
      rw [List.replicate_succ, concatBytes_cons],
      Runs.append_iff hP1 (parses_pubRolls hd t)] at hrun
    obtain ⟨st1, h1, h2⟩ := hrun
    rw [runs_iff_of_parse (parse_append' (parse_num hd) (parse_ops [OP_ROLL] (by decide)) rfl)]
      at h1
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at h1
    have hdec := decodeNum_encodeNum_nat hd
    run_simp [step_num_iff hd, hdec] at h1
    obtain ⟨-, -, x, hx, -, -, rfl⟩ := h1
    rw [getElem?_app3 (j := t) (by omega)] at hx
    obtain ⟨A, R, rfl, hA⟩ := exists_split_of_getElem? hx
    rw [eraseIdx_app3 (j := t) (by omega),
      show (A ++ x :: R).eraseIdx t = A ++ R by
        rw [eraseIdx_append_at (j := 0) (by omega)]; rfl] at h2
    obtain ⟨Q, R', n', pc', hQR, hQ, rfl⟩ :=
      ih (H := x :: H) hP (by simp only [List.length_cons]; omega) h2
    obtain ⟨rfl, rfl⟩ := List.append_inj hQR (by omega)
    exact ⟨A ++ [x], R, n', pc', by simp, by simp [hA], by simp⟩

theorem parse_multisigA {pT D t2 pA : ℕ} (h1 : pT < 2 ^ 31) (h2 : D < 2 ^ 31) (h3 : t2 < 2 ^ 31)
    (h4 : pA < 2 ^ 31) :
    parseScript (encodeSmallInt pT ++ ByteArray.mk #[OP_PICK, OP_SIZE] ++ encodeSmallInt D ++
        ByteArray.mk #[OP_EQUALVERIFY] ++ encodeSmallInt t2 ++ encodeSmallInt pA ++
        ByteArray.mk #[OP_PICK]) =
      some [numItem pT, opItem OP_PICK, opItem OP_SIZE, numItem D, opItem OP_EQUALVERIFY,
        numItem t2, numItem pA, opItem OP_PICK] :=
  parse_append' (parse_append' (parse_append' (parse_append' (parse_append' (parse_append'
    (parse_num h1) (parse_ops [OP_PICK, OP_SIZE] (by decide)) rfl) (parse_num h2) rfl)
    (parse_ops [OP_EQUALVERIFY] (by decide)) rfl) (parse_num h3) rfl) (parse_num h4) rfl)
    (parse_ops [OP_PICK] (by decide)) rfl

theorem parse_multisigC {t2 pA : ℕ} (h3 : t2 < 2 ^ 31) (h4 : pA < 2 ^ 31) :
    parseScript (encodeSmallInt pA ++ ByteArray.mk #[OP_PICK] ++ encodeSmallInt t2 ++
        ByteArray.mk #[OP_CHECKMULTISIGVERIFY]) =
      some [numItem pA, opItem OP_PICK, numItem t2, opItem OP_CHECKMULTISIGVERIFY] :=
  parse_append' (parse_append' (parse_append' (parse_num h4) (parse_ops [OP_PICK] (by decide))
    rfl) (parse_num h3) rfl) (parse_ops [OP_CHECKMULTISIGVERIFY] (by decide)) rfl

theorem legMultisig_eq (params : LegacyParams) (j : Fin 3) :
    legMultisig params j =
      (encodeSmallInt (params.zeta j + params.t j + 3) ++ ByteArray.mk #[OP_PICK, OP_SIZE] ++
        encodeSmallInt (params.D j.succ) ++ ByteArray.mk #[OP_EQUALVERIFY] ++
        encodeSmallInt (params.t j + 2) ++ encodeSmallInt (params.zeta j + params.t j + 4) ++
        ByteArray.mk #[OP_PICK]) ++
      (legPubRolls (params.zeta j + params.t j + 3) (params.t j) ++
        (encodeSmallInt (params.zeta j + params.t j + 4) ++ ByteArray.mk #[OP_PICK] ++
          encodeSmallInt (params.t j + 2) ++ ByteArray.mk #[OP_CHECKMULTISIGVERIFY])) := by
  unfold legMultisig
  apply byteArray_eq_of_data_eq
  simp

theorem parses_multisig {params : LegacyParams} {j : Fin 3}
    (hsmall : params.zeta j + params.t j + 4 < 2 ^ 31) (hD : params.D j.succ < 2 ^ 31) :
    Parses (legMultisig params j) := by
  rw [legMultisig_eq]
  exact Parses.append ⟨_, parse_multisigA (by omega) hD (by omega) hsmall⟩
    ((parses_pubRolls (by omega) _).append ⟨_, parse_multisigC (by omega) hsmall⟩)

/-- The multisig of slot `j` on an arbitrary stack `S`: `Tc` and `Ac` are copies of the items at
depths `lo + t + 2` and `lo + t + 1`, the `t` items `Q` below the first `lo` items `P` and the
item `Bc` below them are the keys, and the signatures and the empty dummy item are on top of
`Tc :: P`. -/
theorem multisig_inv {params : LegacyParams} {j : Fin 3} {lo : ℕ}
    (hlo : params.zeta j + 1 = lo) (hsmall : lo + params.t j + 3 < 2 ^ 31)
    (hD : params.D j.succ < 2 ^ 31)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (legMultisig params j) (mkSt S n pc pb) st') :
    ∃ Tc Ac P Q Bc R sigs dummy rest n',
      S[lo + params.t j + 2]? = some Tc ∧
      encodeNum (params.D j.succ : ℤ) = encodeNum (Tc.size : ℤ) ∧
      S[lo + params.t j + 1]? = some Ac ∧
      S = P ++ (Q ++ Bc :: R) ∧ P.length = lo ∧ Q.length = params.t j ∧
      Tc :: (P ++ Bc :: R) = sigs ++ dummy :: rest ∧ sigs.length = params.t j + 2 ∧
      dummy.size = 0 ∧
      checkMultisigLoop ops ver (multisigScriptCode ver script pb sigs) sigs
        (Bc :: (Q ++ [Ac])) = some true ∧
      st' = mkSt rest n' (pc + (legMultisig params j).size) pb := by
  have hpc := hrun.pc
  have e1 : params.zeta j + params.t j + 3 = lo + params.t j + 2 := by omega
  have e2 : params.zeta j + params.t j + 4 = lo + params.t j + 3 := by omega
  rw [legMultisig_eq, e1, e2] at hrun
  have hT31 : lo + params.t j + 2 < 2 ^ 31 := by omega
  have ht31 : params.t j + 2 < 2 ^ 31 := by omega
  have hPA : Parses _ := ⟨_, parse_multisigA hT31 hD ht31 hsmall⟩
  have hPB := parses_pubRolls hT31 (params.t j)
  have hPC : Parses _ := ⟨_, parse_multisigC ht31 hsmall⟩
  rw [Runs.append_iff hPA (hPB.append hPC)] at hrun
  obtain ⟨st1, h1, h23⟩ := hrun
  rw [Runs.append_iff hPB hPC] at h23
  obtain ⟨st2, h2, h3⟩ := h23
  rw [runs_iff_of_parse (parse_multisigA hT31 hD ht31 hsmall)] at h1
  have hdT := decodeNum_encodeNum_nat hT31
  have hdt := decodeNum_encodeNum_nat ht31
  have hdA := decodeNum_encodeNum_nat hsmall
  run_simp [step_num_iff hT31, step_num_iff hD, step_num_iff ht31, step_num_iff hsmall, hdT, hdt,
    hdA] at h1
  obtain ⟨-, -, Tc, hTc, -, -, -, -, -, -, hsz, -, -, -, -, -, -, Ac, hAc, -, -, rfl⟩ := h1
  have hlen : lo + params.t j + 1 < S.length := (List.getElem?_eq_some_iff.mp hAc).1
  have hS : S = S.take lo ++ S.drop lo := (List.take_append_drop lo S).symm
  have hPl : (S.take lo).length = lo := by rw [List.length_take]; omega
  rw [hS] at h2
  obtain ⟨Q, R0, n2, pc2, hD0, hQ, rfl⟩ :=
    pubRolls_inv (H := [Ac, encodeNum ((params.t j + 2 : ℕ) : ℤ), Tc]) hT31 (params.t j) hPl
      (by simp only [List.length_cons, List.length_nil]; omega) h2
  rw [runs_iff_of_parse (parse_multisigC ht31 hsmall)] at h3
  run_simp [step_num_iff ht31, step_num_iff hsmall, hdt, hdA] at h3
  obtain ⟨-, -, Bc, hBc, -, -, -, -, a, hstep, rfl⟩ := h3
  rw [getElem?_append_at (j := lo + 3) (by omega),
    getElem?_app3 (A := [Ac, encodeNum ((params.t j + 2 : ℕ) : ℤ), Tc]) (j := 0)
      (by simp only [List.length_cons, List.length_nil]; omega)] at hBc
  rcases R0 with _ | ⟨Bc', R⟩
  · simp at hBc
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hBc
  subst hBc
  rw [step_cmsv_iff] at hstep
  obtain ⟨nkB, keys, nsB, sigs, dummy, rest, hsplit, hnk, -, hns, -, hd0, hcm, -, -, rfl⟩ := hstep
  obtain ⟨rfl, hsp1⟩ := List.cons.inj hsplit
  have hkl : keys.length = params.t j + 2 := by
    rw [hdt] at hnk
    exact_mod_cast (Option.some.inj hnk).symm
  have hsplit' : (Bc' :: (Q ++ [Ac])) ++
      (encodeNum ((params.t j + 2 : ℕ) : ℤ) :: Tc :: (List.take lo S ++ Bc' :: R)) =
      keys ++ nsB :: (sigs ++ dummy :: rest) := by
    rw [← hsp1]
    simp
  have hkl' : (Bc' :: (Q ++ [Ac])).length = keys.length := by
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega
  obtain ⟨rfl, hsplit2⟩ := List.append_inj hsplit' hkl'
  obtain ⟨rfl, hsplit3⟩ := List.cons.inj hsplit2
  have hsl : sigs.length = params.t j + 2 := by
    rw [hdt] at hns
    exact_mod_cast (Option.some.inj hns).symm
  exact ⟨Tc, Ac, List.take lo S, Q, Bc', R, sigs, dummy, rest, _, hTc, hsz, hAc,
    hS.trans (by rw [hD0]), hPl, hQ, hsplit3, hsl, hd0, hcm, mkSt_congr rfl hpc⟩

theorem parse_lateBody {params : LegacyParams} {j : Fin 3} {c0 : ℕ}
    (hc : params.poolLen 3 = c0) (h31 : c0 + 5 < 2 ^ 31) :
    parseScript (legLateBody params j) = some
      [numItem (c0 + 4), opItem OP_ROLL, numItem (c0 + 4), opItem OP_ROLL, numItem (c0 + 5),
       opItem OP_ROLL, numItem (c0 + 5), opItem OP_ROLL, opItem OP_CHECKSIGVERIFY,
       opItem (if j = 2 then OP_CHECKSIG else OP_CHECKSIGVERIFY)] := by
  unfold legLateBody
  rw [hc]
  refine parse_append' (parse_append' (parse_append' (parse_append' (parse_append'
    (parse_append' (parse_append' (parse_append' (parse_num (by omega))
    (parse_ops [OP_ROLL] (by decide)) rfl)
    (parse_num (by omega)) rfl) (parse_ops [OP_ROLL] (by decide)) rfl)
    (parse_num (by omega)) rfl) (parse_ops [OP_ROLL] (by decide)) rfl)
    (parse_num (by omega)) rfl) (parse_ops [OP_ROLL] (by decide)) rfl)
    (parse_ops [OP_CHECKSIGVERIFY, if j = 2 then OP_CHECKSIG else OP_CHECKSIGVERIFY] ?_) rfl
  intro o ho
  by_cases hj : j = 2 <;> simp [hj] at ho <;> rcases ho with rfl | rfl <;> decide

/-- The deferred checks of a slot: below the `c0` items `P` and two retained items lie
`B, A, T, Σ`; the checks `(Σ, B)` and `(T, A)` run and the four items leave the stack. -/
theorem lateBody_inv {params : LegacyParams} {j : Fin 3} {c0 : ℕ}
    (hc : params.poolLen 3 = c0) (h31 : c0 + 5 < 2 ^ 31)
    {P R : List ByteArray} {a b Bx Ax Tx Sx : ByteArray} (hP : P.length = c0)
    {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (legLateBody params j)
      (mkSt (P ++ a :: b :: Bx :: Ax :: Tx :: Sx :: R) n pc pb) st') :
    checkSig ops ver (singleSigScriptCode ver script pb Sx) Sx Bx = some true ∧
    ∃ ok n', checkSig ops ver (singleSigScriptCode ver script pb Tx) Tx Ax = some ok ∧
      (j ≠ 2 → ok = true) ∧
      st' = mkSt ((if j = 2 then [boolBytes ok] else []) ++ (P ++ a :: b :: R)) n'
        (pc + (legLateBody params j).size) pb := by
  have hpc := hrun.pc
  rw [runs_iff_of_parse (parse_lateBody hc h31)] at hrun
  have h4 : c0 + 4 < 2 ^ 31 := by omega
  have hd4 := decodeNum_encodeNum_nat h4
  have hd5 := decodeNum_encodeNum_nat h31
  have g1 : (P ++ a :: b :: Bx :: Ax :: Tx :: Sx :: R)[c0 + 4]? = some Tx := by
    rw [getElem?_append_at (j := 4) (by omega)]; rfl
  have e1 : (P ++ a :: b :: Bx :: Ax :: Tx :: Sx :: R).eraseIdx (c0 + 4) =
      P ++ a :: b :: Bx :: Ax :: Sx :: R := by
    rw [eraseIdx_append_at (j := 4) (by omega)]; rfl
  have g2 : (P ++ a :: b :: Bx :: Ax :: Sx :: R)[c0 + 3]? = some Ax := by
    rw [getElem?_append_at (j := 3) (by omega)]; rfl
  have e2 : (P ++ a :: b :: Bx :: Ax :: Sx :: R).eraseIdx (c0 + 3) =
      P ++ a :: b :: Bx :: Sx :: R := by
    rw [eraseIdx_append_at (j := 3) (by omega)]; rfl
  have g3 : (P ++ a :: b :: Bx :: Sx :: R)[c0 + 3]? = some Sx := by
    rw [getElem?_append_at (j := 3) (by omega)]; rfl
  have e3 : (P ++ a :: b :: Bx :: Sx :: R).eraseIdx (c0 + 3) = P ++ a :: b :: Bx :: R := by
    rw [eraseIdx_append_at (j := 3) (by omega)]; rfl
  have g4 : (P ++ a :: b :: Bx :: R)[c0 + 2]? = some Bx := by
    rw [getElem?_append_at (j := 2) (by omega)]; rfl
  have e4 : (P ++ a :: b :: Bx :: R).eraseIdx (c0 + 2) = P ++ a :: b :: R := by
    rw [eraseIdx_append_at (j := 2) (by omega)]; rfl
  by_cases hj : j = 2
  · simp only [hj, ↓reduceIte] at hrun ⊢
    rw [hj] at hpc
    run_simp [step_num_iff h4, step_num_iff h31, hd4, hd5, g1, e1, g2, e2, g3, e3, g4, e4]
      at hrun
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hc1, -, -, ok, hc2, -, -, rfl⟩ := hrun
    exact ⟨hc1, ok, _, hc2, fun h => absurd rfl h, mkSt_congr rfl hpc⟩
  · simp only [hj, ↓reduceIte] at hrun ⊢
    run_simp [step_num_iff h4, step_num_iff h31, hd4, hd5, g1, e1, g2, e2, g3, e3, g4, e4]
      at hrun
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hc1, -, -, hc2, -, -, rfl⟩ := hrun
    exact ⟨hc1, true, _, hc2, fun _ => rfl, mkSt_congr rfl hpc⟩

/-! ## The pool of script literals and the extractor -/

/-- A scalar commitment of the script: its list and its position in the list. -/
structure ScalarEntry (params : LegacyParams) where
  slot : Fin 4
  idx : Fin (params.Ns slot)
deriving DecidableEq

/-- The commitment bytes of a scalar entry. -/
def LegacyParams.scalarComAt (params : LegacyParams) (s : ScalarEntry params) : ByteArray :=
  params.scalarCom s.slot s.idx

/-- The items that the script pushes for its selections: auxiliary commitments, dummy signatures,
the floor, and scalar commitments. -/
inductive PoolItem (params : LegacyParams) where
  | com (e : Fin params.K)
  | dum (e : Fin params.K)
  | floor
  | scal (s : ScalarEntry params)

/-- The bytes of a pool item. -/
def PoolItem.bytes {params : LegacyParams} : PoolItem params → ByteArray
  | .com e => params.auxCom e
  | .dum e => params.dummySig e
  | .floor => legFloor
  | .scal s => params.scalarComAt s

/-- Scalar list `i`, entry `0` first. -/
def scalList (params : LegacyParams) (i : Fin 4) : List (PoolItem params) :=
  (List.finRange (params.Ns i)).map fun x => .scal ⟨i, x⟩

/-- The auxiliary list: each commitment directly above its dummy signature. -/
def auxList (params : LegacyParams) : List (PoolItem params) :=
  (List.finRange params.K).flatMap fun e => [.com e, .dum e]

/-- The pool after slot 0 took entry `q0` of its list: auxiliary list, floor, lists 1, 2, 3, and
the rest of list 0. -/
def legStartPool (params : LegacyParams) (q0 : ℕ) : List (PoolItem params) :=
  auxList params ++ (.floor :: (scalList params 1 ++ (scalList params 2 ++
    (scalList params 3 ++ (scalList params 0).eraseIdx q0))))

/-- Every dummy signature of the pool lies directly below its commitment. -/
def PoolPairs {params : LegacyParams} (pool : List (PoolItem params)) : Prop :=
  ∀ p e, pool[p]? = some (.dum e) → ∃ p', p = p' + 1 ∧ pool[p']? = some (.com e)

theorem PoolPairs.eraseIdx {params : LegacyParams} {pool : List (PoolItem params)}
    (h : PoolPairs pool) {q : ℕ} (hq : ∀ e, pool[q]? ≠ some (.com e)) :
    PoolPairs (pool.eraseIdx q) := by
  intro p e hp
  rw [List.getElem?_eraseIdx] at hp
  by_cases hpq : p < q
  · rw [ite_eq_left hpq] at hp
    obtain ⟨p', rfl, hp'⟩ := h p e hp
    exact ⟨p', rfl, by rw [List.getElem?_eraseIdx, ite_eq_left (by omega)]; exact hp'⟩
  · rw [ite_eq_right hpq] at hp
    obtain ⟨p', hpp, hp'⟩ := h (p + 1) e hp
    obtain rfl : p' = p := by omega
    have hne : p' ≠ q := fun hpq' => hq e (hpq' ▸ hp')
    obtain ⟨p0, rfl⟩ : ∃ p0, p' = p0 + 1 := ⟨p' - 1, by omega⟩
    exact ⟨p0, rfl, by rw [List.getElem?_eraseIdx, ite_eq_right (by omega)]; exact hp'⟩

theorem poolPairs_flatMap {params : LegacyParams} (l : List (Fin params.K)) :
    PoolPairs (l.flatMap fun e => [PoolItem.com e, PoolItem.dum e]) := by
  induction l with
  | nil => intro p e hp; simp at hp
  | cons a l ih =>
    intro p e hp
    rw [List.flatMap_cons] at hp ⊢
    rcases p with _ | _ | p
    · simp at hp
    · simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.some.injEq, PoolItem.dum.injEq] at hp
      subst hp
      exact ⟨0, rfl, rfl⟩
    · simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ] at hp
      obtain ⟨p', rfl, hp'⟩ := ih p e hp
      exact ⟨p' + 2, rfl, by simpa using hp'⟩

theorem PoolPairs.append {params : LegacyParams} {A B : List (PoolItem params)}
    (hA : PoolPairs A) (hB : ∀ e, PoolItem.dum e ∉ B) : PoolPairs (A ++ B) := by
  intro p e hp
  by_cases hpA : p < A.length
  · rw [List.getElem?_append_left hpA] at hp
    obtain ⟨p', rfl, hp'⟩ := hA p e hp
    exact ⟨p', rfl, by rw [List.getElem?_append_left (by omega)]; exact hp'⟩
  · rw [List.getElem?_append_right (by omega)] at hp
    exact absurd (List.mem_of_getElem? hp) (hB e)

theorem mem_auxList {params : LegacyParams} {x : PoolItem params} :
    x ∈ auxList params ↔ ∃ e, x = .com e ∨ x = .dum e := by
  simp [auxList]

theorem mem_scalList {params : LegacyParams} {i : Fin 4} {x : PoolItem params} :
    x ∈ scalList params i ↔ ∃ k, x = .scal ⟨i, k⟩ := by
  simp [scalList, eq_comm]

theorem length_auxList (params : LegacyParams) : (auxList params).length = 2 * params.K := by
  simp [auxList, List.length_flatMap, Nat.mul_comm]

theorem length_scalList (params : LegacyParams) (i : Fin 4) :
    (scalList params i).length = params.Ns i := by
  simp [scalList]

theorem poolPairs_startPool (params : LegacyParams) (q0 : ℕ) :
    PoolPairs (legStartPool params q0) := by
  refine PoolPairs.append (poolPairs_flatMap _) ?_
  intro e he
  simp only [List.mem_cons, List.mem_append, mem_scalList, reduceCtorEq, false_or] at he
  rcases he with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩ | he
  · cases hk
  · cases hk
  · cases hk
  · obtain ⟨k, hk⟩ := mem_scalList.mp ((List.eraseIdx_sublist _ _).subset he)
    cases hk

theorem perm_cons_eraseIdx {α : Type*} {l : List α} {q : ℕ} {x : α} (h : l[q]? = some x) :
    (x :: l.eraseIdx q).Perm l := by
  obtain ⟨A, R, rfl, hA⟩ := exists_split_of_getElem? h
  rw [eraseIdx_append_at (j := 0) (by omega)]
  exact List.perm_middle.symm

theorem sublist_getElem? {α : Type*} {l₁ l₂ : List α} (h : l₁.Sublist l₂) :
    ∀ {i : ℕ} {x : α}, l₁[i]? = some x →
      ∃ i', i' ≤ i + (l₂.length - l₁.length) ∧ l₂[i']? = some x := by
  induction h with
  | slnil => intro i x hx; simp at hx
  | @cons l₁ l₂ a h ih =>
    intro i x hx
    obtain ⟨i', hi', hx'⟩ := ih hx
    have := h.length_le
    exact ⟨i' + 1, by simp only [List.length_cons]; omega, by simpa using hx'⟩
  | @cons_cons l₁ l₂ a h ih =>
    intro i x hx
    rcases i with _ | i
    · exact ⟨0, by omega, by simpa using hx⟩
    · obtain ⟨i', hi', hx'⟩ := ih (by simpa using hx)
      exact ⟨i' + 1, by simp only [List.length_cons]; omega, by simpa using hx'⟩

/-- The auxiliary selections of a slot, as the script performs them: selector `k` reads its list
index `n`, and the item at depth `n`, below the `k` collected signatures, the scalar signature
and the empty item, must be a dummy signature of the pool. -/
def auxSel {params : LegacyParams} (idx : ℕ → Option ℕ) (P : List (PoolItem params)) :
    ℕ → Option (List (Fin params.K) × List (PoolItem params))
  | 0 => some ([], P)
  | k + 1 =>
    (auxSel idx P k).bind fun r =>
      (idx k).bind fun n =>
        if k + 2 ≤ n then
          match r.2[n - (k + 2)]? with
          | some (.dum e) => some (r.1 ++ [e], r.2.eraseIdx (n - (k + 2)))
          | _ => none
        else none

theorem auxSel_succ {params : LegacyParams} {idx : ℕ → Option ℕ} {P : List (PoolItem params)}
    {k n : ℕ} {es : List (Fin params.K)} {pl : List (PoolItem params)} {e : Fin params.K}
    (h : auxSel idx P k = some (es, pl)) (hn : idx k = some n) (hk : k + 2 ≤ n)
    (he : pl[n - (k + 2)]? = some (.dum e)) :
    auxSel idx P (k + 1) = some (es ++ [e], pl.eraseIdx (n - (k + 2))) := by
  simp [auxSel, h, hn, hk, he]

theorem auxSel_succ_inv {params : LegacyParams} {idx : ℕ → Option ℕ}
    {P : List (PoolItem params)} {k : ℕ} {r : List (Fin params.K) × List (PoolItem params)}
    (h : auxSel idx P (k + 1) = some r) :
    ∃ es pl n e, auxSel idx P k = some (es, pl) ∧ idx k = some n ∧ k + 2 ≤ n ∧
      pl[n - (k + 2)]? = some (.dum e) ∧ r = (es ++ [e], pl.eraseIdx (n - (k + 2))) := by
  simp only [auxSel, Option.bind_eq_some_iff] at h
  obtain ⟨⟨es, pl⟩, h0, n, hn, h⟩ := h
  split_ifs at h with hk
  split at h
  · rename_i e he
    exact ⟨es, pl, n, e, h0, hn, hk, he, (Option.some.inj h).symm⟩
  · cases h

/-- What the auxiliary selections do to the pool: `k` dummy signatures leave it. -/
theorem auxSel_facts {params : LegacyParams} {idx : ℕ → Option ℕ} {P : List (PoolItem params)} :
    ∀ {k : ℕ} {es : List (Fin params.K)} {pl : List (PoolItem params)},
      auxSel idx P k = some (es, pl) →
      es.length = k ∧ pl.length + k = P.length ∧ pl.Sublist P ∧ (PoolPairs P → PoolPairs pl) ∧
        (es.map PoolItem.dum ++ pl).Perm P := by
  intro k
  induction k with
  | zero =>
    intro es pl h
    simp only [auxSel, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, List.Sublist.refl _, id, List.Perm.refl _⟩
  | succ k ih =>
    intro es pl h
    obtain ⟨es0, pl0, n, e, h0, -, -, he, hr⟩ := auxSel_succ_inv h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih h0
    have hlen := length_eraseIdx_of_getElem? he
    refine ⟨by simp [h1], by omega, (List.eraseIdx_sublist _ _).trans h3,
      fun hP => (h4 hP).eraseIdx (fun e' => by rw [he]; simp), ?_⟩
    refine List.Perm.trans ?_ h5
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append]
    exact (perm_cons_eraseIdx he).append_left _

/-- The index that auxiliary selector `k` reads from the index items `I` of its slot. -/
def auxIdxOf (I : List ByteArray) (k : ℕ) : Option ℕ :=
  natOf (I.getD (I.length - 1 - k) ByteArray.empty)

/-- The selections of auxiliary slot `j` on the pool: the clamped scalar index `mi` must point at
a scalar commitment (an auxiliary commitment is the exceptional outcome), then the auxiliary
selectors read the index items `I`. -/
def extractSlot (params : LegacyParams) (j : Fin 3) (mi : ByteArray) (I : List ByteArray)
    (pool : List (PoolItem params)) :
    Option ((ScalarEntry params × List (Fin params.K) × List (PoolItem params)) ⊕
      Fin params.K) :=
  (natOf mi).bind fun m =>
    match pool[min m (params.scalarBound j)]? with
    | some (.scal s) =>
      (auxSel (auxIdxOf I) (pool.eraseIdx (min m (params.scalarBound j))) I.length).map
        fun r => .inl (s, r.1, r.2)
    | some (.com e) => some (.inr e)
    | _ => none

theorem extractSlot_inl {params : LegacyParams} {j : Fin 3} {mi : ByteArray}
    {I : List ByteArray} {pool pool' : List (PoolItem params)} {s : ScalarEntry params}
    {es : List (Fin params.K)}
    (h : extractSlot params j mi I pool = some (.inl (s, es, pool'))) :
    ∃ m, natOf mi = some m ∧ pool[min m (params.scalarBound j)]? = some (.scal s) ∧
      auxSel (auxIdxOf I) (pool.eraseIdx (min m (params.scalarBound j))) I.length =
        some (es, pool') := by
  simp only [extractSlot, Option.bind_eq_some_iff] at h
  obtain ⟨m, hm, h⟩ := h
  refine ⟨m, hm, ?_⟩
  split at h
  · rename_i s' hs'
    simp only [Option.map_eq_some_iff, Sum.inl.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨es', pl'⟩, hr, rfl, rfl, rfl⟩ := h
    exact ⟨hs', hr⟩
  · simp at h
  · cases h

/-- A data-only selection certificate: the scalar commitment of each of the four slots, and the
auxiliary entries that each of slots 1, 2, 3 opens. -/
structure LegacyCert (params : LegacyParams) where
  scalarSlot : Fin 4 → ScalarEntry params
  auxEntries : (j : Fin 3) → Fin (params.t j) → Fin params.K

/-- The set of auxiliary entries of slot `j`. -/
def LegacyCert.auxChoice {params : LegacyParams} (c : LegacyCert params) (j : Fin 3) :
    Finset (Fin params.K) :=
  Finset.univ.image (c.auxEntries j)

/-- The signature arguments of slot `j`'s multisig, top first: `T`, the dummy signatures of
selectors `t j - 1, …, 0`, and `Σ`. -/
def legMultisigSigs (params : LegacyParams) (initStack : List ByteArray) (c : LegacyCert params)
    (j : Fin 3) : List ByteArray :=
  legMultisigSigList params initStack j (c.auxEntries j)

/-- The list-index items of auxiliary slot `j`, selector `t j - 1` first. -/
def legIdxRun (params : LegacyParams) (initStack : List ByteArray) (j : Fin 3) :
    List ByteArray :=
  (initStack.drop (legGroupStart params j)).take (params.t j)

/-- The certificate of the selections `s` and `es`, when every slot selected `t j` entries. -/
def mkLegacyCert (params : LegacyParams) (s : Fin 4 → ScalarEntry params)
    (es : Fin 3 → List (Fin params.K)) : Option (LegacyCert params) :=
  if h : ∀ j, (es j).length = params.t j then
    some { scalarSlot := s, auxEntries := fun j m => (es j)[m.val]'(by rw [h j]; exact m.isLt) }
  else none

/-- The extractor of Lemma `lem:impl`: it reads the index items of the initial stack and replays
the selections of the script on the pool of literals. It returns a certificate, or the
auxiliary commitment that a scalar selector fetched together with the scalar signature of that
slot. -/
def extractLegacy (params : LegacyParams) (initStack : List ByteArray) :
    Option (LegacyCert params ⊕ (Fin params.K × ByteArray)) :=
  (natOf (legScalarIdx params initStack 0)).bind fun m0 =>
    if h0 : min m0 (params.Ns 0 - 1) < params.Ns 0 then
      let step := fun (j : Fin 3) (pool : List (PoolItem params)) =>
        extractSlot params j (legScalarIdx params initStack j.succ)
          (legIdxRun params initStack j) pool
      (step 0 (legStartPool params (min m0 (params.Ns 0 - 1)))).bind fun r1 =>
        match r1 with
        | .inr e => some (.inr (e, legScalarSig params initStack 1))
        | .inl (s1, es1, p1) =>
          (step 1 p1).bind fun r2 =>
            match r2 with
            | .inr e => some (.inr (e, legScalarSig params initStack 2))
            | .inl (s2, es2, p2) =>
              (step 2 p2).bind fun r3 =>
                match r3 with
                | .inr e => some (.inr (e, legScalarSig params initStack 3))
                | .inl (s3, es3, _) =>
                  (mkLegacyCert params ![⟨0, ⟨min m0 (params.Ns 0 - 1), h0⟩⟩, s1, s2, s3]
                    ![es1, es2, es3]).map .inl
    else none

/-! ## The auxiliary selectors of a slot

An auxiliary selector has no bound on its index, so its variable `OP_ROLL` may take any item of
the stack. Before selector `k`, either every earlier selector took a dummy signature of the pool
(`SelGood`), or an item that is not a strict-DER signature lies among the top `k + 1` items
(`SelDead`), or witness items were pulled above the retained items (`SelShift`). The multisig
that follows refutes the last two. -/

theorem parseStrictDER_none_of_size {b : ByteArray} (h : b.size < 9) :
    parseStrictDER b = none := by
  cases hp : parseStrictDER b with
  | none => rfl
  | some x => exact absurd (parseStrictDER_props hp).1 (by omega)

theorem PoolItem.bytes_not_der {params : LegacyParams} (hs : LegacySetupOK params) :
    ∀ {x : PoolItem params}, (∀ e, x ≠ .dum e) → parseStrictDER x.bytes = none
  | .com e, _ => hs.aux_not_der e
  | .dum e, h => absurd rfl (h e)
  | .floor, _ => parseStrictDER_none_of_size (show legFloor.size < 9 by decide)
  | .scal s, _ => hs.scalar_not_der s.slot s.idx

theorem PoolItem.of_bytes_size {params : LegacyParams} (hs : LegacySetupOK params) :
    ∀ {x : PoolItem params}, x.bytes.size = 20 → (∃ e, x = .com e) ∨ ∃ s, x = .scal s
  | .com e, _ => Or.inl ⟨e, rfl⟩
  | .dum e, h => by
    have := hs.dummy_size e
    simp only [PoolItem.bytes] at h
    omega
  | .floor, h => absurd h (show ¬ legFloor.size = 20 by decide)
  | .scal s, _ => Or.inr ⟨s, rfl⟩

theorem map_eraseIdx' {α β : Type*} (f : α → β) :
    ∀ (l : List α) (i : ℕ), (l.eraseIdx i).map f = (l.map f).eraseIdx i
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | a :: l, i + 1 => by simp [map_eraseIdx' f l i]

theorem take_succ_eq {α : Type*} {A : List α} {a : ℕ} {x : α} (h : A[a]? = some x) :
    A.take (a + 1) = A.take a ++ [x] := by
  rw [List.take_add_one, h]
  rfl

/-- The retained items below the pool: a strict-DER item lies directly below an item whose
length is not 20, the last two items are too long for a script number, and the last one is a
strict-DER signature. -/
structure RetOK (Ret : List ByteArray) : Prop where
  der_nbr : ∀ i v, Ret[i]? = some v → parseStrictDER v ≠ none →
    ∃ i' v', i = i' + 1 ∧ Ret[i']? = some v' ∧ v'.size ≠ 20
  last_two : ∃ R0 u v, Ret = R0 ++ [u, v] ∧ 4 < u.size ∧ 4 < v.size ∧ parseStrictDER v ≠ none

/-- The fetches of an auxiliary selector on a stack `Top ++ Ret ++ W` whose fixed fetches land
in `W`: either the variable fetch stays in `Top`, or it brings an item that is not a strict-DER
signature to the top, or it takes an item of `W`. -/
theorem loose_step {Top Ret W : List ByteArray} {d o2 nn a r : ℕ} {y X U x : ByteArray}
    (hret : ∀ i v, Ret[i]? = some v → parseStrictDER v ≠ none →
      ∃ i' v', i = i' + 1 ∧ Ret[i']? = some v' ∧ v'.size ≠ 20)
    (hd : d = Top.length + Ret.length + (a - r))
    (ho : o2 = Top.length + Ret.length + (2 * a - r))
    (hy : (Top ++ (Ret ++ W))[d]? = some y)
    (hX : (y :: (Top ++ (Ret ++ W)).eraseIdx d)[nn]? = some X) (hXs : X.size = 20)
    (hU : ((Top ++ (Ret ++ W)).eraseIdx d)[o2]? = some U)
    (hx : (((Top ++ (Ret ++ W)).eraseIdx d).eraseIdx o2)[nn]? = some x) :
    W[a - r]? = some y ∧ (W.eraseIdx (a - r))[2 * a - r]? = some U ∧
    ((nn < Top.length ∧ (y :: Top)[nn]? = some X ∧ Top[nn]? = some x ∧
        (((Top ++ (Ret ++ W)).eraseIdx d).eraseIdx o2).eraseIdx nn =
          Top.eraseIdx nn ++ (Ret ++ (W.eraseIdx (a - r)).eraseIdx (2 * a - r))) ∨
      parseStrictDER x = none ∨
      ∃ W', (((Top ++ (Ret ++ W)).eraseIdx d).eraseIdx o2).eraseIdx nn = Top ++ (Ret ++ W')) := by
  rw [getElem?_app3 hd] at hy
  rw [eraseIdx_app3 hd] at hX hU hx
  rw [getElem?_app3 ho] at hU
  rw [eraseIdx_app3 ho] at hx
  rw [eraseIdx_app3 hd, eraseIdx_app3 ho]
  refine ⟨hy, hU, ?_⟩
  rcases Nat.lt_or_ge nn Top.length with h1 | h1
  · left
    refine ⟨h1, ?_, ?_, ?_⟩
    · rcases nn with _ | nn
      · simpa using hX
      · simp only [List.getElem?_cons_succ] at hX ⊢
        rwa [List.getElem?_append_left (by omega)] at hX
    · rwa [List.getElem?_append_left h1] at hx
    · rw [List.eraseIdx_append_of_lt_length h1]
  · right
    rcases Nat.lt_or_ge nn (Top.length + Ret.length) with h2 | h2
    · left
      by_contra hder
      rw [getElem?_append_at (j := nn - Top.length) (by omega),
        List.getElem?_append_left (by omega)] at hx
      obtain ⟨i', v', hi, hv', hsz⟩ := hret _ _ hx hder
      have hi'lt := (List.getElem?_eq_some_iff.mp hv').1
      obtain rfl : nn = (Top.length + i') + 1 := by omega
      simp only [List.getElem?_cons_succ] at hX
      rw [getElem?_append_at (j := i') rfl, List.getElem?_append_left hi'lt, hv'] at hX
      exact hsz (Option.some.inj hX ▸ hXs)
    · right
      exact ⟨_, eraseIdx_app3 (j := nn - (Top.length + Ret.length)) (by omega)⟩

/-- A variable `OP_ROLL` moves an item of the stack down by at most one position, and not at
all when the rolled item lies at or above it. -/
theorem dead_roll {S : Stack} {p nn : ℕ} {v x : ByteArray} (hv : S[p]? = some v)
    (hx : S[nn]? = some x) :
    ∃ p', p' ≤ p + 1 ∧ (nn ≤ p → p' ≤ p) ∧ (x :: S.eraseIdx nn)[p']? = some v := by
  rcases Nat.lt_trichotomy nn p with h | h | h
  · obtain ⟨p0, rfl⟩ : ∃ p0, p = p0 + 1 := ⟨p - 1, by omega⟩
    refine ⟨p0 + 1, by omega, fun _ => le_rfl, ?_⟩
    rw [List.getElem?_cons_succ, List.getElem?_eraseIdx, ite_eq_right (by omega)]
    exact hv
  · subst h
    exact ⟨0, by omega, fun _ => by omega, by rw [hv] at hx; simpa using hx.symm⟩
  · refine ⟨p + 1, le_rfl, fun h' => by omega, ?_⟩
    rw [List.getElem?_cons_succ, List.getElem?_eraseIdx, ite_eq_left h]
    exact hv

/-- An item among the top `k + 1` items is not a strict-DER signature. -/
def SelDead (k : ℕ) (S : Stack) : Prop :=
  ∃ p x, p ≤ k ∧ S[p]? = some x ∧ parseStrictDER x = none

/-- `r ≥ 1` witness items lie above the retained items `Ret`, on top of the `c0` nominal ones. -/
def SelShift (c0 t : ℕ) (Ret : List ByteArray) (k : ℕ) (S : Stack) : Prop :=
  ∃ r Top W, 1 ≤ r ∧ r + k ≤ t + 1 ∧ S = Top ++ (Ret ++ W) ∧ Top.length = c0 + r

/-- The first `k` selectors took the dummy signatures of the entries `es` from the pool `P`. -/
def SelGood (ops : CryptoOps) (params : LegacyParams) (j : Fin 3) (P : List (PoolItem params))
    (Ret I O Tl : List ByteArray) (Sg : ByteArray) (k : ℕ) (S : Stack) : Prop :=
  ∃ es pl, auxSel (auxIdxOf I) P k = some (es, pl) ∧
    S = (es.reverse.map params.dummySig ++ Sg :: ByteArray.empty :: pl.map PoolItem.bytes) ++
      (Ret ++ (I.take (I.length - k) ++ (O.take (I.length - k) ++ Tl))) ∧
    ∀ m e, es[m]? = some e →
      legAuxHash ops j (O.getD (I.length - 1 - m) ByteArray.empty) = params.auxCom e

/-- The state of the stack before auxiliary selector `k`. -/
def SelInv (ops : CryptoOps) (params : LegacyParams) (j : Fin 3) (P : List (PoolItem params))
    (Ret I O Tl : List ByteArray) (Sg : ByteArray) (k : ℕ) (S : Stack) : Prop :=
  SelGood ops params j P Ret I O Tl Sg k S ∨ SelDead k S ∨
    SelShift (P.length + 2) (params.t j) Ret k S

/-- One auxiliary selector preserves the invariant. -/
theorem sel_step {params : LegacyParams} (hs : LegacySetupOK params) {j : Fin 3}
    {P : List (PoolItem params)} {Ret I O Tl : List ByteArray} {Sg : ByteArray}
    (hash20 : ∀ U, (legAuxHash ops j U).size = 20)
    (hRet : RetOK Ret) (hI : I.length = params.t j) (hO : O.length = params.t j)
    (hP : P.length + 2 + Ret.length = params.zeta j + 1) (hPairs : PoolPairs P)
    (hPt : params.t j ≤ P.length)
    {k : ℕ} (hk : k < params.t j) (hsmall : params.zeta j + 2 * params.t j + 1 < 2 ^ 31)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hinv : SelInv ops params j P Ret I O Tl Sg k S)
    (hrun : Runs ops ver script (legAuxSelector params j k) (mkSt S n pc pb) st') :
    ∃ S' n' pc', st' = mkSt S' n' pc' pb ∧ SelInv ops params j P Ret I O Tl Sg (k + 1) S' := by
  obtain ⟨a, ha⟩ : ∃ a, k + a + 1 = params.t j := ⟨params.t j - k - 1, by omega⟩
  obtain ⟨y, nn, X, U, x, n', hy, hnn, hX, hU, hH, hx, rfl⟩ :=
    auxSelector_inv (d := params.zeta j + 1 + a) (o := params.zeta j + 1 + 2 * a) (by omega)
      (by omega) (by omega) (by omega) hrun
  have hXs : X.size = 20 := hH ▸ hash20 U
  refine ⟨_, _, _, rfl, ?_⟩
  unfold SelInv SelGood SelDead SelShift at hinv ⊢
  rcases hinv with hG | hD | hSh
  · obtain ⟨es, pl, hsel, rfl, hhash⟩ := hG
    obtain ⟨hesl, hpll, -, hpp, -⟩ := auxSel_facts hsel
    have hpp := hpp hPairs
    have hIk : I.length - k = a + 1 := by omega
    have haI : a < I.length := by omega
    have haO : a < O.length := by omega
    have hIa : I[a]? = some I[a] := List.getElem?_eq_getElem haI
    have hOa : O[a]? = some O[a] := List.getElem?_eq_getElem haO
    rw [hIk, take_succ_eq hIa, take_succ_eq hOa] at hy hX hU hx ⊢
    set Top := es.reverse.map params.dummySig ++ Sg :: ByteArray.empty :: pl.map PoolItem.bytes
      with hTopdef
    have hTopl : Top.length = P.length + 2 := by
      simp only [hTopdef, List.length_append, List.length_map, List.length_reverse,
        List.length_cons]
      omega
    obtain ⟨hyW, hUW, hcase⟩ := loose_step (a := a) (r := 0) hRet.der_nbr (by omega) (by omega)
      hy hX hXs hU hx
    simp only [Nat.sub_zero] at hyW hUW hcase
    have hW : (I.take a ++ [I[a]]) ++ ((O.take a ++ [O[a]]) ++ Tl) =
        I.take a ++ (I[a] :: (O.take a ++ (O[a] :: Tl))) := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hIt : (I.take a).length = a := by rw [List.length_take]; omega
    have hOt : (O.take a).length = a := by rw [List.length_take]; omega
    rw [hW, getElem?_append_at (j := 0) (by omega)] at hyW
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hyW
    rw [hW, eraseIdx_append_at (j := 0) (by omega)] at hUW
    simp only [List.eraseIdx_cons_zero] at hUW
    rw [getElem?_app3 (j := 0) (by omega)] at hUW
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hUW
    have hW2 : (((I.take a ++ [I[a]]) ++ ((O.take a ++ [O[a]]) ++ Tl)).eraseIdx a).eraseIdx
        (2 * a) = I.take a ++ (O.take a ++ Tl) := by
      rw [hW, eraseIdx_append_at (j := 0) (by omega)]
      simp only [List.eraseIdx_cons_zero]
      rw [eraseIdx_app3 (j := 0) (by omega)]
      rfl
    have hidx : auxIdxOf I k = some nn := by
      unfold auxIdxOf
      have hik : I.length - 1 - k = a := by omega
      rw [hik, List.getD_eq_getElem?_getD, hIa, Option.getD_some, hyW]
      exact natOf_of_decode hnn
    rcases hcase with ⟨hlt, hXT, hxT, hS'⟩ | hder | ⟨W', hS'⟩
    · rw [hS', hW2]
      rcases Nat.lt_or_ge nn (k + 2) with hn2 | hn2
      · rcases nn with _ | nn
        · simp only [List.getElem?_cons_zero, Option.some.injEq] at hXT
          rw [hXT, decodeNum_none_of_size (by omega)] at hnn
          cases hnn
        · have hemp : Top[k + 1]? = some ByteArray.empty := by
            rw [hTopdef, getElem?_append_at (j := 1) (by simp [hesl])]
            rfl
          obtain ⟨p', -, hp'', hv'⟩ := dead_roll hemp hxT
          refine Or.inr (Or.inl ⟨p', ByteArray.empty, hp'' (by omega), ?_,
            parseStrictDER_none_of_size (by decide)⟩)
          have hp'lt : p' < (x :: Top.eraseIdx (nn + 1)).length :=
            (List.getElem?_eq_some_iff.mp hv').1
          rw [← List.cons_append, List.getElem?_append_left hp'lt]
          exact hv'
      · obtain ⟨q, rfl⟩ : ∃ q, nn = k + 2 + q := ⟨nn - (k + 2), by omega⟩
        have hxq : (pl.map PoolItem.bytes)[q]? = some x := by
          rw [hTopdef, getElem?_append_at (j := q + 2) (by simp [hesl]; omega)] at hxT
          simpa using hxT
        rw [List.getElem?_map] at hxq
        obtain ⟨item, hitem, rfl⟩ := Option.map_eq_some_iff.mp hxq
        rcases q with _ | q
        · rw [show k + 2 + 0 = (k + 1) + 1 from rfl, List.getElem?_cons_succ, hTopdef,
            getElem?_append_at (j := 1) (by simp [hesl])] at hXT
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hXT
          rw [← hXT] at hXs
          exact absurd hXs (by decide)
        · rw [show k + 2 + (q + 1) = (k + 2 + q) + 1 from rfl, List.getElem?_cons_succ, hTopdef,
            getElem?_append_at (j := q + 2) (by simp [hesl]; omega)] at hXT
          simp only [List.getElem?_cons_succ, List.getElem?_map] at hXT
          by_cases hdum : ∃ e, item = .dum e
          · obtain ⟨e, rfl⟩ := hdum
            obtain ⟨q', hq', hcom⟩ := hpp _ e hitem
            obtain rfl : q' = q := by omega
            rw [hcom] at hXT
            simp only [Option.map_some, Option.some.injEq] at hXT
            have hqq : k + 2 + (q' + 1) - (k + 2) = q' + 1 := by omega
            refine Or.inl ⟨es ++ [e], pl.eraseIdx (q' + 1), ?_, ?_, ?_⟩
            · have h1 := auxSel_succ hsel hidx (by omega) (e := e) (by rw [hqq]; exact hitem)
              rwa [hqq] at h1
            · have hIk' : I.length - (k + 1) = a := by omega
              rw [hIk', hTopdef, eraseIdx_append_at (j := q' + 1 + 2) (by simp [hesl]; omega)]
              simp [map_eraseIdx', PoolItem.bytes]
            · intro m e' hm
              rcases Nat.lt_or_ge m es.length with hml | hml
              · rw [List.getElem?_append_left hml] at hm
                exact hhash m e' hm
              · rw [List.getElem?_append_right hml] at hm
                have hm0 : m = es.length := by
                  by_contra hne
                  rw [List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]
                                                omega)] at hm
                  cases hm
                subst hm0
                simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hm
                subst hm
                have hik : I.length - 1 - es.length = a := by omega
                rw [hik, List.getD_eq_getElem?_getD, hOa, Option.getD_some, hUW, hH]
                exact hXT.symm
          · exact Or.inr (Or.inl ⟨0, item.bytes, by omega, rfl,
              PoolItem.bytes_not_der hs (fun e he => hdum ⟨e, he⟩)⟩)
    · exact Or.inr (Or.inl ⟨0, x, by omega, rfl, hder⟩)
    · refine Or.inr (Or.inr ⟨1, x :: Top, W', le_rfl, by omega, ?_, ?_⟩)
      · rw [hS']
        rfl
      · simp only [List.length_cons]
        omega
  · obtain ⟨p, v, hp, hv, hder⟩ := hD
    have hv2 : ((S.eraseIdx (params.zeta j + 1 + a)).eraseIdx
        (params.zeta j + 1 + 2 * a))[p]? = some v := by
      rw [List.getElem?_eraseIdx, ite_eq_left (by omega), List.getElem?_eraseIdx,
        ite_eq_left (by omega)]
      exact hv
    obtain ⟨p', hp', -, hv'⟩ := dead_roll hv2 hx
    exact Or.inr (Or.inl ⟨p', v, by omega, hv', hder⟩)
  · obtain ⟨r, Top, W, hr1, hrk, rfl, hTop⟩ := hSh
    by_cases hra : r ≤ a
    · obtain ⟨-, -, hcase⟩ := loose_step (a := a) (r := r) hRet.der_nbr (by omega) (by omega)
        hy hX hXs hU hx
      rcases hcase with ⟨hlt, -, hxT, hS'⟩ | hder | ⟨W', hS'⟩
      · refine Or.inr (Or.inr ⟨r, x :: Top.eraseIdx nn,
          (W.eraseIdx (a - r)).eraseIdx (2 * a - r), hr1, by omega, ?_, ?_⟩)
        · rw [hS']
          rfl
        · have := length_eraseIdx_of_getElem? hxT
          simp only [List.length_cons]
          omega
      · exact Or.inr (Or.inl ⟨0, x, by omega, rfl, hder⟩)
      · refine Or.inr (Or.inr ⟨r + 1, x :: Top, W', by omega, by omega, ?_, ?_⟩)
        · rw [hS']
          rfl
        · simp only [List.length_cons]
          omega
    · exfalso
      obtain ⟨R0, u, v, rfl, hu, hv, -⟩ := hRet.last_two
      have hRl : (R0 ++ [u, v]).length = R0.length + 2 := by simp
      have hS : Top ++ ((R0 ++ [u, v]) ++ W) = Top ++ (R0 ++ (u :: v :: W)) := by simp
      rw [hS, getElem?_app3 (j := a + 2 - r) (by omega)] at hy
      have hy4 : 4 < y.size := by
        rcases Nat.lt_or_ge (a + 2 - r) 1 with h0 | h0
        · have h00 : a + 2 - r = 0 := by omega
          rw [h00] at hy
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
          exact hy ▸ hu
        · have h01 : a + 2 - r = 1 := by omega
          rw [h01] at hy
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hy
          exact hy ▸ hv
      rw [decodeNum_none_of_size hy4] at hnn
      cases hnn

theorem checkMultisigLoop_all' {sc : ByteArray} {sigs keys : List ByteArray}
    (hlen : sigs.length = keys.length)
    (h : checkMultisigLoop ops ver sc sigs keys = some true) {i : ℕ} {s : ByteArray}
    (hs : sigs[i]? = some s) :
    ∃ k, keys[i]? = some k ∧ checkSig ops ver sc s k = some true := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hs
  exact ⟨keys[i]'(hlen ▸ hi), List.getElem?_eq_getElem _, checkMultisigLoop_all hlen h i hi⟩

/-- The multisig of a slot refutes `SelDead` and `SelShift`; on `SelGood` it checks `T`, the
collected dummy signatures and `Σ` against `B`, the supplied keys and `A`. -/
theorem slot_multisig {params : LegacyParams} {j : Fin 3}
    {P : List (PoolItem params)} {Ret I O Pb Rest : List ByteArray} {B A T Sg : ByteArray}
    (hRet : RetOK Ret) (hI : I.length = params.t j) (hPb : Pb.length = params.t j)
    (ht : 1 ≤ params.t j)
    (hP : P.length + 2 + Ret.length = params.zeta j + 1) (hPt : params.t j ≤ P.length)
    (hsmall : params.zeta j + params.t j + 4 < 2 ^ 31) (hD : params.D j.succ < 2 ^ 31)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hinv : SelInv ops params j P Ret I O (Pb ++ B :: A :: T :: Sg :: Rest) Sg (params.t j) S)
    (hrun : Runs ops ver script (legMultisig params j) (mkSt S n pc pb) st') :
    ∃ es pl n', auxSel (auxIdxOf I) P (params.t j) = some (es, pl) ∧
      (∀ m e, es[m]? = some e →
        legAuxHash ops j (O.getD (I.length - 1 - m) ByteArray.empty) = params.auxCom e) ∧
      T.size = params.D j.succ ∧
      checkMultisigLoop ops ver
        (multisigScriptCode ver script pb (T :: (es.reverse.map params.dummySig ++ [Sg])))
        (T :: (es.reverse.map params.dummySig ++ [Sg])) (B :: (Pb ++ [A])) = some true ∧
      st' = mkSt (pl.map PoolItem.bytes ++ ((Ret ++ [B, A, T, Sg]) ++ Rest)) n'
        (pc + (legMultisig params j).size) pb := by
  obtain ⟨Tc, Ac, Pm, Q, Bc, R, sigs, dummy, rest, n', hTc, hsz, hAc, hS, hPm, hQ, hsplit, hsl,
    hd0, hcm, rfl⟩ := multisig_inv (lo := params.zeta j + 1) rfl (by omega) hD hrun
  have hkl : sigs.length = (Bc :: (Q ++ [Ac])).length := by
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega
  have hsplit2 : (Tc :: Pm.take (params.t j + 1)) ++ (Pm.drop (params.t j + 1) ++ Bc :: R) =
      sigs ++ dummy :: rest := by
    rw [← hsplit, List.cons_append, ← List.append_assoc, List.take_append_drop]
  obtain ⟨hsigs, -⟩ := List.append_inj hsplit2
    (by simp only [List.length_cons, List.length_take]; omega)
  have hsig_at : ∀ p v, p ≤ params.t j → S[p]? = some v → sigs[p + 1]? = some v := by
    intro p v hp hv
    rw [← hsigs, List.getElem?_cons_succ, List.getElem?_take, ite_eq_left (by omega)]
    rw [hS, List.getElem?_append_left (by omega)] at hv
    exact hv
  unfold SelInv SelGood SelDead SelShift at hinv
  rcases hinv with hG | hD' | hSh
  · obtain ⟨es, pl, hsel, hSeq, hhash⟩ := hG
    obtain ⟨hesl, hpll, -, -, -⟩ := auxSel_facts hsel
    have hI0 : I.length - params.t j = 0 := by omega
    rw [hI0] at hSeq
    simp only [List.take_zero, List.nil_append] at hSeq
    set D := es.reverse.map params.dummySig with hDdef
    set PB := pl.map PoolItem.bytes with hPBdef
    have hDl : D.length = params.t j := by simp [hDdef, hesl]
    have hPBl : PB.length + params.t j = P.length := by
      simp only [hPBdef, List.length_map]
      omega
    have hS3 : S = ((D ++ Sg :: ByteArray.empty :: PB) ++ Ret) ++
        (Pb ++ B :: (A :: T :: Sg :: Rest)) := by
      rw [hSeq]
      simp only [List.append_assoc]
    have hlen3 : ((D ++ Sg :: ByteArray.empty :: PB) ++ Ret).length = params.zeta j + 1 := by
      simp only [List.length_append, List.length_cons]
      omega
    rw [hS3] at hS
    obtain ⟨hPmeq, hQeq⟩ := List.append_inj hS (by omega)
    obtain ⟨hQeq1, hQeq2⟩ := List.append_inj hQeq (by omega)
    obtain ⟨rfl, rfl⟩ := List.cons.inj hQeq2
    subst hQeq1 hPmeq
    rw [hS3, getElem?_append_at (j := params.t j + 2) (by omega),
      getElem?_append_at (j := 2) (by omega)] at hTc
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hTc
    rw [hS3, getElem?_append_at (j := params.t j + 1) (by omega),
      getElem?_append_at (j := 1) (by omega)] at hAc
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hAc
    subst hTc hAc
    have hsplit3 : (T :: (D ++ [Sg])) ++
        (ByteArray.empty :: (PB ++ ((Ret ++ [B, A, T, Sg]) ++ Rest))) = sigs ++ dummy :: rest := by
      rw [← hsplit]
      simp
    obtain ⟨hsg, hrst⟩ := List.append_inj hsplit3
      (by simp only [List.length_cons, List.length_append, List.length_nil]; omega)
    obtain ⟨-, hrst2⟩ := List.cons.inj hrst
    subst hsg hrst2
    obtain ⟨kk, -, hck⟩ := checkMultisigLoop_all' hkl hcm (i := 0) (s := T) rfl
    have hle := (checkSig_true_der hck).2.2.1
    exact ⟨es, pl, _, hsel, hhash, (encodeNum_injective_nat hD (by omega) hsz).symm, hcm, rfl⟩
  · exfalso
    obtain ⟨p, v, hp, hv, hder⟩ := hD'
    obtain ⟨kk, -, hck⟩ := checkMultisigLoop_all' hkl hcm (hsig_at p v hp hv)
    exact (checkSig_true_der hck).1 hder
  · exfalso
    obtain ⟨r, Top, W, hr1, hrk, hSeq, hTop⟩ := hSh
    obtain ⟨R0, u, v, rfl, hu, hv, hvder⟩ := hRet.last_two
    have hRl : (R0 ++ [u, v]).length = R0.length + 2 := by simp
    have hS2 : S = (Top ++ (R0 ++ [u])) ++ (v :: W) := by
      rw [hSeq]
      simp
    rw [hS2] at hS
    obtain ⟨-, hQeq⟩ := List.append_inj hS
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    rcases Q with _ | ⟨q0, Q'⟩
    · simp only [List.length_nil] at hQ
      omega
    simp only [List.cons_append, List.cons.injEq] at hQeq
    obtain ⟨rfl, -⟩ := hQeq
    obtain ⟨s1, hs1⟩ : ∃ s1, sigs[1]? = some s1 :=
      ⟨sigs[1]'(by omega), List.getElem?_eq_getElem _⟩
    obtain ⟨kk, hkk, hck⟩ := checkMultisigLoop_all' hkl hcm hs1
    simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hkk
    subst hkk
    exact hvder (checkSig_true_der hck).2.2.2.2.1

/-- An accepting run of auxiliary slot `j` on its nominal stack: the pool, the retained items,
and the slot's index items `I`, openings `O`, dummy keys `Pb`, `B, A, T, Σ` and scalar index
`mi`. Either the scalar selector fetched an auxiliary commitment that is the SHA-1 of `Σ`, or
the extractor reproduces the selections, every opening hashes to its selected commitment, and
the multisig checked `T`, the selected dummy signatures and `Σ`. -/
theorem slot_inv {params : LegacyParams} (hs : LegacySetupOK params) {j : Fin 3}
    (hsha : ∀ b, (ops.sha1 b).size = 20) (hash20 : ∀ U, (legAuxHash ops j U).size = 20)
    {pool : List (PoolItem params)} {Ret I O Pb Rest : List ByteArray} {B A T Sg mi : ByteArray}
    (hRet : RetOK Ret) (hI : I.length = params.t j) (hO : O.length = params.t j)
    (hPb : Pb.length = params.t j)
    (hpool : pool.length + Ret.length = params.zeta j) (hPairs : PoolPairs pool)
    (hbound : params.scalarBound j < pool.length) (hpt : params.t j + 1 ≤ pool.length)
    (hsmall : params.zeta j + 3 * params.t j + 4 < 2 ^ 31) (hD : params.D j.succ < 2 ^ 31)
    {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (legSlot params j)
      (mkSt (pool.map PoolItem.bytes ++
        (Ret ++ (I ++ (O ++ (Pb ++ B :: A :: T :: Sg :: mi :: Rest))))) n pc pb) st') :
    (∃ e, extractSlot params j mi I pool = some (.inr e) ∧ ops.sha1 Sg = params.auxCom e) ∨
    ∃ s es pool' n', extractSlot params j mi I pool = some (.inl (s, es, pool')) ∧
      ops.sha1 Sg = params.scalarComAt s ∧
      (∀ m e, es[m]? = some e →
        legAuxHash ops j (O.getD (params.t j - 1 - m) ByteArray.empty) = params.auxCom e) ∧
      T.size = params.D j.succ ∧
      checkMultisigLoop ops ver
        (multisigScriptCode ver script pb (T :: (es.reverse.map params.dummySig ++ [Sg])))
        (T :: (es.reverse.map params.dummySig ++ [Sg])) (B :: (Pb ++ [A])) = some true ∧
      st' = mkSt (pool'.map PoolItem.bytes ++ ((Ret ++ [B, A, T, Sg]) ++ Rest)) n'
        (pc + (legSlot params j).size) pb := by
  have hpc := hrun.pc
  have ht := hs.t_pos j
  have hc31 : params.scalarBound j < 2 ^ 31 := by omega
  have hP1 : Parses (legSelectScalar (params.zeta j + 3 * params.t j + 4) (params.scalarBound j)
      (params.zeta j + 3 * params.t j + 3)) :=
    ⟨_, parse_selectScalar (by omega) hc31 (by omega)⟩
  have hP2 : Parses (legSlotOpen params j) :=
    ⟨_, parse_slotOpen (v := params.zeta j + 3 * params.t j + 3) (by omega)⟩
  have hpar : ∀ s ∈ (List.range (params.t j)).map (legAuxSelector params j), Parses s := by
    intro s hs'
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hs'
    have hk' := List.mem_range.mp hk
    exact parses_auxSelector (by omega) (by omega)
  have hP3 : Parses (legAuxSelectors params j) := parses_concatBytes hpar
  have hP4 : Parses (legMultisig params j) := parses_multisig (by omega) hD
  unfold legSlot at hrun
  rw [Runs.append_iff ((hP1.append hP2).append hP3) hP4] at hrun
  obtain ⟨st3, h123, h4⟩ := hrun
  rw [Runs.append_iff (hP1.append hP2) hP3] at h123
  obtain ⟨st2, h12, h3⟩ := h123
  rw [Runs.append_iff hP1 hP2] at h12
  obtain ⟨st1, h1, h2⟩ := h12
  set PB := pool.map PoolItem.bytes with hPBdef
  set M := Ret ++ (I ++ (O ++ (Pb ++ [B, A, T]))) with hMdef
  have hPBl : PB.length = pool.length := by simp [hPBdef]
  have hMl : M.length = Ret.length + 3 * params.t j + 3 := by
    simp only [hMdef, List.length_append, List.length_cons, List.length_nil]
    omega
  have hS0 : PB ++ (Ret ++ (I ++ (O ++ (Pb ++ B :: A :: T :: Sg :: mi :: Rest)))) =
      PB ++ (M ++ Sg :: mi :: Rest) := by
    simp [hMdef]
  rw [hS0] at h1
  obtain ⟨y, m, d, X, Y, n1, hy, hm, hmin, hX, hY, hH, rfl⟩ :=
    selectScalar_inv (by omega) hc31 (by omega) (by omega) h1
  rw [getElem?_app3 (j := 1) (by omega)] at hy
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hy
  subst hy
  rw [eraseIdx_app3 (j := 1) (by omega)] at hX hY h2
  simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero] at hX hY h2
  have hdlt : d < PB.length := by omega
  rw [List.getElem?_append_left hdlt] at hX
  rw [List.eraseIdx_append_of_lt_length hdlt] at hY h2
  have hPBe := length_eraseIdx_of_getElem? hX
  rw [getElem?_app3 (j := 0) (by omega)] at hY
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hY
  subst hY
  rw [hPBdef, List.getElem?_map] at hX
  obtain ⟨item, hitem, rfl⟩ := Option.map_eq_some_iff.mp hX
  have hm0 : 0 ≤ m := by omega
  have hnat : natOf mi = some m.toNat := by simp [natOf, hm, hm0]
  have hmin' : min m.toNat (params.scalarBound j) = d := by omega
  rcases PoolItem.of_bytes_size hs (hH ▸ hsha Sg) with ⟨e, rfl⟩ | ⟨s, rfl⟩
  · exact Or.inl ⟨e, by simp [extractSlot, hnat, hmin', hitem], hH⟩
  · right
    obtain ⟨Sc, n2, hSc, rfl⟩ :=
      slotOpen_inv (v := params.zeta j + 3 * params.t j + 2) rfl (by omega) h2
    rw [getElem?_app3 (j := 0) (by omega)] at hSc
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hSc
    subst hSc
    have hPl : (pool.eraseIdx d).length + 1 = pool.length := length_eraseIdx_of_getElem? hitem
    have hOt : O.take I.length = O := by rw [hI, ← hO, List.take_length]
    have hinv0 : SelInv ops params j (pool.eraseIdx d) Ret I O (Pb ++ B :: A :: T :: Sg :: Rest)
        Sg 0 (Sg :: encodeNum ((0 : ℕ) : ℤ) :: (PB.eraseIdx d ++ (M ++ Sg :: Rest))) := by
      refine Or.inl ⟨[], pool.eraseIdx d, rfl, ?_, fun m e hm => by simp at hm⟩
      simp only [map_eraseIdx', hMdef, hPBdef, Nat.cast_zero, encodeNum_zero, List.reverse_nil, List.map_nil,
        List.nil_append, Nat.sub_zero, List.take_length, hOt, List.append_assoc,
        List.cons_append]
    have hstep : ∀ (k : ℕ)
        (hk : k < ((List.range (params.t j)).map (legAuxSelector params j)).length)
        (st st' : ExecState),
        (∃ S n pc, st = mkSt S n pc pb ∧ SelInv ops params j (pool.eraseIdx d) Ret I O
          (Pb ++ B :: A :: T :: Sg :: Rest) Sg k S) →
        Runs ops ver script (((List.range (params.t j)).map (legAuxSelector params j))[k]) st
          st' →
        ∃ S n pc, st' = mkSt S n pc pb ∧ SelInv ops params j (pool.eraseIdx d) Ret I O
          (Pb ++ B :: A :: T :: Sg :: Rest) Sg (k + 1) S := by
      rintro k hk st st' ⟨S, n, pc, rfl, hinv⟩ hr
      have hk' : k < params.t j := by simpa using hk
      rw [List.getElem_map, List.getElem_range] at hr
      exact sel_step hs hash20 hRet hI hO (by omega)
        (hPairs.eraseIdx (fun e => by rw [hitem]; simp)) (by omega) hk' (by omega) hinv hr
    unfold legAuxSelectors at h3
    have hloop := runs_concat_inv hpar _ hstep _ _ ⟨_, _, _, rfl, hinv0⟩ h3
    simp only [List.length_map, List.length_range] at hloop
    obtain ⟨S3, n3, pc3, rfl, hinv3⟩ := hloop
    obtain ⟨es, pl, n4, hsel, hhash, hTsz, hcm, rfl⟩ :=
      slot_multisig hRet hI hPb ht (by omega) (by omega) (by omega) hD hinv3 h4
    refine ⟨s, es, pl, _, ?_, hH, ?_, hTsz, hcm, mkSt_congr rfl hpc⟩
    · simp [extractSlot, hnat, hmin', hitem, hI, hsel]
    · intro m e hm
      rw [← hI]
      exact hhash m e hm

/-! ## Layout arithmetic and the items of a witness group -/

theorem getD_mem {α : Type*} {l : List α} {i : ℕ} (h : i < l.length) (d : α) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

theorem drop_take_split {α : Type*} (l : List α) (g t : ℕ) :
    l.drop g = (l.drop g).take t ++ l.drop (g + t) := by
  rw [← List.drop_drop, List.take_append_drop]

/-- A witness group: three runs of `t` items, then five single items. -/
theorem drop_group {α : Type*} (l : List α) (g t : ℕ) (d : α) (h : g + 3 * t + 5 ≤ l.length) :
    l.drop g = (l.drop g).take t ++ ((l.drop (g + t)).take t ++ ((l.drop (g + 2 * t)).take t ++
      (l.getD (g + 3 * t) d :: l.getD (g + 3 * t + 1) d :: l.getD (g + 3 * t + 2) d ::
        l.getD (g + 3 * t + 3) d :: l.getD (g + 3 * t + 4) d :: l.drop (g + 3 * t + 5)))) := by
  have e2 := drop_take_split l (g + t) t
  have e3 := drop_take_split l (g + 2 * t) t
  rw [show g + t + t = g + 2 * t by omega] at e2
  rw [show g + 2 * t + t = g + 3 * t by omega, drop_eq_getD_cons (k := g + 3 * t) (by omega) d,
    drop_eq_getD_cons (k := g + 3 * t + 1) (by omega) d,
    drop_eq_getD_cons (k := g + 3 * t + 2) (by omega) d,
    drop_eq_getD_cons (k := g + 3 * t + 3) (by omega) d,
    drop_eq_getD_cons (k := g + 3 * t + 4) (by omega) d] at e3
  conv_lhs => rw [drop_take_split l g t, e2, e3]

theorem length_take_drop {α : Type*} (l : List α) {g t : ℕ} (h : g + t ≤ l.length) :
    ((l.drop g).take t).length = t := by
  rw [List.length_take, List.length_drop]
  omega

theorem getD_take_drop {α : Type*} (l : List α) (g t : ℕ) {i : ℕ} (hi : i < t) (d : α) :
    ((l.drop g).take t).getD i d = l.getD (g + i) d := by
  simp [List.getD_eq_getElem?_getD, hi, List.getElem?_drop]

theorem auxUsed_zero (params : LegacyParams) : params.auxUsed 0 = 0 := rfl
theorem auxUsed_one (params : LegacyParams) : params.auxUsed 1 = params.t 0 := rfl
theorem auxUsed_two (params : LegacyParams) : params.auxUsed 2 = params.t 0 + params.t 1 := rfl
theorem auxUsed_three (params : LegacyParams) :
    params.auxUsed 3 = params.t 0 + params.t 1 + params.t 2 := rfl
theorem scalUpTo_zero (params : LegacyParams) : params.scalUpTo 0 = params.Ns 1 := rfl
theorem scalUpTo_one (params : LegacyParams) : params.scalUpTo 1 = params.Ns 1 + params.Ns 2 := rfl
theorem scalUpTo_two (params : LegacyParams) :
    params.scalUpTo 2 = params.Ns 1 + params.Ns 2 + params.Ns 3 := rfl

/-- Unfold the layout numbers of a concrete slot and close the goal by linear arithmetic. -/
local macro "slot_arith" : tactic => `(tactic| (
  simp only [LegacyParams.zeta, LegacyParams.poolLen, LegacyParams.scalarBound, legGroupStart,
    LegacyParams.expectedStackLen, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd,
    Nat.reduceMul, auxUsed_zero, auxUsed_one, auxUsed_two, auxUsed_three, scalUpTo_zero,
    scalUpTo_one, scalUpTo_two] at *
  omega))

/-- The layout numbers of consecutive slots. -/
theorem slot_numbers {params : LegacyParams} (hs : LegacySetupOK params) (j : Fin 3) :
    legGroupStart params ((j : ℕ) + 1) = legGroupStart params j + 3 * params.t j + 5 ∧
    legGroupStart params ((j : ℕ) + 1) ≤ params.expectedStackLen ∧
    params.poolLen ((j : ℕ) + 1) + 1 + params.t j = params.poolLen j ∧
    params.scalarBound j < params.poolLen j ∧
    params.t j + 1 ≤ params.poolLen j := by
  have h1 := hs.Ns_pos 1
  have h2 := hs.Ns_pos 2
  have h3 := hs.Ns_pos 3
  have ht := hs.t_le
  match j with
  | 0 => slot_arith
  | 1 => slot_arith
  | 2 => slot_arith

/-- The script-size limit keeps every depth of the script a small number. -/
theorem legacy_small {params : LegacyParams} (hs : LegacySetupOK params)
    (hsz : (legacyFourScript params).size ≤ MAX_SCRIPT) :
    params.K ≤ 10000 ∧ ∀ i, params.Ns i ≤ 10000 := by
  have hK : params.K ≤ (legPushAux params).size := by
    have := length_le_concatBytes_size
      (fun e => encodePush (params.dummySig e) ++ encodePush (params.auxCom e))
      (fun e => by
        rw [ByteArray.size_append]
        have := one_le_encodePush_size (hs.aux_size e)
        omega) (List.finRange params.K).reverse
    simpa [legPushAux] using this
  have hNs : ∀ i, params.Ns i ≤ (legPushScalars params i).size := by
    intro i
    have := length_le_concatBytes_size (fun j => encodePush (params.scalarCom i j))
      (fun j => one_le_encodePush_size (hs.scalar_size i j)) (List.finRange (params.Ns i)).reverse
    simpa [legPushScalars] using this
  simp only [legacyFourScript, legCodeV, legMid, legPool, ByteArray.size_append] at hsz
  have hmax : MAX_SCRIPT = 10000 := rfl
  have h0 := hNs 0
  have h1 := hNs 1
  have h2 := hNs 2
  have h3 := hNs 3
  refine ⟨by omega, fun i => ?_⟩
  match i with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega

theorem slot_small {params : LegacyParams} (hs : LegacySetupOK params) (hK : params.K ≤ 10000)
    (hN : ∀ i, params.Ns i ≤ 10000) (j : Fin 3) :
    params.zeta j + 3 * params.t j + 4 < 2 ^ 31 ∧ params.scalarBound j < 2 ^ 31 := by
  have h0 := hN 0
  have h1 := hN 1
  have h2 := hN 2
  have h3 := hN 3
  have ht := hs.t_le
  have hj := j.isLt
  have htj : params.t j ≤ params.K := by
    match j with
    | 0 => omega
    | 1 => omega
    | 2 => omega
  have hsu : params.scalUpTo j ≤ params.Ns 1 + params.Ns 2 + params.Ns 3 := by
    unfold LegacyParams.scalUpTo
    split <;> omega
  simp only [LegacyParams.zeta, LegacyParams.poolLen, LegacyParams.scalarBound]
  omega

/-! ## The pushes of the pool -/

theorem parses_pushScalars {params : LegacyParams} (hs : LegacySetupOK params) (i : Fin 4) :
    Parses (legPushScalars params i) := by
  refine parses_concatBytes fun s hs' => ?_
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hs'
  exact parses_push (by rw [hs.scalar_size]; decide)

theorem parses_pushAux {params : LegacyParams} (hs : LegacySetupOK params) :
    Parses (legPushAux params) := by
  refine parses_concatBytes fun s hs' => ?_
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hs'
  exact (parses_push (by rw [hs.dummy_size]; decide)).append
    (parses_push (by rw [hs.aux_size]; decide))

theorem parses_legPool {params : LegacyParams} (hs : LegacySetupOK params)
    (hN0 : params.Ns 0 + 2 < 2 ^ 31) : Parses (legPool params) :=
  ((((((parses_pushScalars hs 0).append
    ⟨_, parse_selectScalar hN0 (by omega) (by omega)⟩).append (parses_pushScalars hs 3)).append
    (parses_pushScalars hs 2)).append (parses_pushScalars hs 1)).append
    (parses_push (by decide))).append (parses_pushAux hs)

theorem parses_legSlot {params : LegacyParams} {j : Fin 3}
    (hsmall : params.zeta j + 3 * params.t j + 4 < 2 ^ 31) (hc : params.scalarBound j < 2 ^ 31)
    (hD : params.D j.succ < 2 ^ 31) : Parses (legSlot params j) := by
  have hpar : ∀ s ∈ (List.range (params.t j)).map (legAuxSelector params j), Parses s := by
    intro s hs'
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hs'
    have hk' := List.mem_range.mp hk
    exact parses_auxSelector (by omega) (by omega)
  exact ((Parses.append ⟨_, parse_selectScalar (by omega) hc (by omega)⟩
    ⟨_, parse_slotOpen (v := params.zeta j + 3 * params.t j + 3) (by omega)⟩).append
    (parses_concatBytes hpar)).append (parses_multisig (by omega) hD)

theorem scalList_getElem? (params : LegacyParams) (i : Fin 4) {d : ℕ} (h : d < params.Ns i) :
    (scalList params i)[d]? = some (.scal ⟨i, ⟨d, h⟩⟩) := by
  rw [scalList, List.getElem?_map, List.getElem?_eq_getElem (by simpa using h)]
  simp

theorem pushScalars_inv {params : LegacyParams} (hs : LegacySetupOK params) (i : Fin 4)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (legPushScalars params i) (mkSt S n pc pb) st') :
    st' = mkSt ((scalList params i).map PoolItem.bytes ++ S) n
      (pc + (legPushScalars params i).size) pb := by
  have hpc := hrun.pc
  have heq : legPushScalars params i = concatBytes
      (((List.finRange (params.Ns i)).reverse.map (params.scalarCom i)).map encodePush) := by
    unfold legPushScalars
    rw [List.map_map]
    rfl
  rw [heq] at hrun
  have h := runs_pushes_inv (fun b hb => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hb
    rw [hs.scalar_size]
    decide) hrun
  subst h
  refine mkSt_eq ?_ rfl hpc rfl
  rw [List.map_reverse, List.reverse_reverse, scalList, List.map_map]
  rfl

theorem reverse_flatMap_pair {α β : Type*} (f g : α → β) (l : List α) :
    (l.reverse.flatMap fun e => [f e, g e]).reverse = l.flatMap fun e => [g e, f e] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons, List.flatMap_append, List.reverse_append, ih]
    rfl

theorem concatBytes_map_pair {α : Type*} (f g : α → ByteArray) (l : List α) :
    concatBytes (l.map fun e => f e ++ g e) = concatBytes (l.flatMap fun e => [f e, g e]) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, concatBytes_cons, ih, List.flatMap_cons, concatBytes_append,
      concatBytes_cons, concatBytes_cons, concatBytes_nil]
    apply byteArray_eq_of_data_eq
    simp

theorem pushAux_inv {params : LegacyParams} (hs : LegacySetupOK params)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (legPushAux params) (mkSt S n pc pb) st') :
    st' = mkSt ((auxList params).map PoolItem.bytes ++ S) n (pc + (legPushAux params).size) pb := by
  have hpc := hrun.pc
  have heq : legPushAux params = concatBytes
      (((List.finRange params.K).reverse.flatMap fun e =>
        [params.dummySig e, params.auxCom e]).map encodePush) := by
    unfold legPushAux
    rw [concatBytes_map_pair, List.map_flatMap]
    rfl
  rw [heq] at hrun
  have h := runs_pushes_inv (fun b hb => by
    obtain ⟨e, -, hb'⟩ := List.mem_flatMap.mp hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with rfl | rfl
    · rw [hs.dummy_size]; decide
    · rw [hs.aux_size]; decide) hrun
  subst h
  refine mkSt_eq ?_ rfl hpc rfl
  rw [reverse_flatMap_pair, auxList, List.map_flatMap]
  rfl

/-- The pool phase: slot 0 selects a scalar commitment that is the SHA-1 of `Σ₀`, and the pool
of literals lies above `B₀` and `Σ₀`. -/
theorem pool_inv {params : LegacyParams} (hs : LegacySetupOK params)
    (hN0 : params.Ns 0 + 2 < 2 ^ 31)
    {B Sg mi : ByteArray} {R : List ByteArray} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (legPool params) (mkSt (B :: Sg :: mi :: R) n pc pb) st') :
    ∃ m0 n', natOf mi = some m0 ∧
      (∀ h0 : min m0 (params.Ns 0 - 1) < params.Ns 0,
        ops.sha1 Sg = params.scalarCom 0 ⟨min m0 (params.Ns 0 - 1), h0⟩) ∧
      st' = mkSt ((legStartPool params (min m0 (params.Ns 0 - 1))).map PoolItem.bytes ++
        B :: Sg :: R) n' (pc + (legPool params).size) pb := by
  have hpc := hrun.pc
  have hNp := hs.Ns_pos 0
  have p0 := parses_pushScalars hs 0
  have p1 := parses_pushScalars hs 1
  have p2 := parses_pushScalars hs 2
  have p3 := parses_pushScalars hs 3
  have psel : Parses (legSelectScalar (params.Ns 0 + 2) (params.Ns 0 - 1) (params.Ns 0 + 1)) :=
    ⟨_, parse_selectScalar hN0 (by omega) (by omega)⟩
  have pfl : Parses (encodePush legFloor) := parses_push (by decide)
  have paux := parses_pushAux hs
  unfold legPool at hrun
  obtain ⟨s6, hrun, h7⟩ := (Runs.append_iff (((((p0.append psel).append p3).append p2).append
    p1).append pfl) paux).mp hrun
  obtain ⟨s5, hrun, h6⟩ := (Runs.append_iff ((((p0.append psel).append p3).append p2).append
    p1) pfl).mp hrun
  obtain ⟨s4, hrun, h5⟩ := (Runs.append_iff (((p0.append psel).append p3).append p2) p1).mp hrun
  obtain ⟨s3, hrun, h4⟩ := (Runs.append_iff ((p0.append psel).append p3) p2).mp hrun
  obtain ⟨s2, hrun, h3⟩ := (Runs.append_iff (p0.append psel) p3).mp hrun
  obtain ⟨s1, h1, h2⟩ := (Runs.append_iff p0 psel).mp hrun
  obtain rfl := pushScalars_inv hs 0 h1
  have hSL : ((scalList params 0).map PoolItem.bytes).length = params.Ns 0 := by
    rw [List.length_map, length_scalList]
  obtain ⟨y, m, d, X, Y, n1, hy, hm, hmin, hX, hY, hH, rfl⟩ :=
    selectScalar_inv hN0 (by omega) (by omega) (by omega) h2
  rw [getElem?_append_at (j := 2) (by omega)] at hy
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hy
  subst hy
  rw [eraseIdx_append_at (j := 2) (by omega)] at hX hY h3
  simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero] at hX hY h3
  have hd : d < params.Ns 0 := by omega
  have hdlt : d < ((scalList params 0).map PoolItem.bytes).length := by omega
  rw [List.getElem?_append_left hdlt, List.getElem?_map, scalList_getElem? params 0 hd] at hX
  rw [List.eraseIdx_append_of_lt_length hdlt] at hY h3
  have hEl := length_eraseIdx_of_getElem? (List.getElem?_eq_getElem hdlt)
  rw [getElem?_append_at (j := 1) (by omega)] at hY
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hY
  subst hY
  have hm0 : 0 ≤ m := by omega
  have hnat : natOf mi = some m.toNat := by simp [natOf, hm, hm0]
  have hmin' : min m.toNat (params.Ns 0 - 1) = d := by omega
  obtain rfl := pushScalars_inv hs 3 h3
  obtain rfl := pushScalars_inv hs 2 h4
  obtain rfl := pushScalars_inv hs 1 h5
  obtain ⟨-, -, rfl⟩ := (runs_push_iff (b := legFloor) (by decide)).mp h6
  obtain rfl := pushAux_inv hs h7
  refine ⟨m.toNat, n1, hnat, fun h0 => ?_, ?_⟩
  · rw [hH]
    simp only [hmin'] at hX ⊢
    exact (Option.some.inj hX).symm
  · rw [hmin']
    refine mkSt_eq ?_ rfl hpc rfl
    simp [legStartPool, map_eraseIdx', PoolItem.bytes]

/-! ## A slot on the items of the witness -/

/-- The signature arguments of slot `j`'s multisig for the selected entries `es`, top first. -/
def slotSigs (params : LegacyParams) (w : List ByteArray) (j : Fin 3)
    (es : List (Fin params.K)) : List ByteArray :=
  legShortSig params w j.succ ::
    (es.reverse.map params.dummySig ++ [legScalarSig params w j.succ])

/-- The public keys of slot `j`'s multisig, top first: `B`, the dummy keys, and `A`. -/
def slotKeys (params : LegacyParams) (w : List ByteArray) (j : Fin 3) : List ByteArray :=
  legKeyB params w j.succ ::
    ((w.drop (legGroupStart params j + 2 * params.t j)).take (params.t j) ++
      [legKeyA params w j.succ])

theorem retOK_pair {B Sg : ByteArray} (hB : parseStrictDER B = none) (hBs : B.size ≠ 20)
    (hB4 : 4 < B.size) (hSg : parseStrictDER Sg ≠ none) (hSg4 : 4 < Sg.size) : RetOK [B, Sg] := by
  refine ⟨?_, [], B, Sg, rfl, hB4, hSg4, hSg⟩
  intro i v hv hder
  rcases i with _ | _ | i
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
    subst hv
    exact absurd hB hder
  · exact ⟨0, B, rfl, rfl, hBs⟩
  · simp at hv

theorem RetOK.snoc4 {Ret : List ByteArray} (h : RetOK Ret) {B A T Sg : ByteArray}
    (hB : parseStrictDER B = none) (hA : parseStrictDER A = none) (hAs : A.size ≠ 20)
    (hTs : T.size ≠ 20) (hT4 : 4 < T.size) (hSg : parseStrictDER Sg ≠ none) (hSg4 : 4 < Sg.size) :
    RetOK (Ret ++ [B, A, T, Sg]) := by
  refine ⟨?_, Ret ++ [B, A], T, Sg, by simp, hT4, hSg4, hSg⟩
  intro i v hv hder
  by_cases hi : i < Ret.length
  · rw [List.getElem?_append_left hi] at hv
    obtain ⟨i', v', rfl, hv', hsz⟩ := h.der_nbr i v hv hder
    exact ⟨i', v', rfl, by rw [List.getElem?_append_left (by omega)]; exact hv', hsz⟩
  · rw [List.getElem?_append_right (by omega)] at hv
    obtain ⟨k, hk⟩ : ∃ k, i - Ret.length = k := ⟨_, rfl⟩
    rw [hk] at hv
    rcases k with _ | _ | _ | _ | k
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
      subst hv
      exact absurd hB hder
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv
      subst hv
      exact absurd hA hder
    · refine ⟨i - 1, A, by omega, ?_, hAs⟩
      rw [getElem?_append_at (j := 1) (by omega)]
      rfl
    · refine ⟨i - 1, T, by omega, ?_, hTs⟩
      rw [getElem?_append_at (j := 2) (by omega)]
      rfl
    · simp at hv

/-- What the selections of a slot do to the pool. -/
theorem extractSlot_facts {params : LegacyParams} {j : Fin 3} {mi : ByteArray}
    {I : List ByteArray} {pool pool' : List (PoolItem params)} {s : ScalarEntry params}
    {es : List (Fin params.K)}
    (h : extractSlot params j mi I pool = some (.inl (s, es, pool'))) :
    es.length = I.length ∧ pool'.length + I.length + 1 = pool.length ∧ pool'.Sublist pool ∧
      (PoolPairs pool → PoolPairs pool') ∧
      (PoolItem.scal s :: (es.map PoolItem.dum ++ pool')).Perm pool ∧
      ∃ i, i ≤ params.scalarBound j ∧ pool[i]? = some (.scal s) := by
  obtain ⟨m, -, hsc, hsel⟩ := extractSlot_inl h
  obtain ⟨h1, h2, h3, h4, h5⟩ := auxSel_facts hsel
  have hlen := length_eraseIdx_of_getElem? hsc
  refine ⟨h1, by omega, h3.trans (List.eraseIdx_sublist _ _),
    fun hP => h4 (hP.eraseIdx fun e => by rw [hsc]; simp), ?_, _, Nat.min_le_right _ _, hsc⟩
  exact (h5.cons _).trans (perm_cons_eraseIdx hsc)

/-- An accepting run of auxiliary slot `j` at its place in the witness. -/
theorem slot_step {params : LegacyParams} (hs : LegacySetupOK params) (hK : params.K ≤ 10000)
    (hN : ∀ i, params.Ns i ≤ 10000)
    (hsha : ∀ b, (ops.sha1 b).size = 20) (hash20 : ∀ (j : Fin 3) U, (legAuxHash ops j U).size = 20)
    {w : List ByteArray} (hw : w.length = params.expectedStackLen) (j : Fin 3)
    {pool : List (PoolItem params)} {Ret : List ByteArray}
    (hRet : RetOK Ret) (hRl : Ret.length = 2 + 4 * (j : ℕ))
    (hpl : pool.length = params.poolLen j) (hPairs : PoolPairs pool)
    {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (legSlot params j)
      (mkSt (pool.map PoolItem.bytes ++ (Ret ++ w.drop (legGroupStart params j))) n pc pb) st') :
    (∃ e, extractSlot params j (legScalarIdx params w j.succ) (legIdxRun params w j) pool =
        some (.inr e) ∧ ops.sha1 (legScalarSig params w j.succ) = params.auxCom e) ∨
    ∃ s es pool' n',
      extractSlot params j (legScalarIdx params w j.succ) (legIdxRun params w j) pool =
        some (.inl (s, es, pool')) ∧
      ops.sha1 (legScalarSig params w j.succ) = params.scalarComAt s ∧
      (∀ m e, es[m]? = some e → legAuxHash ops j (w.getD
        (legGroupStart params j + params.t j + (params.t j - 1 - m)) ByteArray.empty) =
          params.auxCom e) ∧
      (legShortSig params w j.succ).size = params.D j.succ ∧
      checkMultisigLoop ops ver (multisigScriptCode ver script pb (slotSigs params w j es))
        (slotSigs params w j es) (slotKeys params w j) = some true ∧
      RetOK (Ret ++ [legKeyB params w j.succ, legKeyA params w j.succ,
        legShortSig params w j.succ, legScalarSig params w j.succ]) ∧
      st' = mkSt (pool'.map PoolItem.bytes ++ ((Ret ++ [legKeyB params w j.succ,
        legKeyA params w j.succ, legShortSig params w j.succ, legScalarSig params w j.succ]) ++
          w.drop (legGroupStart params ((j : ℕ) + 1)))) n' (pc + (legSlot params j).size) pb := by
  obtain ⟨hg1, hg2, hp1, hp2, hp3⟩ := slot_numbers hs j
  obtain ⟨hsm1, -⟩ := slot_small hs hK hN j
  have hD : params.D j.succ < 2 ^ 31 := by
    have := hs.D_le j.succ
    have hmax : MAX_PUSH = 520 := rfl
    omega
  have hlen : legGroupStart params j + 3 * params.t j + 5 ≤ w.length := by omega
  have hsplit := drop_group w (legGroupStart params j) (params.t j) ByteArray.empty hlen
  have hB : w.getD (legGroupStart params j + 3 * params.t j) ByteArray.empty =
      legKeyB params w j.succ := by rw [legKeyB, Fin.cases_succ]
  have hA : w.getD (legGroupStart params j + 3 * params.t j + 1) ByteArray.empty =
      legKeyA params w j.succ := by rw [legKeyA, Fin.cases_succ]
  have hT : w.getD (legGroupStart params j + 3 * params.t j + 2) ByteArray.empty =
      legShortSig params w j.succ := by rw [legShortSig, Fin.cases_succ]
  have hSg : w.getD (legGroupStart params j + 3 * params.t j + 3) ByteArray.empty =
      legScalarSig params w j.succ := by rw [legScalarSig, legScalarSigPos, Fin.cases_succ]
  have hmi : w.getD (legGroupStart params j + 3 * params.t j + 4) ByteArray.empty =
      legScalarIdx params w j.succ := by rw [legScalarIdx, Fin.cases_succ]
  rw [hsplit, hB, hA, hT, hSg, hmi] at hrun
  have hIl : ((w.drop (legGroupStart params j)).take (params.t j)).length = params.t j :=
    length_take_drop w (by omega)
  have hOl : ((w.drop (legGroupStart params j + params.t j)).take (params.t j)).length =
      params.t j := length_take_drop w (by omega)
  have hPl : ((w.drop (legGroupStart params j + 2 * params.t j)).take (params.t j)).length =
      params.t j := length_take_drop w (by omega)
  rcases slot_inv hs hsha (hash20 j) hRet hIl hOl hPl (by rw [LegacyParams.zeta]; omega) hPairs
    (by omega) (by omega) hsm1 hD hrun with ⟨e, hex, hsh⟩ |
    ⟨s, es, pool', n', hex, hsh, hopen, hTsz, hcm, rfl⟩
  · exact Or.inl ⟨e, hex, hsh⟩
  right
  obtain ⟨hesl, -⟩ := extractSlot_facts hex
  have hkl : (slotSigs params w j es).length = (slotKeys params w j).length := by
    simp only [slotSigs, slotKeys, List.length_cons, List.length_append, List.length_map,
      List.length_reverse, List.length_nil]
    omega
  obtain ⟨k0, hk0, hc0⟩ := checkMultisigLoop_all' hkl hcm (i := 0)
    (s := legShortSig params w j.succ) rfl
  obtain rfl : legKeyB params w j.succ = k0 := Option.some.inj hk0
  have hlast : (slotSigs params w j es)[params.t j + 1]? =
      some (legScalarSig params w j.succ) := by
    rw [slotSigs, List.getElem?_cons_succ, getElem?_append_at (j := 0)
      (by rw [List.length_map, List.length_reverse]; omega)]
    rfl
  obtain ⟨k1, hk1, hc1⟩ := checkMultisigLoop_all' hkl hcm hlast
  have hlastK : (slotKeys params w j)[params.t j + 1]? = some (legKeyA params w j.succ) := by
    rw [slotKeys, List.getElem?_cons_succ, getElem?_append_at (j := 0) (by omega)]
    rfl
  obtain rfl : legKeyA params w j.succ = k1 := Option.some.inj (hlastK.symm.trans hk1)
  have hd0 := checkSig_true_der hc0
  have hd1 := checkSig_true_der hc1
  have hne := hs.D_ne j.succ
  refine ⟨s, es, pool', n', hex, hsh, ?_, hTsz, hcm,
    hRet.snoc4 hd0.2.2.2.2.1 hd1.2.2.2.2.1 (by omega) (by omega) (by omega) hd1.1 (by omega), ?_⟩
  · intro m e hm
    have hm' : m < es.length := (List.getElem?_eq_some_iff.mp hm).1
    rw [← getD_take_drop w (legGroupStart params j + params.t j) (params.t j)
      (i := params.t j - 1 - m) (by omega)]
    exact hopen m e hm
  · rw [hg1]

/-! ## The selections of the extractor are distinct and eligible -/

/-- A number that separates the lists of the pool: the list of a scalar commitment, `4` for the
floor and `5` for the auxiliary list. -/
def PoolItem.tag {params : LegacyParams} : PoolItem params → ℕ
  | .com _ => 5
  | .dum _ => 5
  | .floor => 4
  | .scal s => s.slot

theorem tag_scalList {params : LegacyParams} {i : Fin 4} {x : PoolItem params}
    (h : x ∈ scalList params i) : x.tag = i := by
  obtain ⟨k, rfl⟩ := mem_scalList.mp h
  rfl

theorem tag_auxList {params : LegacyParams} {x : PoolItem params} (h : x ∈ auxList params) :
    x.tag = 5 := by
  obtain ⟨e, rfl | rfl⟩ := mem_auxList.mp h <;> rfl

theorem nodup_scalList (params : LegacyParams) (i : Fin 4) : (scalList params i).Nodup :=
  (List.nodup_finRange _).map fun a b h => by simpa using h

theorem nodup_auxList (params : LegacyParams) : (auxList params).Nodup := by
  unfold auxList
  rw [List.nodup_flatMap]
  refine ⟨fun e _ => by simp, (List.nodup_finRange _).imp ?_⟩
  intro a b hab x hx hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with h | h <;> cases h <;> exact hab rfl

/-- The pool together with slot 0's commitment has no repeated item. -/
theorem nodup_startPool (params : LegacyParams) {q0 : ℕ} (h0 : q0 < params.Ns 0) :
    (PoolItem.scal ⟨0, ⟨q0, h0⟩⟩ :: legStartPool params q0).Nodup := by
  have hq := scalList_getElem? params 0 h0
  have h0nd : (PoolItem.scal ⟨0, ⟨q0, h0⟩⟩ :: (scalList params 0).eraseIdx q0).Nodup :=
    (perm_cons_eraseIdx hq).nodup_iff.mpr (nodup_scalList params 0)
  have hperm : (PoolItem.scal ⟨0, ⟨q0, h0⟩⟩ :: legStartPool params q0).Perm
      ((auxList params ++ (PoolItem.floor :: (scalList params 1 ++
        (scalList params 2 ++ scalList params 3)))) ++
        (PoolItem.scal ⟨0, ⟨q0, h0⟩⟩ :: (scalList params 0).eraseIdx q0)) := by
    have heq : legStartPool params q0 = (auxList params ++ (PoolItem.floor ::
        (scalList params 1 ++ (scalList params 2 ++ scalList params 3)))) ++
        (scalList params 0).eraseIdx q0 := by
      simp [legStartPool]
    rw [heq]
    exact List.perm_middle.symm
  refine hperm.nodup_iff.mpr ?_
  have t3 : ∀ x ∈ scalList params 3, x.tag = 3 := fun x h => tag_scalList h
  have t2 : ∀ x ∈ scalList params 2, x.tag = 2 := fun x h => tag_scalList h
  have t1 : ∀ x ∈ scalList params 1, x.tag = 1 := fun x h => tag_scalList h
  have t23 : ∀ x ∈ scalList params 2 ++ scalList params 3, 2 ≤ x.tag ∧ x.tag ≤ 3 := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · have := t2 x h
      omega
    · have := t3 x h
      omega
  have t123 : ∀ x ∈ scalList params 1 ++ (scalList params 2 ++ scalList params 3),
      1 ≤ x.tag ∧ x.tag ≤ 3 := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · have := t1 x h
      omega
    · have := t23 x h
      omega
  have tF : ∀ x ∈ PoolItem.floor :: (scalList params 1 ++
      (scalList params 2 ++ scalList params 3)), 1 ≤ x.tag ∧ x.tag ≤ 4 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · show 1 ≤ 4 ∧ 4 ≤ 4
      omega
    · have := t123 x h
      omega
  have tA : ∀ x ∈ auxList params ++ (PoolItem.floor :: (scalList params 1 ++
      (scalList params 2 ++ scalList params 3))), 1 ≤ x.tag := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · rw [tag_auxList h]
      omega
    · exact (tF x h).1
  have tB : ∀ x ∈ PoolItem.scal ⟨0, ⟨q0, h0⟩⟩ :: (scalList params 0).eraseIdx q0,
      x.tag = 0 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · rfl
    · exact tag_scalList ((List.eraseIdx_sublist _ _).subset h)
  refine List.Nodup.append ?_ h0nd fun x hA hB => by
    have := tA x hA
    have := tB x hB
    omega
  refine (nodup_auxList params).append (List.nodup_cons.mpr ⟨fun h => ?_, ?_⟩) fun x hA hB => by
    have := tag_auxList hA
    have := tF x hB
    omega
  · have h43 : 4 ≤ 3 := (t123 _ h).2
    omega
  · exact (nodup_scalList params 1).append ((nodup_scalList params 2).append
      (nodup_scalList params 3) fun x hA hB => by
        have := t2 x hA
        have := t3 x hB
        omega) fun x hA hB => by
        have := t1 x hA
        have := t23 x hB
        omega

/-- A scalar commitment near the top of the start pool belongs to an early list. -/
theorem startPool_scal {params : LegacyParams} {q0 i : ℕ} {s : ScalarEntry params}
    (h : (legStartPool params q0)[i]? = some (.scal s)) :
    (i ≤ 2 * params.K + params.Ns 1 → s.slot = 1) ∧
    (i ≤ 2 * params.K + params.Ns 1 + params.Ns 2 → s.slot = 1 ∨ s.slot = 2) := by
  unfold legStartPool at h
  rw [List.getElem?_append] at h
  split at h
  · obtain ⟨e, he | he⟩ := mem_auxList.mp (List.mem_of_getElem? h) <;> cases he
  rename_i hi
  rw [length_auxList] at hi h
  obtain ⟨k, hk⟩ : ∃ k, i - 2 * params.K = k := ⟨_, rfl⟩
  rw [hk] at h
  rcases k with _ | k
  · simp at h
  rw [List.getElem?_cons_succ, List.getElem?_append] at h
  split at h
  · obtain ⟨x, hx⟩ := mem_scalList.mp (List.mem_of_getElem? h)
    cases hx
    exact ⟨fun _ => rfl, fun _ => Or.inl rfl⟩
  rename_i h1
  rw [length_scalList] at h1 h
  rw [List.getElem?_append] at h
  split at h
  · obtain ⟨x, hx⟩ := mem_scalList.mp (List.mem_of_getElem? h)
    cases hx
    exact ⟨fun hle => absurd hle (by omega), fun _ => Or.inr rfl⟩
  rename_i h2
  rw [length_scalList] at h2
  exact ⟨fun hle => absurd hle (by omega), fun hle => absurd hle (by omega)⟩

/-- The scalar commitments of the four slots are distinct and eligible, and no auxiliary entry
is opened twice. -/
theorem selection_facts {params : LegacyParams} (hs : LegacySetupOK params) {q0 : ℕ}
    (h0 : q0 < params.Ns 0) {mi1 mi2 mi3 : ByteArray} {I1 I2 I3 : List ByteArray}
    {s1 s2 s3 : ScalarEntry params} {es1 es2 es3 : List (Fin params.K)}
    {p1 p2 p3 : List (PoolItem params)} (hI1 : I1.length = params.t 0)
    (h1 : extractSlot params 0 mi1 I1 (legStartPool params q0) = some (.inl (s1, es1, p1)))
    (h2 : extractSlot params 1 mi2 I2 p1 = some (.inl (s2, es2, p2)))
    (h3 : extractSlot params 2 mi3 I3 p2 = some (.inl (s3, es3, p3))) :
    Function.Injective (![⟨0, ⟨q0, h0⟩⟩, s1, s2, s3] : Fin 4 → ScalarEntry params) ∧
    (∀ i : Fin 4, ((![⟨0, ⟨q0, h0⟩⟩, s1, s2, s3] : Fin 4 → ScalarEntry params) i).slot ≤ i) ∧
    (es1 ++ (es2 ++ es3)).Nodup := by
  obtain ⟨-, hl1, hsub1, -, hperm1, i1, hi1, hsc1⟩ := extractSlot_facts h1
  obtain ⟨-, -, -, -, hperm2, i2, hi2, hsc2⟩ := extractSlot_facts h2
  obtain ⟨-, -, -, -, hperm3, -⟩ := extractSlot_facts h3
  have hbig : (PoolItem.scal ⟨0, ⟨q0, h0⟩⟩ :: PoolItem.scal s1 :: (es1.map PoolItem.dum ++
      (PoolItem.scal s2 :: (es2.map PoolItem.dum ++ (PoolItem.scal s3 ::
        (es3.map PoolItem.dum ++ p3)))))).Nodup := by
    refine (List.Perm.nodup_iff ?_).mpr (nodup_startPool params h0)
    refine List.Perm.cons _ (List.Perm.trans ?_ hperm1)
    refine List.Perm.cons _ (List.Perm.append_left _ (List.Perm.trans ?_ hperm2))
    exact List.Perm.cons _ (List.Perm.append_left _ hperm3)
  have hsubS : List.Sublist [PoolItem.scal ⟨0, ⟨q0, h0⟩⟩, PoolItem.scal s1, PoolItem.scal s2,
      PoolItem.scal s3] (PoolItem.scal ⟨0, ⟨q0, h0⟩⟩ :: PoolItem.scal s1 ::
        (es1.map PoolItem.dum ++ (PoolItem.scal s2 :: (es2.map PoolItem.dum ++
          (PoolItem.scal s3 :: (es3.map PoolItem.dum ++ p3)))))) :=
    .cons_cons _ (.cons_cons _ ((List.Sublist.cons_cons _
      ((List.Sublist.cons_cons _ (List.nil_sublist _)).trans
        (List.sublist_append_right _ _))).trans (List.sublist_append_right _ _)))
  have hsubE : List.Sublist
      (es1.map PoolItem.dum ++ (es2.map PoolItem.dum ++ es3.map PoolItem.dum))
      (PoolItem.scal ⟨0, ⟨q0, h0⟩⟩ :: PoolItem.scal s1 ::
        (es1.map PoolItem.dum ++ (PoolItem.scal s2 :: (es2.map PoolItem.dum ++
          (PoolItem.scal s3 :: (es3.map PoolItem.dum ++ p3)))))) :=
    .cons _ (.cons _ ((List.Sublist.refl _).append (.cons _ ((List.Sublist.refl _).append
      (.cons _ (List.sublist_append_left _ _))))))
  have hndS : ([⟨0, ⟨q0, h0⟩⟩, s1, s2, s3] : List (ScalarEntry params)).Nodup :=
    List.Nodup.of_map PoolItem.scal (hbig.sublist hsubS)
  have hs1 : s1.slot = 1 := by
    refine (startPool_scal hsc1).1 ?_
    slot_arith
  have hs2 : s2.slot = 1 ∨ s2.slot = 2 := by
    obtain ⟨i', hi', hsc'⟩ := sublist_getElem? hsub1 hsc2
    refine (startPool_scal hsc').2 ?_
    have ht := hs.t_le
    have hn1 := hs.Ns_pos 1
    slot_arith
  refine ⟨?_, ?_, ?_⟩
  · refine List.nodup_ofFn.mp ?_
    rw [show List.ofFn (![⟨0, ⟨q0, h0⟩⟩, s1, s2, s3] : Fin 4 → ScalarEntry params) =
      [⟨0, ⟨q0, h0⟩⟩, s1, s2, s3] from rfl]
    exact hndS
  · intro i
    match i with
    | 0 => exact le_refl _
    | 1 =>
      show s1.slot ≤ 1
      rw [hs1]
    | 2 =>
      show s2.slot ≤ 2
      rcases hs2 with h | h
      · rw [h]
        decide
      · rw [h]
    | 3 => exact Fin.le_last _
  · refine List.Nodup.of_map PoolItem.dum ?_
    rw [List.map_append, List.map_append]
    exact hbig.sublist hsubE

theorem aux_inj_disj {K : ℕ} {t : Fin 3 → ℕ} (ess : Fin 3 → List (Fin K))
    (hl : ∀ j, (ess j).length = t j) (hnd : (ess 0 ++ (ess 1 ++ ess 2)).Nodup) :
    (∀ j, Function.Injective fun m : Fin (t j) => (ess j)[m.val]'(by rw [hl j]; exact m.isLt)) ∧
    ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint
      (Finset.univ.image fun m : Fin (t j₁) => (ess j₁)[m.val]'(by rw [hl j₁]; exact m.isLt))
      (Finset.univ.image fun m : Fin (t j₂) => (ess j₂)[m.val]'(by rw [hl j₂]; exact m.isLt)) := by
  obtain ⟨nd0, nd12, d0⟩ := List.nodup_append.mp hnd
  obtain ⟨nd1, nd2, d12⟩ := List.nodup_append.mp nd12
  have nd : ∀ j, (ess j).Nodup := fun j => by
    match j with
    | 0 => exact nd0
    | 1 => exact nd1
    | 2 => exact nd2
  have key : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → ∀ e, e ∈ ess j₁ → e ∈ ess j₂ → False := by
    intro j₁ j₂ hne e h1 h2
    fin_cases j₁ <;> fin_cases j₂ <;> first
      | exact absurd rfl hne
      | exact d0 e h1 e (List.mem_append_left _ h2) rfl
      | exact d0 e h1 e (List.mem_append_right _ h2) rfl
      | exact d12 e h1 e h2 rfl
      | exact d0 e h2 e (List.mem_append_left _ h1) rfl
      | exact d0 e h2 e (List.mem_append_right _ h1) rfl
      | exact d12 e h2 e h1 rfl
  refine ⟨fun j a b hab => Fin.ext ((nd j).getElem_inj_iff.mp hab), fun j₁ j₂ hne => ?_⟩
  rw [Finset.disjoint_left]
  intro e h1 h2
  obtain ⟨m1, -, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨m2, -, hm2⟩ := Finset.mem_image.mp h2
  exact key j₁ j₂ hne _ (List.getElem_mem _) (hm2 ▸ List.getElem_mem _)

theorem finRange_reverse_map_getElem {α β : Type*} (f : α → β) (l : List α) {t : ℕ}
    (h : l.length = t) :
    (List.finRange t).reverse.map (fun m => f (l[m.val]'(by rw [h]; exact m.isLt))) =
      l.reverse.map f := by
  subst h
  rw [List.map_reverse, List.map_reverse]
  congr 1
  apply List.ext_getElem <;> simp

theorem slotSigs_eq (params : LegacyParams) (w : List ByteArray) (j : Fin 3)
    (es : List (Fin params.K)) (h : es.length = params.t j) :
    slotSigs params w j es =
      legMultisigSigList params w j (fun m => es[m.val]'(by rw [h]; exact m.isLt)) := by
  unfold slotSigs legMultisigSigList
  rw [finRange_reverse_map_getElem params.dummySig es h]
  rfl

/-! ## What an accepting run establishes

The statements of this section are about the checks of the interpreter (`checkSig`,
`checkMultisigLoop`) and the hash equalities it tests. No property of the hash functions or of
ECDSA enters. -/

/-- The checks of auxiliary slot `j` with scalar commitment `s` and auxiliary entries `es`. -/
structure SlotRun (ops : CryptoOps) (ver : SigVersion) (script : ByteArray)
    (params : LegacyParams) (w : List ByteArray) (j : Fin 3) (s : ScalarEntry params)
    (es : List (Fin params.K)) : Prop where
  len : es.length = params.t j
  scalar : ops.sha1 (legScalarSig params w j.succ) = params.scalarComAt s
  opens : ∀ m e, es[m]? = some e → legAuxHash ops j (w.getD
    (legGroupStart params j + params.t j + (params.t j - 1 - m)) ByteArray.empty) =
      params.auxCom e
  short : (legShortSig params w j.succ).size = params.D j.succ
  multi : checkMultisigLoop ops ver
    (multisigScriptCode ver script (legOffsetV params) (slotSigs params w j es))
    (slotSigs params w j es) (slotKeys params w j) = some true
  lateH : checkSig ops ver
    (singleSigScriptCode ver script (legOffsetY params j) (legScalarSig params w j.succ))
    (legScalarSig params w j.succ) (legKeyB params w j.succ) = some true
  lateT : checkSig ops ver
    (singleSigScriptCode ver script (legOffsetY params j) (legShortSig params w j.succ))
    (legShortSig params w j.succ) (legKeyA params w j.succ) = some true

/-- The checks of an accepting run whose selections are the certificate `c`. -/
structure LegacyRun (ops : CryptoOps) (ver : SigVersion) (script : ByteArray)
    (params : LegacyParams) (w : List ByteArray) (c : LegacyCert params) : Prop where
  init_len : w.length = params.expectedStackLen
  ord : checkSig ops ver (singleSigScriptCode ver script 0 (legOrdSig w)) (legOrdSig w)
    params.pub = some true
  s0_HA : checkSig ops ver (singleSigScriptCode ver script 0 (legScalarSig params w 0))
    (legScalarSig params w 0) (legKeyA params w 0) = some true
  s0_TB : checkSig ops ver (singleSigScriptCode ver script 0 (legShortSig params w 0))
    (legShortSig params w 0) (legKeyB params w 0) = some true
  s0_TA : checkSig ops ver
    (singleSigScriptCode ver script (legOffsetV params) (legShortSig params w 0))
    (legShortSig params w 0) (legKeyA params w 0) = some true
  s0_HB : checkSig ops ver
    (singleSigScriptCode ver script (legOffsetV params) (legScalarSig params w 0))
    (legScalarSig params w 0) (legKeyB params w 0) = some true
  s0_short : (legShortSig params w 0).size = params.D 0
  scalar_hash : ∀ i : Fin 4,
    ops.sha1 (legScalarSig params w i) = params.scalarComAt (c.scalarSlot i)
  aux_open : ∀ (j : Fin 3) (m : Fin (params.t j)),
    legAuxHash ops j (legAuxOpen params w j m) = params.auxCom (c.auxEntries j m)
  short : ∀ j : Fin 3, (legShortSig params w j.succ).size = params.D j.succ
  multi : ∀ j : Fin 3, checkMultisigLoop ops ver
    (multisigScriptCode ver script (legOffsetV params) (legMultisigSigs params w c j))
    (legMultisigSigs params w c j) (slotKeys params w j) = some true
  lateH : ∀ j : Fin 3, checkSig ops ver
    (singleSigScriptCode ver script (legOffsetY params j) (legScalarSig params w j.succ))
    (legScalarSig params w j.succ) (legKeyB params w j.succ) = some true
  lateT : ∀ j : Fin 3, checkSig ops ver
    (singleSigScriptCode ver script (legOffsetY params j) (legShortSig params w j.succ))
    (legShortSig params w j.succ) (legKeyA params w j.succ) = some true
  scalar_inj : Function.Injective c.scalarSlot
  scalar_elig : ∀ i : Fin 4, (c.scalarSlot i).slot ≤ i
  aux_inj : ∀ j : Fin 3, Function.Injective (c.auxEntries j)
  aux_disj : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → Disjoint (c.auxChoice j₁) (c.auxChoice j₂)

/-- The certificate of the selections of the four slots, with the checks of the run. -/
theorem LegacyRun.of_slots {params : LegacyParams} {w : List ByteArray}
    {S : Fin 4 → ScalarEntry params} {ess : Fin 3 → List (Fin params.K)}
    (init_len : w.length = params.expectedStackLen)
    (ord : checkSig ops ver (singleSigScriptCode ver script 0 (legOrdSig w)) (legOrdSig w)
      params.pub = some true)
    (s0_HA : checkSig ops ver (singleSigScriptCode ver script 0 (legScalarSig params w 0))
      (legScalarSig params w 0) (legKeyA params w 0) = some true)
    (s0_TB : checkSig ops ver (singleSigScriptCode ver script 0 (legShortSig params w 0))
      (legShortSig params w 0) (legKeyB params w 0) = some true)
    (s0_TA : checkSig ops ver
      (singleSigScriptCode ver script (legOffsetV params) (legShortSig params w 0))
      (legShortSig params w 0) (legKeyA params w 0) = some true)
    (s0_HB : checkSig ops ver
      (singleSigScriptCode ver script (legOffsetV params) (legScalarSig params w 0))
      (legScalarSig params w 0) (legKeyB params w 0) = some true)
    (s0_short : (legShortSig params w 0).size = params.D 0)
    (hS0 : ops.sha1 (legScalarSig params w 0) = params.scalarComAt (S 0))
    (hslots : ∀ j : Fin 3, SlotRun ops ver script params w j (S j.succ) (ess j))
    (hinj : Function.Injective S) (helig : ∀ i, (S i).slot ≤ i)
    (hnd : (ess 0 ++ (ess 1 ++ ess 2)).Nodup) :
    ∃ c, mkLegacyCert params S ess = some c ∧ LegacyRun ops ver script params w c := by
  have hlen : ∀ j, (ess j).length = params.t j := fun j => (hslots j).len
  obtain ⟨hai, had⟩ := aux_inj_disj ess hlen hnd
  refine ⟨{ scalarSlot := S
            auxEntries := fun j m => (ess j)[m.val]'(by rw [hlen j]; exact m.isLt) }, ?_, ?_⟩
  · unfold mkLegacyCert
    rw [dite_eq_left hlen]
  · exact {
      init_len := init_len
      ord := ord
      s0_HA := s0_HA
      s0_TB := s0_TB
      s0_TA := s0_TA
      s0_HB := s0_HB
      s0_short := s0_short
      scalar_hash := fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · exact hS0
        · exact (hslots j).scalar
      aux_open := fun j m => (hslots j).opens m.val _ (List.getElem?_eq_getElem _)
      short := fun j => (hslots j).short
      multi := fun j => by
        have h := (hslots j).multi
        rw [slotSigs_eq params w j (ess j) (hlen j)] at h
        exact h
      lateH := fun j => (hslots j).lateH
      lateT := fun j => (hslots j).lateT
      scalar_inj := hinj
      scalar_elig := helig
      aux_inj := hai
      aux_disj := had }

theorem scalarSig_mem {params : LegacyParams} (hs : LegacySetupOK params) {w : List ByteArray}
    (hw : w.length = params.expectedStackLen) (j : Fin 3) :
    legScalarSig params w j.succ ∈ w := by
  obtain ⟨h1, h2, -⟩ := slot_numbers hs j
  rw [legScalarSig, legScalarSigPos, Fin.cases_succ]
  exact getD_mem (by omega) _

theorem legGroupStart_three (params : LegacyParams) :
    legGroupStart params 3 = params.expectedStackLen := by
  simp only [legGroupStart, auxUsed_three, LegacyParams.expectedStackLen]

/-- The pool after an ordinary slot. -/
theorem slot_pool_next {params : LegacyParams} (hs : LegacySetupOK params) {w : List ByteArray}
    (hw : w.length = params.expectedStackLen) (j : Fin 3)
    {pool pool' : List (PoolItem params)} {s : ScalarEntry params} {es : List (Fin params.K)}
    (hpl : pool.length = params.poolLen j) (hPairs : PoolPairs pool)
    (hex : extractSlot params j (legScalarIdx params w j.succ) (legIdxRun params w j) pool =
      some (.inl (s, es, pool'))) :
    es.length = params.t j ∧ pool'.length = params.poolLen ((j : ℕ) + 1) ∧ PoolPairs pool' := by
  obtain ⟨hg1, hg2, hp1, -⟩ := slot_numbers hs j
  obtain ⟨h1, h2, -, h4, -⟩ := extractSlot_facts hex
  have hIl : (legIdxRun params w j).length = params.t j := length_take_drop w (by omega)
  exact ⟨by omega, by omega, h4 hPairs⟩

/-- The script is the sequence of its blocks. -/
theorem legacy_run_split {params : LegacyParams}
    (pH : Parses (legHead params)) (pB : Parses (legSlot0Before (params.D 0)))
    (pP : Parses (legPool params)) (pS : ∀ j, Parses (legSlot params j))
    (pL : ∀ j, Parses (legLateBody params j)) {st st' : ExecState}
    (h : Runs ops ver script (legacyFourScript params) st st') :
    ∃ a1 a2 a3 a4 a5 a6 a7 a8 b0 c0 b1 c1 b2,
      Runs ops ver script (legHead params) st a1 ∧
      Runs ops ver script (legSlot0Before (params.D 0)) a1 a2 ∧
      Runs ops ver script (ByteArray.mk #[OP_CODESEPARATOR]) a2 a3 ∧
      Runs ops ver script legSlot0After a3 a4 ∧
      Runs ops ver script (legPool params) a4 a5 ∧
      Runs ops ver script (legSlot params 0) a5 a6 ∧
      Runs ops ver script (legSlot params 1) a6 a7 ∧
      Runs ops ver script (legSlot params 2) a7 a8 ∧
      Runs ops ver script (ByteArray.mk #[OP_CODESEPARATOR]) a8 b0 ∧
      Runs ops ver script (legLateBody params 0) b0 c0 ∧
      Runs ops ver script (ByteArray.mk #[OP_CODESEPARATOR]) c0 b1 ∧
      Runs ops ver script (legLateBody params 1) b1 c1 ∧
      Runs ops ver script (ByteArray.mk #[OP_CODESEPARATOR]) c1 b2 ∧
      Runs ops ver script (legLateBody params 2) b2 st' := by
  have pSep : Parses (ByteArray.mk #[OP_CODESEPARATOR]) :=
    parses_ops [OP_CODESEPARATOR] (by decide)
  have pA : Parses legSlot0After :=
    parses_ops [OP_CHECKSIGVERIFY, OP_2DUP, OP_CHECKSIGVERIFY] (by decide)
  have pLate : ∀ j, Parses (legLate params j) := fun j => pSep.append (pL j)
  have pPre : Parses (legPreV params) := (pH.append pB).append pSep
  have pMid : Parses (legMid params) :=
    (((pA.append pP).append (pS 0)).append (pS 1)).append (pS 2)
  have pL12 : Parses (legLate params 1 ++ legLate params 2) := (pLate 1).append (pLate 2)
  have pL012 : Parses (legLate params 0 ++ (legLate params 1 ++ legLate params 2)) :=
    (pLate 0).append pL12
  obtain ⟨a3, hPre, hV⟩ := (Runs.append_iff pPre (pMid.append pL012)).mp h
  obtain ⟨a8, hMid, hLates⟩ := (Runs.append_iff pMid pL012).mp hV
  obtain ⟨c0, hL0, hL12⟩ := (Runs.append_iff (pLate 0) pL12).mp hLates
  obtain ⟨c1, hL1, hL2⟩ := (Runs.append_iff (pLate 1) (pLate 2)).mp hL12
  obtain ⟨a2, hHB, hS⟩ := (Runs.append_iff (pH.append pB) pSep).mp hPre
  obtain ⟨a1, hH, hB⟩ := (Runs.append_iff pH pB).mp hHB
  obtain ⟨a7, hM3, hS2⟩ :=
    (Runs.append_iff (((pA.append pP).append (pS 0)).append (pS 1)) (pS 2)).mp hMid
  obtain ⟨a6, hM2, hS1⟩ := (Runs.append_iff ((pA.append pP).append (pS 0)) (pS 1)).mp hM3
  obtain ⟨a5, hM1, hS0⟩ := (Runs.append_iff (pA.append pP) (pS 0)).mp hM2
  obtain ⟨a4, hA, hP⟩ := (Runs.append_iff pA pP).mp hM1
  obtain ⟨b0, hs0, hb0⟩ := (Runs.append_iff pSep (pL 0)).mp hL0
  obtain ⟨b1, hs1, hb1⟩ := (Runs.append_iff pSep (pL 1)).mp hL1
  obtain ⟨b2, hs2, hb2⟩ := (Runs.append_iff pSep (pL 2)).mp hL2
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, b0, c0, b1, c1, b2, hH, hB, hS, hA, hP, hS0, hS1, hS2,
    hs0, hb0, hs1, hb1, hs2, hb2⟩

/-- **The run of the script.** A run that ends with a true item on top either selected, in some
slot, an auxiliary commitment that is the SHA-1 of that slot's scalar signature, or it has a
certificate with all the checks of `LegacyRun`. The extractor computes which. -/
theorem legacy_run_cases {params : LegacyParams} (hs : LegacySetupOK params)
    (hK : params.K ≤ 10000) (hN : ∀ i, params.Ns i ≤ 10000)
    (hsha : ∀ b, (ops.sha1 b).size = 20) (hash20 : ∀ (j : Fin 3) U, (legAuxHash ops j U).size = 20)
    {w : List ByteArray} (hwl : w.length ≤ MAX_STACK) {st' : ExecState}
    (hrun : Runs ops ver script (legacyFourScript params) (mkSt w 0 0 0) st')
    (hfin : ∃ top rest, st'.stack = top :: rest ∧ castToBool top = true) :
    ∃ res, extractLegacy params w = some res ∧
      match res with
      | .inl c => LegacyRun ops ver script params w c
      | .inr (e, pre) => pre ∈ w ∧ ops.sha1 pre = params.auxCom e := by
  have hmaxS : MAX_STACK = 1000 := rfl
  have hmaxP : MAX_PUSH = 520 := rfl
  have ht := hs.t_le
  have hL : params.expectedStackLen < 2 ^ 31 := by
    unfold LegacyParams.expectedStackLen
    omega
  have hD : ∀ i, params.D i < 2 ^ 31 := fun i => by
    have := hs.D_le i
    omega
  have hN0 := hN 0
  have hNp0 := hs.Ns_pos 0
  have hc3 : params.poolLen 3 + 5 < 2 ^ 31 := by
    have := hN 1
    have := hN 2
    have := hN 3
    unfold LegacyParams.poolLen
    omega
  have pS : ∀ j : Fin 3, Parses (legSlot params j) := fun j =>
    parses_legSlot (slot_small hs hK hN j).1 (slot_small hs hK hN j).2 (hD j.succ)
  have pL : ∀ j : Fin 3, Parses (legLateBody params j) := fun j => ⟨_, parse_lateBody rfl hc3⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, b0, c0, b1, c1, b2, hH, hB, hSep, hA, hP, hS0, hS1, hS2,
    hs0, hb0, hs1, hb1, hs2, hb2⟩ := legacy_run_split (parses_legHead hL hs.pub_size)
      ⟨_, parse_slot0Before (hD 0)⟩ (parses_legPool hs (by omega)) pS pL hrun
  have hsep1 : (ByteArray.mk #[OP_CODESEPARATOR]).size = 1 := rfl
  have hpbV : 0 + (legHead params).size + (legSlot0Before (params.D 0)).size + 1 =
      legOffsetV params := by
    simp only [legOffsetV, legPreV, ByteArray.size_append]
    omega
  have hpbY0 : legOffsetV params + legSlot0After.size + (legPool params).size +
      (legSlot params 0).size + (legSlot params 1).size + (legSlot params 2).size + 1 =
      legOffsetY params 0 := by
    simp only [legOffsetY, legOffsetV, legMid, ByteArray.size_append]
    omega
  have hpbY1 : legOffsetY params 0 + (legLateBody params 0).size + 1 = legOffsetY params 1 := by
    simp only [legOffsetY, legLate_size]
    omega
  have hpbY2 : legOffsetY params 1 + (legLateBody params 1).size + 1 = legOffsetY params 2 := by
    simp only [legOffsetY, legLate_size]
    omega
  -- the head and slot 0
  obtain ⟨sig, R1, n1, hw1, hwlen, hord, rfl⟩ := head_inv hL hs.pub_size (by omega) hH
  obtain ⟨A, T, B, Sg, R, n2, rfl, hHA, hT0, hTB, rfl⟩ := slot0Before_inv (hD 0) hB
  obtain rfl := sep_inv hSep
  obtain ⟨A', T', B', Sg', R', n4, hinj, hTA, hHB, rfl⟩ := slot0After_inv hA
  simp only [List.cons.injEq] at hinj
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hinj
  rw [hpbV] at hTA hHB hP
  have hlen6 : 6 ≤ w.length := by
    rw [hwlen]
    unfold LegacyParams.expectedStackLen
    omega
  have hw5 : w.drop 5 = R := by
    rw [hw1]
    rfl
  have hR : R = legScalarIdx params w 0 :: w.drop (legGroupStart params ((0 : Fin 3) : ℕ)) := by
    rw [← hw5, drop_eq_getD_cons (by omega) ByteArray.empty]
    rfl
  have eOrd : sig = legOrdSig w := by
    rw [hw1]
    rfl
  have eA : A = legKeyA params w 0 := by
    rw [hw1]
    rfl
  have eT : T = legShortSig params w 0 := by
    rw [hw1]
    rfl
  have eB : B = legKeyB params w 0 := by
    rw [hw1]
    rfl
  have eSg : Sg = legScalarSig params w 0 := by
    rw [hw1]
    rfl
  have dTB := checkSig_true_der hTB
  have dHA := checkSig_true_der hHA
  have hBsz := dTB.2.2.2.2.2
  have hSg9 := dHA.2.1
  have hRet0 : RetOK [B, Sg] := retOK_pair dTB.2.2.2.2.1 (by omega) (by omega) dHA.1 (by omega)
  rw [eOrd] at hord
  rw [eSg, eA] at hHA
  rw [eT, eB] at hTB
  rw [eT, eA] at hTA
  rw [eSg, eB] at hHB
  rw [eT] at hT0
  -- the pool
  rw [hR] at hP
  obtain ⟨m0, n5, hnat0, hsha0, rfl⟩ := pool_inv hs (by omega) hP
  have h0 : min m0 (params.Ns 0 - 1) < params.Ns 0 := by omega
  have hsha0' := hsha0 h0
  rw [eSg] at hsha0'
  have hP0len : (legStartPool params (min m0 (params.Ns 0 - 1))).length =
      params.poolLen ((0 : Fin 3) : ℕ) := by
    have he := length_eraseIdx_of_getElem? (scalList_getElem? params 0 h0)
    rw [length_scalList] at he
    simp only [legStartPool, List.length_append, List.length_cons, length_auxList,
      length_scalList, LegacyParams.poolLen, Fin.val_zero, auxUsed_zero]
    omega
  have hPP0 := poolPairs_startPool params (min m0 (params.Ns 0 - 1))
  -- slot 1
  rcases slot_step hs hK hN hsha hash20 hwlen 0 hRet0 rfl hP0len hPP0 hS0 with
    ⟨e, hex1, hsh1⟩ | ⟨s1, es1, p1, n6, hex1, hsc1, hop1, hT1, hcm1, hRet1, rfl⟩
  · refine ⟨.inr (e, legScalarSig params w 1), ?_, scalarSig_mem hs hwlen 0, hsh1⟩
    simp only [extractLegacy, hnat0, Option.bind_some, dite_eq_left h0, hex1]
  obtain ⟨hl1, hpl1, hPP1⟩ := slot_pool_next hs hwlen 0 hP0len hPP0 hex1
  -- slot 2
  rcases slot_step hs hK hN hsha hash20 hwlen 1 hRet1 rfl hpl1 hPP1 hS1 with
    ⟨e, hex2, hsh2⟩ | ⟨s2, es2, p2, n7, hex2, hsc2, hop2, hT2, hcm2, hRet2, rfl⟩
  · refine ⟨.inr (e, legScalarSig params w 2), ?_, scalarSig_mem hs hwlen 1, hsh2⟩
    simp only [extractLegacy, hnat0, Option.bind_some, dite_eq_left h0, hex1, hex2]
  obtain ⟨hl2, hpl2, hPP2⟩ := slot_pool_next hs hwlen 1 hpl1 hPP1 hex2
  -- slot 3
  rcases slot_step hs hK hN hsha hash20 hwlen 2 hRet2 rfl hpl2 hPP2 hS2 with
    ⟨e, hex3, hsh3⟩ | ⟨s3, es3, p3, n8, hex3, hsc3, hop3, hT3, hcm3, hRet3, rfl⟩
  · refine ⟨.inr (e, legScalarSig params w 3), ?_, scalarSig_mem hs hwlen 2, hsh3⟩
    simp only [extractLegacy, hnat0, Option.bind_some, dite_eq_left h0, hex1, hex2, hex3]
  obtain ⟨hl3, hpl3, -⟩ := slot_pool_next hs hwlen 2 hpl2 hPP2 hex3
  -- the deferred checks
  have hdrop : w.drop (legGroupStart params (((2 : Fin 3) : ℕ) + 1)) = [] :=
    List.drop_eq_nil_of_le (by
      show w.length ≤ legGroupStart params 3
      rw [legGroupStart_three, hwlen])
  have hP3 : (p3.map PoolItem.bytes).length = params.poolLen 3 := by
    rw [List.length_map]
    exact hpl3
  simp only [hdrop, List.cons_append, List.nil_append, List.append_nil] at hs0
  obtain rfl := sep_inv hs0
  rw [hpbY0] at hb0
  obtain ⟨hLH1, ok1, n9, hLT1, hok1, rfl⟩ := lateBody_inv (j := 0) rfl hc3 hP3 hb0
  obtain rfl := hok1 (by decide)
  rw [ite_eq_right (by decide), List.nil_append] at hs1
  obtain rfl := sep_inv hs1
  rw [hpbY1] at hb1
  obtain ⟨hLH2, ok2, n10, hLT2, hok2, rfl⟩ := lateBody_inv (j := 1) rfl hc3 hP3 hb1
  obtain rfl := hok2 (by decide)
  rw [ite_eq_right (by decide), List.nil_append] at hs2
  obtain rfl := sep_inv hs2
  rw [hpbY2] at hb2
  obtain ⟨hLH3, ok3, n11, hLT3, -, rfl⟩ := lateBody_inv (j := 2) rfl hc3 hP3 hb2
  obtain ⟨top, rest, hst, htop⟩ := hfin
  rw [ite_eq_left rfl] at hst
  obtain ⟨rfl, -⟩ := List.cons.inj (hst : boolBytes ok3 :: _ = top :: rest)
  rw [castToBool_boolBytes] at htop
  subst htop
  -- the certificate
  have hI1 : (legIdxRun params w 0).length = params.t 0 := by
    obtain ⟨hg1, hg2, -⟩ := slot_numbers hs 0
    exact length_take_drop w (by omega)
  obtain ⟨hinjS, heligS, hnd⟩ := selection_facts hs h0 hI1 hex1 hex2 hex3
  obtain ⟨c, hc, hrunc⟩ := LegacyRun.of_slots
    (S := ![⟨0, ⟨min m0 (params.Ns 0 - 1), h0⟩⟩, s1, s2, s3]) (ess := ![es1, es2, es3])
    hwlen hord hHA hTB hTA hHB hT0 hsha0'
    (fun j => by
      match j with
      | 0 => exact ⟨hl1, hsc1, hop1, hT1, hcm1, hLH1, hLT1⟩
      | 1 => exact ⟨hl2, hsc2, hop2, hT2, hcm2, hLH2, hLT2⟩
      | 2 => exact ⟨hl3, hsc3, hop3, hT3, hcm3, hLH3, hLT3⟩)
    hinjS heligS hnd
  refine ⟨.inl c, ?_, hrunc⟩
  simp only [extractLegacy, hnat0, Option.bind_some, dite_eq_left h0, hex1, hex2, hex3, hc]
  rfl

/-! ## Layer 1: Lemma `lem:impl`, what an accepted spend proves

No hypothesis on the hash functions enters this layer. `CryptoSpec` turns the signature checks
of the run into ECDSA verification conditions; the hash equalities are statements about the
items of the initial stack, not about preimages. -/

/-- **The ordinary relation of the four-slot PQSB-legacy script** (Section 7.2 and Appendix
`app:script`, "Extractor"), stated on the layout accessors of the initial stack. For the
certificate `c`:

* the initial stack has the expected number of items and the co-signature verifies on `Scr`;
* the scalar commitments of the four slots are distinct and each comes from a list of its own
  slot or an earlier one; the auxiliary entries of a slot are distinct and the slots' entries
  are pairwise disjoint;
* the scalar signature of slot `i` hashes to its scalar commitment, and every auxiliary opening
  hashes to its auxiliary commitment;
* every selected dummy signature verifies in its slot's multisig, on the code `V` with all
  signature arguments of the multisig deleted;
* in every slot the four ECDSA verifications of `Σ` and `T` under `A` and `B` hold, on the
  digests of the script codes that the `OP_CODESEPARATOR`s and `FindAndDelete` select. -/
structure LegacyOrdinary {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (ops : CryptoOps) (C : CurveData q E)
    (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E)
    (params : LegacyParams) (initStack : List ByteArray) (c : LegacyCert params) : Prop where
  init_len      : initStack.length = params.expectedStackLen
  ord_ecv       : ∃ (P : E) (rO sO : ℕ) (vO : Fin 256),
    decodePt params.pub = some P ∧
    parseStrictDER (legOrdSig initStack) = some (rO, sO, vO) ∧
    0 < rO ∧ rO < q ∧ 0 < sO ∧ sO < q ∧
    ECV C.G C.xc P (dig .base (legSingleCode (legCodeScr params) (legOrdSig initStack)) vO)
      (rO : ZMod q) (sO : ZMod q)
  scalar_inj    : Function.Injective c.scalarSlot
  scalar_elig   : ∀ i : Fin 4, (c.scalarSlot i).slot ≤ i
  aux_inj       : ∀ j : Fin 3, Function.Injective (c.auxEntries j)
  aux_disj      : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → Disjoint (c.auxChoice j₁) (c.auxChoice j₂)
  scalar_hash   : ∀ i : Fin 4,
    ops.sha1 (legScalarSig params initStack i) = params.scalarComAt (c.scalarSlot i)
  aux_open      : ∀ (j : Fin 3) (m : Fin (params.t j)),
    legAuxHash ops j (legAuxOpen params initStack j m) = params.auxCom (c.auxEntries j m)
  aux_dummy_ecv : ∀ (j : Fin 3) (m : Fin (params.t j)),
    ∃ (Pd : E) (rD sD : ℕ) (vD : Fin 256),
      decodePt (legAuxPub params initStack j m) = some Pd ∧
      parseStrictDER (params.dummySig (c.auxEntries j m)) = some (rD, sD, vD) ∧
      0 < rD ∧ rD < q ∧ 0 < sD ∧ sD < q ∧
      ECV C.G C.xc Pd
        (dig .base (legMultisigCode (legCodeV params) (legMultisigSigs params initStack c j)) vD)
        (rD : ZMod q) (sD : ZMod q)
  slot0_ecv     :
    ∃ (A B : E) (rH sH : ℕ) (vH : Fin 256) (xT tT : ℕ) (vT : Fin 256),
      decodePt (legKeyA params initStack 0) = some A ∧
      decodePt (legKeyB params initStack 0) = some B ∧
      parseStrictDER (legScalarSig params initStack 0) = some (rH, sH, vH) ∧
      parseStrictDER (legShortSig params initStack 0) = some (xT, tT, vT) ∧
      0 < rH ∧ rH < q ∧ 0 < sH ∧ sH < q ∧
      0 < xT ∧ xT < q ∧ 0 < tT ∧ tT < q ∧
      derLen xT + derLen tT + 7 ≤ params.D 0 ∧
      ECV C.G C.xc A
        (dig .base (legSingleCode (legCodeScr params) (legScalarSig params initStack 0)) vH)
        (rH : ZMod q) (sH : ZMod q) ∧
      ECV C.G C.xc B
        (dig .base (legSingleCode (legCodeV params) (legScalarSig params initStack 0)) vH)
        (rH : ZMod q) (sH : ZMod q) ∧
      ECV C.G C.xc B
        (dig .base (legSingleCode (legCodeScr params) (legShortSig params initStack 0)) vT)
        (xT : ZMod q) (tT : ZMod q) ∧
      ECV C.G C.xc A
        (dig .base (legSingleCode (legCodeV params) (legShortSig params initStack 0)) vT)
        (xT : ZMod q) (tT : ZMod q)
  slot_aux_ecv  : ∀ j : Fin 3,
    ∃ (A B : E) (rH sH : ℕ) (vH : Fin 256) (xT tT : ℕ) (vT : Fin 256),
      decodePt (legKeyA params initStack j.succ) = some A ∧
      decodePt (legKeyB params initStack j.succ) = some B ∧
      parseStrictDER (legScalarSig params initStack j.succ) = some (rH, sH, vH) ∧
      parseStrictDER (legShortSig params initStack j.succ) = some (xT, tT, vT) ∧
      0 < rH ∧ rH < q ∧ 0 < sH ∧ sH < q ∧
      0 < xT ∧ xT < q ∧ 0 < tT ∧ tT < q ∧
      derLen xT + derLen tT + 7 ≤ params.D j.succ ∧
      ECV C.G C.xc A
        (dig .base (legMultisigCode (legCodeV params) (legMultisigSigs params initStack c j)) vH)
        (rH : ZMod q) (sH : ZMod q) ∧
      ECV C.G C.xc B
        (dig .base (legSingleCode (legCodeY params j) (legScalarSig params initStack j.succ)) vH)
        (rH : ZMod q) (sH : ZMod q) ∧
      ECV C.G C.xc B
        (dig .base (legMultisigCode (legCodeV params) (legMultisigSigs params initStack c j)) vT)
        (xT : ZMod q) (tT : ZMod q) ∧
      ECV C.G C.xc A
        (dig .base (legSingleCode (legCodeY params j) (legShortSig params initStack j.succ)) vT)
        (xT : ZMod q) (tT : ZMod q)

theorem singleCode_scr (params : LegacyParams) (sig : ByteArray) :
    singleSigScriptCode .base (legacyFourScript params) 0 sig =
      legSingleCode (legCodeScr params) sig := by
  simp only [singleSigScriptCode, legSingleCode, legacyFourScript_extract_zero]

theorem singleCode_V (params : LegacyParams) (sig : ByteArray) :
    singleSigScriptCode .base (legacyFourScript params) (legOffsetV params) sig =
      legSingleCode (legCodeV params) sig := by
  simp only [singleSigScriptCode, legSingleCode, legacyFourScript_extract_V]

theorem singleCode_Y (params : LegacyParams) (j : Fin 3) (sig : ByteArray) :
    singleSigScriptCode .base (legacyFourScript params) (legOffsetY params j) sig =
      legSingleCode (legCodeY params j) sig := by
  simp only [singleSigScriptCode, legSingleCode, legacyFourScript_extract_Y]

theorem multisigCode_V (params : LegacyParams) (sigs : List ByteArray) :
    multisigScriptCode .base (legacyFourScript params) (legOffsetV params) sigs =
      legMultisigCode (legCodeV params) sigs := by
  simp only [multisigScriptCode, legMultisigCode, legacyFourScript_extract_V]

theorem getElem?_take_drop {α : Type*} (l : List α) {g t i : ℕ} (hi : i < t)
    (h : g + t ≤ l.length) (d : α) : ((l.drop g).take t)[i]? = some (l.getD (g + i) d) := by
  have hlt : g + i < l.length := by omega
  rw [List.getElem?_take_of_lt hi, List.getElem?_drop, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hlt]
  rfl

theorem finRange_reverse_map_getElem? {β : Type*} {t : ℕ} (f : Fin t → β) (m : Fin t) :
    ((List.finRange t).reverse.map f)[t - 1 - m.val]? = some (f m) := by
  have hm := m.isLt
  have h1 : (List.finRange t).reverse[t - 1 - m.val]? = some m := by
    rw [List.getElem?_reverse (by rw [List.length_finRange]; omega), List.length_finRange,
      show t - 1 - (t - 1 - m.val) = m.val by omega,
      List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hm)]
    simp
  rw [List.getElem?_map, h1]
  rfl

/-- The signature arguments of a slot's multisig, by position. -/
theorem multisigSigList_getElem? (params : LegacyParams) (w : List ByteArray) (j : Fin 3)
    (es : Fin (params.t j) → Fin params.K) :
    (legMultisigSigList params w j es).length = params.t j + 2 ∧
    (legMultisigSigList params w j es)[0]? = some (legShortSig params w j.succ) ∧
    (legMultisigSigList params w j es)[params.t j + 1]? = some (legScalarSig params w j.succ) ∧
    ∀ m : Fin (params.t j), (legMultisigSigList params w j es)[params.t j - 1 - m.val + 1]? =
      some (params.dummySig (es m)) := by
  unfold legMultisigSigList
  refine ⟨by simp, rfl, ?_, fun m => ?_⟩
  · rw [getElem?_append_at (j := 0) (by simp)]
    rfl
  · have hm := m.isLt
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_cons_succ]
    exact finRange_reverse_map_getElem? (fun m => params.dummySig (es m)) m

/-- The public keys of a slot's multisig, by position. -/
theorem slotKeys_getElem? {params : LegacyParams} (hs : LegacySetupOK params)
    {w : List ByteArray} (hw : w.length = params.expectedStackLen) (j : Fin 3) :
    (slotKeys params w j).length = params.t j + 2 ∧
    (slotKeys params w j)[0]? = some (legKeyB params w j.succ) ∧
    (slotKeys params w j)[params.t j + 1]? = some (legKeyA params w j.succ) ∧
    ∀ m : Fin (params.t j), (slotKeys params w j)[params.t j - 1 - m.val + 1]? =
      some (legAuxPub params w j m) := by
  obtain ⟨h1, h2, -⟩ := slot_numbers hs j
  have hPl : ((w.drop (legGroupStart params j + 2 * params.t j)).take (params.t j)).length =
      params.t j := length_take_drop w (by omega)
  unfold slotKeys
  refine ⟨by simp only [List.length_cons, List.length_append, List.length_nil, hPl], rfl, ?_,
    fun m => ?_⟩
  · rw [List.getElem?_cons_succ, getElem?_append_at (j := 0) (by omega)]
    rfl
  · have hm := m.isLt
    rw [List.getElem?_cons_succ, List.getElem?_append_left (by omega)]
    exact getElem?_take_drop w (by omega) (by omega) ByteArray.empty

section Layer1

variable {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]

/-- The four signature checks of a slot, read as ECDSA verification conditions. -/
theorem four_checks_ecv {ops : CryptoOps} {C : CurveData q E}
    {dig : SigVersion → ByteArray → Fin 256 → ZMod q} {decodePt : ByteArray → Option E}
    (hspec : CryptoSpec ops C dig decodePt)
    {scHA scHB scTB scTA Sg T A B : ByteArray} {D : ℕ}
    (h1 : checkSig ops .base scHA Sg A = some true)
    (h2 : checkSig ops .base scHB Sg B = some true)
    (h3 : checkSig ops .base scTB T B = some true)
    (h4 : checkSig ops .base scTA T A = some true)
    (hT : T.size = D) :
    ∃ (PA PB : E) (rH sH : ℕ) (vH : Fin 256) (xT tT : ℕ) (vT : Fin 256),
      decodePt A = some PA ∧ decodePt B = some PB ∧
      parseStrictDER Sg = some (rH, sH, vH) ∧ parseStrictDER T = some (xT, tT, vT) ∧
      0 < rH ∧ rH < q ∧ 0 < sH ∧ sH < q ∧ 0 < xT ∧ xT < q ∧ 0 < tT ∧ tT < q ∧
      derLen xT + derLen tT + 7 ≤ D ∧
      ECV C.G C.xc PA (dig .base scHA vH) (rH : ZMod q) (sH : ZMod q) ∧
      ECV C.G C.xc PB (dig .base scHB vH) (rH : ZMod q) (sH : ZMod q) ∧
      ECV C.G C.xc PB (dig .base scTB vT) (xT : ZMod q) (tT : ZMod q) ∧
      ECV C.G C.xc PA (dig .base scTA vT) (xT : ZMod q) (tT : ZMod q) := by
  obtain ⟨r1, s1, v1, hp1, -, hr1, hrq1, hs1, hsq1, Q1, hQ1, e1⟩ := checkSig_eq_some_true hspec h1
  obtain ⟨r2, s2, v2, hp2, -, -, -, -, -, Q2, hQ2, e2⟩ := checkSig_eq_some_true hspec h2
  obtain ⟨r3, s3, v3, hp3, -, hr3, hrq3, hs3, hsq3, Q3, hQ3, e3⟩ := checkSig_eq_some_true hspec h3
  obtain ⟨r4, s4, v4, hp4, -, -, -, -, -, Q4, hQ4, e4⟩ := checkSig_eq_some_true hspec h4
  rw [hp1] at hp2
  obtain ⟨rfl, rfl, rfl⟩ : r1 = r2 ∧ s1 = s2 ∧ v1 = v2 := by simpa using hp2
  rw [hp3] at hp4
  obtain ⟨rfl, rfl, rfl⟩ : r3 = r4 ∧ s3 = s4 ∧ v3 = v4 := by simpa using hp4
  rw [hQ1] at hQ4
  obtain rfl : Q1 = Q4 := Option.some.inj hQ4
  rw [hQ2] at hQ3
  obtain rfl : Q2 = Q3 := Option.some.inj hQ3
  have hsz := parseStrictDER_size hp3 hr3 hs3
  exact ⟨Q1, Q2, r1, s1, v1, r3, s3, v3, hQ1, hQ2, hp1, hp3, hr1, hrq1, hs1, hsq1, hr3, hrq3,
    hs3, hsq3, by omega, e1, e2, e3, e4⟩

/-- The checks of an accepting run of the script, read as the ordinary relation. -/
theorem LegacyRun.ordinary {ops : CryptoOps} {C : CurveData q E}
    {dig : SigVersion → ByteArray → Fin 256 → ZMod q} {decodePt : ByteArray → Option E}
    (hspec : CryptoSpec ops C dig decodePt) {params : LegacyParams}
    (hs : LegacySetupOK params) {w : List ByteArray} {c : LegacyCert params}
    (h : LegacyRun ops .base (legacyFourScript params) params w c) :
    LegacyOrdinary ops C dig decodePt params w c := by
  have hord := h.ord
  rw [singleCode_scr] at hord
  obtain ⟨rO, sO, vO, hpO, -, h1, h2, h3, h4, P, hP, eO⟩ := checkSig_eq_some_true hspec hord
  have hmulti : ∀ j : Fin 3, ∀ {i : ℕ} {sg : ByteArray},
      (legMultisigSigs params w c j)[i]? = some sg → ∃ k, (slotKeys params w j)[i]? = some k ∧
        checkSig ops .base (legMultisigCode (legCodeV params) (legMultisigSigs params w c j))
          sg k = some true := by
    intro j i sg hsg
    have hm := h.multi j
    rw [multisigCode_V] at hm
    exact checkMultisigLoop_all'
      ((multisigSigList_getElem? params w j (c.auxEntries j)).1.trans
        (slotKeys_getElem? hs h.init_len j).1.symm) hm hsg
  refine {
    init_len := h.init_len
    ord_ecv := ⟨P, rO, sO, vO, hP, hpO, h1, h2, h3, h4, eO⟩
    scalar_inj := h.scalar_inj
    scalar_elig := h.scalar_elig
    aux_inj := h.aux_inj
    aux_disj := h.aux_disj
    scalar_hash := h.scalar_hash
    aux_open := h.aux_open
    aux_dummy_ecv := ?_
    slot0_ecv := ?_
    slot_aux_ecv := ?_ }
  · intro j m
    obtain ⟨k, hk, hck⟩ := hmulti j ((multisigSigList_getElem? params w j (c.auxEntries j)).2.2.2 m)
    rw [(slotKeys_getElem? hs h.init_len j).2.2.2 m] at hk
    obtain rfl := Option.some.inj hk
    obtain ⟨rD, sD, vD, hp, -, g1, g2, g3, g4, Pd, hPd, e⟩ := checkSig_eq_some_true hspec hck
    exact ⟨Pd, rD, sD, vD, hPd, hp, g1, g2, g3, g4, e⟩
  · have a1 := h.s0_HA
    have a2 := h.s0_HB
    have a3 := h.s0_TB
    have a4 := h.s0_TA
    rw [singleCode_scr] at a1 a3
    rw [singleCode_V] at a2 a4
    exact four_checks_ecv hspec a1 a2 a3 a4 h.s0_short
  · intro j
    obtain ⟨k0, hk0, hc0⟩ := hmulti j (multisigSigList_getElem? params w j (c.auxEntries j)).2.1
    rw [(slotKeys_getElem? hs h.init_len j).2.1] at hk0
    obtain rfl := Option.some.inj hk0
    obtain ⟨k1, hk1, hc1⟩ := hmulti j (multisigSigList_getElem? params w j (c.auxEntries j)).2.2.1
    rw [(slotKeys_getElem? hs h.init_len j).2.2.1] at hk1
    obtain rfl := Option.some.inj hk1
    have a2 := h.lateH j
    have a4 := h.lateT j
    rw [singleCode_Y] at a2 a4
    exact four_checks_ecv hspec hc1 a2 hc0 a4 (h.short j)

/-- **Lemma `lem:impl` (Section 7.2, Appendix `app:script`), functional soundness.** From any
accepting execution of the PQSB-legacy script on an arbitrary initial stack (at most
`MAX_STACK` items of at most `MAX_PUSH` bytes; the unlocking script need not be push-only), the
extractor returns either a certificate that satisfies the ordinary relation, or an auxiliary
commitment together with an item of the initial stack that is its SHA-1 preimage. No
signing-transcript or hash-security assumption is used. -/
theorem legacy_impl_sound
    {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (ops : CryptoOps) (C : CurveData q E)
    (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E)
    (hspec : CryptoSpec ops C dig decodePt)
    (params : LegacyParams) (hsetup : LegacySetupOK params)
    (initStack : List ByteArray)
    (hinit : initStack.length ≤ MAX_STACK ∧ ∀ b ∈ initStack, b.size ≤ MAX_PUSH)
    (hacc : evalLegacyScript ops (legacyFourScript params) initStack = true) :
    ∃ res, extractLegacy params initStack = some res ∧
      match res with
      | Sum.inl c        => LegacyOrdinary ops C dig decodePt params initStack c
      | Sum.inr (e, pre) => pre ∈ initStack ∧ ops.sha1 pre = params.auxCom e := by
  obtain ⟨hsz, -, -, st, top, rest, hrun, -, hstk, htop⟩ := evalLegacyScript_true_iff.mp hacc
  obtain ⟨hK, hN⟩ := legacy_small hsetup hsz
  have hash20 : ∀ (j : Fin 3) U, (legAuxHash ops j U).size = 20 := by
    intro j U
    match j with
    | 0 => exact hspec.hash160_size _
    | 1 => exact hspec.hash160_size _
    | 2 => exact hspec.ripemd160_size _
  obtain ⟨res, hres, hprop⟩ := legacy_run_cases hsetup hK hN hspec.sha1_size hash20 hinit.1 hrun
    ⟨top, rest, hstk, htop⟩
  refine ⟨res, hres, ?_⟩
  match res, hprop with
  | .inl c, h => exact h.ordinary hspec hsetup
  | .inr (e, pre), h => exact h

/-- **Lemma `lem:impl` for a spend.** An accepted spend of the PQSB-legacy script leaves an
initial stack within the consensus limits on which the script accepts, and the extractor
returns one of the two outcomes of `legacy_impl_sound` for it. -/
theorem legacy_spend_sound
    {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (ops : CryptoOps) (C : CurveData q E)
    (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E)
    (hspec : CryptoSpec ops C dig decodePt)
    (params : LegacyParams) (hsetup : LegacySetupOK params)
    (sigScript : ByteArray)
    (hacc : evalLegacySpend ops sigScript (legacyFourScript params) = true) :
    ∃ initStack : List ByteArray,
      initStack.length ≤ MAX_STACK ∧ (∀ b ∈ initStack, b.size ≤ MAX_PUSH) ∧
      evalLegacyScript ops (legacyFourScript params) initStack = true ∧
      ∃ res, extractLegacy params initStack = some res ∧
        match res with
        | Sum.inl c        => LegacyOrdinary ops C dig decodePt params initStack c
        | Sum.inr (e, pre) => pre ∈ initStack ∧ ops.sha1 pre = params.auxCom e := by
  obtain ⟨st, hlen, hsz, hscr⟩ := evalLegacySpend_to_script ops sigScript _ hacc
  exact ⟨st, hlen, hsz, hscr,
    legacy_impl_sound ops C dig decodePt hspec params hsetup st ⟨hlen, hsz⟩ hscr⟩

end Layer1

/-! ## Layer 2: from the extracted certificate to the counted event

The disclosure of the honest signature and the binding of the scalar commitments are hypotheses
of this layer, stated for the initial stack and the certificate of one execution. They are not
part of `CryptoSpec` and the interpreter does not know them. -/

/-- The script code on which key `A` checks the scalar signature of slot `i`. -/
def legCodeHA (params : LegacyParams) (w : List ByteArray) (c : LegacyCert params) :
    Fin 4 → ByteArray :=
  Fin.cases (legSingleCode (legCodeScr params) (legScalarSig params w 0))
    fun j => legMultisigCode (legCodeV params) (legMultisigSigs params w c j)

/-- The script code on which key `B` checks the scalar signature of slot `i`. -/
def legCodeHB (params : LegacyParams) (w : List ByteArray) : Fin 4 → ByteArray :=
  Fin.cases (legSingleCode (legCodeV params) (legScalarSig params w 0))
    fun j => legSingleCode (legCodeY params j) (legScalarSig params w j.succ)

/-- The script code on which key `B` checks the short signature of slot `i`. -/
def legCodeTB (params : LegacyParams) (w : List ByteArray) (c : LegacyCert params) :
    Fin 4 → ByteArray :=
  Fin.cases (legSingleCode (legCodeScr params) (legShortSig params w 0))
    fun j => legMultisigCode (legCodeV params) (legMultisigSigs params w c j)

/-- The script code on which key `A` checks the short signature of slot `i`. -/
def legCodeTA (params : LegacyParams) (w : List ByteArray) : Fin 4 → ByteArray :=
  Fin.cases (legSingleCode (legCodeV params) (legShortSig params w 0))
    fun j => legSingleCode (legCodeY params j) (legShortSig params w j.succ)

section Layer2

variable {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]

/-- The four verification conditions of slot `i`, uniformly in `i`. -/
theorem LegacyOrdinary.slot_ecv {ops : CryptoOps} {C : CurveData q E}
    {dig : SigVersion → ByteArray → Fin 256 → ZMod q} {decodePt : ByteArray → Option E}
    {params : LegacyParams} {w : List ByteArray} {c : LegacyCert params}
    (h : LegacyOrdinary ops C dig decodePt params w c) (i : Fin 4) :
    ∃ (A B : E) (rH sH : ℕ) (vH : Fin 256) (xT tT : ℕ) (vT : Fin 256),
      parseStrictDER (legScalarSig params w i) = some (rH, sH, vH) ∧
      0 < xT ∧ xT < q ∧ 0 < tT ∧ tT < q ∧
      derLen xT + derLen tT + 7 ≤ params.D i ∧
      ECV C.G C.xc A (dig .base (legCodeHA params w c i) vH) (rH : ZMod q) (sH : ZMod q) ∧
      ECV C.G C.xc B (dig .base (legCodeHB params w i) vH) (rH : ZMod q) (sH : ZMod q) ∧
      ECV C.G C.xc B (dig .base (legCodeTB params w c i) vT) (xT : ZMod q) (tT : ZMod q) ∧
      ECV C.G C.xc A (dig .base (legCodeTA params w i) vT) (xT : ZMod q) (tT : ZMod q) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · obtain ⟨A, B, rH, sH, vH, xT, tT, vT, -, -, hpH, -, -, -, -, -, hx0, hxq, ht0, htq, hlen,
      e1, e2, e3, e4⟩ := h.slot0_ecv
    exact ⟨A, B, rH, sH, vH, xT, tT, vT, hpH, hx0, hxq, ht0, htq, hlen, e1, e2, e3, e4⟩
  · obtain ⟨A, B, rH, sH, vH, xT, tT, vT, -, -, hpH, -, -, -, -, -, hx0, hxq, ht0, htq, hlen,
      e1, e2, e3, e4⟩ := h.slot_aux_ecv j
    simp only [legCodeHA, legCodeHB, legCodeTB, legCodeTA, Fin.cases_succ]
    exact ⟨A, B, rH, sH, vH, xT, tT, vT, hpH, hx0, hxq, ht0, htq, hlen, e1, e2, e3, e4⟩

/-- **Section 7.2.2, "all selections are fixed", scalars.** The honest signature discloses one
scalar entry `s i` of the list of every slot `i`. If every scalar entry of the certificate is a
disclosed one, the certificate uses `s i` in slot `i`. The script enforces the two premises of
`PQSB.scalar_selection_fixed`: no entry is used twice, and slot `i` selects from the lists of
slots `0, …, i`. -/
theorem legacy_scalar_selection_fixed {ops : CryptoOps} {C : CurveData q E}
    {dig : SigVersion → ByteArray → Fin 256 → ZMod q} {decodePt : ByteArray → Option E}
    {params : LegacyParams} {w : List ByteArray} {c : LegacyCert params}
    (h : LegacyOrdinary ops C dig decodePt params w c)
    (s : Fin 4 → ScalarEntry params) (hs : ∀ i, (s i).slot = i)
    (hdisc : ∀ i, ∃ j, c.scalarSlot i = s j) : c.scalarSlot = s := by
  refine PQSB.scalar_selection_fixed
    (fun j => (Finset.univ.image c.scalarSlot ∪ Finset.univ.image s).filter (·.slot = j))
    (fun i j hij => ?_) s c.scalarSlot (fun i => ?_) h.scalar_inj (fun i => ?_) hdisc
  · refine Finset.disjoint_filter.mpr fun x _ h1 h2 => hij ?_
    rw [← h1, ← h2]
  · exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)), hs i⟩
  · exact ⟨(c.scalarSlot i).slot, h.scalar_elig i, Finset.mem_filter.mpr ⟨Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)), rfl⟩⟩

/-- **Section 7.2.2, "all selections are fixed", auxiliary subsets.** The honest signature
discloses the auxiliary subsets `X0 j`, of the sizes `t j` that the script requires. If every
auxiliary entry of slot `j` of the certificate is disclosed for a slot up to `j`, the
certificate selects the disclosed subsets. The script enforces the premises of
`PQSB.aux_selection_fixed`: slot `j` selects `t j` distinct entries, and the selections of the
slots are pairwise disjoint. -/
theorem legacy_aux_selection_fixed {ops : CryptoOps} {C : CurveData q E}
    {dig : SigVersion → ByteArray → Fin 256 → ZMod q} {decodePt : ByteArray → Option E}
    {params : LegacyParams} {w : List ByteArray} {c : LegacyCert params}
    (h : LegacyOrdinary ops C dig decodePt params w c)
    (X0 : Fin 3 → Finset (Fin params.K)) (hcard : ∀ j, (X0 j).card = params.t j)
    (havail : ∀ j, ∀ e ∈ c.auxChoice j, ∃ j', j' ≤ j ∧ e ∈ X0 j') : c.auxChoice = X0 :=
  PQSB.aux_selection_fixed X0 c.auxChoice
    (fun j => by
      rw [LegacyCert.auxChoice, Finset.card_image_of_injective _ (h.aux_inj j), Finset.card_univ,
        Fintype.card_fin, hcard])
    h.aux_disj havail

/-- **The outcome of `legacy_impl_sound` when no auxiliary commitment is opened under SHA-1.**
If no item of the initial stack is a SHA-1 preimage of an auxiliary commitment, the extractor
returns a certificate that satisfies the ordinary relation. -/
theorem legacy_impl_sound_ordinary (ops : CryptoOps) (C : CurveData q E)
    (dig : SigVersion → ByteArray → Fin 256 → ZMod q) (decodePt : ByteArray → Option E)
    (hspec : CryptoSpec ops C dig decodePt)
    (params : LegacyParams) (hsetup : LegacySetupOK params) (initStack : List ByteArray)
    (hinit : initStack.length ≤ MAX_STACK ∧ ∀ b ∈ initStack, b.size ≤ MAX_PUSH)
    (hacc : evalLegacyScript ops (legacyFourScript params) initStack = true)
    (hno : ∀ pre ∈ initStack, ∀ e, ops.sha1 pre ≠ params.auxCom e) :
    ∃ c, extractLegacy params initStack = some (Sum.inl c) ∧
      LegacyOrdinary ops C dig decodePt params initStack c := by
  obtain ⟨res, hres, hprop⟩ :=
    legacy_impl_sound ops C dig decodePt hspec params hsetup initStack hinit hacc
  match res, hres, hprop with
  | .inl c, hres, h => exact ⟨c, hres, h⟩
  | .inr (e, pre), _, h => exact absurd h.2 (hno pre h.1 e)

/-- **The digests of one execution.** For every slot `i`, the digests with hash-type byte `1`
of the two codes checked under `A` and `B` for the scalar signature, and of the two codes
checked for the short signature, are the canonical pair `z i`: `(z i).2` for the earlier code,
`(z i).1` for the later one. The digests of the short signature's codes with the other bytes
are the tables `y1 i` and `y0 i`. -/
def LegacyDigests (dig : SigVersion → ByteArray → Fin 256 → ZMod q) (params : LegacyParams)
    (w : List ByteArray) (c : LegacyCert params) (y0 y1 : Fin 4 → Fin 256 → ZMod q)
    (z : Fin 4 → ZMod q × ZMod q) : Prop :=
  ∀ i : Fin 4,
    dig .base (legCodeHA params w c i) 1 = (z i).2 ∧
    dig .base (legCodeHB params w i) 1 = (z i).1 ∧
    dig .base (legCodeTB params w c i) 1 = (z i).2 ∧
    dig .base (legCodeTA params w i) 1 = (z i).1 ∧
    (∀ v : Fin 256, v ≠ 1 → dig .base (legCodeTB params w c i) v = y1 i v) ∧
    (∀ v : Fin 256, v ≠ 1 → dig .base (legCodeTA params w i) v = y0 i v)

/-- **The binding hypothesis for one execution.** The scalar signature shown in slot `i` is the
authentic opening of its scalar entry: the signature `(r, sTable (c.scalarSlot i))` with
hash-type byte `1`. -/
def LegacyOpeningBound (C : CurveData q E) (params : LegacyParams)
    (sTable : ScalarEntry params → ZMod q) (w : List ByteArray) (c : LegacyCert params) : Prop :=
  ∀ i : Fin 4, ∃ r s, parseStrictDER (legScalarSig params w i) = some (r, s, 1) ∧
    (r : ZMod q) = C.r ∧ (s : ZMod q) = sTable (c.scalarSlot i)

/-- **An ordinary certificate with bound openings satisfies the relaxed predicate in every
slot.** This connects the certificate to `PQSB.RelaxedAccepts`, the object of the counting
bounds. -/
theorem legacy_accept_relaxed (ops : CryptoOps) (C : CurveData q E)
    (dig : SigVersion → ByteArray → Fin 256 → ZMod q) (decodePt : ByteArray → Option E)
    (params : LegacyParams) (sTable : ScalarEntry params → ZMod q)
    (y0 y1 : Fin 4 → Fin 256 → ZMod q) (z : Fin 4 → ZMod q × ZMod q)
    (w : List ByteArray) (c : LegacyCert params)
    (hord : LegacyOrdinary ops C dig decodePt params w c)
    (hdig : LegacyDigests dig params w c y0 y1 z)
    (hbind : LegacyOpeningBound C params sTable w c) :
    ∀ i : Fin 4, PQSB.RelaxedAccepts C (params.D i) (sTable (c.scalarSlot i)) (y0 i) (y1 i)
      (z i).1 (z i).2 := by
  intro i
  obtain ⟨A, B, rH, sH, vH, xT, tT, vT, hpH, hx0, hxq, ht0, htq, hlen, e1, e2, e3, e4⟩ :=
    hord.slot_ecv i
  obtain ⟨r, s, hp', hr, hs⟩ := hbind i
  obtain ⟨hHA, hHB, hTB, hTA, hy1, hy0⟩ := hdig i
  rw [hpH] at hp'
  obtain ⟨rfl, rfl, rfl⟩ : rH = r ∧ sH = s ∧ vH = 1 := by simpa using hp'
  rw [hHA, hr, hs] at e1
  rw [hHB, hr, hs] at e2
  refine ⟨A, B, xT, tT, vT, hx0, hxq, ht0, htq, hlen, e1, e2, ?_, ?_⟩
  · by_cases hv : vT = 1
    · rw [PQSB.dig, ite_eq_left hv, ← hTB, ← hv]
      exact e3
    · rw [PQSB.dig, ite_eq_right hv, ← hy1 vT hv]
      exact e3
  · by_cases hv : vT = 1
    · rw [PQSB.dig, ite_eq_left hv, ← hTA, ← hv]
      exact e4
    · rw [PQSB.dig, ite_eq_right hv, ← hy0 vT hv]
      exact e4

/-- **The challenge `ch` is hit by an ordinary certificate with bound, disclosed openings.**
The challenge of a label consists of the canonical digest pairs `ch.1` of the four slots and
further oracle outputs `ch.2`, which determine the digests of the other hash types. Some
primitives whose digests of the script codes are given by `ch`, some initial stack and some
certificate satisfy the ordinary relation, every scalar entry of the certificate is one of the
disclosed entries `s`, and the openings are bound. The disclosure `s`, the table of secrets
`sTable` and the tables `y0`, `y1` are fixed outside; only `ch` varies. -/
def LegacyBoundRun (C : CurveData q E) (params : LegacyParams) (s : Fin 4 → ScalarEntry params)
    (sTable : ScalarEntry params → ZMod q) {W : Type*}
    (y0 y1 : W → Fin 4 → Fin 256 → ZMod q) (ch : (Fin 4 → ZMod q × ZMod q) × W) : Prop :=
  ∃ (ops : CryptoOps) (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E) (w : List ByteArray) (c : LegacyCert params),
    LegacyOrdinary ops C dig decodePt params w c ∧
    LegacyDigests dig params w c (y0 ch.2) (y1 ch.2) ch.1 ∧
    (∀ i, ∃ j, c.scalarSlot i = s j) ∧
    LegacyOpeningBound C params sTable w c

/-- The same event stated on the interpreter: the script accepts an initial stack within the
consensus limits, no item of which is a SHA-1 preimage of an auxiliary commitment, and the
certificate that the extractor returns has disclosed, bound openings and the digests `ch`. -/
def LegacyBindingRun (C : CurveData q E) (params : LegacyParams) (s : Fin 4 → ScalarEntry params)
    (sTable : ScalarEntry params → ZMod q) {W : Type*}
    (y0 y1 : W → Fin 4 → Fin 256 → ZMod q) (ch : (Fin 4 → ZMod q × ZMod q) × W) : Prop :=
  ∃ (ops : CryptoOps) (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E) (w : List ByteArray),
    CryptoSpec ops C dig decodePt ∧
    (w.length ≤ MAX_STACK ∧ ∀ b ∈ w, b.size ≤ MAX_PUSH) ∧
    evalLegacyScript ops (legacyFourScript params) w = true ∧
    (∀ pre ∈ w, ∀ e, ops.sha1 pre ≠ params.auxCom e) ∧
    ∀ c : LegacyCert params, extractLegacy params w = some (Sum.inl c) →
      LegacyDigests dig params w c (y0 ch.2) (y1 ch.2) ch.1 ∧
      (∀ i, ∃ j, c.scalarSlot i = s j) ∧
      LegacyOpeningBound C params sTable w c

/-- An accepted initial stack whose extracted certificate is bound has an ordinary bound
certificate: the interpreter accepts, so `legacy_impl_sound` produces one. -/
theorem LegacyBindingRun.boundRun {C : CurveData q E} {params : LegacyParams}
    (hsetup : LegacySetupOK params) {s : Fin 4 → ScalarEntry params}
    {sTable : ScalarEntry params → ZMod q} {W : Type*} {y0 y1 : W → Fin 4 → Fin 256 → ZMod q}
    {ch : (Fin 4 → ZMod q × ZMod q) × W}
    (hrun : LegacyBindingRun C params s sTable y0 y1 ch) :
    LegacyBoundRun C params s sTable y0 y1 ch := by
  obtain ⟨ops, dig, decodePt, w, hspec, hinit, hacc, hno, hall⟩ := hrun
  obtain ⟨c, hext, hord⟩ :=
    legacy_impl_sound_ordinary ops C dig decodePt hspec params hsetup w hinit hacc hno
  obtain ⟨hdig, hdisc, hbind⟩ := hall c hext
  exact ⟨ops, dig, decodePt, w, c, hord, hdig, hdisc, hbind⟩

open scoped Classical in
/-- **The accepted challenges lie in the counted event.** With the disclosed entries `s` (one of
the list of every slot), the secrets `sTable` and the tables `y0`, `y1` fixed, the challenges
that are hit by an ordinary certificate with bound, disclosed openings form a subset of
`PQSB.legacyAccept`, the event of `PQSB.legacy_search_bound`, for the disclosed secrets. The
selection of the certificate is the disclosed one by `legacy_scalar_selection_fixed`, so there
is no assignment factor. -/
theorem legacy_accept_event_subset (C : CurveData q E) (params : LegacyParams)
    (s : Fin 4 → ScalarEntry params) (hs : ∀ i, (s i).slot = i)
    (sTable : ScalarEntry params → ZMod q) {W : Type*} [Fintype W]
    (y0 y1 : W → Fin 4 → Fin 256 → ZMod q) :
    (Finset.univ.filter fun ch : (Fin 4 → ZMod q × ZMod q) × W =>
        LegacyBoundRun C params s sTable y0 y1 ch) ⊆
      PQSB.legacyAccept C params.D (fun i => sTable (s i)) y0 y1 := by
  intro ch hch
  rw [Finset.mem_filter] at hch
  obtain ⟨-, ops, dig, decodePt, w, c, hord, hdig, hdisc, hbind⟩ := hch
  have hsel := legacy_scalar_selection_fixed hord s hs hdisc
  rw [PQSB.legacyAccept, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun i => ?_⟩
  have h := legacy_accept_relaxed ops C dig decodePt params sTable (y0 ch.2) (y1 ch.2) ch.1 w c
    hord hdig hbind i
  rwa [hsel] at h

open scoped Classical in
/-- The event stated on the interpreter is a subset of the same counted event. Here the
acceptance by the interpreter is used: it supplies the certificate. -/
theorem legacy_accept_event_subset_of_binding (C : CurveData q E) (params : LegacyParams)
    (hsetup : LegacySetupOK params) (s : Fin 4 → ScalarEntry params) (hs : ∀ i, (s i).slot = i)
    (sTable : ScalarEntry params → ZMod q) {W : Type*} [Fintype W]
    (y0 y1 : W → Fin 4 → Fin 256 → ZMod q) :
    (Finset.univ.filter fun ch : (Fin 4 → ZMod q × ZMod q) × W =>
        LegacyBindingRun C params s sTable y0 y1 ch) ⊆
      PQSB.legacyAccept C params.D (fun i => sTable (s i)) y0 y1 := by
  refine Finset.Subset.trans ?_ (legacy_accept_event_subset C params s hs sTable y0 y1)
  intro ch hch
  rw [Finset.mem_filter] at hch ⊢
  exact ⟨hch.1, hch.2.boundRun hsetup⟩

/-- A strategy that hits a family of sets hits every larger family. -/
theorem strategy_hits_mono {X Y : Type*} {T T' : X → Finset Y} (hT : ∀ x, T x ⊆ T' x)
    (H : X → Y) : ∀ strat : PQSB.Strategy X Y, strat.hits T H → strat.hits T' H
  | .done x, h => hT x h
  | .query x next, h => h.imp (fun h1 => hT x h1) (strategy_hits_mono hT H (next (H x)))

open scoped Classical in
/-- **The search term `(Q + 1) ∏_i (p_{D_i} + Δ_{D_i})` for accepted spends** (Section 7.2.2).
The random oracle assigns to every message-nonce label an independent uniform challenge. An
adaptive adversary makes at most `Q` label queries and outputs a label. The probability that
the challenge of a queried label or of the output label is hit by an ordinary certificate with
bound, disclosed openings is at most `(Q + 1) ∏_i (p_{D_i} + Δ_{D_i})`. This is
`PQSB.legacy_search_bound` applied to the event of `legacy_accept_event_subset`. -/
theorem legacy_accept_search_bound (C : CurveData q E) (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) (params : LegacyParams)
    (s : Fin 4 → ScalarEntry params) (hs : ∀ i, (s i).slot = i)
    (sTable : ScalarEntry params → ZMod q)
    {X W : Type*} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] [Nonempty W]
    (y0 y1 : W → Fin 4 → Fin 256 → ZMod q)
    (strat : PQSB.Strategy X ((Fin 4 → ZMod q × ZMod q) × W)) (Q : ℕ) (hQ : strat.depth ≤ Q) :
    ((Finset.univ.filter fun H : X → (Fin 4 → ZMod q × ZMod q) × W =>
        PQSB.Strategy.hits
          (fun _ => Finset.univ.filter fun ch => LegacyBoundRun C params s sTable y0 y1 ch)
          H strat).card : ℚ)
        / Fintype.card (X → (Fin 4 → ZMod q × ZMod q) × W)
      ≤ (Q + 1) * ∏ i, (pD C (params.D i) + DeltaD C (params.D i)) :=
  le_trans
    (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card fun H hH => by
        rw [Finset.mem_filter] at hH ⊢
        exact ⟨hH.1, strategy_hits_mono
          (fun _ => legacy_accept_event_subset C params s hs sTable y0 y1) H strat hH.2⟩))
      (by positivity))
    (PQSB.legacy_search_bound C hq hfr hneg params.D (fun i => sTable (s i)) y0 y1 strat Q hQ)

open scoped Classical in
/-- The same bound for the event stated on the interpreter. -/
theorem legacy_accept_search_bound_of_binding (C : CurveData q E) (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) (params : LegacyParams) (hsetup : LegacySetupOK params)
    (s : Fin 4 → ScalarEntry params) (hs : ∀ i, (s i).slot = i)
    (sTable : ScalarEntry params → ZMod q)
    {X W : Type*} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] [Nonempty W]
    (y0 y1 : W → Fin 4 → Fin 256 → ZMod q)
    (strat : PQSB.Strategy X ((Fin 4 → ZMod q × ZMod q) × W)) (Q : ℕ) (hQ : strat.depth ≤ Q) :
    ((Finset.univ.filter fun H : X → (Fin 4 → ZMod q × ZMod q) × W =>
        PQSB.Strategy.hits
          (fun _ => Finset.univ.filter fun ch => LegacyBindingRun C params s sTable y0 y1 ch)
          H strat).card : ℚ)
        / Fintype.card (X → (Fin 4 → ZMod q × ZMod q) × W)
      ≤ (Q + 1) * ∏ i, (pD C (params.D i) + DeltaD C (params.D i)) :=
  le_trans
    (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card fun H hH => by
        rw [Finset.mem_filter] at hH ⊢
        exact ⟨hH.1, strategy_hits_mono
          (fun _ => legacy_accept_event_subset_of_binding C params hsetup s hs sTable y0 y1)
          H strat hH.2⟩))
      (by positivity))
    (PQSB.legacy_search_bound C hq hfr hneg params.D (fun i => sTable (s i)) y0 y1 strat Q hQ)

end Layer2

/-! ## Script codes of the legacy signature hash on a fixed prefix

`FindAndDelete` and the removal of the separators scan the script code item by item. Items
whose opcode is neither a separator nor the first byte of the deleted push are copied, so a
prefix made of such items survives. -/

/-- The opcode of a parsed item is the byte at its position. -/
theorem parseOneAt_opcode {script : ByteArray} {pos : ℕ} {item : ScriptItem}
    (h : parseOneAt script pos = some item) :
    ∃ hp : pos < script.size, item.opcode = script[pos]'hp := by
  unfold parseOneAt at h
  dsimp only at h
  split_ifs at h
  all_goals
    cases h
    exact ⟨by assumption, rfl⟩

/-- A slice that equals a nonempty pattern starts with the first byte of the pattern. -/
theorem extract_eq_first {script pat : ByteArray} {pos : ℕ} {b0 : UInt8} {tl0 : List UInt8}
    (hp : pos < script.size) (hpat : pat.data.toList = b0 :: tl0)
    (h : script.extract pos (pos + pat.size) = pat) : script[pos]'hp = b0 := by
  have hsz : pat.size = tl0.length + 1 := by
    rw [← byteArray_data_toList_length, hpat, List.length_cons]
  have h1 := congrArg (fun b : ByteArray => b.data.toList.head?) h
  simp only [byteArray_extract_data_toList, Nat.add_sub_cancel_left, hpat, List.head?_cons, hsz,
    List.head?_take, Nat.add_one_ne_zero, ↓reduceIte, List.head?_drop] at h1
  rw [List.getElem?_eq_getElem (by rw [byteArray_data_toList_length]; exact hp)] at h1
  rw [byteArray_getElem_eq_toList]
  exact Option.some.inj h1

theorem extract_append_extract (a : ByteArray) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    a.extract i j ++ a.extract j k = a.extract i k := by
  apply byteArray_eq_of_data_eq
  rw [byteArray_append_data_toList, byteArray_extract_data_toList, byteArray_extract_data_toList,
    byteArray_extract_data_toList, show k - i = (j - i) + (k - j) by omega, List.take_add,
    List.drop_drop, show i + (j - i) = j by omega]

theorem extract_self (a : ByteArray) (i : ℕ) : a.extract i i = ByteArray.empty := by
  apply byteArray_eq_of_data_eq
  rw [byteArray_extract_data_toList, Nat.sub_self, List.take_zero]
  rfl

theorem byteArray_append_empty (a : ByteArray) : a ++ ByteArray.empty = a := by
  apply byteArray_eq_of_data_eq
  rw [byteArray_append_data_toList]
  exact List.append_nil _

theorem byteArray_empty_append (a : ByteArray) : ByteArray.empty ++ a = a := by
  apply byteArray_eq_of_data_eq
  rw [byteArray_append_data_toList]
  exact List.nil_append _

theorem byteArray_append_assoc (a b c : ByteArray) : a ++ b ++ c = a ++ (b ++ c) := by
  apply byteArray_eq_of_data_eq
  simp only [byteArray_append_data_toList, List.append_assoc]

/-- One step of `FindAndDelete` over an item that does not start like the pattern. -/
theorem findAndDeleteFrom_step {script pat : ByteArray} {pos : ℕ} {item : ScriptItem}
    {b0 : UInt8} {tl0 : List UInt8} (hi : parseOneAt script pos = some item)
    (hpat : pat.data.toList = b0 :: tl0) (hne : item.opcode ≠ b0) (acc : ByteArray) :
    findAndDeleteFrom script pat pos acc =
      findAndDeleteFrom script pat (pos + item.rawLen)
        (acc ++ script.extract pos (pos + item.rawLen)) := by
  obtain ⟨hp, hop⟩ := parseOneAt_opcode hi
  have hnm : ¬ (pat.size > 0 ∧ pos + pat.size ≤ script.size ∧
      (script.extract pos (pos + pat.size) == pat) = true) := by
    rintro ⟨-, -, heq⟩
    exact hne (hop.trans (extract_eq_first hp hpat (by simpa using heq)))
  rw [findAndDeleteFrom, dite_eq_left hp, dite_eq_right hnm]
  split
  · rename_i h1
    rw [hi] at h1
    cases h1
  · rename_i it h1
    rw [hi] at h1
    cases h1
    rfl

/-- The accumulator of `FindAndDelete` is a prefix of its result. -/
theorem findAndDeleteFrom_prefix (script pat : ByteArray) :
    ∀ (n pos : ℕ) (acc : ByteArray), script.size - pos = n →
      ∃ tl, (findAndDeleteFrom script pat pos acc).data.toList = acc.data.toList ++ tl := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro pos acc hn
    rw [findAndDeleteFrom]
    by_cases hp : pos < script.size
    · rw [dite_eq_left hp]
      by_cases hpat : pat.size > 0 ∧ pos + pat.size ≤ script.size ∧
          (script.extract pos (pos + pat.size) == pat) = true
      · rw [dite_eq_left hpat]
        exact ih _ (by omega) _ _ rfl
      · rw [dite_eq_right hpat]
        split
        · exact ⟨_, byteArray_append_data_toList _ _⟩
        · rename_i item h1
          have hb := parseOneAt_bounds h1
          obtain ⟨tl, htl⟩ := ih _ (by omega) (pos + item.rawLen)
            (acc ++ script.extract pos (pos + item.rawLen)) rfl
          exact ⟨_, by rw [htl, byteArray_append_data_toList, List.append_assoc]⟩
    · rw [dite_eq_right hp]
      exact ⟨[], (List.append_nil _).symm⟩

/-- `FindAndDelete` copies a prefix whose items do not start like the pattern. -/
theorem findAndDeleteFrom_walk {pre X pat : ByteArray} {b0 : UInt8} {tl0 : List UInt8}
    (hpat : pat.data.toList = b0 :: tl0) :
    ∀ (fuel pos : ℕ) (its : List ScriptItem) (acc : ByteArray),
      parseScriptFuel fuel pre pos = some its → (∀ it ∈ its, it.opcode ≠ b0) →
      findAndDeleteFrom (pre ++ X) pat pos acc =
        findAndDeleteFrom (pre ++ X) pat pre.size (acc ++ pre.extract pos pre.size) := by
  intro fuel
  induction fuel with
  | zero =>
    intro pos its acc h
    simp [parseScriptFuel] at h
  | succ fuel ih =>
    intro pos its acc h hop
    rw [parseScriptFuel] at h
    by_cases hp : pos < pre.size
    · rw [ite_eq_left hp] at h
      cases hi : parseOneAt pre pos with
      | none => simp [hi] at h
      | some item =>
        cases hr : parseScriptFuel fuel pre (pos + item.rawLen) with
        | none => simp [hi, hr] at h
        | some rest =>
          simp only [hi, hr, Option.some.injEq] at h
          subst h
          have hb := parseOneAt_bounds hi
          rw [findAndDeleteFrom_step (parseOneAt_append_left hi) hpat (hop item (by simp)) acc,
            ih _ _ _ hr (fun it hit => hop it (by simp [hit])),
            byteArray_extract_append_left _ _ _ _ hb.2, byteArray_append_assoc,
            extract_append_extract pre (by omega) hb.2]
    · rw [ite_eq_right hp] at h
      by_cases he : pos = pre.size
      · subst he
        rw [extract_self, byteArray_append_empty]
      · simp [he] at h

/-- `FindAndDelete` keeps a prefix whose items do not start like the push of the signature. -/
theorem findAndDelete_prefix {pre : ByteArray} {its : List ScriptItem} {sig : ByteArray}
    {b0 : UInt8} {tl0 : List UInt8} (hpre : parseScript pre = some its)
    (hpat : (encodePush sig).data.toList = b0 :: tl0) (hop : ∀ it ∈ its, it.opcode ≠ b0)
    (X : ByteArray) : ∃ X', findAndDelete (pre ++ X) sig = pre ++ X' := by
  unfold findAndDelete
  rw [findAndDeleteFrom_walk hpat _ 0 its ByteArray.empty hpre hop, byteArray_extract_full,
    byteArray_empty_append]
  obtain ⟨tl, htl⟩ := findAndDeleteFrom_prefix (pre ++ X) (encodePush sig) _ pre.size pre rfl
  exact ⟨ByteArray.mk tl.toArray, byteArray_eq_of_data_eq
    (by rw [htl, byteArray_append_data_toList])⟩

/-- One step of the removal of the separators over an item that is not a separator. -/
theorem stripSeparatorsFrom_step {script : ByteArray} {pos : ℕ} {item : ScriptItem}
    (hi : parseOneAt script pos = some item) (hne : item.opcode ≠ OP_CODESEPARATOR)
    (acc : ByteArray) :
    stripSeparatorsFrom script pos acc =
      stripSeparatorsFrom script (pos + item.rawLen)
        (acc ++ script.extract pos (pos + item.rawLen)) := by
  obtain ⟨hp, -⟩ := parseOneAt_opcode hi
  rw [stripSeparatorsFrom, dite_eq_left hp]
  split
  · rename_i h1
    rw [hi] at h1
    cases h1
  · rename_i it h1
    rw [hi] at h1
    cases h1
    rw [ite_eq_right (by simpa using hne)]

/-- The accumulator of the removal of the separators is a prefix of its result. -/
theorem stripSeparatorsFrom_prefix (script : ByteArray) :
    ∀ (n pos : ℕ) (acc : ByteArray), script.size - pos = n →
      ∃ tl, (stripSeparatorsFrom script pos acc).data.toList = acc.data.toList ++ tl := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro pos acc hn
    rw [stripSeparatorsFrom]
    by_cases hp : pos < script.size
    · rw [dite_eq_left hp]
      split
      · exact ⟨_, byteArray_append_data_toList _ _⟩
      · rename_i item h1
        have hb := parseOneAt_bounds h1
        split
        · exact ih _ (by omega) _ _ rfl
        · obtain ⟨tl, htl⟩ := ih _ (by omega) (pos + item.rawLen)
            (acc ++ script.extract pos (pos + item.rawLen)) rfl
          exact ⟨_, by rw [htl, byteArray_append_data_toList, List.append_assoc]⟩
    · rw [dite_eq_right hp]
      exact ⟨[], (List.append_nil _).symm⟩

/-- The removal of the separators copies a prefix without separators. -/
theorem stripSeparatorsFrom_walk {pre X : ByteArray} :
    ∀ (fuel pos : ℕ) (its : List ScriptItem) (acc : ByteArray),
      parseScriptFuel fuel pre pos = some its → (∀ it ∈ its, it.opcode ≠ OP_CODESEPARATOR) →
      stripSeparatorsFrom (pre ++ X) pos acc =
        stripSeparatorsFrom (pre ++ X) pre.size (acc ++ pre.extract pos pre.size) := by
  intro fuel
  induction fuel with
  | zero =>
    intro pos its acc h
    simp [parseScriptFuel] at h
  | succ fuel ih =>
    intro pos its acc h hop
    rw [parseScriptFuel] at h
    by_cases hp : pos < pre.size
    · rw [ite_eq_left hp] at h
      cases hi : parseOneAt pre pos with
      | none => simp [hi] at h
      | some item =>
        cases hr : parseScriptFuel fuel pre (pos + item.rawLen) with
        | none => simp [hi, hr] at h
        | some rest =>
          simp only [hi, hr, Option.some.injEq] at h
          subst h
          have hb := parseOneAt_bounds hi
          rw [stripSeparatorsFrom_step (parseOneAt_append_left hi) (hop item (by simp)) acc,
            ih _ _ _ hr (fun it hit => hop it (by simp [hit])),
            byteArray_extract_append_left _ _ _ _ hb.2, byteArray_append_assoc,
            extract_append_extract pre (by omega) hb.2]
    · rw [ite_eq_right hp] at h
      by_cases he : pos = pre.size
      · subst he
        rw [extract_self, byteArray_append_empty]
      · simp [he] at h

/-- The removal of the separators keeps a prefix without separators. -/
theorem stripSeparators_prefix {pre : ByteArray} {its : List ScriptItem}
    (hpre : parseScript pre = some its) (hop : ∀ it ∈ its, it.opcode ≠ OP_CODESEPARATOR)
    (X : ByteArray) : ∃ X', stripSeparators (pre ++ X) = pre ++ X' := by
  unfold stripSeparators
  rw [stripSeparatorsFrom_walk _ 0 its ByteArray.empty hpre hop, byteArray_extract_full,
    byteArray_empty_append]
  obtain ⟨tl, htl⟩ := stripSeparatorsFrom_prefix (pre ++ X) _ pre.size pre rfl
  exact ⟨ByteArray.mk tl.toArray, byteArray_eq_of_data_eq
    (by rw [htl, byteArray_append_data_toList])⟩

/-- A prefix of the script code is clean for the signatures of the sizes `ns` when it is a
sequence of whole items, none of which is a separator or starts like a push of such a size. -/
def CleanPrefix (pre : ByteArray) (ns : List ℕ) : Prop :=
  ∃ its, parseScript pre = some its ∧ (∀ it ∈ its, it.opcode ≠ OP_CODESEPARATOR) ∧
    ∀ n ∈ ns, ∀ it ∈ its, it.opcode ≠ UInt8.ofNat n

theorem cleanPrefix_of_check {pre : ByteArray} {ns : List ℕ}
    (h : (match parseScript pre with
      | some its => its.all fun it =>
          it.opcode != OP_CODESEPARATOR && ns.all fun n => it.opcode != UInt8.ofNat n
      | none => false) = true) : CleanPrefix pre ns := by
  cases hp : parseScript pre with
  | none => simp [hp] at h
  | some its =>
    simp only [hp, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact ⟨its, hp, fun it hit => (h it hit).1, fun n hn it hit => (h it hit).2 n hn⟩

/-- The script code of a single signature check keeps a clean prefix. -/
theorem legSingleCode_prefix {pre : ByteArray} {ns : List ℕ} (hpre : CleanPrefix pre ns)
    {sig : ByteArray} (h0 : 0 < sig.size) (h75 : sig.size ≤ 75) (hn : sig.size ∈ ns)
    (X : ByteArray) : ∃ X', legSingleCode (pre ++ X) sig = pre ++ X' := by
  obtain ⟨its, hp, hsep, hop⟩ := hpre
  obtain ⟨X1, h1⟩ := findAndDelete_prefix hp (encodePush_data h0 h75) (hop _ hn) X
  obtain ⟨X2, h2⟩ := stripSeparators_prefix hp hsep X1
  exact ⟨X2, by rw [legSingleCode, h1, h2]⟩

/-- The script code of a multisig keeps a clean prefix. -/
theorem legMultisigCode_prefix {pre : ByteArray} {ns : List ℕ} (hpre : CleanPrefix pre ns)
    {sigs : List ByteArray} (hs : ∀ s ∈ sigs, 0 < s.size ∧ s.size ≤ 75 ∧ s.size ∈ ns)
    (X : ByteArray) : ∃ X', legMultisigCode (pre ++ X) sigs = pre ++ X' := by
  obtain ⟨its, hp, hsep, hop⟩ := hpre
  have key : ∀ (sigs : List ByteArray), (∀ s ∈ sigs, 0 < s.size ∧ s.size ≤ 75 ∧ s.size ∈ ns) →
      ∀ X, ∃ X1, sigs.foldl findAndDelete (pre ++ X) = pre ++ X1 := by
    intro sigs
    induction sigs with
    | nil => exact fun _ X => ⟨X, rfl⟩
    | cons s sigs ih =>
      intro hs X
      obtain ⟨h0, h75, hn⟩ := hs s (by simp)
      obtain ⟨X1, h1⟩ := findAndDelete_prefix hp (encodePush_data h0 h75) (hop _ hn) X
      rw [List.foldl_cons, h1]
      exact ih (fun s' hs' => hs s' (by simp [hs'])) X1
  obtain ⟨X1, h1⟩ := key sigs hs X
  obtain ⟨X2, h2⟩ := stripSeparators_prefix hp hsep X1
  exact ⟨X2, by rw [legMultisigCode, h1, h2]⟩

/-- The default toy digest of a legacy script code reads the hash-type byte and the first 29
bytes of the code. -/
theorem defaultToyDig_base_of_prefix (q : ℕ) {pre X : ByteArray} (hpre : 29 ≤ pre.size)
    (v : Fin 256) :
    defaultToyDig q .base (pre ++ X) v =
      ((bigEndianNatAux 0 (0x22 :: 0x01 :: v.toUInt8 :: pre.data.toList.take 29) : ℕ) : ZMod q) := by
  unfold defaultToyDig
  dsimp only
  rw [toySha256_of_prefix (L := UInt8.ofNat 1 :: v.toUInt8 :: pre.data.toList.take 29)
    (tl := pre.data.toList.drop 29 ++ X.data.toList)
    (by rw [List.length_cons, List.length_cons, List.length_take, byteArray_data_toList_length]
        omega)
    (by rw [byteArray_append_data_toList, byteArray_append_data_toList]
        simp only [List.cons_append, List.nil_append]
        rw [← List.append_assoc, List.take_append_drop])]
  rfl

/-! ## Accepting runs of single checks

The converse direction for the opcodes that check signatures, and two bridges from computed
facts to `Runs` and `Parses`. They serve to exhibit an accepted spend at the end of this file. -/

theorem runs_of_eval {seg : ByteArray} {st st' : ExecState}
    (h : (parseScript seg).bind (fun its => evalOps ops ver script its st) = some st') :
    Runs ops ver script seg st st' := by
  obtain ⟨its, hp, he⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨its, hp, he⟩

theorem parses_of_isSome {seg : ByteArray} (h : (parseScript seg).isSome = true) : Parses seg :=
  Option.isSome_iff_exists.mp h

theorem csv_run {pub sig : ByteArray} {R : Stack} {n pc pb : ℕ}
    (hc : checkSig ops ver (singleSigScriptCode ver script pb sig) sig pub = some true)
    (hn : n + 1 ≤ MAX_OPS) (hlen : R.length ≤ MAX_STACK) :
    Runs ops ver script (ByteArray.mk #[OP_CHECKSIGVERIFY]) (mkSt (pub :: sig :: R) n pc pb)
      (mkSt R (n + 1) (pc + 1) pb) := by
  rw [runs_iff_of_parse (parse_ops [OP_CHECKSIGVERIFY] (by decide))]
  show evalOps ops ver script [opItem OP_CHECKSIGVERIFY] _ = _
  rw [evalOps_cons, Option.bind_eq_some_iff]
  exact ⟨_, step_checksigverify_iff.mpr ⟨pub, sig, R, rfl, hc, hn, hlen, rfl⟩, rfl⟩

theorem checksig_run {pub sig : ByteArray} {R : Stack} {n pc pb : ℕ}
    (hc : checkSig ops ver (singleSigScriptCode ver script pb sig) sig pub = some true)
    (hn : n + 1 ≤ MAX_OPS) (hlen : R.length + 1 ≤ MAX_STACK) :
    Runs ops ver script (ByteArray.mk #[OP_CHECKSIG]) (mkSt (pub :: sig :: R) n pc pb)
      (mkSt (boolBytes true :: R) (n + 1) (pc + 1) pb) := by
  rw [runs_iff_of_parse (parse_ops [OP_CHECKSIG] (by decide))]
  show evalOps ops ver script [opItem OP_CHECKSIG] _ = _
  rw [evalOps_cons, Option.bind_eq_some_iff]
  exact ⟨_, step_checksig_iff.mpr ⟨pub, sig, R, true, rfl, hc, hn, hlen, rfl⟩, rfl⟩

theorem cmsv_run {nkB nsB dummy : ByteArray} {keys sigs : List ByteArray} {rest : Stack}
    {n pc pb : ℕ} (hk : decodeNum nkB = some (keys.length : ℤ))
    (hkm : keys.length ≤ MAX_MULTISIG_KEYS) (hs : decodeNum nsB = some (sigs.length : ℤ))
    (hsk : sigs.length ≤ keys.length) (hd : dummy.size = 0)
    (hc : checkMultisigLoop ops ver (multisigScriptCode ver script pb sigs) sigs keys = some true)
    (hn : n + 1 + keys.length ≤ MAX_OPS) (hlen : rest.length ≤ MAX_STACK) :
    Runs ops ver script (ByteArray.mk #[OP_CHECKMULTISIGVERIFY])
      (mkSt (nkB :: (keys ++ nsB :: (sigs ++ dummy :: rest))) n pc pb)
      (mkSt rest (n + 1 + keys.length) (pc + 1) pb) := by
  rw [runs_iff_of_parse (parse_ops [OP_CHECKMULTISIGVERIFY] (by decide))]
  show evalOps ops ver script [opItem OP_CHECKMULTISIGVERIFY] _ = _
  rw [evalOps_cons, Option.bind_eq_some_iff]
  exact ⟨_, step_cmsv_iff.mpr
    ⟨nkB, keys, nsB, sigs, dummy, rest, rfl, hk, hkm, hs, hsk, hd, hc, hn, hlen, rfl⟩, rfl⟩

theorem checkMultisigLoop_three {sc s1 s2 s3 k1 k2 k3 : ByteArray}
    (h1 : checkSig ops ver sc s1 k1 = some true) (h2 : checkSig ops ver sc s2 k2 = some true)
    (h3 : checkSig ops ver sc s3 k3 = some true) :
    checkMultisigLoop ops ver sc [s1, s2, s3] [k1, k2, k3] = some true := by
  simp [checkMultisigLoop, h1, h2, h3]

theorem legCodeScr_split (params : LegacyParams) :
    legCodeScr params = legHead params ++ (legSlot0Before (params.D 0) ++
      (ByteArray.mk #[OP_CODESEPARATOR] ++ legCodeV params)) := by
  simp only [legCodeScr, legacyFourScript, legPreV, byteArray_append_assoc]

theorem legCodeV_split (params : LegacyParams) :
    ∃ X, legCodeV params = (legSlot0After ++ legPushScalars params 0) ++ X := by
  constructor
  rw [byteArray_append_assoc]
  simp only [legCodeV, legMid, legPool, byteArray_append_assoc]
  rfl

/-! ## An accepted four-slot spend on the toy primitives

A concrete four-slot lock on the default toy primitives over `toyCurve 257`: every auxiliary
slot opens one of `K = 4` entries, and every scalar list has two commitments. The interpreter
accepts it on an explicit initial stack, and that stack satisfies every hypothesis of
`legacy_impl_sound` at once. So the theorems of this file have content. All the computations
are checked by the kernel on small numbers. -/

section ToyLegacy

/-- A signature check of the default toy primitives succeeds on an encoded signature and an
encoded key that satisfy the toy ECDSA condition at the digest of the script code. -/
theorem toy_checkSig_ver (ver : SigVersion) {sc : ByteArray} {r s : ℕ}
    {Q : ZMod defaultToyPrime} (v : Fin 256)
    (hr0 : 0 < r) (hr : r < defaultToyPrime) (hs0 : 0 < s) (hs : s < defaultToyPrime)
    (hecv : ECV (toyCurve defaultToyPrime).G (toyCurve defaultToyPrime).xc Q
      (defaultToyDig defaultToyPrime ver sc v) (r : ZMod defaultToyPrime)
      (s : ZMod defaultToyPrime)) :
    checkSig defaultToyOps ver sc (encodeStrictDER r s v)
      (toyEncodePt defaultToyPrime Q) = some true := by
  have hq := defaultToyPrime_le
  have : NeZero defaultToyPrime := ⟨(Fact.out : defaultToyPrime.Prime).ne_zero⟩
  have hder := parseStrictDER_encodeStrictDER hr0 (lt_of_lt_of_le hr hq) hs0
    (lt_of_lt_of_le hs hq) v
  have hsz := parseStrictDER_size hder hr0 hs0
  have hsz0 : ((encodeStrictDER r s v).size == 0) = false := by
    rw [hsz]; simp
  have hver := (toyEcdsaVerify_eq_true_iff defaultToyPrime hq (defaultToyDig defaultToyPrime)
    (ver := ver) (sc := sc) hder (toyDecodePt_encodePt hq Q)).mpr
    ⟨hr0, hr, hs0, hs, hecv⟩
  unfold checkSig
  simp only [hsz0, Bool.false_eq_true, ↓reduceIte, hder, isValidPubkey_toyEncodePt]
  exact congrArg some hver

/-- The toy digest of a legacy script code that starts with `pre`. -/
def toyPreDig (pre : ByteArray) (v : Fin 256) : ZMod defaultToyPrime :=
  ((bigEndianNatAux 0 (0x22 :: 0x01 :: v.toUInt8 :: pre.data.toList.take 29) : ℕ) :
    ZMod defaultToyPrime)

/-- A legacy signature check on the toy primitives, from the value of the digest and a
verification point. -/
theorem toy_check_base {sc : ByteArray} {y : ZMod defaultToyPrime}
    (hy : defaultToyDig defaultToyPrime .base sc 1 = y) (r s : ℕ) (Q U : ZMod defaultToyPrime)
    (h : 0 < r ∧ r < defaultToyPrime ∧ 0 < s ∧ s < defaultToyPrime ∧ Q ≠ 0 ∧
      (r : ZMod defaultToyPrime) ≠ 0 ∧ (s : ZMod defaultToyPrime) ≠ 0 ∧ U ≠ 0 ∧
      U * U = (r : ZMod defaultToyPrime) ∧ y + (r : ZMod defaultToyPrime) * Q = s * U) :
    checkSig defaultToyOps .base sc (encodeStrictDER r s 1)
      (toyEncodePt defaultToyPrime Q) = some true := by
  obtain ⟨hr0, hr, hs0, hs, hQ, hrz, hsz, hU, hx, he⟩ := h
  exact toy_checkSig_ver .base 1 hr0 hr hs0 hs (by rw [hy]; exact toy_ecv hQ hrz hsz hU hx he)

/-- The scalar signatures `(r, s)` of the four slots, with `r = 193`, the first component of
`R = 2⁻¹ G` on `toyCurve 257`, and `s = 2, 3, 5, 7`. -/
def toyLS0 : ByteArray := encodeStrictDER 193 2 1

@[inherit_doc toyLS0]
def toyLS1 : ByteArray := encodeStrictDER 193 3 1

@[inherit_doc toyLS0]
def toyLS2 : ByteArray := encodeStrictDER 193 5 1

@[inherit_doc toyLS0]
def toyLS3 : ByteArray := encodeStrictDER 193 7 1

/-- The short signatures of the four slots. -/
def toyLT0 : ByteArray := encodeStrictDER 64 3 1

@[inherit_doc toyLT0]
def toyLT1 : ByteArray := encodeStrictDER 64 108 1

@[inherit_doc toyLT0]
def toyLT2 : ByteArray := encodeStrictDER 64 109 1

@[inherit_doc toyLT0]
def toyLT3 : ByteArray := encodeStrictDER 64 38 1

/-- The recovered keys `A` of the four slots. -/
def toyLA0 : ByteArray := toyEncodePt defaultToyPrime 237

@[inherit_doc toyLA0]
def toyLA1 : ByteArray := toyEncodePt defaultToyPrime 122

@[inherit_doc toyLA0]
def toyLA2 : ByteArray := toyEncodePt defaultToyPrime 126

@[inherit_doc toyLA0]
def toyLA3 : ByteArray := toyEncodePt defaultToyPrime 130

/-- The recovered keys `B` of the four slots. -/
def toyLB0 : ByteArray := toyEncodePt defaultToyPrime 120

@[inherit_doc toyLB0]
def toyLB1 : ByteArray := toyEncodePt defaultToyPrime 256

@[inherit_doc toyLB0]
def toyLB2 : ByteArray := toyEncodePt defaultToyPrime 251

@[inherit_doc toyLB0]
def toyLB3 : ByteArray := toyEncodePt defaultToyPrime 72

/-- The keys under which the dummy signatures of the three auxiliary slots verify. -/
def toyLP0 : ByteArray := toyEncodePt defaultToyPrime 72

@[inherit_doc toyLP0]
def toyLP1 : ByteArray := toyEncodePt defaultToyPrime 201

@[inherit_doc toyLP0]
def toyLP2 : ByteArray := toyEncodePt defaultToyPrime 73

/-- The auxiliary openings of the three auxiliary slots. -/
def toyLU0 : ByteArray := ByteArray.mk #[0x07]

@[inherit_doc toyLU0]
def toyLU1 : ByteArray := ByteArray.mk #[0x08]

@[inherit_doc toyLU0]
def toyLU2 : ByteArray := ByteArray.mk #[0x09]

/-- The co-signature. -/
def toyLOrd : ByteArray := encodeStrictDER 9 3 1

/-- The dummy signatures of the four auxiliary entries. -/
def toyLD0 : ByteArray := encodeStrictDER 4 1 1

@[inherit_doc toyLD0]
def toyLD1 : ByteArray := encodeStrictDER 4 2 1

@[inherit_doc toyLD0]
def toyLD2 : ByteArray := encodeStrictDER 4 3 1

@[inherit_doc toyLD0]
def toyLD3 : ByteArray := encodeStrictDER 4 4 1

/-- The toy lock: short signatures of nine bytes, one auxiliary entry per slot out of four, two
scalar commitments per list. Entry `0` of scalar list `i` commits to the scalar signature of
slot `i`, and auxiliary entry `j` to the opening of auxiliary slot `j`; the other entries are
fixed fillers. -/
def toyLegacyParams : LegacyParams where
  D := fun _ => 9
  t := fun _ => 1
  K := 4
  Ns := fun _ => 2
  scalarCom := fun i j =>
    if j.val = 0 then defaultToyOps.sha1 (![toyLS0, toyLS1, toyLS2, toyLS3] i)
    else ByteArray.mk (List.replicate 20 (UInt8.ofNat (0x50 + i.val))).toArray
  auxCom := fun e =>
    match e.val with
    | 0 => legAuxHash defaultToyOps 0 toyLU0
    | 1 => legAuxHash defaultToyOps 1 toyLU1
    | 2 => legAuxHash defaultToyOps 2 toyLU2
    | _ => ByteArray.mk (List.replicate 20 (0x60 : UInt8)).toArray
  dummySig := fun e => ![toyLD0, toyLD1, toyLD2, toyLD3] e
  pub := toyEncodePt defaultToyPrime 86

/-- The initial stack of the toy spend, top first: the co-signature, slot 0 with scalar index
`0`, and the three auxiliary slots, each with its list index, opening, dummy key, `B`, `A`, `T`,
`Σ` and scalar index `9`. -/
def toyLegacyInit : List ByteArray :=
  [toyLOrd, toyLA0, toyLT0, toyLB0, toyLS0, ByteArray.empty,
   encodeNum 3, toyLU0, toyLP0, toyLB1, toyLA1, toyLT1, toyLS1, encodeNum 9,
   encodeNum 4, toyLU1, toyLP1, toyLB2, toyLA2, toyLT2, toyLS2, encodeNum 9,
   encodeNum 5, toyLU2, toyLP2, toyLB3, toyLA3, toyLT3, toyLS3, encodeNum 9]

/-- The first items of the script: the head. -/
theorem toyLHead_clean : CleanPrefix (legHead toyLegacyParams) [9, 10] :=
  cleanPrefix_of_check (by decide +kernel)

/-- The first items of the script after slot 0's separator: its last checks and the scalar
commitments of list 0. -/
theorem toyLPreV_clean :
    CleanPrefix (legSlot0After ++ legPushScalars toyLegacyParams 0) [9, 10] :=
  cleanPrefix_of_check (by decide +kernel)

theorem toyLHead_size : 29 ≤ (legHead toyLegacyParams).size := by decide +kernel

theorem toyLPreV_size : 29 ≤ (legSlot0After ++ legPushScalars toyLegacyParams 0).size := by
  decide +kernel

/-- The digests of the script codes that start with the head, and with the first items after
slot 0's separator, with hash-type byte `1`. -/
theorem toyLHead_dig : toyPreDig (legHead toyLegacyParams) 1 = 6 := by decide +kernel

@[inherit_doc toyLHead_dig]
theorem toyLPreV_dig : toyPreDig (legSlot0After ++ legPushScalars toyLegacyParams 0) 1 = 228 := by
  decide +kernel

/-- The toy digests of the script codes of the toy lock: the whole script and the script after
slot 0's separator, with one signature or the signatures of a multisig deleted. -/
theorem toyL_dig_scr {sig : ByteArray}
    (hsz : 0 < sig.size ∧ sig.size ≤ 75 ∧ sig.size ∈ [9, 10]) (v : Fin 256) :
    defaultToyDig defaultToyPrime .base (legSingleCode (legCodeScr toyLegacyParams) sig) v =
      toyPreDig (legHead toyLegacyParams) v := by
  obtain ⟨X, hX⟩ := legSingleCode_prefix toyLHead_clean hsz.1 hsz.2.1 hsz.2.2
    (legSlot0Before (toyLegacyParams.D 0) ++
      (ByteArray.mk #[OP_CODESEPARATOR] ++ legCodeV toyLegacyParams))
  rw [legCodeScr_split, hX]
  exact defaultToyDig_base_of_prefix _ toyLHead_size v

@[inherit_doc toyL_dig_scr]
theorem toyL_dig_V {sig : ByteArray}
    (hsz : 0 < sig.size ∧ sig.size ≤ 75 ∧ sig.size ∈ [9, 10]) (v : Fin 256) :
    defaultToyDig defaultToyPrime .base (legSingleCode (legCodeV toyLegacyParams) sig) v =
      toyPreDig (legSlot0After ++ legPushScalars toyLegacyParams 0) v := by
  obtain ⟨X0, hV⟩ := legCodeV_split toyLegacyParams
  obtain ⟨X, hX⟩ := legSingleCode_prefix toyLPreV_clean hsz.1 hsz.2.1 hsz.2.2 X0
  rw [hV, hX]
  exact defaultToyDig_base_of_prefix _ toyLPreV_size v

@[inherit_doc toyL_dig_scr]
theorem toyL_dig_M {sigs : List ByteArray}
    (hsz : ∀ sg ∈ sigs, 0 < sg.size ∧ sg.size ≤ 75 ∧ sg.size ∈ [9, 10]) (v : Fin 256) :
    defaultToyDig defaultToyPrime .base (legMultisigCode (legCodeV toyLegacyParams) sigs) v =
      toyPreDig (legSlot0After ++ legPushScalars toyLegacyParams 0) v := by
  obtain ⟨X0, hV⟩ := legCodeV_split toyLegacyParams
  obtain ⟨X, hX⟩ := legMultisigCode_prefix toyLPreV_clean hsz X0
  rw [hV, hX]
  exact defaultToyDig_base_of_prefix _ toyLPreV_size v

/-- A check of an individual signature on the whole script. -/
theorem toyL_check_scr (r s : ℕ) (Q U : ZMod defaultToyPrime)
    (hsz : 0 < (encodeStrictDER r s 1).size ∧ (encodeStrictDER r s 1).size ≤ 75 ∧
      (encodeStrictDER r s 1).size ∈ [9, 10])
    (h : 0 < r ∧ r < defaultToyPrime ∧ 0 < s ∧ s < defaultToyPrime ∧ Q ≠ 0 ∧
      (r : ZMod defaultToyPrime) ≠ 0 ∧ (s : ZMod defaultToyPrime) ≠ 0 ∧ U ≠ 0 ∧
      U * U = (r : ZMod defaultToyPrime) ∧ 6 + (r : ZMod defaultToyPrime) * Q = s * U) :
    checkSig defaultToyOps .base
      (singleSigScriptCode .base (legacyFourScript toyLegacyParams) 0 (encodeStrictDER r s 1))
      (encodeStrictDER r s 1) (toyEncodePt defaultToyPrime Q) = some true := by
  rw [singleCode_scr]
  exact toy_check_base ((toyL_dig_scr hsz 1).trans toyLHead_dig) r s Q U h

/-- A check of an individual signature on the script after slot 0's separator. -/
theorem toyL_check_V (r s : ℕ) (Q U : ZMod defaultToyPrime)
    (hsz : 0 < (encodeStrictDER r s 1).size ∧ (encodeStrictDER r s 1).size ≤ 75 ∧
      (encodeStrictDER r s 1).size ∈ [9, 10])
    (h : 0 < r ∧ r < defaultToyPrime ∧ 0 < s ∧ s < defaultToyPrime ∧ Q ≠ 0 ∧
      (r : ZMod defaultToyPrime) ≠ 0 ∧ (s : ZMod defaultToyPrime) ≠ 0 ∧ U ≠ 0 ∧
      U * U = (r : ZMod defaultToyPrime) ∧ 228 + (r : ZMod defaultToyPrime) * Q = s * U) :
    checkSig defaultToyOps .base
      (singleSigScriptCode .base (legacyFourScript toyLegacyParams)
        (legOffsetV toyLegacyParams) (encodeStrictDER r s 1))
      (encodeStrictDER r s 1) (toyEncodePt defaultToyPrime Q) = some true := by
  rw [singleCode_V]
  exact toy_check_base ((toyL_dig_V hsz 1).trans toyLPreV_dig) r s Q U h

/-- The multisig of an auxiliary slot: the short signature under `B`, the dummy signature under
its key, and the scalar signature under `A`, on the script after slot 0's separator with the
three signatures deleted. -/
theorem toyL_check_multi (x t d sd sH : ℕ) (B Pd A U1 U2 U3 : ZMod defaultToyPrime)
    (hsz : ∀ sg ∈ [encodeStrictDER x t 1, encodeStrictDER d sd 1, encodeStrictDER 193 sH 1],
      0 < sg.size ∧ sg.size ≤ 75 ∧ sg.size ∈ [9, 10])
    (h1 : 0 < x ∧ x < defaultToyPrime ∧ 0 < t ∧ t < defaultToyPrime ∧ B ≠ 0 ∧
      (x : ZMod defaultToyPrime) ≠ 0 ∧ (t : ZMod defaultToyPrime) ≠ 0 ∧ U1 ≠ 0 ∧
      U1 * U1 = (x : ZMod defaultToyPrime) ∧ 228 + (x : ZMod defaultToyPrime) * B = t * U1)
    (h2 : 0 < d ∧ d < defaultToyPrime ∧ 0 < sd ∧ sd < defaultToyPrime ∧ Pd ≠ 0 ∧
      (d : ZMod defaultToyPrime) ≠ 0 ∧ (sd : ZMod defaultToyPrime) ≠ 0 ∧ U2 ≠ 0 ∧
      U2 * U2 = (d : ZMod defaultToyPrime) ∧ 228 + (d : ZMod defaultToyPrime) * Pd = sd * U2)
    (h3 : 0 < 193 ∧ 193 < defaultToyPrime ∧ 0 < sH ∧ sH < defaultToyPrime ∧ A ≠ 0 ∧
      ((193 : ℕ) : ZMod defaultToyPrime) ≠ 0 ∧ (sH : ZMod defaultToyPrime) ≠ 0 ∧ U3 ≠ 0 ∧
      U3 * U3 = ((193 : ℕ) : ZMod defaultToyPrime) ∧
      228 + ((193 : ℕ) : ZMod defaultToyPrime) * A = sH * U3) :
    checkMultisigLoop defaultToyOps .base
      (multisigScriptCode .base (legacyFourScript toyLegacyParams) (legOffsetV toyLegacyParams)
        [encodeStrictDER x t 1, encodeStrictDER d sd 1, encodeStrictDER 193 sH 1])
      [encodeStrictDER x t 1, encodeStrictDER d sd 1, encodeStrictDER 193 sH 1]
      [toyEncodePt defaultToyPrime B, toyEncodePt defaultToyPrime Pd,
        toyEncodePt defaultToyPrime A] = some true := by
  rw [multisigCode_V]
  have hy := (toyL_dig_M hsz 1).trans toyLPreV_dig
  exact checkMultisigLoop_three (toy_check_base hy x t B U1 h1) (toy_check_base hy d sd Pd U2 h2)
    (toy_check_base hy 193 sH A U3 h3)

/-- The co-signature check. -/
theorem toyL_ord : checkSig defaultToyOps .base
    (singleSigScriptCode .base (legacyFourScript toyLegacyParams) 0 toyLOrd) toyLOrd
    toyLegacyParams.pub = some true :=
  toyL_check_scr 9 3 86 3 (by decide +kernel) (by decide)

/-- The four checks of slot 0. -/
theorem toyL_HA0 : checkSig defaultToyOps .base
    (singleSigScriptCode .base (legacyFourScript toyLegacyParams) 0 toyLS0) toyLS0 toyLA0 =
      some true :=
  toyL_check_scr 193 2 237 129 (by decide +kernel) (by decide)

@[inherit_doc toyL_HA0]
theorem toyL_TB0 : checkSig defaultToyOps .base
    (singleSigScriptCode .base (legacyFourScript toyLegacyParams) 0 toyLT0) toyLT0 toyLB0 =
      some true :=
  toyL_check_scr 64 3 120 249 (by decide +kernel) (by decide)

@[inherit_doc toyL_HA0]
theorem toyL_TA0 : checkSig defaultToyOps .base
    (singleSigScriptCode .base (legacyFourScript toyLegacyParams) (legOffsetV toyLegacyParams)
      toyLT0) toyLT0 toyLA0 = some true :=
  toyL_check_V 64 3 237 249 (by decide +kernel) (by decide)

@[inherit_doc toyL_HA0]
theorem toyL_HB0 : checkSig defaultToyOps .base
    (singleSigScriptCode .base (legacyFourScript toyLegacyParams) (legOffsetV toyLegacyParams)
      toyLS0) toyLS0 toyLB0 = some true :=
  toyL_check_V 193 2 120 129 (by decide +kernel) (by decide)

/-- The multisigs of the three auxiliary slots. -/
theorem toyL_multi0 : checkMultisigLoop defaultToyOps .base
    (multisigScriptCode .base (legacyFourScript toyLegacyParams) (legOffsetV toyLegacyParams)
      [toyLT1, toyLD0, toyLS1])
    [toyLT1, toyLD0, toyLS1] [toyLB1, toyLP0, toyLA1] = some true :=
  toyL_check_multi 64 108 4 1 3 256 72 122 249 2 129 (by decide +kernel) (by decide) (by decide)
    (by decide)

@[inherit_doc toyL_multi0]
theorem toyL_multi1 : checkMultisigLoop defaultToyOps .base
    (multisigScriptCode .base (legacyFourScript toyLegacyParams) (legOffsetV toyLegacyParams)
      [toyLT2, toyLD1, toyLS2])
    [toyLT2, toyLD1, toyLS2] [toyLB2, toyLP1, toyLA2] = some true :=
  toyL_check_multi 64 109 4 2 5 251 201 126 8 2 129 (by decide +kernel) (by decide) (by decide)
    (by decide)

@[inherit_doc toyL_multi0]
theorem toyL_multi2 : checkMultisigLoop defaultToyOps .base
    (multisigScriptCode .base (legacyFourScript toyLegacyParams) (legOffsetV toyLegacyParams)
      [toyLT3, toyLD2, toyLS3])
    [toyLT3, toyLD2, toyLS3] [toyLB3, toyLP2, toyLA3] = some true :=
  toyL_check_multi 64 38 4 3 7 72 73 130 249 2 129 (by decide +kernel) (by decide) (by decide)
    (by decide)

/-- The deferred checks of the three auxiliary slots, on the short script codes after their
separators. -/
theorem toyL_late (j : Fin 3) :
    checkSig defaultToyOps .base
      (singleSigScriptCode .base (legacyFourScript toyLegacyParams) (legOffsetY toyLegacyParams j)
        (![toyLS1, toyLS2, toyLS3] j)) (![toyLS1, toyLS2, toyLS3] j)
      (![toyLB1, toyLB2, toyLB3] j) = some true ∧
    checkSig defaultToyOps .base
      (singleSigScriptCode .base (legacyFourScript toyLegacyParams) (legOffsetY toyLegacyParams j)
        (![toyLT1, toyLT2, toyLT3] j)) (![toyLT1, toyLT2, toyLT3] j)
      (![toyLA1, toyLA2, toyLA3] j) = some true := by
  rw [singleCode_Y, singleCode_Y]
  revert j
  decide +kernel

end ToyLegacy

section ToyLegacyRun

/-- The pool of the toy lock at the entry of auxiliary slots 0, 1, 2 and after the last one:
each slot takes the first scalar commitment of its list and the dummy signature of its entry. -/
def toyLPool0 : List ByteArray := (legStartPool toyLegacyParams 0).map PoolItem.bytes

@[inherit_doc toyLPool0]
def toyLPool1 : List ByteArray := (toyLPool0.eraseIdx 9).eraseIdx 1

@[inherit_doc toyLPool0]
def toyLPool2 : List ByteArray := (toyLPool1.eraseIdx 9).eraseIdx 2

@[inherit_doc toyLPool0]
def toyLPool3 : List ByteArray := (toyLPool2.eraseIdx 9).eraseIdx 3

/-- The pieces of the toy script between its signature checks: the head without its check, the
two fetches of slot 0, its separator, its `OP_2DUP`, the pool with auxiliary slot 0 up to its
multisig, auxiliary slots 1 and 2 up to their multisigs, and a separator with the four fetches
of the deferred checks. -/
def toyLF1 : ByteArray :=
  ByteArray.mk #[OP_DEPTH] ++ encodeSmallInt toyLegacyParams.expectedStackLen ++
    ByteArray.mk #[OP_EQUALVERIFY] ++ encodePush toyLegacyParams.pub

@[inherit_doc toyLF1]
def toyLF2 : ByteArray := encodeSmallInt 3 ++ ByteArray.mk #[OP_PICK, OP_OVER]

@[inherit_doc toyLF1]
def toyLF3 : ByteArray :=
  ByteArray.mk #[OP_OVER, OP_SIZE] ++ encodeSmallInt 9 ++ ByteArray.mk #[OP_EQUALVERIFY] ++
    encodeSmallInt 3 ++ ByteArray.mk #[OP_PICK]

@[inherit_doc toyLF1]
def toyLSlotPre (j : Fin 3) : ByteArray :=
  (legSlot toyLegacyParams j).extract 0 ((legSlot toyLegacyParams j).size - 1)

@[inherit_doc toyLF1]
def toyLF6 : ByteArray := legPool toyLegacyParams ++ toyLSlotPre 0

@[inherit_doc toyLF1]
def toyLF9 : ByteArray :=
  ByteArray.mk #[OP_CODESEPARATOR] ++ (legLateBody toyLegacyParams 0).extract 0 8

/-- The toy script as the sequence of its check-free pieces and its signature checks. -/
def toyLSegs : List ByteArray :=
  [toyLF1, ByteArray.mk #[OP_CHECKSIGVERIFY],
   toyLF2, ByteArray.mk #[OP_CHECKSIGVERIFY],
   toyLF3, ByteArray.mk #[OP_CHECKSIGVERIFY],
   ByteArray.mk #[OP_CODESEPARATOR], ByteArray.mk #[OP_CHECKSIGVERIFY],
   ByteArray.mk #[OP_2DUP], ByteArray.mk #[OP_CHECKSIGVERIFY],
   toyLF6, ByteArray.mk #[OP_CHECKMULTISIGVERIFY],
   toyLSlotPre 1, ByteArray.mk #[OP_CHECKMULTISIGVERIFY],
   toyLSlotPre 2, ByteArray.mk #[OP_CHECKMULTISIGVERIFY],
   toyLF9, ByteArray.mk #[OP_CHECKSIGVERIFY], ByteArray.mk #[OP_CHECKSIGVERIFY],
   toyLF9, ByteArray.mk #[OP_CHECKSIGVERIFY], ByteArray.mk #[OP_CHECKSIGVERIFY],
   toyLF9, ByteArray.mk #[OP_CHECKSIGVERIFY], ByteArray.mk #[OP_CHECKSIG]]

theorem toyLSegs_eq : legacyFourScript toyLegacyParams = concatBytes toyLSegs := by
  decide +kernel

/-- The items that slots 0, 1, 2 leave on the stack for the deferred checks. -/
def toyLRet : List ByteArray :=
  [toyLB0, toyLS0, toyLB1, toyLA1, toyLT1, toyLS1, toyLB2, toyLA2, toyLT2, toyLS2]

/-- The check-free pieces of the toy script run between the states that the signature checks
expect. Each run is computed by the kernel. -/
theorem toyL_run1 : Runs defaultToyOps .base (legacyFourScript toyLegacyParams) toyLF1
    (mkSt toyLegacyInit 0 0 0)
    (mkSt (toyLegacyParams.pub :: toyLOrd :: toyLegacyInit.drop 1) 2 38 0) :=
  runs_of_eval (by decide +kernel)

@[inherit_doc toyL_run1]
theorem toyL_run2 : Runs defaultToyOps .base (legacyFourScript toyLegacyParams) toyLF2
    (mkSt (toyLegacyInit.drop 1) 3 39 0)
    (mkSt (toyLA0 :: toyLS0 :: toyLegacyInit.drop 1) 5 42 0) :=
  runs_of_eval (by decide +kernel)

@[inherit_doc toyL_run1]
theorem toyL_run3 : Runs defaultToyOps .base (legacyFourScript toyLegacyParams) toyLF3
    (mkSt (toyLegacyInit.drop 1) 6 43 0)
    (mkSt (toyLB0 :: toyLT0 :: toyLegacyInit.drop 1) 10 49 0) :=
  runs_of_eval (by decide +kernel)

@[inherit_doc toyL_run1]
theorem toyL_run4 : Runs defaultToyOps .base (legacyFourScript toyLegacyParams)
    (ByteArray.mk #[OP_CODESEPARATOR]) (mkSt (toyLegacyInit.drop 1) 11 50 0)
    (mkSt (toyLA0 :: toyLT0 :: toyLegacyInit.drop 3) 12 51 (legOffsetV toyLegacyParams)) :=
  runs_of_eval (by decide +kernel)

@[inherit_doc toyL_run1]
theorem toyL_run5 : Runs defaultToyOps .base (legacyFourScript toyLegacyParams)
    (ByteArray.mk #[OP_2DUP])
    (mkSt (toyLegacyInit.drop 3) 13 52 (legOffsetV toyLegacyParams))
    (mkSt (toyLB0 :: toyLS0 :: toyLegacyInit.drop 3) 14 53 (legOffsetV toyLegacyParams)) :=
  runs_of_eval (by decide +kernel)

@[inherit_doc toyL_run1]
theorem toyL_run6 : Runs defaultToyOps .base (legacyFourScript toyLegacyParams) toyLF6
    (mkSt (toyLegacyInit.drop 3) 15 54 (legOffsetV toyLegacyParams))
    (mkSt (encodeNum 3 :: ([toyLB1, toyLP0, toyLA1] ++ encodeNum 3 ::
        ([toyLT1, toyLD0, toyLS1] ++ ByteArray.empty :: (toyLPool1 ++
          (toyLRet.take 6 ++ toyLegacyInit.drop 14))))) 42 401 (legOffsetV toyLegacyParams)) :=
  runs_of_eval (by decide +kernel)

@[inherit_doc toyL_run1]
theorem toyL_run7 : Runs defaultToyOps .base (legacyFourScript toyLegacyParams) (toyLSlotPre 1)
    (mkSt (toyLPool1 ++ (toyLRet.take 6 ++ toyLegacyInit.drop 14)) 46 402
      (legOffsetV toyLegacyParams))
    (mkSt (encodeNum 3 :: ([toyLB2, toyLP1, toyLA2] ++ encodeNum 3 ::
        ([toyLT2, toyLD1, toyLS2] ++ ByteArray.empty :: (toyLPool2 ++
          (toyLRet ++ toyLegacyInit.drop 22))))) 66 445 (legOffsetV toyLegacyParams)) :=
  runs_of_eval (by decide +kernel)

@[inherit_doc toyL_run1]
theorem toyL_run8 : Runs defaultToyOps .base (legacyFourScript toyLegacyParams) (toyLSlotPre 2)
    (mkSt (toyLPool2 ++ (toyLRet ++ toyLegacyInit.drop 22)) 70 446 (legOffsetV toyLegacyParams))
    (mkSt (encodeNum 3 :: ([toyLB3, toyLP2, toyLA3] ++ encodeNum 3 ::
        ([toyLT3, toyLD2, toyLS3] ++ ByteArray.empty :: (toyLPool3 ++
          (toyLRet ++ [toyLB3, toyLA3, toyLT3, toyLS3]))))) 90 489
      (legOffsetV toyLegacyParams)) :=
  runs_of_eval (by decide +kernel)

@[inherit_doc toyL_run1]
theorem toyL_run9 : Runs defaultToyOps .base (legacyFourScript toyLegacyParams) toyLF9
    (mkSt (toyLPool3 ++ (toyLRet ++ [toyLB3, toyLA3, toyLT3, toyLS3])) 94 490
      (legOffsetV toyLegacyParams))
    (mkSt (toyLB1 :: toyLS1 :: toyLA1 :: toyLT1 :: (toyLPool3 ++ (toyLB0 :: toyLS0 ::
        toyLRet.drop 6 ++ [toyLB3, toyLA3, toyLT3, toyLS3]))) 99 499
      (legOffsetY toyLegacyParams 0)) :=
  runs_of_eval (by decide +kernel)

@[inherit_doc toyL_run1]
theorem toyL_run10 : Runs defaultToyOps .base (legacyFourScript toyLegacyParams) toyLF9
    (mkSt (toyLPool3 ++ (toyLB0 :: toyLS0 :: toyLRet.drop 6 ++
      [toyLB3, toyLA3, toyLT3, toyLS3])) 101 501 (legOffsetY toyLegacyParams 0))
    (mkSt (toyLB2 :: toyLS2 :: toyLA2 :: toyLT2 :: (toyLPool3 ++
        [toyLB0, toyLS0, toyLB3, toyLA3, toyLT3, toyLS3])) 106 510
      (legOffsetY toyLegacyParams 1)) :=
  runs_of_eval (by decide +kernel)

@[inherit_doc toyL_run1]
theorem toyL_run11 : Runs defaultToyOps .base (legacyFourScript toyLegacyParams) toyLF9
    (mkSt (toyLPool3 ++ [toyLB0, toyLS0, toyLB3, toyLA3, toyLT3, toyLS3]) 108 512
      (legOffsetY toyLegacyParams 1))
    (mkSt (toyLB3 :: toyLS3 :: toyLA3 :: toyLT3 :: (toyLPool3 ++ [toyLB0, toyLS0])) 113 521
      (legOffsetY toyLegacyParams 2)) :=
  runs_of_eval (by decide +kernel)

theorem runs_concat_nil {a : ExecState} :
    Parses (concatBytes []) ∧ Runs ops ver script (concatBytes []) a a :=
  ⟨⟨[], parseScript_empty⟩, runs_empty_iff.mpr rfl⟩

theorem runs_concat_cons {s : ByteArray} {ss : List ByteArray} {a b c : ExecState}
    (hs : Parses s) (h1 : Runs ops ver script s a b)
    (h2 : Parses (concatBytes ss) ∧ Runs ops ver script (concatBytes ss) b c) :
    Parses (concatBytes (s :: ss)) ∧ Runs ops ver script (concatBytes (s :: ss)) a c := by
  rw [concatBytes_cons]
  exact ⟨hs.append h2.1, (Runs.append_iff hs h2.1).mpr ⟨b, h1, h2.2⟩⟩

/-- **The toy script runs** from the initial stack and leaves a true item on top. -/
theorem toyL_run : Runs defaultToyOps .base (legacyFourScript toyLegacyParams)
    (legacyFourScript toyLegacyParams) (mkSt toyLegacyInit 0 0 0)
    (mkSt (boolBytes true :: (toyLPool3 ++ [toyLB0, toyLS0])) 115 523
      (legOffsetY toyLegacyParams 2)) := by
  have pC : Parses (ByteArray.mk #[OP_CHECKSIGVERIFY]) :=
    parses_ops [OP_CHECKSIGVERIFY] (by decide)
  have pM : Parses (ByteArray.mk #[OP_CHECKMULTISIGVERIFY]) :=
    parses_ops [OP_CHECKMULTISIGVERIFY] (by decide)
  have pK : Parses (ByteArray.mk #[OP_CHECKSIG]) := parses_ops [OP_CHECKSIG] (by decide)
  have pS : Parses (ByteArray.mk #[OP_CODESEPARATOR]) :=
    parses_ops [OP_CODESEPARATOR] (by decide)
  have pD : Parses (ByteArray.mk #[OP_2DUP]) := parses_ops [OP_2DUP] (by decide)
  have p1 : Parses toyLF1 := parses_of_isSome (by decide +kernel)
  have p2 : Parses toyLF2 := parses_of_isSome (by decide +kernel)
  have p3 : Parses toyLF3 := parses_of_isSome (by decide +kernel)
  have p6 : Parses toyLF6 := parses_of_isSome (by decide +kernel)
  have p7 : Parses (toyLSlotPre 1) := parses_of_isSome (by decide +kernel)
  have p8 : Parses (toyLSlotPre 2) := parses_of_isSome (by decide +kernel)
  have p9 : Parses toyLF9 := parses_of_isSome (by decide +kernel)
  have h : Runs defaultToyOps .base (legacyFourScript toyLegacyParams) (concatBytes toyLSegs)
      (mkSt toyLegacyInit 0 0 0) (mkSt (boolBytes true :: (toyLPool3 ++ [toyLB0, toyLS0])) 115 523
        (legOffsetY toyLegacyParams 2)) := (runs_concat_cons p1 toyL_run1 <|
    runs_concat_cons pC (csv_run toyL_ord (by decide) (by decide +kernel)) <|
    runs_concat_cons p2 toyL_run2 <|
    runs_concat_cons pC (csv_run toyL_HA0 (by decide) (by decide +kernel)) <|
    runs_concat_cons p3 toyL_run3 <|
    runs_concat_cons pC (csv_run toyL_TB0 (by decide) (by decide +kernel)) <|
    runs_concat_cons pS toyL_run4 <|
    runs_concat_cons pC (csv_run toyL_TA0 (by decide) (by decide +kernel)) <|
    runs_concat_cons pD toyL_run5 <|
    runs_concat_cons pC (csv_run toyL_HB0 (by decide) (by decide +kernel)) <|
    runs_concat_cons p6 toyL_run6 <|
    runs_concat_cons pM (cmsv_run (keys := [toyLB1, toyLP0, toyLA1])
      (sigs := [toyLT1, toyLD0, toyLS1]) (by decide +kernel) (by decide) (by decide +kernel)
      (by decide) (by decide) toyL_multi0 (by decide) (by decide +kernel)) <|
    runs_concat_cons p7 toyL_run7 <|
    runs_concat_cons pM (cmsv_run (keys := [toyLB2, toyLP1, toyLA2])
      (sigs := [toyLT2, toyLD1, toyLS2]) (by decide +kernel) (by decide) (by decide +kernel)
      (by decide) (by decide) toyL_multi1 (by decide) (by decide +kernel)) <|
    runs_concat_cons p8 toyL_run8 <|
    runs_concat_cons pM (cmsv_run (keys := [toyLB3, toyLP2, toyLA3])
      (sigs := [toyLT3, toyLD2, toyLS3]) (by decide +kernel) (by decide) (by decide +kernel)
      (by decide) (by decide) toyL_multi2 (by decide) (by decide +kernel)) <|
    runs_concat_cons p9 toyL_run9 <|
    runs_concat_cons pC (csv_run (toyL_late 0).1 (by decide) (by decide +kernel)) <|
    runs_concat_cons pC (csv_run (toyL_late 0).2 (by decide) (by decide +kernel)) <|
    runs_concat_cons p9 toyL_run10 <|
    runs_concat_cons pC (csv_run (toyL_late 1).1 (by decide) (by decide +kernel)) <|
    runs_concat_cons pC (csv_run (toyL_late 1).2 (by decide) (by decide +kernel)) <|
    runs_concat_cons p9 toyL_run11 <|
    runs_concat_cons pC (csv_run (toyL_late 2).1 (by decide) (by decide +kernel)) <|
    runs_concat_cons pK (checksig_run (toyL_late 2).2 (by decide) (by decide +kernel)) <|
    runs_concat_nil).2
  rw [← toyLSegs_eq] at h
  exact h

/-- **The interpreter accepts the toy spend.** -/
theorem toy_legacy_accept :
    evalLegacyScript defaultToyOps (legacyFourScript toyLegacyParams) toyLegacyInit = true := by
  rw [evalLegacyScript_true_iff]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, _, _, _, toyL_run, rfl, rfl,
    castToBool_boolBytes true⟩

end ToyLegacyRun

section ToyLegacyNonvacuous

theorem toyLegacy_setup : LegacySetupOK toyLegacyParams where
  scalar_size := by decide +kernel
  scalar_not_der := by decide +kernel
  aux_size := by decide +kernel
  aux_not_der := by decide +kernel
  dummy_size := by decide +kernel
  pub_size := by decide +kernel
  D_le := by decide +kernel
  D_ne := by decide +kernel
  Ns_pos := by decide +kernel
  K_pos := by decide +kernel
  t_pos := by decide +kernel
  t_le := by decide +kernel

theorem toyLegacy_init :
    toyLegacyInit.length ≤ MAX_STACK ∧ ∀ b ∈ toyLegacyInit, b.size ≤ MAX_PUSH := by
  decide +kernel

/-- No item of the toy stack is a SHA-1 preimage of an auxiliary commitment. -/
theorem toyLegacy_no_preimage :
    ∀ pre ∈ toyLegacyInit, ∀ e, defaultToyOps.sha1 pre ≠ toyLegacyParams.auxCom e := by
  decide +kernel

/-- An unlocking script of the toy spend: the pushes of the initial stack, bottom first. -/
def toyLegacyUnlock : ByteArray := concatBytes (toyLegacyInit.reverse.map encodePush)

/-- **The interpreter accepts the toy spend from its unlocking script.** -/
theorem toy_legacy_spend :
    evalLegacySpend defaultToyOps toyLegacyUnlock (legacyFourScript toyLegacyParams) = true := by
  have h : evalScript defaultToyOps .base toyLegacyUnlock [] = some toyLegacyInit := by
    decide +kernel
  unfold evalLegacySpend
  rw [h]
  exact toy_legacy_accept

/-- The scalar entries that the toy spend discloses: entry `0` of the list of every slot. -/
def toyLScalar (i : Fin 4) : ScalarEntry toyLegacyParams := ⟨i, ⟨0, Nat.zero_lt_two⟩⟩

/-- The secrets of the scalar entries of the toy lock. -/
def toyLSTable (e : ScalarEntry toyLegacyParams) : ZMod defaultToyPrime :=
  if e.idx.val = 0 then ![2, 3, 5, 7] e.slot else 0

/-- The canonical digest pairs of the four slots of the toy spend. -/
def toyLZ : Fin 4 → ZMod defaultToyPrime × ZMod defaultToyPrime :=
  ![(228, 6), (66, 228), (4, 228), (114, 228)]

/-- The digests of the earlier script code of a slot, by hash-type byte. -/
def toyLY1 (i : Fin 4) (v : Fin 256) : ZMod defaultToyPrime :=
  Fin.cases (toyPreDig (legHead toyLegacyParams) v)
    (fun _ => toyPreDig (legSlot0After ++ legPushScalars toyLegacyParams 0) v) i

/-- The digests of the later script code of a slot, by hash-type byte. -/
def toyLY0 (i : Fin 4) (v : Fin 256) : ZMod defaultToyPrime :=
  Fin.cases (toyPreDig (legSlot0After ++ legPushScalars toyLegacyParams 0) v)
    (fun j => defaultToyDig defaultToyPrime .base
      (legSingleCode (legCodeY toyLegacyParams j) (legShortSig toyLegacyParams toyLegacyInit j.succ))
      v) i

theorem toyL_sig_sizes (i : Fin 4) :
    (0 < (legScalarSig toyLegacyParams toyLegacyInit i).size ∧
      (legScalarSig toyLegacyParams toyLegacyInit i).size ≤ 75 ∧
      (legScalarSig toyLegacyParams toyLegacyInit i).size ∈ [9, 10]) ∧
    (0 < (legShortSig toyLegacyParams toyLegacyInit i).size ∧
      (legShortSig toyLegacyParams toyLegacyInit i).size ≤ 75 ∧
      (legShortSig toyLegacyParams toyLegacyInit i).size ∈ [9, 10]) := by
  revert i
  decide +kernel

theorem toyL_multisig_sizes (c : LegacyCert toyLegacyParams) (j : Fin 3) :
    ∀ s ∈ legMultisigSigs toyLegacyParams toyLegacyInit c j,
      0 < s.size ∧ s.size ≤ 75 ∧ s.size ∈ [9, 10] := by
  have hD : ∀ e, 0 < (toyLegacyParams.dummySig e).size ∧ (toyLegacyParams.dummySig e).size ≤ 75 ∧
      (toyLegacyParams.dummySig e).size ∈ [9, 10] := by decide +kernel
  intro s hs
  simp only [legMultisigSigs, legMultisigSigList, List.mem_append, List.mem_cons, List.mem_map,
    List.not_mem_nil, or_false] at hs
  rcases hs with (rfl | ⟨m, -, rfl⟩) | rfl
  · exact (toyL_sig_sizes j.succ).2
  · exact hD _
  · exact (toyL_sig_sizes j.succ).1

/-- The certificate of the toy spend uses the disclosed scalar entries: the scalar signature of
slot `i` hashes to no other scalar commitment of the lock. -/
theorem toyL_scalarSlot {c : LegacyCert toyLegacyParams}
    (hord : LegacyOrdinary defaultToyOps (toyCurve defaultToyPrime) (defaultToyDig defaultToyPrime)
      (toyDecodePt defaultToyPrime) toyLegacyParams toyLegacyInit c) :
    c.scalarSlot = toyLScalar := by
  have huniq : ∀ (i sl : Fin 4) (ix : Fin (toyLegacyParams.Ns sl)),
      defaultToyOps.sha1 (legScalarSig toyLegacyParams toyLegacyInit i) =
        toyLegacyParams.scalarCom sl ix → sl = i ∧ ix.val = 0 := by decide +kernel
  funext i
  have h := hord.scalar_hash i
  rcases hsl : c.scalarSlot i with ⟨sl, ix⟩
  rw [hsl] at h
  obtain ⟨rfl, hix⟩ := huniq i sl ix h
  unfold toyLScalar
  congr 1
  exact Fin.ext hix

/-- The digests of the script codes of the toy spend, for any certificate. -/
theorem toyL_digests (c : LegacyCert toyLegacyParams) :
    LegacyDigests (defaultToyDig defaultToyPrime) toyLegacyParams toyLegacyInit c toyLY0 toyLY1
      toyLZ := by
  have hz : ∀ j : Fin 3, (toyLZ j.succ).2 = 228 := by decide +kernel
  have hYS : ∀ j : Fin 3, defaultToyDig defaultToyPrime .base
      (legSingleCode (legCodeY toyLegacyParams j)
        (legScalarSig toyLegacyParams toyLegacyInit j.succ)) 1 = (toyLZ j.succ).1 := by
    decide +kernel
  have hYT : ∀ j : Fin 3, defaultToyDig defaultToyPrime .base
      (legSingleCode (legCodeY toyLegacyParams j)
        (legShortSig toyLegacyParams toyLegacyInit j.succ)) 1 = (toyLZ j.succ).1 := by
    decide +kernel
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ⟨(toyL_dig_scr (toyL_sig_sizes 0).1 1).trans toyLHead_dig,
      (toyL_dig_V (toyL_sig_sizes 0).1 1).trans toyLPreV_dig,
      (toyL_dig_scr (toyL_sig_sizes 0).2 1).trans toyLHead_dig,
      (toyL_dig_V (toyL_sig_sizes 0).2 1).trans toyLPreV_dig,
      fun v _ => toyL_dig_scr (toyL_sig_sizes 0).2 v,
      fun v _ => toyL_dig_V (toyL_sig_sizes 0).2 v⟩
  · simp only [legCodeHA, legCodeHB, legCodeTB, legCodeTA, toyLY0, toyLY1, Fin.cases_succ]
    have hM := toyL_dig_M (toyL_multisig_sizes c j)
    exact ⟨((hM 1).trans toyLPreV_dig).trans (hz j).symm, hYS j,
      ((hM 1).trans toyLPreV_dig).trans (hz j).symm, hYT j, fun v _ => hM v, fun _ _ => trivial⟩

/-- **The binding hypothesis holds for the toy spend**, with the secrets `toyLSTable`. -/
theorem toyL_bound {c : LegacyCert toyLegacyParams} (hsel : c.scalarSlot = toyLScalar) :
    LegacyOpeningBound (toyCurve defaultToyPrime) toyLegacyParams toyLSTable toyLegacyInit c := by
  have hder : ∀ i : Fin 4, parseStrictDER (legScalarSig toyLegacyParams toyLegacyInit i) =
      some (193, ![2, 3, 5, 7] i, 1) := by decide +kernel
  have hs : ∀ i : Fin 4, ((![2, 3, 5, 7] i : ℕ) : ZMod defaultToyPrime) =
      toyLSTable (toyLScalar i) := by decide +kernel
  intro i
  rw [hsel]
  exact ⟨193, ![2, 3, 5, 7] i, hder i, toy_r, hs i⟩

/-- **The theorems of this file are not vacuous.** For the toy lock and the initial stack
`toyLegacyInit` on the default toy primitives:

* every hypothesis of `legacy_impl_sound` holds, the acceptance by the interpreter included;
* the extractor returns a certificate, and it satisfies the ordinary relation;
* that certificate uses the disclosed scalar entries, the digests of its script codes are
  `toyLZ`, and its openings are bound, so every hypothesis of `legacy_accept_relaxed` holds;
* so the relaxed predicate holds in all four slots. -/
theorem toy_legacy_nonvacuous :
    (CryptoSpec defaultToyOps (toyCurve defaultToyPrime) (defaultToyDig defaultToyPrime)
        (toyDecodePt defaultToyPrime) ∧
      LegacySetupOK toyLegacyParams ∧
      (toyLegacyInit.length ≤ MAX_STACK ∧ ∀ b ∈ toyLegacyInit, b.size ≤ MAX_PUSH) ∧
      evalLegacyScript defaultToyOps (legacyFourScript toyLegacyParams) toyLegacyInit = true) ∧
    ∃ c, extractLegacy toyLegacyParams toyLegacyInit = some (Sum.inl c) ∧
      LegacyOrdinary defaultToyOps (toyCurve defaultToyPrime) (defaultToyDig defaultToyPrime)
        (toyDecodePt defaultToyPrime) toyLegacyParams toyLegacyInit c ∧
      c.scalarSlot = toyLScalar ∧
      LegacyDigests (defaultToyDig defaultToyPrime) toyLegacyParams toyLegacyInit c toyLY0 toyLY1
        toyLZ ∧
      LegacyOpeningBound (toyCurve defaultToyPrime) toyLegacyParams toyLSTable toyLegacyInit c ∧
      ∀ i : Fin 4, PQSB.RelaxedAccepts (toyCurve defaultToyPrime) (toyLegacyParams.D i)
        (toyLSTable (toyLScalar i)) (toyLY0 i) (toyLY1 i) (toyLZ i).1 (toyLZ i).2 := by
  refine ⟨⟨defaultToyCryptoSpec, toyLegacy_setup, toyLegacy_init, toy_legacy_accept⟩, ?_⟩
  obtain ⟨c, hext, hord⟩ := legacy_impl_sound_ordinary defaultToyOps (toyCurve defaultToyPrime)
    (defaultToyDig defaultToyPrime) (toyDecodePt defaultToyPrime) defaultToyCryptoSpec
    toyLegacyParams toyLegacy_setup toyLegacyInit toyLegacy_init toy_legacy_accept
    toyLegacy_no_preimage
  have hsel := toyL_scalarSlot hord
  have hrel := legacy_accept_relaxed defaultToyOps (toyCurve defaultToyPrime)
    (defaultToyDig defaultToyPrime) (toyDecodePt defaultToyPrime) toyLegacyParams toyLSTable
    toyLY0 toyLY1 toyLZ toyLegacyInit c hord (toyL_digests c) (toyL_bound hsel)
  rw [hsel] at hrel
  exact ⟨c, hext, hord, hsel, toyL_digests c, toyL_bound hsel, hrel⟩

/-- The challenge with the digest pairs `toyLZ` lies in the event of
`legacy_accept_event_subset`, in both of its forms: that event is inhabited. -/
theorem toy_legacy_bindingRun :
    LegacyBindingRun (toyCurve defaultToyPrime) toyLegacyParams toyLScalar toyLSTable
      (fun _ : Unit => toyLY0) (fun _ : Unit => toyLY1) (toyLZ, ()) := by
  refine ⟨defaultToyOps, defaultToyDig defaultToyPrime, toyDecodePt defaultToyPrime,
    toyLegacyInit, defaultToyCryptoSpec, toyLegacy_init, toy_legacy_accept,
    toyLegacy_no_preimage, fun c hc => ?_⟩
  obtain ⟨c', hext, hord⟩ := legacy_impl_sound_ordinary defaultToyOps (toyCurve defaultToyPrime)
    (defaultToyDig defaultToyPrime) (toyDecodePt defaultToyPrime) defaultToyCryptoSpec
    toyLegacyParams toyLegacy_setup toyLegacyInit toyLegacy_init toy_legacy_accept
    toyLegacy_no_preimage
  rw [hc] at hext
  obtain rfl : c = c' := Sum.inl.inj (Option.some.inj hext)
  have hsel := toyL_scalarSlot hord
  exact ⟨toyL_digests c, fun i => ⟨i, congrFun hsel i⟩, toyL_bound hsel⟩

@[inherit_doc toy_legacy_bindingRun]
theorem toy_legacy_boundRun :
    LegacyBoundRun (toyCurve defaultToyPrime) toyLegacyParams toyLScalar toyLSTable
      (fun _ : Unit => toyLY0) (fun _ : Unit => toyLY1) (toyLZ, ()) :=
  toy_legacy_bindingRun.boundRun toyLegacy_setup

end ToyLegacyNonvacuous

end PQSB.Script
