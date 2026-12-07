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

end PQSB.Script
