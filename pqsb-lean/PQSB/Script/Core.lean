/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Consensus-faithful raw-`ByteArray` operational semantics for Bitcoin Script
(`VERIFY_ALL_PRE_TAPROOT`: P2SH, DERSIG, NULLDUMMY, WITNESS; `OP_CHECKLOCKTIMEVERIFY`
(`0xb1`) and `OP_CHECKSEQUENCEVERIFY` (`0xb2`) are unmodeled and return `none`, as PQSB
locks do not use timelock opcodes; no relay-only rules such as MINIMALDATA, LOW_S,
NULLFAIL, STRICTENC, or SIGPUSHONLY).

The interpreter operates directly on `Stack := List ByteArray` (top of stack at head,
index `0`) with zero role tags. Cryptographic primitives are split into:
* `CryptoOps`: purely computable functions (so executable conformance harnesses can pass
  real SHA1/SHA256/RIPEMD160/secp256k1/SignatureHash directly), and
* `CryptoSpec`: propositional output-length bounds and ECDSA verification soundness
  bridging to `PQSB.ECV` over `PQSB.CurveData`, with zero hash-security assumptions.
-/
module

public import PQSB.DER
public import PQSB.ECDSA

@[expose] public section

/-- Convert a sighash type byte `v : Fin 256` to `UInt8`. -/
def Fin.toUInt8 (v : Fin 256) : UInt8 := UInt8.ofNat v.val

@[simp] theorem Fin.toUInt8_toNat (v : Fin 256) : v.toUInt8.toNat = v.val := by
  simp [Fin.toUInt8]

namespace PQSB.Script

/-! ### Raw stack and consensus limits -/

/-- The Bitcoin Script stack: raw byte strings, top of stack at head (index `0`). -/
abbrev Stack := List ByteArray

/-- Consensus maximum script length in bytes (`MAX_SCRIPT_SIZE`). -/
def MAX_SCRIPT : ℕ := 10000

/-- Consensus maximum non-push opcode count per script (`MAX_OPS_PER_SCRIPT`). -/
def MAX_OPS : ℕ := 201

/-- Consensus maximum stack element / push size in bytes (`MAX_SCRIPT_ELEMENT_SIZE`). -/
def MAX_PUSH : ℕ := 520

/-- Consensus maximum combined main + alt stack depth (`MAX_STACK_SIZE`). -/
def MAX_STACK : ℕ := 1000

/-- Consensus maximum public keys in a single `OP_CHECKMULTISIG[VERIFY]` (`MAX_PUBKEYS_PER_MULTISIG`). -/
def MAX_MULTISIG_KEYS : ℕ := 20

/-! ### Bitcoin Script opcodes -/

def OP_0 : UInt8 := 0x00
def OP_PUSHDATA1 : UInt8 := 0x4c
def OP_PUSHDATA2 : UInt8 := 0x4d
def OP_PUSHDATA4 : UInt8 := 0x4e
def OP_1NEGATE : UInt8 := 0x4f
def OP_RESERVED : UInt8 := 0x50
def OP_1 : UInt8 := 0x51
def OP_2 : UInt8 := 0x52
def OP_3 : UInt8 := 0x53
def OP_4 : UInt8 := 0x54
def OP_5 : UInt8 := 0x55
def OP_6 : UInt8 := 0x56
def OP_7 : UInt8 := 0x57
def OP_8 : UInt8 := 0x58
def OP_9 : UInt8 := 0x59
def OP_10 : UInt8 := 0x5a
def OP_11 : UInt8 := 0x5b
def OP_12 : UInt8 := 0x5c
def OP_13 : UInt8 := 0x5d
def OP_14 : UInt8 := 0x5e
def OP_15 : UInt8 := 0x5f
def OP_16 : UInt8 := 0x60

def OP_NOP : UInt8 := 0x61
def OP_VER : UInt8 := 0x62
def OP_IF : UInt8 := 0x63
def OP_NOTIF : UInt8 := 0x64
def OP_VERIF : UInt8 := 0x65
def OP_VERNOTIF : UInt8 := 0x66
def OP_ELSE : UInt8 := 0x67
def OP_ENDIF : UInt8 := 0x68
def OP_VERIFY : UInt8 := 0x69
def OP_RETURN : UInt8 := 0x6a

def OP_TOALTSTACK : UInt8 := 0x6b
def OP_FROMALTSTACK : UInt8 := 0x6c
def OP_2DROP : UInt8 := 0x6d
def OP_2DUP : UInt8 := 0x6e
def OP_3DUP : UInt8 := 0x6f
def OP_2OVER : UInt8 := 0x70
def OP_2ROT : UInt8 := 0x71
def OP_2SWAP : UInt8 := 0x72
def OP_IFDUP : UInt8 := 0x73
def OP_DEPTH : UInt8 := 0x74
def OP_DROP : UInt8 := 0x75
def OP_DUP : UInt8 := 0x76
def OP_NIP : UInt8 := 0x77
def OP_OVER : UInt8 := 0x78
def OP_PICK : UInt8 := 0x79
def OP_ROLL : UInt8 := 0x7a
def OP_ROT : UInt8 := 0x7b
def OP_SWAP : UInt8 := 0x7c
def OP_TUCK : UInt8 := 0x7d

def OP_CAT : UInt8 := 0x7e
def OP_SUBSTR : UInt8 := 0x7f
def OP_LEFT : UInt8 := 0x80
def OP_RIGHT : UInt8 := 0x81
def OP_SIZE : UInt8 := 0x82

def OP_INVERT : UInt8 := 0x83
def OP_AND : UInt8 := 0x84
def OP_OR : UInt8 := 0x85
def OP_XOR : UInt8 := 0x86
def OP_EQUAL : UInt8 := 0x87
def OP_EQUALVERIFY : UInt8 := 0x88
def OP_RESERVED1 : UInt8 := 0x89
def OP_RESERVED2 : UInt8 := 0x8a

def OP_1ADD : UInt8 := 0x8b
def OP_1SUB : UInt8 := 0x8c
def OP_2MUL : UInt8 := 0x8d
def OP_2DIV : UInt8 := 0x8e
def OP_NEGATE : UInt8 := 0x8f
def OP_ABS : UInt8 := 0x90
def OP_NOT : UInt8 := 0x91
def OP_0NOTEQUAL : UInt8 := 0x92
def OP_ADD : UInt8 := 0x93
def OP_SUB : UInt8 := 0x94
def OP_MUL : UInt8 := 0x95
def OP_DIV : UInt8 := 0x96
def OP_MOD : UInt8 := 0x97
def OP_LSHIFT : UInt8 := 0x98
def OP_RSHIFT : UInt8 := 0x99
def OP_BOOLAND : UInt8 := 0x9a
def OP_BOOLOR : UInt8 := 0x9b
def OP_NUMEQUAL : UInt8 := 0x9c
def OP_NUMEQUALVERIFY : UInt8 := 0x9d
def OP_NUMNOTEQUAL : UInt8 := 0x9e
def OP_LESSTHAN : UInt8 := 0x9f
def OP_GREATERTHAN : UInt8 := 0xa0
def OP_LESSTHANOREQUAL : UInt8 := 0xa1
def OP_GREATERTHANOREQUAL : UInt8 := 0xa2
def OP_MIN : UInt8 := 0xa3
def OP_MAX : UInt8 := 0xa4
def OP_WITHIN : UInt8 := 0xa5

def OP_RIPEMD160 : UInt8 := 0xa6
def OP_SHA1 : UInt8 := 0xa7
def OP_SHA256 : UInt8 := 0xa8
def OP_HASH160 : UInt8 := 0xa9
def OP_HASH256 : UInt8 := 0xaa
def OP_CODESEPARATOR : UInt8 := 0xab
def OP_CHECKSIG : UInt8 := 0xac
def OP_CHECKSIGVERIFY : UInt8 := 0xad
def OP_CHECKMULTISIG : UInt8 := 0xae
def OP_CHECKMULTISIGVERIFY : UInt8 := 0xaf

def OP_NOP1 : UInt8 := 0xb0
def OP_CHECKLOCKTIMEVERIFY : UInt8 := 0xb1
def OP_CHECKSEQUENCEVERIFY : UInt8 := 0xb2
def OP_NOP4 : UInt8 := 0xb3
def OP_NOP5 : UInt8 := 0xb4
def OP_NOP6 : UInt8 := 0xb5
def OP_NOP7 : UInt8 := 0xb6
def OP_NOP8 : UInt8 := 0xb7
def OP_NOP9 : UInt8 := 0xb8
def OP_NOP10 : UInt8 := 0xb9

/-- Opcodes disabled unconditionally in Bitcoin Core (rejected even in unexecuted branches). -/
def isDisabledOpcode (op : UInt8) : Bool :=
  op == OP_CAT || op == OP_SUBSTR || op == OP_LEFT || op == OP_RIGHT ||
  op == OP_INVERT || op == OP_AND || op == OP_OR || op == OP_XOR ||
  op == OP_2MUL || op == OP_2DIV ||
  op == OP_MUL || op == OP_DIV || op == OP_MOD || op == OP_LSHIFT || op == OP_RSHIFT

/-- Canonical Bitcoin Script boolean encoding (`true ↦ 0x01`, `false ↦ empty`). -/
def boolBytes (b : Bool) : ByteArray :=
  if b then ByteArray.mk #[0x01] else ByteArray.empty

/-! ### `ByteArray` and `UInt8` helper lemmas -/

theorem uint8_and_0x80_eq_zero_iff (b : UInt8) : (b &&& 0x80) = 0 ↔ b.toNat < 128 := by
  have h : ∀ x : UInt8, ((x &&& 0x80) == 0) = decide (x.toNat < 128) := by decide
  have hx := h b
  constructor
  · intro hb
    have : decide (b.toNat < 128) = true := by rw [← hx]; simpa using hb
    exact of_decide_eq_true this
  · intro hlt
    have : ((b &&& 0x80) == 0) = true := by rw [hx]; exact decide_eq_true hlt
    exact beq_iff_eq.mp this

theorem uint8_and_0x7f_of_lt128 {b : UInt8} (h : b.toNat < 128) : (b &&& 0x7f).toNat = b.toNat := by
  have hall : ∀ x : UInt8, x.toNat < 128 → (x &&& 0x7f).toNat = x.toNat := by decide
  exact hall b h

theorem byteArray_eq_of_data_eq {a b : ByteArray} (h : a.data.toList = b.data.toList) : a = b :=
  ByteArray.ext (Array.ext' h)

theorem byteArray_data_toList_length (a : ByteArray) : a.data.toList.length = a.size := by
  rw [Array.length_toList]; rfl

theorem byteArray_append_data_toList (a b : ByteArray) :
    (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
  rw [ByteArray.data_append, Array.toList_append]

theorem byteArray_extract_data_toList (a : ByteArray) (s e : ℕ) :
    (a.extract s e).data.toList = (a.data.toList.drop s).take (e - s) := by
  have h1 : (a.extract s e).data = a.data.extract s e := by
    simp [ByteArray.extract, ByteArray.copySlice]
    by_cases hse : s ≤ e
    · have : s + (e - s) = e := by omega
      rw [this]
    · have h0 : e - s = 0 := by omega
      rw [h0, Nat.add_zero, Array.extract_eq_empty_of_le (by omega),
          Array.extract_eq_empty_of_le (by omega)]
  rw [h1, Array.toList_extract]

theorem byteArray_extract_size (a : ByteArray) (s e : ℕ) :
    (a.extract s e).size = min e a.size - s := by
  rw [← byteArray_data_toList_length, byteArray_extract_data_toList,
    List.length_take, List.length_drop, byteArray_data_toList_length]
  omega

theorem byteArray_extract_append_left (a b : ByteArray) (s e : ℕ) (he : e ≤ a.size) :
    (a ++ b).extract s e = a.extract s e := by
  apply byteArray_eq_of_data_eq
  rw [byteArray_extract_data_toList, byteArray_extract_data_toList, byteArray_append_data_toList]
  have hlen := byteArray_data_toList_length a
  by_cases hse : s ≤ e
  · rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hlen]; omega)]
  · have h0 : e - s = 0 := by omega
    simp [h0]

theorem byteArray_extract_append_right (a b : ByteArray) (s e : ℕ) :
    (a ++ b).extract (a.size + s) (a.size + e) = b.extract s e := by
  apply byteArray_eq_of_data_eq
  rw [byteArray_extract_data_toList, byteArray_extract_data_toList, byteArray_append_data_toList]
  have hlen := byteArray_data_toList_length a
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
  have hsub : a.size + s - a.data.toList.length = s := by omega
  have hsub2 : a.size + e - (a.size + s) = e - s := by omega
  rw [hsub, hsub2]

theorem byteArray_extract_full (a : ByteArray) : a.extract 0 a.size = a := by
  apply byteArray_eq_of_data_eq
  rw [byteArray_extract_data_toList]
  have hlen := byteArray_data_toList_length a
  simp [hlen]

theorem byteArray_extract_suffix_append (a b : ByteArray) :
    (a ++ b).extract a.size (a ++ b).size = b := by
  rw [ByteArray.size_append]
  have h := byteArray_extract_append_right a b 0 b.size
  simpa [byteArray_extract_full] using h

theorem byteArray_getElem_eq_toList (a : ByteArray) (i : ℕ) (hi : i < a.size) :
    a[i]'hi = a.data.toList[i]'(by rw [byteArray_data_toList_length]; exact hi) := rfl

/-! ### `CScriptNum`, `castToBool`, `isValidPubkey`, and `parseStrictDER` -/

/-- Little-endian unsigned magnitude of a byte list. -/
def decodeNumAux : List UInt8 → ℕ
  | [] => 0
  | b :: bs => b.toNat + 256 * decodeNumAux bs

/-- Consensus Bitcoin `CScriptNum` decoding (`VERIFY_ALL_PRE_TAPROOT`: enforces ONLY
`b.size ≤ 4`, with NO `MINIMALDATA` requirement). -/
def decodeNum (b : ByteArray) : Option Int :=
  if hgt : b.size > 4 then none
  else if hz : b.size = 0 then some 0
  else
    have hlt : b.size - 1 < b.size := by omega
    let last := b[b.size - 1]'hlt
    let isNeg := (last &&& 0x80) != 0
    let topByte := (last &&& 0x7f).toNat
    let lowBytes := (b.extract 0 (b.size - 1)).data.toList
    let mag := decodeNumAux lowBytes + topByte * 256 ^ (b.size - 1)
    some (if isNeg then -(mag : Int) else (mag : Int))

/-- Little-endian unsigned bytes of a natural number (`0 ↦ []`). -/
def natToLEBytes : ℕ → List UInt8
  | 0 => []
  | n + 1 =>
    let k := n + 1
    UInt8.ofNat (k % 256) :: natToLEBytes (k / 256)
termination_by n => n

/-- Minimal Bitcoin `CScriptNum` encoding (`0 ↦ empty`, little-endian sign-magnitude).
May return a 5-byte `ByteArray` for values with magnitude `≥ 2^31` (e.g. `OP_ADD` overflow). -/
def encodeNum (v : Int) : ByteArray :=
  if v == 0 then ByteArray.empty
  else
    let neg := v < 0
    let bytes := natToLEBytes v.natAbs
    match bytes.reverse with
    | [] => ByteArray.empty
    | last :: revInit =>
      if (last &&& 0x80) != 0 then
        ByteArray.mk (Array.mk (bytes ++ [if neg then 0x80 else 0x00]))
      else if neg then
        ByteArray.mk (Array.mk (revInit.reverse ++ [last ||| 0x80]))
      else
        ByteArray.mk (Array.mk bytes)

theorem natToLEBytes_nil_iff (n : ℕ) : natToLEBytes n = [] ↔ n = 0 := by
  cases n with
  | zero => simp [natToLEBytes]
  | succ k => simp [natToLEBytes]

theorem decodeNumAux_natToLEBytes (n : ℕ) : decodeNumAux (natToLEBytes n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [natToLEBytes, decodeNumAux]
    | succ k =>
      rw [natToLEBytes, decodeNumAux]
      have hlt : (k + 1) / 256 < k + 1 := by omega
      rw [ih _ hlt]
      simp
      omega

theorem decodeNumAux_append (xs ys : List UInt8) :
    decodeNumAux (xs ++ ys) = decodeNumAux xs + 256 ^ xs.length * decodeNumAux ys := by
  induction xs with
  | nil => simp [decodeNumAux]
  | cons x xs ih =>
    simp only [List.cons_append, decodeNumAux, ih, List.length_cons, pow_succ']
    ring

theorem natToLEBytes_length_le_of_lt {n k : ℕ} (h : n < 256 ^ k) :
    (natToLEBytes n).length ≤ k := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by simp at h; omega
    subst hn; simp [natToLEBytes]
  | succ k ih =>
    cases n with
    | zero => simp [natToLEBytes]
    | succ m =>
      unfold natToLEBytes
      simp only [List.length_cons]
      have hdiv : (m + 1) / 256 < 256 ^ k := by
        rw [pow_succ'] at h
        omega
      have := ih hdiv
      omega

theorem encodeNum_zero : encodeNum 0 = ByteArray.empty := rfl

theorem decodeNum_empty : decodeNum ByteArray.empty = some 0 := by
  simp [decodeNum]

theorem decodeNum_encodeNum_nat {n : ℕ} (hn : n < 2 ^ 31) :
    decodeNum (encodeNum (n : Int)) = some (n : Int) := by
  cases n with
  | zero => simp [encodeNum, decodeNum]
  | succ k =>
    have hpos : (↑(k + 1) : Int) ≠ 0 := by omega
    have hnotneg : ¬ ((↑(k + 1) : Int) < 0) := by omega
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
    have hdecode_orig : decodeNumAux (revInit.reverse) + last.toNat * 256 ^ revInit.length = k + 1 := by
      have h := decodeNumAux_natToLEBytes (k + 1)
      rw [hbytes_eq, decodeNumAux_append] at h
      simp [decodeNumAux] at h
      linarith
    have hlast_high_len : (last &&& 0x80) != 0 → (natToLEBytes (k + 1)).length ≤ 3 := by
      intro hbit
      have hne0 : (last &&& 0x80) ≠ 0 := by
        intro h0; simp [h0] at hbit
      have hlast_ge : 128 ≤ last.toNat := by
        by_contra hlt
        exact hne0 ((uint8_and_0x80_eq_zero_iff last).mpr (by omega))
      by_contra hgt3
      have hlen4 : (natToLEBytes (k + 1)).length = 4 := by omega
      have hrev3 : revInit.length = 3 := by
        rw [hbytes_eq] at hlen4; simp at hlen4; omega
      rw [hrev3] at hdecode_orig
      have : 128 * 256 ^ 3 ≤ last.toNat * 256 ^ 3 := Nat.mul_le_mul_right _ hlast_ge
      have : (2 : ℕ) ^ 31 = 128 * 256 ^ 3 := by norm_num
      omega
    unfold encodeNum
    simp only [beq_iff_eq, hpos, ↓reduceIte, Int.natAbs_natCast, hrev, hnotneg]
    by_cases hbit : (last &&& 0x80) != 0
    · simp only [hbit, ↓reduceIte]
      have hle3 := hlast_high_len hbit
      set ba := ByteArray.mk (Array.mk (natToLEBytes (k + 1) ++ [0x00]))
      have hsz : ba.size = (natToLEBytes (k + 1)).length + 1 := by
        simp [ba, ByteArray.size]
      unfold decodeNum
      have hnotgt : ¬ (ba.size > 4) := by omega
      have hnotz : ba.size ≠ 0 := by omega
      simp only [hnotgt, hnotz, ↓reduceDIte]
      have hlast0 : ba[ba.size - 1]'(by omega) = 0x00 := by
        rw [byteArray_getElem_eq_toList]
        simp [ba, hsz]
      have hlow : (ba.extract 0 (ba.size - 1)).data.toList = natToLEBytes (k + 1) := by
        rw [byteArray_extract_data_toList, hsz]
        simp [ba]
      rw [hlast0, hlow, decodeNumAux_natToLEBytes]
      simp
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
      set ba := ByteArray.mk (Array.mk (natToLEBytes (k + 1)))
      have hsz : ba.size = (natToLEBytes (k + 1)).length := by
        change (Array.mk (natToLEBytes (k + 1))).size = _
        simp
      have hlen_pos : 0 < (natToLEBytes (k + 1)).length := by
        rw [hbytes_eq]; simp
      unfold decodeNum
      have hnotgt : ¬ (ba.size > 4) := by omega
      have hnotz : ba.size ≠ 0 := by omega
      simp only [hnotgt, hnotz, ↓reduceDIte]
      have hlast_eq : ba[ba.size - 1]'(by omega) = last := by
        rw [byteArray_getElem_eq_toList]
        change (natToLEBytes (k + 1))[ba.size - 1]'(by rw [hsz]; omega) = last
        simp [hsz, hbytes_eq]
      have hlow : (ba.extract 0 (ba.size - 1)).data.toList = revInit.reverse := by
        rw [byteArray_extract_data_toList, hsz]
        change ((natToLEBytes (k + 1)).drop 0).take ((natToLEBytes (k + 1)).length - 1) = _
        simp [hbytes_eq]
      have hlast_zero : (last &&& 0x80) = 0 := by simpa using hbit
      have hlast_lt128 : last.toNat < 128 := (uint8_and_0x80_eq_zero_iff last).mp hlast_zero
      have hmask : (last &&& 0x7f).toNat = last.toNat := uint8_and_0x7f_of_lt128 hlast_lt128
      have hrev_len : ba.size - 1 = revInit.length := by
        rw [hsz, hbytes_eq]; simp
      rw [hlast_eq, hlow, hmask, hrev_len]
      simp only [hbit, Bool.false_eq_true, ↓reduceIte, hdecode_orig]

theorem encodeNum_of_pos_lt_128 {v : ℕ} (h0 : 0 < v) (h128 : v < 128) :
    encodeNum (v : Int) = ByteArray.mk #[UInt8.ofNat v] := by
  have hne : (v : Int) ≠ 0 := by omega
  have hnn : ¬ ((v : Int) < 0) := by omega
  have hle : natToLEBytes v = [UInt8.ofNat v] := by
    cases v with
    | zero => omega
    | succ k =>
      rw [natToLEBytes]
      have hdiv : (k + 1) / 256 = 0 := by omega
      have hmod : (k + 1) % 256 = k + 1 := by omega
      rw [hdiv, hmod, natToLEBytes]
  have hbit : (UInt8.ofNat v &&& 0x80) = 0 := by
    rw [uint8_and_0x80_eq_zero_iff]
    simp; omega
  unfold encodeNum
  have hv0 : v ≠ 0 := by omega
  simp [hv0, hle, hbit, hnn]

theorem encodeNum_size_le_four_nat {n : ℕ} (hn : n < 2 ^ 31) :
    (encodeNum (n : Int)).size ≤ 4 := by
  have h := decodeNum_encodeNum_nat hn
  unfold decodeNum at h
  by_contra hgt
  have hgt' : (encodeNum (n : Int)).size > 4 := by omega
  simp [hgt'] at h

theorem encodeNum_injective_nat {a b : ℕ} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31)
    (h : encodeNum (a : Int) = encodeNum (b : Int)) : a = b := by
  have h1 := decodeNum_encodeNum_nat ha
  have h2 := decodeNum_encodeNum_nat hb
  rw [h] at h1
  rw [h1] at h2
  have := Option.some.inj h2
  omega

/-- Bitcoin Core `CastToBool` on a list of bytes: `false` iff all bytes are `0x00` or
all leading bytes are `0x00` and the final byte is `0x80` (negative zero of any length). -/
def castToBoolList : List UInt8 → Bool
  | [] => false
  | [b] => b != 0x00 && b != 0x80
  | b :: bs => if b != 0x00 then true else castToBoolList bs

/-- Consensus `CastToBool` for arbitrary-length `ByteArray`. -/
def castToBool (b : ByteArray) : Bool :=
  castToBoolList b.data.toList

@[simp] theorem castToBool_empty : castToBool ByteArray.empty = false := rfl
@[simp] theorem castToBool_one : castToBool (ByteArray.mk #[0x01]) = true := rfl
@[simp] theorem castToBool_boolBytes (b : Bool) : castToBool (boolBytes b) = b := by
  cases b <;> rfl

/-- Consensus `CPubKey::GetLen` validity check under `VERIFY_ALL_PRE_TAPROOT`
(neither `STRICTENC` nor `WITNESS_PUBKEYTYPE` is enabled):
33 bytes starting `0x02`/`0x03`, OR 65 bytes starting `0x04`/`0x06`/`0x07` (hybrid keys).
Strictly rejects 20-byte hashes and `0x30`-prefixed DER signatures. -/
def isValidPubkey (pub : ByteArray) : Bool :=
  if h33 : pub.size = 33 then
    let b0 := pub[0]'(by omega)
    b0 == 0x02 || b0 == 0x03
  else if h65 : pub.size = 65 then
    let b0 := pub[0]'(by omega)
    b0 == 0x04 || b0 == 0x06 || b0 == 0x07
  else
    false

/-- Big-endian unsigned integer decoding helper. -/
def bigEndianNatAux (acc : ℕ) : List UInt8 → ℕ
  | [] => acc
  | b :: bs => bigEndianNatAux (acc * 256 + b.toNat) bs

/-- Big-endian unsigned integer value of a `ByteArray`. -/
def bigEndianNat (b : ByteArray) : ℕ :=
  bigEndianNatAux 0 b.data.toList

theorem bigEndianNatAux_eq (acc : ℕ) (bs : List UInt8) :
    bigEndianNatAux acc bs = acc * 256 ^ bs.length + bigEndianNatAux 0 bs := by
  induction bs generalizing acc with
  | nil => simp [bigEndianNatAux]
  | cons b bs ih =>
    simp only [bigEndianNatAux, List.length_cons, pow_succ']
    rw [ih (acc * 256 + b.toNat), ih (0 * 256 + b.toNat)]
    ring

theorem bigEndianNatAux_lt (bs : List UInt8) : bigEndianNatAux 0 bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [bigEndianNatAux]
  | cons b bs ih =>
    simp only [bigEndianNatAux, List.length_cons, pow_succ']
    rw [bigEndianNatAux_eq]
    have hb : b.toNat < 256 := b.toNat_lt
    have : 0 * 256 + b.toNat = b.toNat := by omega
    rw [this]
    have hmul : (b.toNat + 1) * 256 ^ bs.length ≤ 256 * 256 ^ bs.length :=
      Nat.mul_le_mul_right _ hb
    nlinarith

/-- Safe total byte read (returns `0` if out of bounds, avoiding dependent proof term bloat). -/
def byteAt (b : ByteArray) (i : ℕ) : UInt8 :=
  if h : i < b.size then b[i]'h else 0

theorem byteAt_eq {b : ByteArray} {i : ℕ} (h : i < b.size) : byteAt b i = b[i]'h :=
  dite_eq_left h

/-- BIP 66 `IsValidSignatureEncoding` strict DER parser (including trailing sighash byte `v`).
Returns `some (r, s, v)` iff `sig` is a valid strict-DER signature with trailing sighash byte. -/
def parseStrictDER (sig : ByteArray) : Option (ℕ × ℕ × Fin 256) :=
  let n := sig.size
  if n < 9 ∨ n > 73 then none
  else if byteAt sig 0 != 0x30 then none
  else if (byteAt sig 1).toNat != n - 3 then none
  else
    let lr := (byteAt sig 3).toNat
    if 5 + lr ≥ n then none
    else
      let ls := (byteAt sig (5 + lr)).toNat
      if lr + ls + 7 ≠ n then none
      else if byteAt sig 2 != 0x02 then none
      else if lr = 0 then none
      else if (byteAt sig 4 &&& 0x80) != 0 then none
      else if lr > 1 && byteAt sig 4 == 0x00 && (byteAt sig 5 &&& 0x80) == 0 then none
      else if byteAt sig (lr + 4) != 0x02 then none
      else if ls = 0 then none
      else if (byteAt sig (lr + 6) &&& 0x80) != 0 then none
      else if ls > 1 && byteAt sig (lr + 6) == 0x00 && (byteAt sig (lr + 7) &&& 0x80) == 0 then none
      else
        let r := bigEndianNat (sig.extract 4 (4 + lr))
        let s := bigEndianNat (sig.extract (6 + lr) (6 + lr + ls))
        let v : Fin 256 := ⟨(byteAt sig (n - 1)).toNat, UInt8.toNat_lt _⟩
        some (r, s, v)

/-- Length of a minimally-encoded non-negative big-endian DER integer slice equals `derLen`. -/
theorem derLen_of_minimal_slice (bs : List UInt8) (hne : bs ≠ [])
    (hhi : (bs[0]'(List.length_pos_of_ne_nil hne) &&& 0x80) = 0)
    (hmin : ∀ hgt : 1 < bs.length, bs[0]'(by omega) = 0x00 → (bs[1]'hgt &&& 0x80) ≠ 0)
    (hpos : 0 < bigEndianNatAux 0 bs) :
    bs.length = derLen (bigEndianNatAux 0 bs) := by
  cases bs with
  | nil => contradiction
  | cons b0 rest =>
    have hb0_lt128 : b0.toNat < 128 := (uint8_and_0x80_eq_zero_iff b0).mp hhi
    have hval : bigEndianNatAux 0 (b0 :: rest) = b0.toNat * 256 ^ rest.length + bigEndianNatAux 0 rest := by
      rw [bigEndianNatAux, bigEndianNatAux_eq]; simp
    have hrest_lt : bigEndianNatAux 0 rest < 256 ^ rest.length := bigEndianNatAux_lt rest
    by_cases hb0z : b0 = 0x00
    · cases rest with
      | nil =>
        subst hb0z
        simp [bigEndianNatAux] at hpos
      | cons b1 rest' =>
        have hgt1 : 1 < (b0 :: b1 :: rest').length := by simp
        have hb1_ne : (b1 &&& 0x80) ≠ 0 := hmin hgt1 hb0z
        have hb1_ge128 : 128 ≤ b1.toNat := by
          by_contra hlt
          exact hb1_ne ((uint8_and_0x80_eq_zero_iff b1).mpr (by omega))
        have hb1_lt256 : b1.toNat < 256 := b1.toNat_lt
        have hval2 : bigEndianNatAux 0 (b0 :: b1 :: rest') =
            b1.toNat * 256 ^ rest'.length + bigEndianNatAux 0 rest' := by
          subst hb0z
          rw [bigEndianNatAux, bigEndianNatAux, bigEndianNatAux_eq]; simp
        have hrest'_lt : bigEndianNatAux 0 rest' < 256 ^ rest'.length := bigEndianNatAux_lt rest'
        have hpow256 : (256 : ℕ) ^ rest'.length = 2 ^ (8 * rest'.length) := by
          rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
        have hlo : 2 ^ (8 * rest'.length + 7) ≤ bigEndianNatAux 0 (b0 :: b1 :: rest') := by
          rw [hval2, pow_add, show (2 : ℕ) ^ 7 = 128 by norm_num, ← hpow256]
          have : 128 * 256 ^ rest'.length ≤ b1.toNat * 256 ^ rest'.length :=
            Nat.mul_le_mul_right _ hb1_ge128
          omega
        have hhi' : bigEndianNatAux 0 (b0 :: b1 :: rest') < 2 ^ (8 * rest'.length + 8) := by
          rw [hval2, pow_add, show (2 : ℕ) ^ 8 = 256 by norm_num, ← hpow256]
          have : (b1.toNat + 1) * 256 ^ rest'.length ≤ 256 * 256 ^ rest'.length :=
            Nat.mul_le_mul_right _ hb1_lt256
          nlinarith
        have hsz_le : Nat.size (bigEndianNatAux 0 (b0 :: b1 :: rest')) ≤ 8 * rest'.length + 8 :=
          Nat.size_le.mpr hhi'
        have hsz_gt : 8 * rest'.length + 7 < Nat.size (bigEndianNatAux 0 (b0 :: b1 :: rest')) :=
          Nat.lt_size.mpr hlo
        unfold derLen
        simp only [List.length_cons]
        omega
    · have hb0_pos : 1 ≤ b0.toNat := by
        by_contra h0
        have : b0.toNat = (0x00 : UInt8).toNat := by
          have hz : (0x00 : UInt8).toNat = 0 := rfl
          omega
        exact hb0z (UInt8.toNat_inj.mp this)
      have hpow256 : (256 : ℕ) ^ rest.length = 2 ^ (8 * rest.length) := by
        rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
      have hlo : 2 ^ (8 * rest.length) ≤ bigEndianNatAux 0 (b0 :: rest) := by
        rw [hval, ← hpow256]
        have : 1 * 256 ^ rest.length ≤ b0.toNat * 256 ^ rest.length :=
          Nat.mul_le_mul_right _ hb0_pos
        omega
      have hhi' : bigEndianNatAux 0 (b0 :: rest) < 2 ^ (8 * rest.length + 7) := by
        rw [hval, pow_add, show (2 : ℕ) ^ 7 = 128 by norm_num, ← hpow256]
        have : (b0.toNat + 1) * 256 ^ rest.length ≤ 128 * 256 ^ rest.length :=
          Nat.mul_le_mul_right _ hb0_lt128
        nlinarith
      have hsz_le : Nat.size (bigEndianNatAux 0 (b0 :: rest)) ≤ 8 * rest.length + 7 :=
        Nat.size_le.mpr hhi'
      have hsz_gt : 8 * rest.length < Nat.size (bigEndianNatAux 0 (b0 :: rest)) :=
        Nat.lt_size.mpr hlo
      unfold derLen
      simp only [List.length_cons]
      omega

theorem derLen_extract (sig : ByteArray) (a len : ℕ) (hlen : 0 < len) (hbound : a + len ≤ sig.size)
    (hhi : (byteAt sig a &&& 0x80) = 0)
    (hmin : 1 < len → byteAt sig a = 0x00 → (byteAt sig (a + 1) &&& 0x80) ≠ 0)
    (hpos : 0 < bigEndianNat (sig.extract a (a + len))) :
    len = derLen (bigEndianNat (sig.extract a (a + len))) := by
  set bs := (sig.extract a (a + len)).data.toList with hbs_def
  have hsz : bs.length = len := by
    rw [hbs_def, byteArray_data_toList_length, byteArray_extract_size]; omega
  have hget : ∀ (idx : ℕ) (hidx : idx < bs.length),
      bs[idx]'hidx = byteAt sig (a + idx) := by
    intro idx hidx
    rw [byteAt_eq (by omega), byteArray_getElem_eq_toList]
    simp only [hbs_def, byteArray_extract_data_toList, List.getElem_take, List.getElem_drop]
  unfold bigEndianNat
  rw [← hbs_def, ← hsz]
  exact derLen_of_minimal_slice bs
    (fun hnil => by rw [hnil] at hsz; simp at hsz; omega)
    (by rw [hget 0 (by omega)]; simpa using hhi)
    (fun hgt h0z => by
      rw [hget 0 (by omega)] at h0z
      rw [hget 1 hgt]
      exact hmin (by omega) (by simpa using h0z))
    (by simpa [bigEndianNat, hbs_def] using hpos)

/-- Exact size identity for any strict-DER signature with positive scalars `r, s`. -/
theorem parseStrictDER_size {sig : ByteArray} {r s : ℕ} {v : Fin 256}
    (h : parseStrictDER sig = some (r, s, v)) (hr : 0 < r) (hs : 0 < s) :
    sig.size = derLen r + derLen s + 7 := by
  unfold parseStrictDER at h
  dsimp only at h
  set lr := (byteAt sig 3).toNat
  set ls := (byteAt sig (5 + lr)).toNat
  by_cases h1 : sig.size < 9 ∨ sig.size > 73
  · rw [ite_eq_left h1] at h; cases h
  rw [ite_eq_right h1] at h
  by_cases h0 : (byteAt sig 0 != 0x30) = true
  · rw [ite_eq_left h0] at h; cases h
  rw [ite_eq_right h0] at h
  by_cases h1b : ((byteAt sig 1).toNat != sig.size - 3) = true
  · rw [ite_eq_left h1b] at h; cases h
  rw [ite_eq_right h1b] at h
  by_cases h2 : 5 + lr ≥ sig.size
  · rw [ite_eq_left h2] at h; cases h
  rw [ite_eq_right h2] at h
  by_cases h3 : lr + ls + 7 ≠ sig.size
  · rw [ite_eq_left h3] at h; cases h
  rw [ite_eq_right h3] at h
  by_cases h2b : (byteAt sig 2 != 0x02) = true
  · rw [ite_eq_left h2b] at h; cases h
  rw [ite_eq_right h2b] at h
  by_cases h4 : lr = 0
  · rw [ite_eq_left h4] at h; cases h
  rw [ite_eq_right h4] at h
  by_cases hrhi : ((byteAt sig 4 &&& 0x80) != 0) = true
  · rw [ite_eq_left hrhi] at h; cases h
  rw [ite_eq_right hrhi] at h
  by_cases hrmin : (decide (lr > 1) && (byteAt sig 4 == 0x00) && ((byteAt sig 5 &&& 0x80) == 0)) = true
  · rw [ite_eq_left hrmin] at h; cases h
  rw [ite_eq_right hrmin] at h
  by_cases hs2 : (byteAt sig (lr + 4) != 0x02) = true
  · rw [ite_eq_left hs2] at h; cases h
  rw [ite_eq_right hs2] at h
  by_cases h5 : ls = 0
  · rw [ite_eq_left h5] at h; cases h
  rw [ite_eq_right h5] at h
  by_cases hshi : ((byteAt sig (lr + 6) &&& 0x80) != 0) = true
  · rw [ite_eq_left hshi] at h; cases h
  rw [ite_eq_right hshi] at h
  by_cases hsmin : (decide (ls > 1) && (byteAt sig (lr + 6) == 0x00) && ((byteAt sig (lr + 7) &&& 0x80) == 0)) = true
  · rw [ite_eq_left hsmin] at h; cases h
  rw [ite_eq_right hsmin] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hr_def, hs_def, _⟩ := h
  have hr_eq : lr = derLen r := by
    rw [← hr_def]
    exact derLen_extract sig 4 lr (by omega) (by omega)
      (by simpa using hrhi)
      (fun hgt h0z hzero => hrmin (by simp [show lr > 1 by omega, h0z, hzero]))
      (by rw [hr_def]; exact hr)
  have hs_eq : ls = derLen s := by
    rw [← hs_def]
    exact derLen_extract sig (6 + lr) ls (by omega) (by omega)
      (by
        have e0 : 6 + lr = lr + 6 := by omega
        rw [e0]
        simpa using hshi)
      (fun hgt h0z hzero => hsmin (by
        have e0 : 6 + lr = lr + 6 := by omega
        have e1 : 6 + lr + 1 = lr + 7 := by omega
        rw [e0] at h0z
        rw [e1] at hzero
        simp [show ls > 1 by omega, h0z, hzero]))
      (by rw [hs_def]; exact hs)
  omega

/-- Big-endian unsigned bytes of a natural number (`0 ↦ []`). -/
def natToBEBytes (n : ℕ) : List UInt8 :=
  (natToLEBytes n).reverse

/-- Minimal strict-DER integer payload bytes of a natural number (matches `qsb2/ecc.py:der_int`). -/
def encodeDERInt (v : ℕ) : ByteArray :=
  match natToBEBytes v with
  | [] => ByteArray.mk #[0x00]
  | b0 :: rest =>
    if (b0 &&& 0x80) != 0 then
      ByteArray.mk (Array.mk (0x00 :: b0 :: rest))
    else
      ByteArray.mk (Array.mk (b0 :: rest))

/-- Strict-DER signature encoder with trailing sighash byte (matches `qsb2/ecc.py:der`). -/
def encodeStrictDER (r s : ℕ) (v : Fin 256) : ByteArray :=
  let rb := encodeDERInt r
  let sb := encodeDERInt s
  let body := ByteArray.mk #[0x02, UInt8.ofNat rb.size] ++ rb ++
              ByteArray.mk #[0x02, UInt8.ofNat sb.size] ++ sb
  ByteArray.mk #[0x30, UInt8.ofNat body.size] ++ body ++ ByteArray.mk #[v.toUInt8]

/-! ### Push and small-integer encoders -/

/-- Shortest Bitcoin Script push encoding for arbitrary data `b`
(matches Bitcoin Core `CScript() << b` and `qsb2/script.py:push`).
In particular, `encodePush ByteArray.empty = #[0x00]` (`OP_0`). -/
def encodePush (b : ByteArray) : ByteArray :=
  let n := b.size
  if n == 0 then
    ByteArray.mk #[OP_0]
  else if n ≤ 75 then
    ByteArray.mk #[UInt8.ofNat n] ++ b
  else if n ≤ 255 then
    ByteArray.mk #[OP_PUSHDATA1, UInt8.ofNat n] ++ b
  else if n ≤ 65535 then
    ByteArray.mk #[OP_PUSHDATA2, UInt8.ofNat (n % 256), UInt8.ofNat (n / 256)] ++ b
  else
    ByteArray.mk #[OP_PUSHDATA4,
      UInt8.ofNat (n % 256),
      UInt8.ofNat ((n / 256) % 256),
      UInt8.ofNat ((n / 65536) % 256),
      UInt8.ofNat ((n / 16777216) % 256)] ++ b

/-- Shortest Bitcoin Script push of a nonnegative integer `v`
(`0 ↦ OP_0`, `1..16 ↦ OP_1..OP_16`, `> 16 ↦ encodePush (encodeNum v)`),
matching `qsb2/script.py:num`. -/
def encodeSmallInt (v : ℕ) : ByteArray :=
  if v == 0 then
    ByteArray.mk #[OP_0]
  else if v ≤ 16 then
    ByteArray.mk #[UInt8.ofNat (0x50 + v)]
  else
    encodePush (encodeNum (v : Int))

/-! ### Opcode-boundary script parser -/

/-- A single parsed Bitcoin Script instruction.
Absolute byte offsets are tracked in `ExecState.pc`, making `parseScript` invariant
under concatenation (`parseScript_append`). -/
structure ScriptItem where
  opcode   : UInt8
  pushData : Option ByteArray
  rawLen   : ℕ
  deriving DecidableEq

/-- Parse one instruction starting at byte offset `pos` in `script`. -/
def parseOneAt (script : ByteArray) (pos : ℕ) : Option ScriptItem :=
  if h : pos < script.size then
    let op := script[pos]'h
    if op == 0x00 then
      some { opcode := op, pushData := some ByteArray.empty, rawLen := 1 }
    else if op ≤ 0x4b then
      let len := op.toNat
      if pos + 1 + len ≤ script.size then
        some { opcode := op, pushData := some (script.extract (pos + 1) (pos + 1 + len)), rawLen := 1 + len }
      else none
    else if op == OP_PUSHDATA1 then
      if h2 : pos + 2 ≤ script.size then
        let len := (script[pos + 1]'(by omega)).toNat
        if pos + 2 + len ≤ script.size then
          some { opcode := op, pushData := some (script.extract (pos + 2) (pos + 2 + len)), rawLen := 2 + len }
        else none
      else none
    else if op == OP_PUSHDATA2 then
      if h3 : pos + 3 ≤ script.size then
        let len := (script[pos + 1]'(by omega)).toNat + 256 * (script[pos + 2]'(by omega)).toNat
        if pos + 3 + len ≤ script.size then
          some { opcode := op, pushData := some (script.extract (pos + 3) (pos + 3 + len)), rawLen := 3 + len }
        else none
      else none
    else if op == OP_PUSHDATA4 then
      if h5 : pos + 5 ≤ script.size then
        let b0 := (script[pos + 1]'(by omega)).toNat
        let b1 := (script[pos + 2]'(by omega)).toNat
        let b2 := (script[pos + 3]'(by omega)).toNat
        let b3 := (script[pos + 4]'(by omega)).toNat
        let len := b0 + 256 * (b1 + 256 * (b2 + 256 * b3))
        if pos + 5 + len ≤ script.size then
          some { opcode := op, pushData := some (script.extract (pos + 5) (pos + 5 + len)), rawLen := 5 + len }
        else none
      else none
    else
      some { opcode := op, pushData := none, rawLen := 1 }
  else none

theorem parseOneAt_bounds {script : ByteArray} {pos : ℕ} {item : ScriptItem}
    (h : parseOneAt script pos = some item) :
    1 ≤ item.rawLen ∧ pos + item.rawLen ≤ script.size := by
  unfold parseOneAt at h
  dsimp only at h
  split_ifs at h
  all_goals
    cases h
    dsimp only
    omega

/-- Structurally recursive fuel-bounded script parser (total; `fuel > script.size - pos`
always suffices because every instruction consumes at least 1 byte). -/
def parseScriptFuel : ℕ → ByteArray → ℕ → Option (List ScriptItem)
  | 0, _, _ => none
  | fuel + 1, script, pos =>
    if pos < script.size then
      match parseOneAt script pos with
      | none => none
      | some item =>
        match parseScriptFuel fuel script (pos + item.rawLen) with
        | none => none
        | some rest => some (item :: rest)
    else if pos = script.size then
      some []
    else
      none

/-- Parse a raw script `ByteArray` into its sequence of instructions. -/
def parseScript (script : ByteArray) : Option (List ScriptItem) :=
  parseScriptFuel (script.size + 1) script 0

theorem parseScriptFuel_eq {f1 f2 : ℕ} {script : ByteArray} {pos : ℕ}
    (h1 : script.size - pos < f1) (h2 : script.size - pos < f2) :
    parseScriptFuel f1 script pos = parseScriptFuel f2 script pos := by
  induction f1 generalizing f2 pos with
  | zero => omega
  | succ f1 ih =>
    cases f2 with
    | zero => omega
    | succ f2 =>
      unfold parseScriptFuel
      by_cases hpos : pos < script.size
      · simp only [hpos, ↓reduceIte]
        cases hitem : parseOneAt script pos with
        | none => rfl
        | some item =>
          dsimp only
          have hb := parseOneAt_bounds hitem
          rw [ih (f2 := f2) (pos := pos + item.rawLen) (by omega) (by omega)]
      · simp [hpos]

theorem parseScript_empty : parseScript ByteArray.empty = some [] := rfl

theorem parseOneAt_append_left {a b : ByteArray} {pos : ℕ} {item : ScriptItem}
    (h : parseOneAt a pos = some item) :
    parseOneAt (a ++ b) pos = some item := by
  unfold parseOneAt at h ⊢
  dsimp only at h ⊢
  by_cases hpos : pos < a.size
  · have hpos' : pos < (a ++ b).size := by rw [ByteArray.size_append]; omega
    simp only [hpos, ↓reduceDIte] at h
    simp only [hpos', ↓reduceDIte, ByteArray.getElem_append_left hpos]
    by_cases h0 : (a[pos]'hpos == 0x00) = true
    · simp only [h0, ↓reduceIte] at h ⊢; exact h
    · simp only [h0] at h ⊢
      by_cases h4b : a[pos]'hpos ≤ 0x4b
      · simp only [h4b, ↓reduceIte] at h ⊢
        by_cases hlen1 : pos + 1 + (a[pos]'hpos).toNat ≤ a.size
        · have hlen' : pos + 1 + (a[pos]'hpos).toNat ≤ (a ++ b).size := by rw [ByteArray.size_append]; omega
          simp only [hlen1, ↓reduceIte] at h
          simp only [hlen', ↓reduceIte, byteArray_extract_append_left a b _ _ hlen1]
          exact h
        · simp [hlen1] at h
      · simp only [h4b, ↓reduceIte] at h ⊢
        by_cases h4c : (a[pos]'hpos == OP_PUSHDATA1) = true
        · simp only [h4c, ↓reduceIte] at h ⊢
          by_cases h2 : pos + 2 ≤ a.size
          · have h2' : pos + 2 ≤ (a ++ b).size := by rw [ByteArray.size_append]; omega
            simp only [h2, ↓reduceDIte] at h
            simp only [h2', ↓reduceDIte, ByteArray.getElem_append_left (by omega : pos + 1 < a.size)]
            by_cases hlen2 : pos + 2 + (a[pos + 1]'(by omega)).toNat ≤ a.size
            · have hlen' : pos + 2 + (a[pos + 1]'(by omega)).toNat ≤ (a ++ b).size := by rw [ByteArray.size_append]; omega
              simp only [hlen2, ↓reduceIte] at h
              simp only [hlen', ↓reduceIte, byteArray_extract_append_left a b _ _ hlen2]
              exact h
            · simp [hlen2] at h
          · simp [h2] at h
        · simp only [h4c] at h ⊢
          by_cases h4d : (a[pos]'hpos == OP_PUSHDATA2) = true
          · simp only [h4d, ↓reduceIte] at h ⊢
            by_cases h3 : pos + 3 ≤ a.size
            · have h3' : pos + 3 ≤ (a ++ b).size := by rw [ByteArray.size_append]; omega
              simp only [h3, ↓reduceDIte] at h
              simp only [h3', ↓reduceDIte,
                ByteArray.getElem_append_left (by omega : pos + 1 < a.size),
                ByteArray.getElem_append_left (by omega : pos + 2 < a.size)]
              by_cases hlen3 : pos + 3 + ((a[pos + 1]'(by omega)).toNat + 256 * (a[pos + 2]'(by omega)).toNat) ≤ a.size
              · have hlen' : pos + 3 + ((a[pos + 1]'(by omega)).toNat + 256 * (a[pos + 2]'(by omega)).toNat) ≤ (a ++ b).size := by
                  rw [ByteArray.size_append]; omega
                simp only [hlen3, ↓reduceIte] at h
                simp only [hlen', ↓reduceIte, byteArray_extract_append_left a b _ _ hlen3]
                exact h
              · simp [hlen3] at h
            · simp [h3] at h
          · simp only [h4d] at h ⊢
            by_cases h4e : (a[pos]'hpos == OP_PUSHDATA4) = true
            · simp only [h4e, ↓reduceIte] at h ⊢
              by_cases h5 : pos + 5 ≤ a.size
              · have h5' : pos + 5 ≤ (a ++ b).size := by rw [ByteArray.size_append]; omega
                simp only [h5, ↓reduceDIte] at h
                simp only [h5', ↓reduceDIte,
                  ByteArray.getElem_append_left (by omega : pos + 1 < a.size),
                  ByteArray.getElem_append_left (by omega : pos + 2 < a.size),
                  ByteArray.getElem_append_left (by omega : pos + 3 < a.size),
                  ByteArray.getElem_append_left (by omega : pos + 4 < a.size)]
                by_cases hlen5 : pos + 5 + ((a[pos + 1]'(by omega)).toNat + 256 * ((a[pos + 2]'(by omega)).toNat +
                    256 * ((a[pos + 3]'(by omega)).toNat + 256 * (a[pos + 4]'(by omega)).toNat))) ≤ a.size
                · have hlen' : pos + 5 + ((a[pos + 1]'(by omega)).toNat + 256 * ((a[pos + 2]'(by omega)).toNat +
                      256 * ((a[pos + 3]'(by omega)).toNat + 256 * (a[pos + 4]'(by omega)).toNat))) ≤ (a ++ b).size := by
                    rw [ByteArray.size_append]; omega
                  simp only [hlen5, ↓reduceIte] at h
                  simp only [hlen', ↓reduceIte, byteArray_extract_append_left a b _ _ hlen5]
                  exact h
                · simp [hlen5] at h
              · simp [h5] at h
            · simp only [h4e] at h ⊢; exact h
  · simp [hpos] at h

theorem parseOneAt_append_right (a b : ByteArray) (pos : ℕ) :
    parseOneAt (a ++ b) (a.size + pos) = parseOneAt b pos := by
  have hgetR : ∀ (k : ℕ) (hk : k < b.size),
      (a ++ b)[a.size + k]'(by rw [ByteArray.size_append]; omega) = b[k]'hk := by
    intro k hk
    rw [ByteArray.getElem_append_right (by omega)]
    simp
  unfold parseOneAt
  dsimp only
  by_cases hpos : pos < b.size
  · have hpos' : a.size + pos < (a ++ b).size := by rw [ByteArray.size_append]; omega
    simp only [hpos, hpos', ↓reduceDIte, hgetR pos hpos]
    by_cases h0 : b[pos]'hpos == 0x00
    · simp [h0]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      by_cases h4b : b[pos]'hpos ≤ 0x4b
      · simp only [h4b, ↓reduceIte, ByteArray.size_append]
        by_cases hle : pos + 1 + (b[pos]'hpos).toNat ≤ b.size
        · have hle' : a.size + pos + 1 + (b[pos]'hpos).toNat ≤ a.size + b.size := by omega
          simp only [hle, hle', ↓reduceIte]
          have he1 : a.size + pos + 1 = a.size + (pos + 1) := by omega
          have he2 : a.size + (pos + 1) + (b[pos]'hpos).toNat = a.size + (pos + 1 + (b[pos]'hpos).toNat) := by omega
          rw [he1, he2, byteArray_extract_append_right]
        · have hle' : ¬ (a.size + pos + 1 + (b[pos]'hpos).toNat ≤ a.size + b.size) := by omega
          simp [hle, hle']
      · simp only [h4b, ↓reduceIte]
        by_cases h4c : b[pos]'hpos == OP_PUSHDATA1
        · simp only [h4c, ↓reduceIte, ByteArray.size_append]
          by_cases h2 : pos + 2 ≤ b.size
          · have h2' : a.size + pos + 2 ≤ a.size + b.size := by omega
            simp only [h2, h2', ↓reduceDIte]
            have hg1 : (a ++ b)[a.size + pos + 1]'(by rw [ByteArray.size_append]; omega) =
                b[pos + 1]'(by omega) := by
              have e : a.size + pos + 1 = a.size + (pos + 1) := by omega
              simpa [e] using hgetR (pos + 1) (by omega)
            rw [hg1]
            by_cases hle : pos + 2 + (b[pos + 1]'(by omega)).toNat ≤ b.size
            · have hle' : a.size + pos + 2 + (b[pos + 1]'(by omega)).toNat ≤ a.size + b.size := by omega
              simp only [hle, hle', ↓reduceIte]
              have e1 : a.size + pos + 2 = a.size + (pos + 2) := by omega
              have e2 : a.size + (pos + 2) + (b[pos + 1]'(by omega)).toNat =
                  a.size + (pos + 2 + (b[pos + 1]'(by omega)).toNat) := by omega
              rw [e1, e2, byteArray_extract_append_right]
            · have hle' : ¬ (a.size + pos + 2 + (b[pos + 1]'(by omega)).toNat ≤ a.size + b.size) := by omega
              simp [hle, hle']
          · have h2' : ¬ (a.size + pos + 2 ≤ a.size + b.size) := by omega
            simp [h2, h2']
        · simp only [h4c, Bool.false_eq_true, ↓reduceIte]
          by_cases h4d : b[pos]'hpos == OP_PUSHDATA2
          · simp only [h4d, ↓reduceIte, ByteArray.size_append]
            by_cases h3 : pos + 3 ≤ b.size
            · have h3' : a.size + pos + 3 ≤ a.size + b.size := by omega
              simp only [h3, h3', ↓reduceDIte]
              have hg1 : (a ++ b)[a.size + pos + 1]'(by rw [ByteArray.size_append]; omega) =
                  b[pos + 1]'(by omega) := by
                have e : a.size + pos + 1 = a.size + (pos + 1) := by omega
                simpa [e] using hgetR (pos + 1) (by omega)
              have hg2 : (a ++ b)[a.size + pos + 2]'(by rw [ByteArray.size_append]; omega) =
                  b[pos + 2]'(by omega) := by
                have e : a.size + pos + 2 = a.size + (pos + 2) := by omega
                simpa [e] using hgetR (pos + 2) (by omega)
              rw [hg1, hg2]
              set len := (b[pos + 1]'(by omega)).toNat + 256 * (b[pos + 2]'(by omega)).toNat
              by_cases hle : pos + 3 + len ≤ b.size
              · have hle' : a.size + pos + 3 + len ≤ a.size + b.size := by omega
                simp only [hle, hle', ↓reduceIte]
                have e1 : a.size + pos + 3 = a.size + (pos + 3) := by omega
                have e2 : a.size + (pos + 3) + len = a.size + (pos + 3 + len) := by omega
                rw [e1, e2, byteArray_extract_append_right]
              · have hle' : ¬ (a.size + pos + 3 + len ≤ a.size + b.size) := by omega
                simp [hle, hle']
            · have h3' : ¬ (a.size + pos + 3 ≤ a.size + b.size) := by omega
              simp [h3, h3']
          · simp only [h4d, Bool.false_eq_true, ↓reduceIte]
            by_cases h4e : b[pos]'hpos == OP_PUSHDATA4
            · simp only [h4e, ↓reduceIte, ByteArray.size_append]
              by_cases h5 : pos + 5 ≤ b.size
              · have h5' : a.size + pos + 5 ≤ a.size + b.size := by omega
                simp only [h5, h5', ↓reduceDIte]
                have hg1 : (a ++ b)[a.size + pos + 1]'(by rw [ByteArray.size_append]; omega) =
                    b[pos + 1]'(by omega) := by
                  have e : a.size + pos + 1 = a.size + (pos + 1) := by omega
                  simpa [e] using hgetR (pos + 1) (by omega)
                have hg2 : (a ++ b)[a.size + pos + 2]'(by rw [ByteArray.size_append]; omega) =
                    b[pos + 2]'(by omega) := by
                  have e : a.size + pos + 2 = a.size + (pos + 2) := by omega
                  simpa [e] using hgetR (pos + 2) (by omega)
                have hg3 : (a ++ b)[a.size + pos + 3]'(by rw [ByteArray.size_append]; omega) =
                    b[pos + 3]'(by omega) := by
                  have e : a.size + pos + 3 = a.size + (pos + 3) := by omega
                  simpa [e] using hgetR (pos + 3) (by omega)
                have hg4 : (a ++ b)[a.size + pos + 4]'(by rw [ByteArray.size_append]; omega) =
                    b[pos + 4]'(by omega) := by
                  have e : a.size + pos + 4 = a.size + (pos + 4) := by omega
                  simpa [e] using hgetR (pos + 4) (by omega)
                rw [hg1, hg2, hg3, hg4]
                set len := (b[pos + 1]'(by omega)).toNat + 256 * ((b[pos + 2]'(by omega)).toNat +
                  256 * ((b[pos + 3]'(by omega)).toNat + 256 * (b[pos + 4]'(by omega)).toNat))
                by_cases hle : pos + 5 + len ≤ b.size
                · have hle' : a.size + pos + 5 + len ≤ a.size + b.size := by omega
                  simp only [hle, hle', ↓reduceIte]
                  have e1 : a.size + pos + 5 = a.size + (pos + 5) := by omega
                  have e2 : a.size + (pos + 5) + len = a.size + (pos + 5 + len) := by omega
                  rw [e1, e2, byteArray_extract_append_right]
                · have hle' : ¬ (a.size + pos + 5 + len ≤ a.size + b.size) := by omega
                  simp [hle, hle']
              · have h5' : ¬ (a.size + pos + 5 ≤ a.size + b.size) := by omega
                simp [h5, h5']
            · simp [h4e]
  · have hpos' : ¬ (a.size + pos < (a ++ b).size) := by rw [ByteArray.size_append]; omega
    simp [hpos]

theorem parseScriptFuel_append_right (fuel : ℕ) (a b : ByteArray) (pos : ℕ) :
    parseScriptFuel fuel (a ++ b) (a.size + pos) = parseScriptFuel fuel b pos := by
  induction fuel generalizing pos with
  | zero => rfl
  | succ fuel ih =>
    unfold parseScriptFuel
    by_cases hpos : pos < b.size
    · have hpos' : a.size + pos < (a ++ b).size := by rw [ByteArray.size_append]; omega
      simp only [hpos, hpos', ↓reduceIte, parseOneAt_append_right]
      cases parseOneAt b pos with
      | none => rfl
      | some item =>
        dsimp only
        have heq : a.size + pos + item.rawLen = a.size + (pos + item.rawLen) := by omega
        rw [heq, ih (pos + item.rawLen)]
    · have hpos' : ¬ (a.size + pos < (a ++ b).size) := by rw [ByteArray.size_append]; omega
      rw [ite_eq_right hpos', ite_eq_right hpos, ByteArray.size_append]
      by_cases heq : pos = b.size
      · subst heq; simp
      · have heq' : a.size + pos ≠ a.size + b.size := by omega
        rw [ite_eq_right heq, ite_eq_right heq']

theorem parseScriptFuel_append {f1 f2 : ℕ} {a b : ByteArray} {pos : ℕ} {xs : List ScriptItem}
    (ha : parseScriptFuel f1 a pos = some xs) (hf2 : b.size < f2) :
    parseScriptFuel (f1 + f2) (a ++ b) pos = (parseScriptFuel f2 b 0).map (xs ++ ·) := by
  induction f1 generalizing pos xs with
  | zero => simp [parseScriptFuel] at ha
  | succ f1 ih =>
    unfold parseScriptFuel at ha
    by_cases hpos : pos < a.size
    · simp only [hpos, ↓reduceIte] at ha
      cases h1 : parseOneAt a pos with
      | none => simp [h1] at ha
      | some item =>
        simp only [h1] at ha
        cases hrest : parseScriptFuel f1 a (pos + item.rawLen) with
        | none => simp [hrest] at ha
        | some rest =>
          simp only [hrest, Option.some.injEq] at ha
          subst ha
          have hpos' : pos < (a ++ b).size := by rw [ByteArray.size_append]; omega
          have hsucc : f1 + 1 + f2 = (f1 + f2) + 1 := by omega
          rw [hsucc]
          conv_lhs => unfold parseScriptFuel
          simp only [hpos', ↓reduceIte, parseOneAt_append_left h1]
          rw [ih hrest]
          cases parseScriptFuel f2 b 0 with
          | none => rfl
          | some ys => rfl
    · simp only [hpos, ↓reduceIte] at ha
      by_cases heq : pos = a.size
      · simp only [heq, ↓reduceIte, Option.some.injEq] at ha
        subst ha; subst heq
        have hfuel : parseScriptFuel (f1 + 1 + f2) (a ++ b) a.size = parseScriptFuel f2 b 0 := by
          calc parseScriptFuel (f1 + 1 + f2) (a ++ b) a.size
              = parseScriptFuel f2 (a ++ b) a.size :=
                  parseScriptFuel_eq (by rw [ByteArray.size_append]; omega)
                                     (by rw [ByteArray.size_append]; omega)
            _ = parseScriptFuel f2 (a ++ b) (a.size + 0) := by simp
            _ = parseScriptFuel f2 b 0 := parseScriptFuel_append_right f2 a b 0
        rw [hfuel]
        cases parseScriptFuel f2 b 0 <;> rfl
      · simp [heq] at ha

/-- Concatenating two valid scripts concatenates their parsed instruction lists. -/
theorem parseScript_append {a b : ByteArray} {xs ys : List ScriptItem}
    (ha : parseScript a = some xs) (hb : parseScript b = some ys) :
    parseScript (a ++ b) = some (xs ++ ys) := by
  unfold parseScript at ha hb ⊢
  have h1 := parseScriptFuel_append ha (f2 := b.size + 1) (b := b) (by omega)
  rw [hb] at h1
  have h2 : parseScriptFuel ((a ++ b).size + 1) (a ++ b) 0 =
      parseScriptFuel (a.size + 1 + (b.size + 1)) (a ++ b) 0 := by
    apply parseScriptFuel_eq <;> (rw [ByteArray.size_append]; omega)
  rw [h2, h1]; rfl

theorem parseScriptFuel_rawLen_sum {fuel : ℕ} {script : ByteArray} {pos : ℕ} {xs : List ScriptItem}
    (h : parseScriptFuel fuel script pos = some xs) :
    pos + (xs.map (·.rawLen)).sum = script.size := by
  induction fuel generalizing pos xs with
  | zero => simp [parseScriptFuel] at h
  | succ fuel ih =>
    unfold parseScriptFuel at h
    by_cases hpos : pos < script.size
    · simp only [hpos, ↓reduceIte] at h
      cases h1 : parseOneAt script pos with
      | none => simp [h1] at h
      | some item =>
        simp only [h1] at h
        cases hrest : parseScriptFuel fuel script (pos + item.rawLen) with
        | none => simp [hrest] at h
        | some rest =>
          simp only [hrest, Option.some.injEq] at h
          subst h
          have hrec := ih hrest
          simp only [List.map_cons, List.sum_cons]
          omega
    · simp only [hpos, ↓reduceIte] at h
      by_cases heq : pos = script.size
      · simp only [heq, ↓reduceIte, Option.some.injEq] at h
        subst h; simp [heq]
      · simp [heq] at h

/-- The instruction lengths of a parsed script sum to its exact byte size. -/
theorem parseScript_rawLen_sum {script : ByteArray} {xs : List ScriptItem}
    (h : parseScript script = some xs) :
    (xs.map (·.rawLen)).sum = script.size := by
  have := parseScriptFuel_rawLen_sum h
  omega

/-- Parsing a single non-push opcode (`op ≥ 0x4f`). -/
theorem parseScript_single_nonpush {op : UInt8} (hop : 0x4f ≤ op) :
    parseScript (ByteArray.mk #[op]) = some [{ opcode := op, pushData := none, rawLen := 1 }] := by
  have h1 : parseOneAt (ByteArray.mk #[op]) 0 = some { opcode := op, pushData := none, rawLen := 1 } := by
    unfold parseOneAt
    have hsz : (ByteArray.mk #[op]).size = 1 := rfl
    have hget0 : (ByteArray.mk #[op])[0]'(by rw [hsz]; omega) = op := rfl
    have hne0 : (op == 0x00) = false := by
      have hall : ∀ x : UInt8, 0x4f ≤ x → (x == 0x00) = false := by decide
      exact hall op hop
    have hnle : ¬ (op ≤ 0x4b) := by
      have hall : ∀ x : UInt8, 0x4f ≤ x → ¬ (x ≤ 0x4b) := by decide
      exact hall op hop
    have hne4c : (op == OP_PUSHDATA1) = false := by
      have hall : ∀ x : UInt8, 0x4f ≤ x → (x == OP_PUSHDATA1) = false := by decide
      exact hall op hop
    have hne4d : (op == OP_PUSHDATA2) = false := by
      have hall : ∀ x : UInt8, 0x4f ≤ x → (x == OP_PUSHDATA2) = false := by decide
      exact hall op hop
    have hne4e : (op == OP_PUSHDATA4) = false := by
      have hall : ∀ x : UInt8, 0x4f ≤ x → (x == OP_PUSHDATA4) = false := by decide
      exact hall op hop
    simp only [hsz, Nat.zero_lt_one, ↓reduceDIte, hget0, hne0, hnle, hne4c, hne4d, hne4e,
      Bool.false_eq_true, ↓reduceIte]
  have hsz : (ByteArray.mk #[op]).size = 1 := rfl
  unfold parseScript
  rw [hsz]
  simp [parseScriptFuel, hsz, h1]

/-- Parsing `encodePush b` for any `b` with `b.size ≤ MAX_PUSH` produces a single push item
with opcode `≤ 0x4e`. -/
theorem parseScript_encodePush {b : ByteArray} (hb : b.size ≤ MAX_PUSH) :
    ∃ op : UInt8, op ≤ 0x4e ∧
      parseScript (encodePush b) = some [{ opcode := op, pushData := some b, rawLen := (encodePush b).size }] := by
  have parse_single : ∀ (s : ByteArray) (item : ScriptItem),
      0 < s.size → item.rawLen = s.size → parseOneAt s 0 = some item →
      parseScript s = some [item] := by
    intro s item hpos hlen h1
    unfold parseScript
    have h2 : parseScriptFuel (s.size + 1) s 0 = parseScriptFuel 2 s 0 := by
      cases hs : s.size with
      | zero => omega
      | succ m =>
        unfold parseScriptFuel
        simp only [show 0 < s.size by omega, ↓reduceIte, h1, Nat.zero_add, hlen]
        have hfl : parseScriptFuel (m + 1) s s.size = some [] := by
          unfold parseScriptFuel; simp
        have hfl2 : parseScriptFuel 1 s s.size = some [] := by
          unfold parseScriptFuel; simp
        rw [hfl, hfl2]
    rw [h2]
    unfold parseScriptFuel
    simp only [hpos, ↓reduceIte, h1, Nat.zero_add, hlen]
    unfold parseScriptFuel
    simp
  unfold encodePush
  by_cases h0 : b.size = 0
  · refine ⟨OP_0, by decide, ?_⟩
    simp only [beq_iff_eq, h0, ↓reduceIte]
    have hb_empty : b = ByteArray.empty := by
      apply byteArray_eq_of_data_eq
      have : b.data.toList.length = 0 := by simpa [byteArray_data_toList_length] using h0
      exact List.eq_nil_of_length_eq_zero this
    subst hb_empty
    apply parse_single _ _ (by decide) rfl
    decide
  · simp only [beq_iff_eq, h0, ↓reduceIte]
    by_cases h75 : b.size ≤ 75
    · refine ⟨UInt8.ofNat b.size, by change (UInt8.ofNat b.size).toNat ≤ 78; simp; omega, ?_⟩
      simp only [h75, ↓reduceIte]
      set hdr := ByteArray.mk #[UInt8.ofNat b.size]
      have hsz : (hdr ++ b).size = 1 + b.size := by rw [ByteArray.size_append]; rfl
      have hhdr1 : hdr.size = 1 := rfl
      have hget0 : (hdr ++ b)[0]'(by omega) = UInt8.ofNat b.size := by
        exact ByteArray.getElem_append_left (a := hdr) (b := b) (i := 0) (by omega)
      have htonat : (UInt8.ofNat b.size).toNat = b.size := by simp; omega
      have hne0 : (UInt8.ofNat b.size == 0x00) = false := by
        simp; intro h; have := congrArg UInt8.toNat h; rw [htonat] at this; exact h0 this
      have hle4b : UInt8.ofNat b.size ≤ 0x4b := by
        change (UInt8.ofNat b.size).toNat ≤ 75; omega
      have hext : (hdr ++ b).extract 1 (1 + b.size) = b := by
        have h := byteArray_extract_suffix_append hdr b
        rwa [hhdr1, hsz] at h
      apply parse_single _ _ (by omega) rfl
      unfold parseOneAt
      simp [hsz, hget0, hne0, hle4b, htonat, hext]
    · simp only [h75, ↓reduceIte]
      by_cases h255 : b.size ≤ 255
      · refine ⟨OP_PUSHDATA1, by decide, ?_⟩
        simp only [h255, ↓reduceIte]
        set hdr := ByteArray.mk #[OP_PUSHDATA1, UInt8.ofNat b.size]
        have hsz : (hdr ++ b).size = 2 + b.size := by rw [ByteArray.size_append]; rfl
        have hhdr2 : hdr.size = 2 := rfl
        have hget0 : (hdr ++ b)[0]'(by omega) = OP_PUSHDATA1 := by
          exact ByteArray.getElem_append_left (a := hdr) (b := b) (i := 0) (by omega)
        have hget1 : (hdr ++ b)[1]'(by omega) = UInt8.ofNat b.size := by
          exact ByteArray.getElem_append_left (a := hdr) (b := b) (i := 1) (by omega)
        have htonat : (UInt8.ofNat b.size).toNat = b.size := by simp; omega
        have hext : (hdr ++ b).extract 2 (2 + b.size) = b := by
          have h := byteArray_extract_suffix_append hdr b
          rwa [hhdr2, hsz] at h
        have hne0 : (OP_PUSHDATA1 == 0x00) = false := by decide
        have hnle : ¬ (OP_PUSHDATA1 ≤ 0x4b) := by decide
        apply parse_single _ _ (by omega) rfl
        unfold parseOneAt
        simp [hsz, hget0, hget1, hne0, hnle, htonat, hext]
      · simp only [h255, ↓reduceIte]
        have h65535 : b.size ≤ 65535 := by unfold MAX_PUSH at hb; omega
        refine ⟨OP_PUSHDATA2, by decide, ?_⟩
        simp only [h65535, ↓reduceIte]
        set hdr := ByteArray.mk #[OP_PUSHDATA2, UInt8.ofNat (b.size % 256), UInt8.ofNat (b.size / 256)]
        have hsz : (hdr ++ b).size = 3 + b.size := by rw [ByteArray.size_append]; rfl
        have hhdr3 : hdr.size = 3 := rfl
        have hget0 : (hdr ++ b)[0]'(by omega) = OP_PUSHDATA2 := by
          exact ByteArray.getElem_append_left (a := hdr) (b := b) (i := 0) (by omega)
        have hget1 : (hdr ++ b)[1]'(by omega) = UInt8.ofNat (b.size % 256) := by
          exact ByteArray.getElem_append_left (a := hdr) (b := b) (i := 1) (by omega)
        have hget2 : (hdr ++ b)[2]'(by omega) = UInt8.ofNat (b.size / 256) := by
          exact ByteArray.getElem_append_left (a := hdr) (b := b) (i := 2) (by omega)
        have hlen_rec : b.size % 256 + 256 * (b.size / 256 % 256) = b.size := by omega
        have hext : (hdr ++ b).extract 3 (3 + b.size) = b := by
          have h := byteArray_extract_suffix_append hdr b
          rwa [hhdr3, hsz] at h
        have hne0 : (OP_PUSHDATA2 == 0x00) = false := by decide
        have hnle : ¬ (OP_PUSHDATA2 ≤ 0x4b) := by decide
        have hne4c : (OP_PUSHDATA2 == OP_PUSHDATA1) = false := by decide
        apply parse_single _ _ (by omega) rfl
        unfold parseOneAt
        simp [hsz, hget0, hget1, hget2, hne0, hnle, hne4c, hlen_rec, hext]

/-! ### Legacy `findAndDelete` and `stripSeparators` -/

/-- Opcode-boundary scan deleting every instruction matching `pat` (Bitcoin Core `CScript::FindAndDelete`). -/
def findAndDeleteFrom (script pat : ByteArray) (pos : ℕ) (acc : ByteArray) : ByteArray :=
  if h : pos < script.size then
    if hpat : pat.size > 0 ∧ pos + pat.size ≤ script.size ∧
        script.extract pos (pos + pat.size) == pat then
      have _ : script.size - (pos + pat.size) < script.size - pos := by omega
      findAndDeleteFrom script pat (pos + pat.size) acc
    else
      match h1 : parseOneAt script pos with
      | none => acc ++ script.extract pos script.size
      | some item =>
        have _ : script.size - (pos + item.rawLen) < script.size - pos := by
          have hb := parseOneAt_bounds h1
          omega
        findAndDeleteFrom script pat (pos + item.rawLen)
          (acc ++ script.extract pos (pos + item.rawLen))
  else
    acc
termination_by script.size - pos

/-- Bitcoin Core's `FindAndDelete(scriptCode, CScript() << sig)` for Legacy (`SigVersion.base`) sighashes. -/
def findAndDelete (scriptCode sig : ByteArray) : ByteArray :=
  findAndDeleteFrom scriptCode (encodePush sig) 0 ByteArray.empty

/-- Opcode-boundary scan removing all `OP_CODESEPARATOR` (`0xab`) instructions. -/
def stripSeparatorsFrom (script : ByteArray) (pos : ℕ) (acc : ByteArray) : ByteArray :=
  if h : pos < script.size then
    match h1 : parseOneAt script pos with
    | none => acc ++ script.extract pos script.size
    | some item =>
      have _ : script.size - (pos + item.rawLen) < script.size - pos := by
        have hb := parseOneAt_bounds h1
        omega
      if item.opcode == OP_CODESEPARATOR then
        stripSeparatorsFrom script (pos + item.rawLen) acc
      else
        stripSeparatorsFrom script (pos + item.rawLen)
          (acc ++ script.extract pos (pos + item.rawLen))
  else
    acc
termination_by script.size - pos

/-- Remove every `OP_CODESEPARATOR` at opcode boundaries (for Legacy sighash serialization). -/
def stripSeparators (scriptCode : ByteArray) : ByteArray :=
  stripSeparatorsFrom scriptCode 0 ByteArray.empty

/-! ### Cryptographic interface (`CryptoOps` / `CryptoSpec`) -/

/-- Signature-hash version: Legacy (`base`) or SegWit v0 (`witnessV0`, BIP 143). -/
inductive SigVersion
  | base
  | witnessV0
  deriving DecidableEq, Repr

/-- Computable cryptographic primitives passed into `evalScript`.
No proof obligations or algebraic types live here so executable conformance harnesses
can pass real SHA1/SHA256/RIPEMD160/secp256k1/SignatureHash directly. -/
structure CryptoOps where
  sha1        : ByteArray → ByteArray
  sha256      : ByteArray → ByteArray
  ripemd160   : ByteArray → ByteArray
  sigHash     : SigVersion → ByteArray → UInt8 → ByteArray
  ecdsaVerify : ByteArray → ByteArray → ByteArray → Bool

/-- Derived `OP_HASH160` (`RIPEMD160(SHA256(b))`), never an independent field. -/
def CryptoOps.hash160 (ops : CryptoOps) (b : ByteArray) : ByteArray :=
  ops.ripemd160 (ops.sha256 b)

/-- Propositional bridge from `CryptoOps` to `PQSB.ECV` over `CurveData q E`.
`parseStrictDER` and `isValidPubkey` are HYPOTHESES (established by `evalScript`
before calling `ops.ecdsaVerify`). Contains zero hash injectivity, collision-resistance,
or preimage-resistance assumptions. -/
structure CryptoSpec {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (ops : CryptoOps) (C : CurveData q E)
    (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E) : Prop where
  sha1_size      : ∀ b, (ops.sha1 b).size = 20
  sha256_size    : ∀ b, (ops.sha256 b).size = 32
  ripemd160_size : ∀ b, (ops.ripemd160 b).size = 20
  sigHash_size   : ∀ ver sc v, (ops.sigHash ver sc v).size = 32
  ecdsa_sound    : ∀ ver sc sig pub r s v,
    parseStrictDER sig = some (r, s, v) →
    isValidPubkey pub = true →
    ops.ecdsaVerify sig pub (ops.sigHash ver sc v.toUInt8) = true →
    0 < r ∧ r < q ∧ 0 < s ∧ s < q ∧
    ∃ Q, decodePt pub = some Q ∧
      ECV C.G C.xc Q (dig ver sc v) (r : ZMod q) (s : ZMod q)

theorem CryptoSpec.hash160_size {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    {ops : CryptoOps} {C : CurveData q E}
    {dig : SigVersion → ByteArray → Fin 256 → ZMod q}
    {decodePt : ByteArray → Option E}
    (hspec : CryptoSpec ops C dig decodePt) (b : ByteArray) :
    (ops.hash160 b).size = 20 :=
  hspec.ripemd160_size (ops.sha256 b)

/-! ### Operational semantics (`evalStep`, `evalOps`, `evalScript`) -/

/-- Machine state during script execution. -/
structure ExecState where
  stack          : Stack
  altStack       : Stack
  ifStack        : List Bool
  nOpCount       : ℕ
  pc             : ℕ
  pbegincodehash : ℕ
  deriving DecidableEq

/-- Whether the current branch is executing (`!ifStack.contains false`). -/
def ExecState.fExec (st : ExecState) : Bool :=
  st.ifStack.all id

/-- Compute the `scriptCode` for a single signature check (`OP_CHECKSIG[VERIFY]`). -/
def singleSigScriptCode (ver : SigVersion) (script : ByteArray) (pbegincodehash : ℕ)
    (sig : ByteArray) : ByteArray :=
  let baseCode := script.extract pbegincodehash script.size
  match ver with
  | .base => stripSeparators (findAndDelete baseCode sig)
  | .witnessV0 => baseCode

/-- Compute the `scriptCode` for a multisig check (`OP_CHECKMULTISIG[VERIFY]`). -/
def multisigScriptCode (ver : SigVersion) (script : ByteArray) (pbegincodehash : ℕ)
    (sigs : List ByteArray) : ByteArray :=
  let baseCode := script.extract pbegincodehash script.size
  match ver with
  | .base => stripSeparators (sigs.foldl findAndDelete baseCode)
  | .witnessV0 => baseCode

/-- Consensus signature verification check (`VERIFY_ALL_PRE_TAPROOT`, `DERSIG` ON, `NULLFAIL` OFF):
* Empty signature returns `some false` (no DER check, no abort).
* Non-empty non-strict-DER signature returns `none` (immediate script abort).
* Strict-DER signature with invalid pubkey returns `some false` (no `ecdsaVerify`, no abort).
* Strict-DER signature with valid pubkey delegates to `ops.ecdsaVerify`. -/
def checkSig (ops : CryptoOps) (ver : SigVersion) (scriptCode sig pub : ByteArray) : Option Bool :=
  if sig.size == 0 then
    some false
  else
    match parseStrictDER sig with
    | none => none
    | some (_, _, v) =>
      if isValidPubkey pub then
        some (ops.ecdsaVerify sig pub (ops.sigHash ver scriptCode v.toUInt8))
      else
        some false

theorem checkSig_eq_some_true
    {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    {ops : CryptoOps} {C : CurveData q E}
    {dig : SigVersion → ByteArray → Fin 256 → ZMod q}
    {decodePt : ByteArray → Option E}
    (hspec : CryptoSpec ops C dig decodePt)
    {ver : SigVersion} {scriptCode sig pub : ByteArray}
    (hok : checkSig ops ver scriptCode sig pub = some true) :
    ∃ r s v,
      parseStrictDER sig = some (r, s, v) ∧
      isValidPubkey pub = true ∧
      0 < r ∧ r < q ∧ 0 < s ∧ s < q ∧
      ∃ Q, decodePt pub = some Q ∧
        ECV C.G C.xc Q (dig ver scriptCode v) (r : ZMod q) (s : ZMod q) := by
  unfold checkSig at hok
  by_cases h0 : sig.size == 0
  · simp [h0] at hok
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hok
    cases hder : parseStrictDER sig with
    | none => simp [hder] at hok
    | some rsv =>
      obtain ⟨r, s, v⟩ := rsv
      simp only [hder] at hok
      by_cases hpub : isValidPubkey pub
      · simp only [hpub, ↓reduceIte] at hok
        have hev : ops.ecdsaVerify sig pub (ops.sigHash ver scriptCode v.toUInt8) = true :=
          Option.some.inj hok
        obtain ⟨hr0, hrq, hs0, hsq, Q, hQ, hecv⟩ := hspec.ecdsa_sound ver scriptCode sig pub r s v hder hpub hev
        exact ⟨r, s, v, rfl, hpub, hr0, hrq, hs0, hsq, Q, hQ, hecv⟩
      · simp [hpub] at hok

/-- Sequential multisig verification loop (structural recursion on `keys`), matching Bitcoin Core:
aborts immediately if any inspected signature is non-empty and non-strict-DER; stops as soon as
more signatures remain than public keys. -/
def checkMultisigLoop (ops : CryptoOps) (ver : SigVersion) (scriptCode : ByteArray) :
    List ByteArray → List ByteArray → Option Bool
  | [], _ => some true
  | _ :: _, [] => some false
  | sig :: restSigs, pub :: restKeys => do
      let ok ← checkSig ops ver scriptCode sig pub
      let nextSigs := if ok then restSigs else sig :: restSigs
      if nextSigs.length > restKeys.length then
        some false
      else
        checkMultisigLoop ops ver scriptCode nextSigs restKeys

/-- Pop `n` elements from the top of the stack (returning them top-first together with the tail). -/
def popN (n : ℕ) (s : Stack) : Option (List ByteArray × Stack) :=
  if n ≤ s.length then
    some (s.take n, s.drop n)
  else
    none

/-- Execute a single non-push opcode in an executing branch (`fExec = true`). -/
def evalExecOp (ops : CryptoOps) (ver : SigVersion) (script : ByteArray)
    (stBase : ExecState) (op : UInt8) : Option ExecState :=
  match op with
  | 0x4f => some { stBase with stack := ByteArray.mk #[0x81] :: stBase.stack } -- OP_1NEGATE
  | 0x51 => some { stBase with stack := ByteArray.mk #[0x01] :: stBase.stack } -- OP_1
  | 0x52 => some { stBase with stack := ByteArray.mk #[0x02] :: stBase.stack } -- OP_2
  | 0x53 => some { stBase with stack := ByteArray.mk #[0x03] :: stBase.stack } -- OP_3
  | 0x54 => some { stBase with stack := ByteArray.mk #[0x04] :: stBase.stack } -- OP_4
  | 0x55 => some { stBase with stack := ByteArray.mk #[0x05] :: stBase.stack } -- OP_5
  | 0x56 => some { stBase with stack := ByteArray.mk #[0x06] :: stBase.stack } -- OP_6
  | 0x57 => some { stBase with stack := ByteArray.mk #[0x07] :: stBase.stack } -- OP_7
  | 0x58 => some { stBase with stack := ByteArray.mk #[0x08] :: stBase.stack } -- OP_8
  | 0x59 => some { stBase with stack := ByteArray.mk #[0x09] :: stBase.stack } -- OP_9
  | 0x5a => some { stBase with stack := ByteArray.mk #[0x0a] :: stBase.stack } -- OP_10
  | 0x5b => some { stBase with stack := ByteArray.mk #[0x0b] :: stBase.stack } -- OP_11
  | 0x5c => some { stBase with stack := ByteArray.mk #[0x0c] :: stBase.stack } -- OP_12
  | 0x5d => some { stBase with stack := ByteArray.mk #[0x0d] :: stBase.stack } -- OP_13
  | 0x5e => some { stBase with stack := ByteArray.mk #[0x0e] :: stBase.stack } -- OP_14
  | 0x5f => some { stBase with stack := ByteArray.mk #[0x0f] :: stBase.stack } -- OP_15
  | 0x60 => some { stBase with stack := ByteArray.mk #[0x10] :: stBase.stack } -- OP_16
  -- Flow control
  | 0x61 | 0xb0 | 0xb3 | 0xb4 | 0xb5 | 0xb6 | 0xb7 | 0xb8 | 0xb9 => some stBase -- NOPs
  | 0x63 => -- OP_IF
    match stBase.stack with
    | [] => none
    | x :: rest => some { stBase with stack := rest, ifStack := castToBool x :: stBase.ifStack }
  | 0x64 => -- OP_NOTIF
    match stBase.stack with
    | [] => none
    | x :: rest => some { stBase with stack := rest, ifStack := (!castToBool x) :: stBase.ifStack }
  | 0x67 => -- OP_ELSE
    match stBase.ifStack with
    | [] => none
    | b :: bs => some { stBase with ifStack := (!b) :: bs }
  | 0x68 => -- OP_ENDIF
    match stBase.ifStack with
    | [] => none
    | _ :: bs => some { stBase with ifStack := bs }
  | 0x69 => -- OP_VERIFY
    match stBase.stack with
    | [] => none
    | x :: rest => if castToBool x then some { stBase with stack := rest } else none
  | 0x6a => none -- OP_RETURN
  -- Stack & altstack
  | 0x6b => -- OP_TOALTSTACK
    match stBase.stack with
    | [] => none
    | x :: rest => some { stBase with stack := rest, altStack := x :: stBase.altStack }
  | 0x6c => -- OP_FROMALTSTACK
    match stBase.altStack with
    | [] => none
    | x :: rest => some { stBase with stack := x :: stBase.stack, altStack := rest }
  | 0x6d => -- OP_2DROP
    match stBase.stack with
    | _ :: _ :: rest => some { stBase with stack := rest }
    | _ => none
  | 0x6e => -- OP_2DUP
    match stBase.stack with
    | x0 :: x1 :: rest => some { stBase with stack := x0 :: x1 :: x0 :: x1 :: rest }
    | _ => none
  | 0x6f => -- OP_3DUP
    match stBase.stack with
    | x0 :: x1 :: x2 :: rest => some { stBase with stack := x0 :: x1 :: x2 :: x0 :: x1 :: x2 :: rest }
    | _ => none
  | 0x70 => -- OP_2OVER
    match stBase.stack with
    | x0 :: x1 :: x2 :: x3 :: rest =>
      some { stBase with stack := x2 :: x3 :: x0 :: x1 :: x2 :: x3 :: rest }
    | _ => none
  | 0x71 => -- OP_2ROT
    match stBase.stack with
    | x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: rest =>
      some { stBase with stack := x4 :: x5 :: x0 :: x1 :: x2 :: x3 :: rest }
    | _ => none
  | 0x72 => -- OP_2SWAP
    match stBase.stack with
    | x0 :: x1 :: x2 :: x3 :: rest =>
      some { stBase with stack := x2 :: x3 :: x0 :: x1 :: rest }
    | _ => none
  | 0x73 => -- OP_IFDUP
    match stBase.stack with
    | [] => none
    | x :: rest =>
      if castToBool x then some { stBase with stack := x :: x :: rest } else some stBase
  | 0x74 => -- OP_DEPTH
    some { stBase with stack := encodeNum (stBase.stack.length : Int) :: stBase.stack }
  | 0x75 => -- OP_DROP
    match stBase.stack with
    | _ :: rest => some { stBase with stack := rest }
    | _ => none
  | 0x76 => -- OP_DUP
    match stBase.stack with
    | x :: rest => some { stBase with stack := x :: x :: rest }
    | _ => none
  | 0x77 => -- OP_NIP
    match stBase.stack with
    | x0 :: _ :: rest => some { stBase with stack := x0 :: rest }
    | _ => none
  | 0x78 => -- OP_OVER
    match stBase.stack with
    | x0 :: x1 :: rest => some { stBase with stack := x1 :: x0 :: x1 :: rest }
    | _ => none
  | 0x79 => -- OP_PICK
    match stBase.stack with
    | [] => none
    | nBytes :: rest => do
      let n ← decodeNum nBytes
      if h : 0 ≤ n ∧ n < (rest.length : Int) then
        let k := n.toNat
        have hk : k < rest.length := by omega
        some { stBase with stack := rest[k]'hk :: rest }
      else none
  | 0x7a => -- OP_ROLL
    match stBase.stack with
    | [] => none
    | nBytes :: rest => do
      let n ← decodeNum nBytes
      if h : 0 ≤ n ∧ n < (rest.length : Int) then
        let k := n.toNat
        have hk : k < rest.length := by omega
        some { stBase with stack := rest[k]'hk :: rest.eraseIdx k }
      else none
  | 0x7b => -- OP_ROT
    match stBase.stack with
    | x0 :: x1 :: x2 :: rest => some { stBase with stack := x2 :: x0 :: x1 :: rest }
    | _ => none
  | 0x7c => -- OP_SWAP
    match stBase.stack with
    | x0 :: x1 :: rest => some { stBase with stack := x1 :: x0 :: rest }
    | _ => none
  | 0x7d => -- OP_TUCK
    match stBase.stack with
    | x0 :: x1 :: rest => some { stBase with stack := x0 :: x1 :: x0 :: rest }
    | _ => none
  | 0x82 => -- OP_SIZE
    match stBase.stack with
    | [] => none
    | x :: rest => some { stBase with stack := encodeNum (x.size : Int) :: x :: rest }
  -- Equality
  | 0x87 => -- OP_EQUAL
    match stBase.stack with
    | x0 :: x1 :: rest => some { stBase with stack := boolBytes (x0 == x1) :: rest }
    | _ => none
  | 0x88 => -- OP_EQUALVERIFY
    match stBase.stack with
    | x0 :: x1 :: rest => if x0 == x1 then some { stBase with stack := rest } else none
    | _ => none
  -- Unary arithmetic
  | 0x8b => -- OP_1ADD
    match stBase.stack with
    | x :: rest => do let a ← decodeNum x; some { stBase with stack := encodeNum (a + 1) :: rest }
    | _ => none
  | 0x8c => -- OP_1SUB
    match stBase.stack with
    | x :: rest => do let a ← decodeNum x; some { stBase with stack := encodeNum (a - 1) :: rest }
    | _ => none
  | 0x8f => -- OP_NEGATE
    match stBase.stack with
    | x :: rest => do let a ← decodeNum x; some { stBase with stack := encodeNum (-a) :: rest }
    | _ => none
  | 0x90 => -- OP_ABS
    match stBase.stack with
    | x :: rest => do
      let a ← decodeNum x
      some { stBase with stack := encodeNum (if a < 0 then -a else a) :: rest }
    | _ => none
  | 0x91 => -- OP_NOT (uses CScriptNum in Bitcoin Core)
    match stBase.stack with
    | x :: rest => do let a ← decodeNum x; some { stBase with stack := boolBytes (a == 0) :: rest }
    | _ => none
  | 0x92 => -- OP_0NOTEQUAL
    match stBase.stack with
    | x :: rest => do let a ← decodeNum x; some { stBase with stack := boolBytes (a != 0) :: rest }
    | _ => none
  -- Binary arithmetic
  | 0x93 => -- OP_ADD
    match stBase.stack with
    | x0 :: x1 :: rest => do
      let bn2 ← decodeNum x0; let bn1 ← decodeNum x1
      some { stBase with stack := encodeNum (bn1 + bn2) :: rest }
    | _ => none
  | 0x94 => -- OP_SUB
    match stBase.stack with
    | x0 :: x1 :: rest => do
      let bn2 ← decodeNum x0; let bn1 ← decodeNum x1
      some { stBase with stack := encodeNum (bn1 - bn2) :: rest }
    | _ => none
  | 0x9a => -- OP_BOOLAND
    match stBase.stack with
    | x0 :: x1 :: rest => do
      let bn2 ← decodeNum x0; let bn1 ← decodeNum x1
      some { stBase with stack := boolBytes (bn1 != 0 && bn2 != 0) :: rest }
    | _ => none
  | 0x9b => -- OP_BOOLOR
    match stBase.stack with
    | x0 :: x1 :: rest => do
      let bn2 ← decodeNum x0; let bn1 ← decodeNum x1
      some { stBase with stack := boolBytes (bn1 != 0 || bn2 != 0) :: rest }
    | _ => none
  | 0x9c => -- OP_NUMEQUAL
    match stBase.stack with
    | x0 :: x1 :: rest => do
      let bn2 ← decodeNum x0; let bn1 ← decodeNum x1
      some { stBase with stack := boolBytes (bn1 == bn2) :: rest }
    | _ => none
  | 0x9d => -- OP_NUMEQUALVERIFY
    match stBase.stack with
    | x0 :: x1 :: rest => do
      let bn2 ← decodeNum x0; let bn1 ← decodeNum x1
      if bn1 == bn2 then some { stBase with stack := rest } else none
    | _ => none
  | 0x9e => -- OP_NUMNOTEQUAL
    match stBase.stack with
    | x0 :: x1 :: rest => do
      let bn2 ← decodeNum x0; let bn1 ← decodeNum x1
      some { stBase with stack := boolBytes (bn1 != bn2) :: rest }
    | _ => none
  | 0x9f => -- OP_LESSTHAN
    match stBase.stack with
    | x0 :: x1 :: rest => do
      let bn2 ← decodeNum x0; let bn1 ← decodeNum x1
      some { stBase with stack := boolBytes (bn1 < bn2) :: rest }
    | _ => none
  | 0xa0 => -- OP_GREATERTHAN
    match stBase.stack with
    | x0 :: x1 :: rest => do
      let bn2 ← decodeNum x0; let bn1 ← decodeNum x1
      some { stBase with stack := boolBytes (bn1 > bn2) :: rest }
    | _ => none
  | 0xa1 => -- OP_LESSTHANOREQUAL
    match stBase.stack with
    | x0 :: x1 :: rest => do
      let bn2 ← decodeNum x0; let bn1 ← decodeNum x1
      some { stBase with stack := boolBytes (bn1 ≤ bn2) :: rest }
    | _ => none
  | 0xa2 => -- OP_GREATERTHANOREQUAL
    match stBase.stack with
    | x0 :: x1 :: rest => do
      let bn2 ← decodeNum x0; let bn1 ← decodeNum x1
      some { stBase with stack := boolBytes (bn1 ≥ bn2) :: rest }
    | _ => none
  | 0xa3 => -- OP_MIN
    match stBase.stack with
    | x0 :: x1 :: rest => do
      let bn2 ← decodeNum x0; let bn1 ← decodeNum x1
      some { stBase with stack := encodeNum (min bn1 bn2) :: rest }
    | _ => none
  | 0xa4 => -- OP_MAX
    match stBase.stack with
    | x0 :: x1 :: rest => do
      let bn2 ← decodeNum x0; let bn1 ← decodeNum x1
      some { stBase with stack := encodeNum (max bn1 bn2) :: rest }
    | _ => none
  | 0xa5 => -- OP_WITHIN
    match stBase.stack with
    | x0 :: x1 :: x2 :: rest => do
      let bn3 ← decodeNum x0; let bn2 ← decodeNum x1; let bn1 ← decodeNum x2
      some { stBase with stack := boolBytes (bn2 ≤ bn1 && bn1 < bn3) :: rest }
    | _ => none
  -- Crypto & signatures
  | 0xa6 => -- OP_RIPEMD160
    match stBase.stack with
    | x :: rest => some { stBase with stack := ops.ripemd160 x :: rest }
    | _ => none
  | 0xa7 => -- OP_SHA1
    match stBase.stack with
    | x :: rest => some { stBase with stack := ops.sha1 x :: rest }
    | _ => none
  | 0xa8 => -- OP_SHA256
    match stBase.stack with
    | x :: rest => some { stBase with stack := ops.sha256 x :: rest }
    | _ => none
  | 0xa9 => -- OP_HASH160
    match stBase.stack with
    | x :: rest => some { stBase with stack := ops.hash160 x :: rest }
    | _ => none
  | 0xaa => -- OP_HASH256
    match stBase.stack with
    | x :: rest => some { stBase with stack := ops.sha256 (ops.sha256 x) :: rest }
    | _ => none
  | 0xab => -- OP_CODESEPARATOR
    some { stBase with pbegincodehash := stBase.pc }
  | 0xac => -- OP_CHECKSIG
    match stBase.stack with
    | pub :: sig :: rest => do
      let sc := singleSigScriptCode ver script stBase.pbegincodehash sig
      let ok ← checkSig ops ver sc sig pub
      some { stBase with stack := boolBytes ok :: rest }
    | _ => none
  | 0xad => -- OP_CHECKSIGVERIFY
    match stBase.stack with
    | pub :: sig :: rest => do
      let sc := singleSigScriptCode ver script stBase.pbegincodehash sig
      let ok ← checkSig ops ver sc sig pub
      if ok then some { stBase with stack := rest } else none
    | _ => none
  | 0xae | 0xaf => -- OP_CHECKMULTISIG / OP_CHECKMULTISIGVERIFY
    match stBase.stack with
    | [] => none
    | nkBytes :: s1 => do
      let nkInt ← decodeNum nkBytes
      if !(0 ≤ nkInt && nkInt ≤ (MAX_MULTISIG_KEYS : Int)) then none
      let nk := nkInt.toNat
      let nOpCount'' := stBase.nOpCount + nk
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
          let sc := multisigScriptCode ver script stBase.pbegincodehash sigs
          let ok ← checkMultisigLoop ops ver sc sigs keys
          if op == OP_CHECKMULTISIGVERIFY then
            if ok then some { stBase with stack := rest, nOpCount := nOpCount'' } else none
          else
            some { stBase with stack := boolBytes ok :: rest, nOpCount := nOpCount'' }
  | _ => none

/-- Core step logic before the final combined-stack-size guard and `pc` stamp. -/
def evalStepCore (ops : CryptoOps) (ver : SigVersion) (script : ByteArray)
    (st : ExecState) (item : ScriptItem) : Option ExecState := do
  if let some data := item.pushData then
    if data.size > MAX_PUSH then none
  let nOpCount' := if item.opcode > 0x60 then st.nOpCount + 1 else st.nOpCount
  if nOpCount' > MAX_OPS then none
  if isDisabledOpcode item.opcode then none
  if item.opcode == OP_VERIF || item.opcode == OP_VERNOTIF then none
  let stBase : ExecState := { st with nOpCount := nOpCount', pc := st.pc + item.rawLen }
  if !st.fExec then
    if item.opcode == OP_IF || item.opcode == OP_NOTIF then
      some { stBase with ifStack := false :: st.ifStack }
    else if item.opcode == OP_ELSE then
      match st.ifStack with
      | [] => none
      | b :: bs => some { stBase with ifStack := (!b) :: bs }
    else if item.opcode == OP_ENDIF then
      match st.ifStack with
      | [] => none
      | _ :: bs => some { stBase with ifStack := bs }
    else
      some stBase
  else
    match item.pushData with
    | some data => some { stBase with stack := data :: st.stack }
    | none => evalExecOp ops ver script stBase item.opcode

/-- Execute one parsed instruction on `st`, enforcing all `VERIFY_ALL_PRE_TAPROOT` consensus limits. -/
def evalStep (ops : CryptoOps) (ver : SigVersion) (script : ByteArray)
    (st : ExecState) (item : ScriptItem) : Option ExecState := do
  let stNext ← evalStepCore ops ver script st item
  if stNext.stack.length + stNext.altStack.length > MAX_STACK then none
  else some { stNext with pc := st.pc + item.rawLen }

/-- Execute a list of parsed instructions sequentially. -/
def evalOps (ops : CryptoOps) (ver : SigVersion) (script : ByteArray)
    (items : List ScriptItem) (st : ExecState) : Option ExecState :=
  items.foldlM (evalStep ops ver script) st

/-- Execute a raw Bitcoin Script on an initial stack under consensus limits. -/
def evalScript (ops : CryptoOps) (ver : SigVersion) (script : ByteArray)
    (initStack : Stack) : Option Stack :=
  if script.size > MAX_SCRIPT then none
  else if initStack.length > MAX_STACK then none
  else if !initStack.all (fun b => b.size ≤ MAX_PUSH) then none
  else
    match parseScript script with
    | none => none
    | some items =>
      let st0 : ExecState := {
        stack := initStack
        altStack := []
        ifStack := []
        nOpCount := 0
        pc := 0
        pbegincodehash := 0
      }
      match evalOps ops ver script items st0 with
      | none => none
      | some st =>
        if st.ifStack.isEmpty then some st.stack else none

/-- Consensus SegWit v0 script evaluation (BIP 141/143: `CLEANSTACK`, `MAX_SCRIPT`, `MAX_STACK`, `MAX_PUSH`). -/
def evalSegwitV0 (ops : CryptoOps) (script : ByteArray) (initStack : List ByteArray) : Bool :=
  match evalScript ops .witnessV0 script initStack with
  | some [top] => castToBool top
  | _ => false

/-- Consensus Legacy scriptPubKey evaluation on a given initial stack. -/
def evalLegacyScript (ops : CryptoOps) (script : ByteArray) (initStack : List ByteArray) : Bool :=
  match evalScript ops .base script initStack with
  | some (top :: _) => castToBool top
  | _ => false

/-- Consensus bare-Legacy spend evaluation: runs arbitrary `scriptSig` (no `SIGPUSHONLY`),
resets `nOpCount` and `pbegincodehash`, and evaluates `scriptPubKey` on the resulting stack. -/
def evalLegacySpend (ops : CryptoOps) (scriptSig scriptPubKey : ByteArray) : Bool :=
  match evalScript ops .base scriptSig [] with
  | none => false
  | some st => evalLegacyScript ops scriptPubKey st

/-- Connects the spend-level Legacy conformance entry point (`evalLegacySpend`)
directly to `evalLegacyScript` with its exact initial-stack consensus bounds. -/
theorem evalLegacySpend_to_script (ops : CryptoOps) (sigScript spk : ByteArray)
    (hacc : evalLegacySpend ops sigScript spk = true) :
    ∃ st : List ByteArray,
      st.length ≤ MAX_STACK ∧
      (∀ b ∈ st, b.size ≤ MAX_PUSH) ∧
      evalLegacyScript ops spk st = true := by
  unfold evalLegacySpend at hacc
  cases hsig : evalScript ops .base sigScript [] with
  | none => simp [hsig] at hacc
  | some st =>
    simp only [hsig] at hacc
    refine ⟨st, ?_, ?_, hacc⟩
    · unfold evalLegacyScript evalScript at hacc
      by_contra hgt
      have hgt' : st.length > MAX_STACK := by omega
      by_cases h1 : spk.size > MAX_SCRIPT
      · simp [h1] at hacc
      · simp [h1, hgt'] at hacc
    · unfold evalLegacyScript evalScript at hacc
      by_cases h1 : spk.size > MAX_SCRIPT
      · simp [h1] at hacc
      · by_cases h2 : st.length > MAX_STACK
        · simp [h1, h2] at hacc
        · by_cases h3 : (!st.all (fun b => decide (b.size ≤ MAX_PUSH))) = true
          · simp [h1, h2, h3] at hacc
          · intro b hb
            have hall : st.all (fun b => decide (b.size ≤ MAX_PUSH)) = true := by
              simpa using h3
            exact of_decide_eq_true (List.all_eq_true.mp hall b hb)

/-! ### Compositional execution lemmas for script proofs -/

@[simp] theorem evalOps_nil (ops : CryptoOps) (ver : SigVersion) (script : ByteArray) (st : ExecState) :
    evalOps ops ver script [] st = some st := rfl

@[simp] theorem evalOps_cons (ops : CryptoOps) (ver : SigVersion) (script : ByteArray)
    (x : ScriptItem) (xs : List ScriptItem) (st : ExecState) :
    evalOps ops ver script (x :: xs) st =
      (evalStep ops ver script st x).bind (evalOps ops ver script xs) := rfl

theorem evalOps_append (ops : CryptoOps) (ver : SigVersion) (script : ByteArray)
    (xs ys : List ScriptItem) (st : ExecState) :
    evalOps ops ver script (xs ++ ys) st =
      (evalOps ops ver script xs st).bind (evalOps ops ver script ys) :=
  List.foldlM_append

theorem evalStep_pc {ops : CryptoOps} {ver : SigVersion} {script : ByteArray}
    {st st' : ExecState} {item : ScriptItem}
    (h : evalStep ops ver script st item = some st') :
    st'.pc = st.pc + item.rawLen := by
  unfold evalStep at h
  dsimp only [bind, Option.bind] at h
  cases hcore : evalStepCore ops ver script st item with
  | none => simp [hcore] at h
  | some stNext =>
    simp only [hcore] at h
    by_cases hsz : stNext.stack.length + stNext.altStack.length > MAX_STACK
    · simp [hsz] at h
    · simp only [hsz, ↓reduceIte, Option.some.injEq] at h
      subst h; rfl

theorem evalOps_pc {ops : CryptoOps} {ver : SigVersion} {script : ByteArray}
    {xs : List ScriptItem} {st st' : ExecState}
    (h : evalOps ops ver script xs st = some st') :
    st'.pc = st.pc + (xs.map (·.rawLen)).sum := by
  induction xs generalizing st with
  | nil =>
    simp only [evalOps_nil, Option.some.injEq] at h
    subst h; simp
  | cons x xs ih =>
    simp only [evalOps_cons, Option.bind_eq_some_iff] at h
    obtain ⟨st1, h1, h2⟩ := h
    have hpc1 := evalStep_pc h1
    have hpc2 := ih h2
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Helper to simplify `evalStep` on a push item when `st.ifStack = []`. -/
theorem evalStep_push {ops : CryptoOps} {ver : SigVersion} {script : ByteArray}
    {st st' : ExecState} {op : UInt8} {data : ByteArray} {len : ℕ}
    (hif : st.ifStack = []) (hop : op ≤ 0x4e)
    (h : evalStep ops ver script st { opcode := op, pushData := some data, rawLen := len } = some st') :
    data.size ≤ MAX_PUSH ∧
    st.nOpCount ≤ MAX_OPS ∧
    st.stack.length + 1 + st.altStack.length ≤ MAX_STACK ∧
    st' = { st with stack := data :: st.stack, pc := st.pc + len } := by
  have hnotgt : ¬ (op > 0x60) := by
    have : op.toNat ≤ 0x4e := hop
    change ¬ (0x60 < op.toNat)
    omega
  have hnotdis : isDisabledOpcode op = false := by
    have hall : ∀ x : UInt8, x ≤ 0x4e → isDisabledOpcode x = false := by decide
    exact hall op hop
  have hnotver : (op == OP_VERIF || op == OP_VERNOTIF) = false := by
    have hall : ∀ x : UInt8, x ≤ 0x4e → (x == OP_VERIF || x == OP_VERNOTIF) = false := by decide
    exact hall op hop
  unfold evalStep evalStepCore at h
  dsimp only [bind, Option.bind] at h
  simp only [ExecState.fExec, hif, List.all_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hnotgt, hnotdis, hnotver] at h
  by_cases hpush : data.size > MAX_PUSH
  · simp [hpush] at h
  · simp only [hpush, ↓reduceIte] at h
    by_cases hops : st.nOpCount > MAX_OPS
    · simp [hops] at h
    · simp only [hops, ↓reduceIte] at h
      simp only [List.length_cons, Option.ite_none_left_eq_some, Option.some.injEq, not_lt] at h
      obtain ⟨hstk, heq⟩ := h
      subst heq
      exact ⟨by omega, by omega, hstk, by cases st; simp_all⟩

/-- Executing `encodePush b` pushes `b` onto the stack (forward direction). -/
theorem evalOps_encodePush {ops : CryptoOps} {ver : SigVersion} {script : ByteArray}
    {st : ExecState} {b : ByteArray} {items : List ScriptItem}
    (hif : st.ifStack = []) (hb : b.size ≤ MAX_PUSH)
    (hops : st.nOpCount ≤ MAX_OPS) (hstk : st.stack.length + 1 + st.altStack.length ≤ MAX_STACK)
    (hp : parseScript (encodePush b) = some items) :
    evalOps ops ver script items st =
      some { st with stack := b :: st.stack, pc := st.pc + (encodePush b).size } := by
  obtain ⟨op, hop, hp'⟩ := parseScript_encodePush hb
  rw [hp'] at hp
  have hitems := Option.some.inj hp
  subst hitems
  have hnotgt : ¬ (op > 0x60) := by
    have : op.toNat ≤ 0x4e := hop
    change ¬ (0x60 < op.toNat); omega
  have hnotdis : isDisabledOpcode op = false := by
    have hall : ∀ x : UInt8, x ≤ 0x4e → isDisabledOpcode x = false := by decide
    exact hall op hop
  have hnotver : (op == OP_VERIF || op == OP_VERNOTIF) = false := by
    have hall : ∀ x : UInt8, x ≤ 0x4e → (x == OP_VERIF || x == OP_VERNOTIF) = false := by decide
    exact hall op hop
  have h1 : ¬ (b.size > MAX_PUSH) := by omega
  have h2 : ¬ (st.nOpCount > MAX_OPS) := by omega
  have h3 : ¬ (MAX_STACK < st.stack.length + 1 + st.altStack.length) := by omega
  cases st with
  | mk stack altStack ifStack nOpCount pc pbegincodehash =>
    dsimp only at hif hops hstk h2 h3 ⊢
    subst hif
    rw [evalOps_cons]
    have hstep : evalStep ops ver script
        (ExecState.mk stack altStack [] nOpCount pc pbegincodehash)
        { opcode := op, pushData := some b, rawLen := (encodePush b).size } =
        some (ExecState.mk (b :: stack) altStack [] nOpCount (pc + (encodePush b).size) pbegincodehash) := by
      simp [evalStep, evalStepCore, bind, Option.bind, ExecState.fExec, hnotgt, hnotdis, hnotver, h1, h2, h3]
    rw [hstep]; rfl

/-- Parsing and evaluating `encodeSmallInt v` for any `v < 2^31` pushes a single item
encoding `v` (specifically `encodeNum v`). -/
theorem parseScript_encodeSmallInt {v : ℕ} (hv : v < 2 ^ 31) :
    ∃ item : ScriptItem,
      parseScript (encodeSmallInt v) = some [item] ∧
      item.rawLen = (encodeSmallInt v).size ∧
      item.opcode ≤ 0x60 ∧
      ∀ (ops : CryptoOps) (ver : SigVersion) (script : ByteArray) (st : ExecState),
        st.ifStack = [] →
        st.nOpCount ≤ MAX_OPS →
        st.stack.length + 1 + st.altStack.length ≤ MAX_STACK →
        evalStep ops ver script st item =
          some { st with stack := encodeNum (v : Int) :: st.stack, pc := st.pc + (encodeSmallInt v).size } := by
  unfold encodeSmallInt
  by_cases h0 : v = 0
  · subst h0
    refine ⟨{ opcode := OP_0, pushData := some ByteArray.empty, rawLen := 1 }, ?_, ?_, by decide, ?_⟩
    · simp only [beq_self_eq_true, ↓reduceIte]
      decide
    · simp [ByteArray.size]
    · intro ops ver script st hif hops hstk
      cases st with
      | mk stack altStack ifStack nOpCount pc pbegincodehash =>
        dsimp only at hif hops hstk ⊢
        subst hif
        have h2 : ¬ (nOpCount > MAX_OPS) := by omega
        have hnotgt : ¬ (OP_0 > 0x60) := by decide
        have hnotdis : isDisabledOpcode OP_0 = false := by decide
        have hnotver : (OP_0 == OP_VERIF || OP_0 == OP_VERNOTIF) = false := by decide
        have hstk0 : ¬ (MAX_STACK < stack.length + 1 + altStack.length) := by omega
        simp [evalStep, evalStepCore, bind, Option.bind, ExecState.fExec, hnotgt, hnotdis, hnotver,
          h2, hstk0, encodeNum_zero, ByteArray.size]
  · simp only [beq_iff_eq, h0, ↓reduceIte]
    by_cases h16 : v ≤ 16
    · simp only [h16, ↓reduceIte]
      set op := UInt8.ofNat (0x50 + v)
      have hop_lo : 0x4f ≤ op := by
        change 79 ≤ (UInt8.ofNat (80 + v)).toNat; simp; omega
      have hop_hi : op ≤ 0x60 := by
        change (UInt8.ofNat (80 + v)).toNat ≤ 96; simp; omega
      refine ⟨{ opcode := op, pushData := none, rawLen := 1 }, parseScript_single_nonpush hop_lo, rfl, hop_hi, ?_⟩
      intro ops ver script st hif hops hstk
      cases st with
      | mk stack altStack ifStack nOpCount pc pbegincodehash =>
        dsimp only at hif hops hstk ⊢
        subst hif
        have hnotgt : ¬ (op > 0x60) := by
          have : op.toNat ≤ 96 := hop_hi; change ¬ (96 < op.toNat); omega
        have hnotdis : isDisabledOpcode op = false := by
          have hall : ∀ x : UInt8, x ≤ 0x60 → isDisabledOpcode x = false := by decide
          exact hall op hop_hi
        have hnotver : (op == OP_VERIF || op == OP_VERNOTIF) = false := by
          have hall : ∀ x : UInt8, x ≤ 0x60 → (x == OP_VERIF || x == OP_VERNOTIF) = false := by decide
          exact hall op hop_hi
        have h2 : ¬ (nOpCount > MAX_OPS) := by omega
        have hbyte : encodeNum (v : Int) = ByteArray.mk #[UInt8.ofNat v] :=
          encodeNum_of_pos_lt_128 (by omega) (by omega)
        have hop_eval : evalExecOp ops ver script
            (ExecState.mk stack altStack [] nOpCount (pc + 1) pbegincodehash) op =
            some (ExecState.mk (ByteArray.mk #[UInt8.ofNat v] :: stack) altStack [] nOpCount (pc + 1) pbegincodehash) := by
          have hcases : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨
                        v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 ∨ v = 15 ∨ v = 16 := by omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                             rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        have hstk' : ¬ (MAX_STACK < stack.length + 1 + altStack.length) := by omega
        simp only [evalStep, evalStepCore, bind, Option.bind, ExecState.fExec, List.all_nil,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnotgt, hnotdis, hnotver, h2, hop_eval]
        rw [← hbyte]
        simp [hstk', ByteArray.size]
    · simp only [h16, ↓reduceIte]
      have hsz4 : (encodeNum (v : Int)).size ≤ 4 := encodeNum_size_le_four_nat hv
      have hszPush : (encodeNum (v : Int)).size ≤ MAX_PUSH := by unfold MAX_PUSH; omega
      obtain ⟨op, hop, hp⟩ := parseScript_encodePush hszPush
      have hop60 : op ≤ 0x60 := by
        have : op.toNat ≤ 0x4e := hop
        change op.toNat ≤ 0x60; omega
      refine ⟨{ opcode := op, pushData := some (encodeNum (v : Int)), rawLen := (encodePush (encodeNum (v : Int))).size },
        hp, rfl, hop60, ?_⟩
      intro ops ver script st hif hops hstk
      have hev := evalOps_encodePush (ops := ops) (ver := ver) (script := script) hif hszPush hops hstk hp
      simp only [evalOps_cons] at hev
      have hnil : evalOps ops ver script [] = some := rfl
      rw [hnil, Option.bind_fun_some] at hev
      exact hev

/-- Helper to simplify `evalStep` on any single non-push opcode (`pushData = none`) when `st.ifStack = []`. -/
theorem evalStep_nonpush {ops : CryptoOps} {ver : SigVersion} {script : ByteArray}
    {st st' : ExecState} {op : UInt8} {len : ℕ}
    (hif : st.ifStack = [])
    (hnotdis : isDisabledOpcode op = false)
    (hnotver : (op == OP_VERIF || op == OP_VERNOTIF) = false)
    (h : evalStep ops ver script st { opcode := op, pushData := none, rawLen := len } = some st') :
    let nOpCount' := if op > 0x60 then st.nOpCount + 1 else st.nOpCount
    nOpCount' ≤ MAX_OPS ∧
    ∃ stNext,
      evalExecOp ops ver script { st with nOpCount := nOpCount', pc := st.pc + len } op = some stNext ∧
      stNext.stack.length + stNext.altStack.length ≤ MAX_STACK ∧
      st' = { stNext with pc := st.pc + len } := by
  cases st with
  | mk stack altStack ifStack nOpCount pc pbegincodehash =>
    dsimp only at hif
    subst hif
    unfold evalStep evalStepCore at h
    dsimp only [bind, Option.bind] at h
    simp only [ExecState.fExec, List.all_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hnotdis, hnotver] at h
    set nOpCount' := if op > 0x60 then nOpCount + 1 else nOpCount
    by_cases hops : nOpCount' > MAX_OPS
    · simp [hops] at h
    · simp only [hops, ↓reduceIte] at h
      cases hev : evalExecOp ops ver script
          { stack := stack, altStack := altStack, ifStack := [], nOpCount := nOpCount',
            pc := pc + len, pbegincodehash := pbegincodehash } op with
      | none => simp [hev] at h
      | some stNext =>
        simp only [hev] at h
        by_cases hstk : stNext.stack.length + stNext.altStack.length > MAX_STACK
        · simp [hstk] at h
        · simp only [hstk, ↓reduceIte, Option.some.injEq] at h
          exact ⟨by omega, stNext, hev, by omega, h.symm⟩

end PQSB.Script
