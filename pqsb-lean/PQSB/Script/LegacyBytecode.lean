/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Exact PQSB-legacy bytecode emitter (byte-for-byte identical to
`qsb2/legacy_four.py:Lock._layout`), the script contexts of its signature checks
(`legCodeScr`, `legCodeV`, `legCodeY` with `legSingleCode` and `legMultisigCode`), and
deterministic layout accessors for the initial stack (`legOrdSig`, `legScalarSig`, `legShortSig`,
`legKeyA`, `legKeyB`, `legScalarIdx`, `legAuxIdx`, `legAuxOpen`, `legAuxPub`).
-/
module

public import PQSB.Script.SegwitBytecode

@[expose] public section

namespace PQSB.Script

/-! ### Parameters and setup conditions -/

/-- The parameters of a four-slot PQSB-legacy lock: the lengths `D i` of the short signatures,
the numbers `t j` of auxiliary entries that slots 1, 2, 3 open, the `K` auxiliary entries
(a commitment `auxCom e` and a dummy signature `dummySig e` each), the four lists of scalar
commitments, and the public key of the co-signature. -/
structure LegacyParams where
  D : Fin 4 → ℕ
  t : Fin 3 → ℕ
  K : ℕ
  Ns : Fin 4 → ℕ
  scalarCom : (i : Fin 4) → Fin (Ns i) → ByteArray
  auxCom : Fin K → ByteArray
  dummySig : Fin K → ByteArray
  pub : ByteArray

/-- The setup conditions on the literals of the script that do not concern the scalars
themselves (`qsb2/legacy_four.py:check_setup` and the widths of `dummy_signatures`): commitments
have 20 bytes and none is a strict-DER signature, dummy signatures have 9 bytes, the pushed items
fit a push, no short-signature length is 20, every list is nonempty, every auxiliary slot opens an
entry, and the list holds the entries of all three slots. -/
structure LegacySetupOK (params : LegacyParams) : Prop where
  scalar_size : ∀ i j, (params.scalarCom i j).size = 20
  scalar_not_der : ∀ i j, parseStrictDER (params.scalarCom i j) = none
  aux_size : ∀ e, (params.auxCom e).size = 20
  aux_not_der : ∀ e, parseStrictDER (params.auxCom e) = none
  dummy_size : ∀ e, (params.dummySig e).size = 9
  pub_size : params.pub.size ≤ MAX_PUSH
  D_le : ∀ i, params.D i ≤ MAX_PUSH
  D_ne : ∀ i, params.D i ≠ 20
  Ns_pos : ∀ i, 1 ≤ params.Ns i
  K_pos : 1 ≤ params.K
  t_pos : ∀ j, 1 ≤ params.t j
  t_le : params.t 0 + params.t 1 + params.t 2 ≤ params.K

namespace LegacyParams

variable (params : LegacyParams)

/-- Dummy signatures consumed before auxiliary slot `m` (slots `0, 1, 2`; `3` is the total). -/
def auxUsed : ℕ → ℕ
  | 0 => 0
  | 1 => params.t 0
  | 2 => params.t 0 + params.t 1
  | _ => params.t 0 + params.t 1 + params.t 2

/-- Scalar commitments in the lists of auxiliary slots `0 .. m`. -/
def scalUpTo : ℕ → ℕ
  | 0 => params.Ns 1
  | 1 => params.Ns 1 + params.Ns 2
  | _ => params.Ns 1 + params.Ns 2 + params.Ns 3

/-- The number of items of the initial stack: `21 + 3 (t₁ + t₂ + t₃)`. -/
def expectedStackLen : ℕ := 21 + 3 * (params.t 0 + params.t 1 + params.t 2)

/-- Items of the pool (auxiliary list, floor, scalar lists) at the entry of auxiliary slot `m`. -/
def poolLen (m : ℕ) : ℕ :=
  (2 * params.K - params.auxUsed m) + 1 + (params.Ns 1 + params.Ns 2 + params.Ns 3 - m) +
    (params.Ns 0 - 1)

/-- Depth of the first intact witness item at the entry of auxiliary slot `m`: the pool and the
`2 + 4 m` fields that the earlier slots left in place lie above it. -/
def zeta (m : ℕ) : ℕ := params.poolLen m + (2 + 4 * m)

/-- The bound of the scalar selector of auxiliary slot `m`: the depth of the last scalar
commitment of its own list. -/
def scalarBound (m : ℕ) : ℕ := (2 * params.K - params.auxUsed m) + params.scalUpTo m - m

end LegacyParams

/-! ### Bytecode segments (matching `qsb2/legacy_four.py:136-211`) -/

/-- The one-byte item pushed between the scalar lists and the auxiliary list. -/
def legFloor : ByteArray := ByteArray.mk #[0x42]

/-- `OP_DEPTH <items> OP_EQUALVERIFY <pub> OP_CHECKSIGVERIFY`. -/
def legHead (params : LegacyParams) : ByteArray :=
  ByteArray.mk #[OP_DEPTH] ++ encodeSmallInt params.expectedStackLen ++
  ByteArray.mk #[OP_EQUALVERIFY] ++ encodePush params.pub ++ ByteArray.mk #[OP_CHECKSIGVERIFY]

/-- Slot 0 before its `OP_CODESEPARATOR`: `(Σ₀, A₀)`, `|T₀| = D₀`, and `(T₀, B₀)`. -/
def legSlot0Before (D0 : ℕ) : ByteArray :=
  encodeSmallInt 3 ++ ByteArray.mk #[OP_PICK, OP_OVER, OP_CHECKSIGVERIFY, OP_OVER, OP_SIZE] ++
  encodeSmallInt D0 ++ ByteArray.mk #[OP_EQUALVERIFY] ++ encodeSmallInt 3 ++
  ByteArray.mk #[OP_PICK, OP_CHECKSIGVERIFY]

/-- Slot 0 after its `OP_CODESEPARATOR`: `(T₀, A₀)` and `(Σ₀, B₀)`; `Σ₀` and `B₀` stay. -/
def legSlot0After : ByteArray :=
  ByteArray.mk #[OP_CHECKSIGVERIFY, OP_2DUP, OP_CHECKSIGVERIFY]

/-- The scalar commitments of list `i`, pushed so that entry `0` is on top. -/
def legPushScalars (params : LegacyParams) (i : Fin 4) : ByteArray :=
  concatBytes ((List.finRange (params.Ns i)).reverse.map fun j => encodePush (params.scalarCom i j))

/-- The auxiliary list: for `e = K-1, …, 0` the dummy signature `J_e`, then its commitment
`C_e`, so that `C_0` is on top. -/
def legPushAux (params : LegacyParams) : ByteArray :=
  concatBytes ((List.finRange params.K).reverse.map fun e =>
    encodePush (params.dummySig e) ++ encodePush (params.auxCom e))

/-- A scalar selector `<a> OP_ROLL <c> OP_MIN OP_ROLL <b> OP_PICK OP_SHA1 OP_EQUALVERIFY`. -/
def legSelectScalar (a c b : ℕ) : ByteArray :=
  encodeSmallInt a ++ ByteArray.mk #[OP_ROLL] ++ encodeSmallInt c ++
  ByteArray.mk #[OP_MIN, OP_ROLL] ++ encodeSmallInt b ++
  ByteArray.mk #[OP_PICK, OP_SHA1, OP_EQUALVERIFY]

/-- The scalar lists, slot 0's selection, the floor, and the auxiliary list. -/
def legPool (params : LegacyParams) : ByteArray :=
  legPushScalars params 0 ++
  legSelectScalar (params.Ns 0 + 2) (params.Ns 0 - 1) (params.Ns 0 + 1) ++
  legPushScalars params 3 ++ legPushScalars params 2 ++ legPushScalars params 1 ++
  encodePush legFloor ++ legPushAux params

/-- The hash opcodes of an auxiliary opening in slots 1, 2, 3 (`OPEN_OPS`). -/
def legOpenOps : Fin 3 → ByteArray
  | 0 => ByteArray.mk #[OP_SHA256, OP_HASH160]
  | 1 => ByteArray.mk #[OP_HASH160]
  | 2 => ByteArray.mk #[OP_RIPEMD160]

/-- Auxiliary selector `k` of slot `j`, with no bound on the index:
`<i> OP_ROLL OP_DUP OP_PICK <o> OP_ROLL <hash> OP_EQUALVERIFY OP_ROLL`. -/
def legAuxSelector (params : LegacyParams) (j : Fin 3) (k : ℕ) : ByteArray :=
  encodeSmallInt (params.zeta j + params.t j - k) ++ ByteArray.mk #[OP_ROLL, OP_DUP, OP_PICK] ++
  encodeSmallInt (params.zeta j + 2 * params.t j - 2 * k + 1) ++ ByteArray.mk #[OP_ROLL] ++
  legOpenOps j ++ ByteArray.mk #[OP_EQUALVERIFY, OP_ROLL]

/-- The `t` fixed fetches of the dummy public keys. -/
def legPubRolls (depth t : ℕ) : ByteArray :=
  concatBytes (List.replicate t (encodeSmallInt depth ++ ByteArray.mk #[OP_ROLL]))

/-- The size check of `T` and the `(t+2)`-of-`(t+2)` `OP_CHECKMULTISIGVERIFY` of slot `j`. -/
def legMultisig (params : LegacyParams) (j : Fin 3) : ByteArray :=
  encodeSmallInt (params.zeta j + params.t j + 3) ++ ByteArray.mk #[OP_PICK, OP_SIZE] ++
  encodeSmallInt (params.D j.succ) ++ ByteArray.mk #[OP_EQUALVERIFY] ++
  encodeSmallInt (params.t j + 2) ++
  encodeSmallInt (params.zeta j + params.t j + 4) ++ ByteArray.mk #[OP_PICK] ++
  legPubRolls (params.zeta j + params.t j + 3) (params.t j) ++
  encodeSmallInt (params.zeta j + params.t j + 4) ++ ByteArray.mk #[OP_PICK] ++
  encodeSmallInt (params.t j + 2) ++ ByteArray.mk #[OP_CHECKMULTISIGVERIFY]

/-- The auxiliary selectors `0 .. t j - 1` of slot `j`. -/
def legAuxSelectors (params : LegacyParams) (j : Fin 3) : ByteArray :=
  concatBytes ((List.range (params.t j)).map (legAuxSelector params j))

/-- The empty item and a copy of the slot's scalar signature, below the collected dummies. -/
def legSlotOpen (params : LegacyParams) (j : Fin 3) : ByteArray :=
  ByteArray.mk #[OP_0] ++ encodeSmallInt (params.zeta j + 3 * params.t j + 3) ++
  ByteArray.mk #[OP_PICK]

/-- Auxiliary slot `j` (slot `j + 1` of the lock): scalar selection, the empty item and a copy
of the scalar signature, `t j` auxiliary selectors, and the multisig. -/
def legSlot (params : LegacyParams) (j : Fin 3) : ByteArray :=
  legSelectScalar (params.zeta j + 3 * params.t j + 4) (params.scalarBound j)
    (params.zeta j + 3 * params.t j + 3) ++
  legSlotOpen params j ++ legAuxSelectors params j ++ legMultisig params j

/-- The deferred checks of slot `j` after their `OP_CODESEPARATOR`: fetch `T, A, Σ, B`, then
check `(Σ, B)` and `(T, A)`; the last check of the script is `OP_CHECKSIG`. -/
def legLateBody (params : LegacyParams) (j : Fin 3) : ByteArray :=
  encodeSmallInt (params.poolLen 3 + 4) ++ ByteArray.mk #[OP_ROLL] ++
  encodeSmallInt (params.poolLen 3 + 4) ++ ByteArray.mk #[OP_ROLL] ++
  encodeSmallInt (params.poolLen 3 + 5) ++ ByteArray.mk #[OP_ROLL] ++
  encodeSmallInt (params.poolLen 3 + 5) ++ ByteArray.mk #[OP_ROLL] ++
  ByteArray.mk #[OP_CHECKSIGVERIFY, if j = 2 then OP_CHECKSIG else OP_CHECKSIGVERIFY]

/-- The deferred checks of slot `j` with their `OP_CODESEPARATOR`. -/
def legLate (params : LegacyParams) (j : Fin 3) : ByteArray :=
  ByteArray.mk #[OP_CODESEPARATOR] ++ legLateBody params j

/-- The script up to and including slot 0's `OP_CODESEPARATOR`. -/
def legPreV (params : LegacyParams) : ByteArray :=
  legHead params ++ legSlot0Before (params.D 0) ++ ByteArray.mk #[OP_CODESEPARATOR]

/-- The script from slot 0's last two checks through the three multisigs. -/
def legMid (params : LegacyParams) : ByteArray :=
  legSlot0After ++ legPool params ++ legSlot params 0 ++ legSlot params 1 ++ legSlot params 2

/-! ### Script contexts of the signature checks -/

/-- `Y_j`: the script after the `OP_CODESEPARATOR` of slot `j`'s deferred checks. -/
def legCodeY (params : LegacyParams) : Fin 3 → ByteArray
  | 0 => legLateBody params 0 ++ (legLate params 1 ++ legLate params 2)
  | 1 => legLateBody params 1 ++ legLate params 2
  | 2 => legLateBody params 2

/-- `V`: the script after slot 0's `OP_CODESEPARATOR`. -/
def legCodeV (params : LegacyParams) : ByteArray :=
  legMid params ++ (legLate params 0 ++ (legLate params 1 ++ legLate params 2))

/-- Exact PQSB-legacy locking script (byte-for-byte `qsb2/legacy_four.py:Lock._layout`). -/
def legacyFourScript (params : LegacyParams) : ByteArray :=
  legPreV params ++ legCodeV params

/-- `Scr`: the whole script. -/
def legCodeScr (params : LegacyParams) : ByteArray := legacyFourScript params

/-- The script code of an individual `OP_CHECKSIG[VERIFY]` in context `baseCode`: the check's
own signature is deleted, then the separators. -/
def legSingleCode (baseCode sig : ByteArray) : ByteArray :=
  stripSeparators (findAndDelete baseCode sig)

/-- The script code of an `OP_CHECKMULTISIGVERIFY` in context `baseCode`: all its signature
arguments are deleted, top first, then the separators. -/
def legMultisigCode (baseCode : ByteArray) (sigs : List ByteArray) : ByteArray :=
  stripSeparators (sigs.foldl findAndDelete baseCode)

/-- The hash that slot `j` applies to an auxiliary opening (`Open_{j+1}`). -/
def legAuxHash (ops : CryptoOps) : Fin 3 → ByteArray → ByteArray
  | 0, u => ops.hash160 (ops.sha256 u)
  | 1, u => ops.hash160 u
  | 2, u => ops.ripemd160 u

/-- Byte offset of `V` in the script. -/
def legOffsetV (params : LegacyParams) : ℕ := (legPreV params).size

/-- Byte offset of `Y_j` in the script. -/
def legOffsetY (params : LegacyParams) : Fin 3 → ℕ
  | 0 => (legPreV params).size + (legMid params).size + 1
  | 1 => (legPreV params).size + (legMid params).size + (legLate params 0).size + 1
  | 2 => (legPreV params).size + (legMid params).size + (legLate params 0).size +
      (legLate params 1).size + 1

theorem legacyFourScript_extract_zero (params : LegacyParams) :
    (legacyFourScript params).extract 0 (legacyFourScript params).size = legCodeScr params :=
  byteArray_extract_full _

theorem legacyFourScript_extract_V (params : LegacyParams) :
    (legacyFourScript params).extract (legOffsetV params) (legacyFourScript params).size =
      legCodeV params :=
  byteArray_extract_suffix_append _ _

theorem legLate_size (params : LegacyParams) (j : Fin 3) :
    (legLate params j).size = 1 + (legLateBody params j).size := by
  unfold legLate
  rw [ByteArray.size_append]
  rfl

theorem legacyFourScript_extract_Y (params : LegacyParams) (j : Fin 3) :
    (legacyFourScript params).extract (legOffsetY params j) (legacyFourScript params).size =
      legCodeY params j := by
  have hsep : (ByteArray.mk #[OP_CODESEPARATOR]).size = 1 := rfl
  have key : ∀ (pre suf : ByteArray), legacyFourScript params = pre ++ suf →
      legOffsetY params j = pre.size → legCodeY params j = suf →
      (legacyFourScript params).extract (legOffsetY params j) (legacyFourScript params).size =
        legCodeY params j := by
    intro pre suf h1 h2 h3
    rw [h1, h2, h3]
    exact byteArray_extract_suffix_append _ _
  fin_cases j
  · refine key (legPreV params ++ legMid params ++ ByteArray.mk #[OP_CODESEPARATOR])
      (legLateBody params 0 ++ (legLate params 1 ++ legLate params 2)) ?_ ?_ rfl
    · unfold legacyFourScript legCodeV legLate
      apply byteArray_eq_of_data_eq
      simp
    · simp only [ByteArray.size_append, hsep]
      rfl
  · refine key (legPreV params ++ legMid params ++ legLate params 0 ++
        ByteArray.mk #[OP_CODESEPARATOR])
      (legLateBody params 1 ++ legLate params 2) ?_ ?_ rfl
    · unfold legacyFourScript legCodeV
      conv_lhs => rw [show legLate params 1 = ByteArray.mk #[OP_CODESEPARATOR] ++
        legLateBody params 1 from rfl]
      apply byteArray_eq_of_data_eq
      simp
    · simp only [ByteArray.size_append, hsep]
      rfl
  · refine key (legPreV params ++ legMid params ++ legLate params 0 ++ legLate params 1 ++
        ByteArray.mk #[OP_CODESEPARATOR])
      (legLateBody params 2) ?_ ?_ rfl
    · unfold legacyFourScript legCodeV
      conv_lhs => rw [show legLate params 2 = ByteArray.mk #[OP_CODESEPARATOR] ++
        legLateBody params 2 from rfl]
      apply byteArray_eq_of_data_eq
      simp
    · simp only [ByteArray.size_append, hsep]
      rfl

/-! ### Deterministic layout accessors (top-first `initStack : List ByteArray`)

The initial stack, top first: the co-signature, `A₀, T₀, B₀, Σ₀` and slot 0's scalar index, then
for each auxiliary slot `j = 0, 1, 2` its `t j` list indices, `t j` openings and `t j` dummy keys
(each run with entry `t j - 1` on top), `B, A, T, Σ`, and its scalar index
(`qsb2/legacy_four.py:witness_labels`, read from the end). -/

/-- Index in the initial stack of the first item of auxiliary slot `j`'s group. -/
def legGroupStart (params : LegacyParams) (j : ℕ) : ℕ := 6 + 5 * j + 3 * params.auxUsed j

/-- The co-signature, on top of the initial stack. -/
def legOrdSig (initStack : List ByteArray) : ByteArray :=
  initStack.getD 0 ByteArray.empty

/-- Index in the initial stack of slot `i`'s scalar signature `Σ_i`. -/
def legScalarSigPos (params : LegacyParams) (i : Fin 4) : ℕ :=
  Fin.cases 4 (fun j : Fin 3 => legGroupStart params j + 3 * params.t j + 3) i

/-- The scalar signature `Σ_i` of slot `i`. -/
def legScalarSig (params : LegacyParams) (initStack : List ByteArray) (i : Fin 4) : ByteArray :=
  initStack.getD (legScalarSigPos params i) ByteArray.empty

/-- The short signature `T_i` of slot `i`. -/
def legShortSig (params : LegacyParams) (initStack : List ByteArray) (i : Fin 4) : ByteArray :=
  initStack.getD (Fin.cases 2 (fun j : Fin 3 => legGroupStart params j + 3 * params.t j + 2) i)
    ByteArray.empty

/-- The public key `A_i` of slot `i`. -/
def legKeyA (params : LegacyParams) (initStack : List ByteArray) (i : Fin 4) : ByteArray :=
  initStack.getD (Fin.cases 1 (fun j : Fin 3 => legGroupStart params j + 3 * params.t j + 1) i)
    ByteArray.empty

/-- The public key `B_i` of slot `i`. -/
def legKeyB (params : LegacyParams) (initStack : List ByteArray) (i : Fin 4) : ByteArray :=
  initStack.getD (Fin.cases 3 (fun j : Fin 3 => legGroupStart params j + 3 * params.t j) i)
    ByteArray.empty

/-- The scalar-selector index of slot `i`. -/
def legScalarIdx (params : LegacyParams) (initStack : List ByteArray) (i : Fin 4) : ByteArray :=
  initStack.getD (Fin.cases 5 (fun j : Fin 3 => legGroupStart params j + 3 * params.t j + 4) i)
    ByteArray.empty

/-- The list index of auxiliary selector `m` of slot `j`. -/
def legAuxIdx (params : LegacyParams) (initStack : List ByteArray) (j : Fin 3)
    (m : Fin (params.t j)) : ByteArray :=
  initStack.getD (legGroupStart params j + (params.t j - 1 - m)) ByteArray.empty

/-- The opening supplied to auxiliary selector `m` of slot `j`. -/
def legAuxOpen (params : LegacyParams) (initStack : List ByteArray) (j : Fin 3)
    (m : Fin (params.t j)) : ByteArray :=
  initStack.getD (legGroupStart params j + params.t j + (params.t j - 1 - m)) ByteArray.empty

/-- The public key under which the dummy signature of selector `m` of slot `j` is checked. -/
def legAuxPub (params : LegacyParams) (initStack : List ByteArray) (j : Fin 3)
    (m : Fin (params.t j)) : ByteArray :=
  initStack.getD (legGroupStart params j + 2 * params.t j + (params.t j - 1 - m)) ByteArray.empty

/-- The signature arguments of slot `j`'s multisig, top first, for the selected auxiliary
entries `es`: `T`, the dummy signatures of selectors `t j - 1, …, 0`, and `Σ`. -/
def legMultisigSigList (params : LegacyParams) (initStack : List ByteArray) (j : Fin 3)
    (es : Fin (params.t j) → Fin params.K) : List ByteArray :=
  legShortSig params initStack j.succ ::
    ((List.finRange (params.t j)).reverse.map fun m => params.dummySig (es m)) ++
    [legScalarSig params initStack j.succ]

end PQSB.Script
