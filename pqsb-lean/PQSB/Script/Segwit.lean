/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Soundness of the PQSB-segwit script (paper Appendix `app:script`, "Selection and opening
checks") over the consensus semantics of `PQSB.Script.Core` and the exact bytecode of
`PQSB.Script.SegwitBytecode`.

Main results:

* `segwit_accept_witness_len`, `segwit_accept_extract`: a witness on which the interpreter
  accepts the script has `1 + 5h + p` items and carries a selection with the properties
  `SegwitExtracted`. The only hypothesis on the primitives is `CryptoSpec`.
* `segwit_accept_relaxed`, `segwit_accept_event_subset`, `segwit_accept_prob`: with the binding
  of the commitments as the hypothesis `SegwitOpeningBound`, the selection is an arrangement
  that satisfies the relaxed predicate at every position, so the accepted digest vectors lie in
  the event that `PQSB.relaxed_alpha_pinned_prob` bounds.
* `toy_segwit_accept`, `toy_segwit_nonvacuous`: an accepted spend with `N = 5`, `h = 2`,
  `p = 1` on the default toy primitives, which satisfies all these hypotheses at once.
-/
module

public import PQSB.Script.SegwitBytecode
public import PQSB.Script.ToyOracle
public import PQSB.Pins
public import PQSB.PinsAlpha

@[expose] public section

namespace PQSB.Script

variable {ops : CryptoOps} {ver : SigVersion} {script : ByteArray}

/-! ### Machine states and single instructions -/

/-- A machine state with empty alt stack and no open conditional. -/
abbrev mkSt (S : Stack) (n pc pb : ℕ) : ExecState :=
  { stack := S, altStack := [], ifStack := [], nOpCount := n, pc := pc, pbegincodehash := pb }

/-- The parsed instruction of a one-byte opcode that is not a push. -/
abbrev opItem (op : UInt8) : ScriptItem := { opcode := op, pushData := none, rawLen := 1 }

/-- One counted opcode (`op > 0x60`) on a state `mkSt S n pc pb`: the opcode count rises by one,
`evalExecOp` runs with the program counter after the opcode, and the stack limit is checked. -/
theorem evalStep_op_iff {S : Stack} {n pc pb : ℕ} {op : UInt8} {st' : ExecState}
    (hop : 0x60 < op) (hnd : isDisabledOpcode op = false)
    (hnv : (op == OP_VERIF || op == OP_VERNOTIF) = false) :
    evalStep ops ver script (mkSt S n pc pb) (opItem op) = some st' ↔
      n + 1 ≤ MAX_OPS ∧ ∃ stN,
        evalExecOp ops ver script (mkSt S (n + 1) (pc + 1) pb) op = some stN ∧
        stN.stack.length + stN.altStack.length ≤ MAX_STACK ∧ st' = { stN with pc := pc + 1 } := by
  have hgt : op > 0x60 := hop
  constructor
  · intro h
    have h' := evalStep_nonpush (st := mkSt S n pc pb) rfl hnd hnv h
    simp only [hgt, ↓reduceIte] at h'
    exact h'
  · rintro ⟨hn, stN, hev, hlen, rfl⟩
    have hn' : ¬ (n + 1 > MAX_OPS) := by omega
    have hlen' : ¬ (stN.stack.length + stN.altStack.length > MAX_STACK) := by omega
    simp [evalStep, evalStepCore, bind, Option.bind, ExecState.fExec, hgt, hnd, hnv, hn', hev, hlen']

theorem step_pick_iff {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    evalStep ops ver script (mkSt S n pc pb) (opItem OP_PICK) = some st' ↔
      ∃ y R, ∃ (d : ℕ), ∃ x, S = y :: R ∧ decodeNum y = some (d : ℤ) ∧ R[d]? = some x ∧
        n + 1 ≤ MAX_OPS ∧ R.length + 1 ≤ MAX_STACK ∧ st' = mkSt (x :: R) (n + 1) (pc + 1) pb := by
  rw [evalStep_op_iff (by decide) (by decide) (by decide)]
  have hex : evalExecOp ops ver script (mkSt S (n + 1) (pc + 1) pb) OP_PICK =
      match S with
      | [] => none
      | nBytes :: rest => (decodeNum nBytes).bind fun m =>
        if h : 0 ≤ m ∧ m < (rest.length : Int) then
          some (mkSt (rest[m.toNat]'(by omega) :: rest) (n + 1) (pc + 1) pb)
        else none := rfl
  rw [hex]
  constructor
  · rintro ⟨hn, stN, hev, hlen, rfl⟩
    rcases S with _ | ⟨y, R⟩
    · simp at hev
    · simp only [Option.bind_eq_some_iff] at hev
      obtain ⟨m, hm, hev⟩ := hev
      split_ifs at hev with hr
      cases hev
      refine ⟨y, R, m.toNat, R[m.toNat]'(by omega), rfl, ?_, ?_, hn, ?_, rfl⟩
      · rw [hm, Int.toNat_of_nonneg hr.1]
      · exact List.getElem?_eq_getElem _
      · simpa using hlen
  · rintro ⟨y, R, d, x, rfl, hd, hx, hn, hlen, rfl⟩
    obtain ⟨hdlt, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    refine ⟨hn, mkSt (R[d] :: R) (n + 1) (pc + 1) pb, ?_, ?_, rfl⟩
    · simp [hd, hdlt]
    · simp only [List.length_cons, List.length_nil] at hlen ⊢; omega

theorem step_over_iff {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    evalStep ops ver script (mkSt S n pc pb) (opItem OP_OVER) = some st' ↔
      ∃ x0 x1 R, S = x0 :: x1 :: R ∧ n + 1 ≤ MAX_OPS ∧ R.length + 3 ≤ MAX_STACK ∧
        st' = mkSt (x1 :: x0 :: x1 :: R) (n + 1) (pc + 1) pb := by
  rw [evalStep_op_iff (by decide) (by decide) (by decide)]
  have hex : evalExecOp ops ver script (mkSt S (n + 1) (pc + 1) pb) OP_OVER =
      match S with
      | x0 :: x1 :: rest => some (mkSt (x1 :: x0 :: x1 :: rest) (n + 1) (pc + 1) pb)
      | _ => none := rfl
  rw [hex]
  constructor
  · rintro ⟨hn, stN, hev, hlen, rfl⟩
    rcases S with _ | ⟨x0, _ | ⟨x1, R⟩⟩ <;> simp at hev
    subst hev
    exact ⟨x0, x1, R, rfl, hn, by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩
  · rintro ⟨x0, x1, R, rfl, hn, hlen, rfl⟩
    exact ⟨hn, mkSt (x1 :: x0 :: x1 :: R) (n + 1) (pc + 1) pb, rfl,
      by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩

theorem step_roll_iff {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    evalStep ops ver script (mkSt S n pc pb) (opItem OP_ROLL) = some st' ↔
      ∃ y R, ∃ (d : ℕ), ∃ x, S = y :: R ∧ decodeNum y = some (d : ℤ) ∧ R[d]? = some x ∧
        n + 1 ≤ MAX_OPS ∧ R.length ≤ MAX_STACK ∧
        st' = mkSt (x :: R.eraseIdx d) (n + 1) (pc + 1) pb := by
  rw [evalStep_op_iff (by decide) (by decide) (by decide)]
  have hex : evalExecOp ops ver script (mkSt S (n + 1) (pc + 1) pb) OP_ROLL =
      match S with
      | [] => none
      | nBytes :: rest => (decodeNum nBytes).bind fun m =>
        if h : 0 ≤ m ∧ m < (rest.length : Int) then
          some (mkSt (rest[m.toNat]'(by omega) :: rest.eraseIdx m.toNat) (n + 1) (pc + 1) pb)
        else none := rfl
  rw [hex]
  constructor
  · rintro ⟨hn, stN, hev, hlen, rfl⟩
    rcases S with _ | ⟨y, R⟩
    · simp at hev
    · simp only [Option.bind_eq_some_iff] at hev
      obtain ⟨m, hm, hev⟩ := hev
      split_ifs at hev with hr
      cases hev
      have hlt : m.toNat < R.length := by omega
      refine ⟨y, R, m.toNat, R[m.toNat]'hlt, rfl, ?_, ?_, hn, ?_, rfl⟩
      · rw [hm, Int.toNat_of_nonneg hr.1]
      · exact List.getElem?_eq_getElem _
      · simp only [List.length_cons, List.length_nil, List.length_eraseIdx, hlt, ↓reduceIte] at hlen
        omega
  · rintro ⟨y, R, d, x, rfl, hd, hx, hn, hlen, rfl⟩
    obtain ⟨hdlt, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    refine ⟨hn, mkSt (R[d] :: R.eraseIdx d) (n + 1) (pc + 1) pb, ?_, ?_, rfl⟩
    · simp [hd, hdlt]
    · simp only [List.length_cons, List.length_nil, List.length_eraseIdx, hdlt, ↓reduceIte]
      omega

theorem step_hash160_iff {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    evalStep ops ver script (mkSt S n pc pb) (opItem OP_HASH160) = some st' ↔
      ∃ x R, S = x :: R ∧ n + 1 ≤ MAX_OPS ∧ R.length + 1 ≤ MAX_STACK ∧
        st' = mkSt (ops.hash160 x :: R) (n + 1) (pc + 1) pb := by
  rw [evalStep_op_iff (by decide) (by decide) (by decide)]
  have hex : evalExecOp ops ver script (mkSt S (n + 1) (pc + 1) pb) OP_HASH160 =
      match S with
      | x :: rest => some (mkSt (ops.hash160 x :: rest) (n + 1) (pc + 1) pb)
      | _ => none := rfl
  rw [hex]
  constructor
  · rintro ⟨hn, stN, hev, hlen, rfl⟩
    rcases S with _ | ⟨x, R⟩ <;> simp at hev
    subst hev
    exact ⟨x, R, rfl, hn, by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩
  · rintro ⟨x, R, rfl, hn, hlen, rfl⟩
    exact ⟨hn, mkSt (ops.hash160 x :: R) (n + 1) (pc + 1) pb, rfl,
      by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩

theorem step_ripemd160_iff {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    evalStep ops ver script (mkSt S n pc pb) (opItem OP_RIPEMD160) = some st' ↔
      ∃ x R, S = x :: R ∧ n + 1 ≤ MAX_OPS ∧ R.length + 1 ≤ MAX_STACK ∧
        st' = mkSt (ops.ripemd160 x :: R) (n + 1) (pc + 1) pb := by
  rw [evalStep_op_iff (by decide) (by decide) (by decide)]
  have hex : evalExecOp ops ver script (mkSt S (n + 1) (pc + 1) pb) OP_RIPEMD160 =
      match S with
      | x :: rest => some (mkSt (ops.ripemd160 x :: rest) (n + 1) (pc + 1) pb)
      | _ => none := rfl
  rw [hex]
  constructor
  · rintro ⟨hn, stN, hev, hlen, rfl⟩
    rcases S with _ | ⟨x, R⟩ <;> simp at hev
    subst hev
    exact ⟨x, R, rfl, hn, by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩
  · rintro ⟨x, R, rfl, hn, hlen, rfl⟩
    exact ⟨hn, mkSt (ops.ripemd160 x :: R) (n + 1) (pc + 1) pb, rfl,
      by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩

theorem step_equalverify_iff {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    evalStep ops ver script (mkSt S n pc pb) (opItem OP_EQUALVERIFY) = some st' ↔
      ∃ x0 x1 R, S = x0 :: x1 :: R ∧ x0 = x1 ∧ n + 1 ≤ MAX_OPS ∧ R.length ≤ MAX_STACK ∧
        st' = mkSt R (n + 1) (pc + 1) pb := by
  rw [evalStep_op_iff (by decide) (by decide) (by decide)]
  have hex : evalExecOp ops ver script (mkSt S (n + 1) (pc + 1) pb) OP_EQUALVERIFY =
      match S with
      | x0 :: x1 :: rest => if x0 == x1 then some (mkSt rest (n + 1) (pc + 1) pb) else none
      | _ => none := rfl
  rw [hex]
  constructor
  · rintro ⟨hn, stN, hev, hlen, rfl⟩
    rcases S with _ | ⟨x0, _ | ⟨x1, R⟩⟩ <;> simp at hev
    obtain ⟨heq, rfl⟩ := hev
    exact ⟨x0, x1, R, rfl, heq, hn, by simpa using hlen, rfl⟩
  · rintro ⟨x0, x1, R, rfl, rfl, hn, hlen, rfl⟩
    exact ⟨hn, mkSt R (n + 1) (pc + 1) pb, by simp, by simpa using hlen, rfl⟩

theorem step_add_iff {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    evalStep ops ver script (mkSt S n pc pb) (opItem OP_ADD) = some st' ↔
      ∃ x0 x1 R a b, S = x0 :: x1 :: R ∧ decodeNum x0 = some a ∧ decodeNum x1 = some b ∧
        n + 1 ≤ MAX_OPS ∧ R.length + 1 ≤ MAX_STACK ∧
        st' = mkSt (encodeNum (b + a) :: R) (n + 1) (pc + 1) pb := by
  rw [evalStep_op_iff (by decide) (by decide) (by decide)]
  have hex : evalExecOp ops ver script (mkSt S (n + 1) (pc + 1) pb) OP_ADD =
      match S with
      | x0 :: x1 :: rest => (decodeNum x0).bind fun bn2 => (decodeNum x1).bind fun bn1 =>
          some (mkSt (encodeNum (bn1 + bn2) :: rest) (n + 1) (pc + 1) pb)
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
    exact ⟨hn, mkSt (encodeNum (b + a) :: R) (n + 1) (pc + 1) pb, by simp [ha, hb],
      by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩

theorem step_2drop_iff {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    evalStep ops ver script (mkSt S n pc pb) (opItem OP_2DROP) = some st' ↔
      ∃ x0 x1 R, S = x0 :: x1 :: R ∧ n + 1 ≤ MAX_OPS ∧ R.length ≤ MAX_STACK ∧
        st' = mkSt R (n + 1) (pc + 1) pb := by
  rw [evalStep_op_iff (by decide) (by decide) (by decide)]
  have hex : evalExecOp ops ver script (mkSt S (n + 1) (pc + 1) pb) OP_2DROP =
      match S with
      | _ :: _ :: rest => some (mkSt rest (n + 1) (pc + 1) pb)
      | _ => none := rfl
  rw [hex]
  constructor
  · rintro ⟨hn, stN, hev, hlen, rfl⟩
    rcases S with _ | ⟨x0, _ | ⟨x1, R⟩⟩ <;> simp at hev
    subst hev
    exact ⟨x0, x1, R, rfl, hn, by simpa using hlen, rfl⟩
  · rintro ⟨x0, x1, R, rfl, hn, hlen, rfl⟩
    exact ⟨hn, mkSt R (n + 1) (pc + 1) pb, rfl, by simpa using hlen, rfl⟩

theorem step_drop_iff {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    evalStep ops ver script (mkSt S n pc pb) (opItem OP_DROP) = some st' ↔
      ∃ x R, S = x :: R ∧ n + 1 ≤ MAX_OPS ∧ R.length ≤ MAX_STACK ∧
        st' = mkSt R (n + 1) (pc + 1) pb := by
  rw [evalStep_op_iff (by decide) (by decide) (by decide)]
  have hex : evalExecOp ops ver script (mkSt S (n + 1) (pc + 1) pb) OP_DROP =
      match S with
      | _ :: rest => some (mkSt rest (n + 1) (pc + 1) pb)
      | _ => none := rfl
  rw [hex]
  constructor
  · rintro ⟨hn, stN, hev, hlen, rfl⟩
    rcases S with _ | ⟨x, R⟩ <;> simp at hev
    subst hev
    exact ⟨x, R, rfl, hn, by simpa using hlen, rfl⟩
  · rintro ⟨x, R, rfl, hn, hlen, rfl⟩
    exact ⟨hn, mkSt R (n + 1) (pc + 1) pb, rfl, by simpa using hlen, rfl⟩

theorem step_size_iff {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    evalStep ops ver script (mkSt S n pc pb) (opItem OP_SIZE) = some st' ↔
      ∃ x R, S = x :: R ∧ n + 1 ≤ MAX_OPS ∧ R.length + 2 ≤ MAX_STACK ∧
        st' = mkSt (encodeNum (x.size : ℤ) :: x :: R) (n + 1) (pc + 1) pb := by
  rw [evalStep_op_iff (by decide) (by decide) (by decide)]
  have hex : evalExecOp ops ver script (mkSt S (n + 1) (pc + 1) pb) OP_SIZE =
      match S with
      | [] => none
      | x :: rest => some (mkSt (encodeNum (x.size : ℤ) :: x :: rest) (n + 1) (pc + 1) pb) := rfl
  rw [hex]
  constructor
  · rintro ⟨hn, stN, hev, hlen, rfl⟩
    rcases S with _ | ⟨x, R⟩ <;> simp at hev
    subst hev
    exact ⟨x, R, rfl, hn, by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩
  · rintro ⟨x, R, rfl, hn, hlen, rfl⟩
    exact ⟨hn, mkSt (encodeNum (x.size : ℤ) :: x :: R) (n + 1) (pc + 1) pb, rfl,
      by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩

theorem step_codesep_iff {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    evalStep ops ver script (mkSt S n pc pb) (opItem OP_CODESEPARATOR) = some st' ↔
      n + 1 ≤ MAX_OPS ∧ S.length ≤ MAX_STACK ∧ st' = mkSt S (n + 1) (pc + 1) (pc + 1) := by
  rw [evalStep_op_iff (by decide) (by decide) (by decide)]
  have hex : evalExecOp ops ver script (mkSt S (n + 1) (pc + 1) pb) OP_CODESEPARATOR =
      some (mkSt S (n + 1) (pc + 1) (pc + 1)) := rfl
  rw [hex]
  constructor
  · rintro ⟨hn, stN, hev, hlen, rfl⟩
    cases hev
    exact ⟨hn, by simpa using hlen, rfl⟩
  · rintro ⟨hn, hlen, rfl⟩
    exact ⟨hn, mkSt S (n + 1) (pc + 1) (pc + 1), rfl, by simpa using hlen, rfl⟩

theorem step_checksigverify_iff {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    evalStep ops ver script (mkSt S n pc pb) (opItem OP_CHECKSIGVERIFY) = some st' ↔
      ∃ pub sig R, S = pub :: sig :: R ∧
        checkSig ops ver (singleSigScriptCode ver script pb sig) sig pub = some true ∧
        n + 1 ≤ MAX_OPS ∧ R.length ≤ MAX_STACK ∧ st' = mkSt R (n + 1) (pc + 1) pb := by
  rw [evalStep_op_iff (by decide) (by decide) (by decide)]
  have hex : evalExecOp ops ver script (mkSt S (n + 1) (pc + 1) pb) OP_CHECKSIGVERIFY =
      match S with
      | pub :: sig :: rest =>
        (checkSig ops ver (singleSigScriptCode ver script pb sig) sig pub).bind fun ok =>
          if ok then some (mkSt rest (n + 1) (pc + 1) pb) else none
      | _ => none := rfl
  rw [hex]
  constructor
  · rintro ⟨hn, stN, hev, hlen, rfl⟩
    rcases S with _ | ⟨pub, _ | ⟨sig, R⟩⟩
    · simp at hev
    · simp at hev
    simp only [Option.bind_eq_some_iff] at hev
    obtain ⟨ok, hok, hev⟩ := hev
    cases ok
    · simp at hev
    simp only [↓reduceIte, Option.some.injEq] at hev
    subst hev
    exact ⟨pub, sig, R, rfl, hok, hn, by simpa using hlen, rfl⟩
  · rintro ⟨pub, sig, R, rfl, hok, hn, hlen, rfl⟩
    exact ⟨hn, mkSt R (n + 1) (pc + 1) pb, by simp [hok], by simpa using hlen, rfl⟩

theorem step_checksig_iff {S : Stack} {n pc pb : ℕ} {st' : ExecState} :
    evalStep ops ver script (mkSt S n pc pb) (opItem OP_CHECKSIG) = some st' ↔
      ∃ pub sig R ok, S = pub :: sig :: R ∧
        checkSig ops ver (singleSigScriptCode ver script pb sig) sig pub = some ok ∧
        n + 1 ≤ MAX_OPS ∧ R.length + 1 ≤ MAX_STACK ∧
        st' = mkSt (boolBytes ok :: R) (n + 1) (pc + 1) pb := by
  rw [evalStep_op_iff (by decide) (by decide) (by decide)]
  have hex : evalExecOp ops ver script (mkSt S (n + 1) (pc + 1) pb) OP_CHECKSIG =
      match S with
      | pub :: sig :: rest =>
        (checkSig ops ver (singleSigScriptCode ver script pb sig) sig pub).bind fun ok =>
          some (mkSt (boolBytes ok :: rest) (n + 1) (pc + 1) pb)
      | _ => none := rfl
  rw [hex]
  constructor
  · rintro ⟨hn, stN, hev, hlen, rfl⟩
    rcases S with _ | ⟨pub, _ | ⟨sig, R⟩⟩
    · simp at hev
    · simp at hev
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at hev
    obtain ⟨ok, hok, rfl⟩ := hev
    exact ⟨pub, sig, R, ok, rfl, hok, hn,
      by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩
  · rintro ⟨pub, sig, R, ok, rfl, hok, hn, hlen, rfl⟩
    exact ⟨hn, mkSt (boolBytes ok :: R) (n + 1) (pc + 1) pb, by simp [hok],
      by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩

/-- A data push (`op ≤ 0x4e`): no opcode is counted, and the item must fit the push limit. -/
theorem step_push_iff {S : Stack} {n pc pb : ℕ} {st' : ExecState} {op : UInt8} (hop : op ≤ 0x4e)
    {data : ByteArray} {len : ℕ} :
    evalStep ops ver script (mkSt S n pc pb) { opcode := op, pushData := some data, rawLen := len }
        = some st' ↔
      data.size ≤ MAX_PUSH ∧ n ≤ MAX_OPS ∧ S.length + 1 ≤ MAX_STACK ∧
        st' = mkSt (data :: S) n (pc + len) pb := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4⟩ := evalStep_push (st := mkSt S n pc pb) rfl hop h
    exact ⟨h1, h2, by simpa using h3, h4⟩
  · rintro ⟨h1, h2, h3, rfl⟩
    have hnotgt : ¬ (op > 0x60) := by
      have : op.toNat ≤ 0x4e := hop
      change ¬ (0x60 < op.toNat); omega
    have hnotdis : isDisabledOpcode op = false := by
      have hall : ∀ x : UInt8, x ≤ 0x4e → isDisabledOpcode x = false := by decide
      exact hall op hop
    have hnotver : (op == OP_VERIF || op == OP_VERNOTIF) = false := by
      have hall : ∀ x : UInt8, x ≤ 0x4e → (x == OP_VERIF || x == OP_VERNOTIF) = false := by decide
      exact hall op hop
    have h1' : ¬ (data.size > MAX_PUSH) := by omega
    have h2' : ¬ (n > MAX_OPS) := by omega
    have h3' : ¬ (MAX_STACK < S.length + 1) := by omega
    simp [evalStep, evalStepCore, bind, Option.bind, ExecState.fExec, hnotgt, hnotdis, hnotver,
      h1', h2', h3']

/-! ### Small-integer pushes -/

/-- The single parsed instruction of `encodeSmallInt v`. -/
def numItem (v : ℕ) : ScriptItem :=
  match parseScript (encodeSmallInt v) with
  | some [item] => item
  | _ => opItem OP_NOP

theorem parse_num {v : ℕ} (hv : v < 2 ^ 31) :
    parseScript (encodeSmallInt v) = some [numItem v] := by
  obtain ⟨item, hp, -⟩ := parseScript_encodeSmallInt hv
  simp [numItem, hp]

theorem numItem_eq_of_parse {v : ℕ} {item : ScriptItem}
    (hp : parseScript (encodeSmallInt v) = some [item]) : numItem v = item := by
  simp [numItem, hp]

/-- Pushing a small integer `v`: the stack gains `encodeNum v`, and no opcode is counted. -/
theorem step_num_iff {S : Stack} {n pc pb : ℕ} {st' : ExecState} {v : ℕ} (hv : v < 2 ^ 31) :
    evalStep ops ver script (mkSt S n pc pb) (numItem v) = some st' ↔
      n ≤ MAX_OPS ∧ S.length + 1 ≤ MAX_STACK ∧
        st' = mkSt (encodeNum (v : ℤ) :: S) n (pc + (encodeSmallInt v).size) pb := by
  constructor
  · intro h
    by_cases h0 : v = 0
    · subst h0
      have hp : parseScript (encodeSmallInt 0) =
          some [{ opcode := OP_0, pushData := some ByteArray.empty, rawLen := 1 }] := by decide
      rw [numItem_eq_of_parse hp, step_push_iff (by decide)] at h
      obtain ⟨-, h2, h3, rfl⟩ := h
      exact ⟨h2, h3, rfl⟩
    · by_cases h16 : v ≤ 16
      · have henc : encodeSmallInt v = ByteArray.mk #[UInt8.ofNat (0x50 + v)] := by
          simp [encodeSmallInt, h0, h16]
        set op := UInt8.ofNat (0x50 + v) with hop_def
        have hop_lo : 0x4f ≤ op := by
          change 79 ≤ (UInt8.ofNat (80 + v)).toNat; simp; omega
        have hop_hi : op ≤ 0x60 := by
          change (UInt8.ofNat (80 + v)).toNat ≤ 96; simp; omega
        have hp : parseScript (encodeSmallInt v) = some [opItem op] := by
          rw [henc]; exact parseScript_single_nonpush hop_lo
        rw [numItem_eq_of_parse hp] at h
        have hnotgt : ¬ (op > 0x60) := by
          have : op.toNat ≤ 96 := hop_hi; change ¬ (96 < op.toNat); omega
        have hnotdis : isDisabledOpcode op = false := by
          have hall : ∀ x : UInt8, x ≤ 0x60 → isDisabledOpcode x = false := by decide
          exact hall op hop_hi
        have hnotver : (op == OP_VERIF || op == OP_VERNOTIF) = false := by
          have hall : ∀ x : UInt8, x ≤ 0x60 → (x == OP_VERIF || x == OP_VERNOTIF) = false := by
            decide
          exact hall op hop_hi
        have h' := evalStep_nonpush (st := mkSt S n pc pb) rfl hnotdis hnotver h
        simp only [hnotgt, ↓reduceIte] at h'
        obtain ⟨hn, stN, hev, hlen, rfl⟩ := h'
        have hbyte : encodeNum (v : Int) = ByteArray.mk #[UInt8.ofNat v] :=
          encodeNum_of_pos_lt_128 (by omega) (by omega)
        have hop_eval : evalExecOp ops ver script (mkSt S n (pc + 1) pb) op =
            some (mkSt (ByteArray.mk #[UInt8.ofNat v] :: S) n (pc + 1) pb) := by
          have hcases : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨
              v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 ∨ v = 15 ∨ v = 16 := by omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        rw [hop_eval] at hev
        cases hev
        have hsz : (encodeSmallInt v).size = 1 := by rw [henc]; rfl
        rw [hbyte, hsz]
        exact ⟨hn, by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega, rfl⟩
      · have henc : encodeSmallInt v = encodePush (encodeNum (v : Int)) := by
          simp [encodeSmallInt, h0, h16]
        have hsz4 : (encodeNum (v : Int)).size ≤ 4 := encodeNum_size_le_four_nat hv
        obtain ⟨op, hop, hp⟩ := parseScript_encodePush
          (b := encodeNum (v : Int)) (by unfold MAX_PUSH; omega)
        rw [← henc] at hp
        rw [numItem_eq_of_parse hp, step_push_iff hop] at h
        obtain ⟨-, h2, h3, rfl⟩ := h
        exact ⟨h2, h3, by rw [henc]⟩
  · rintro ⟨h1, h2, rfl⟩
    obtain ⟨item, hp, -, -, hfw⟩ := parseScript_encodeSmallInt hv
    rw [numItem_eq_of_parse hp]
    exact hfw ops ver script (mkSt S n pc pb) rfl h1 (by simpa using h2)

/-! ### Parsing and running script segments -/

theorem parse_append' {a b : ByteArray} {xs ys zs : List ScriptItem}
    (ha : parseScript a = some xs) (hb : parseScript b = some ys) (h : xs ++ ys = zs) :
    parseScript (a ++ b) = some zs := h ▸ parseScript_append ha hb

/-- A byte string of one-byte opcodes that are not pushes parses to those opcodes. -/
theorem parse_ops (os : List UInt8) (hos : ∀ o ∈ os, 0x4f ≤ o) :
    parseScript (ByteArray.mk os.toArray) = some (os.map opItem) := by
  induction os with
  | nil => exact parseScript_empty
  | cons o os ih =>
    have hsplit : ByteArray.mk (o :: os).toArray = ByteArray.mk #[o] ++ ByteArray.mk os.toArray := by
      apply byteArray_eq_of_data_eq; simp
    rw [hsplit]
    exact parseScript_append (parseScript_single_nonpush (hos o (by simp)))
      (ih fun o' ho' => hos o' (by simp [ho']))

/-- `seg` parses to instructions whose execution inside `script` leads from `st` to `st'`. -/
def Runs (ops : CryptoOps) (ver : SigVersion) (script seg : ByteArray) (st st' : ExecState) : Prop :=
  ∃ items, parseScript seg = some items ∧ evalOps ops ver script items st = some st'

/-- `seg` is a sequence of whole instructions. -/
def Parses (seg : ByteArray) : Prop := ∃ items, parseScript seg = some items

theorem runs_iff_of_parse {seg : ByteArray} {items : List ScriptItem} {st st' : ExecState}
    (hp : parseScript seg = some items) :
    Runs ops ver script seg st st' ↔ evalOps ops ver script items st = some st' := by
  constructor
  · rintro ⟨items', hp', h⟩
    rw [hp] at hp'; cases hp'; exact h
  · intro h; exact ⟨items, hp, h⟩

theorem Parses.append {a b : ByteArray} (ha : Parses a) (hb : Parses b) : Parses (a ++ b) := by
  obtain ⟨xs, hxs⟩ := ha
  obtain ⟨ys, hys⟩ := hb
  exact ⟨_, parseScript_append hxs hys⟩

theorem Runs.append_iff {a b : ByteArray} {st st'' : ExecState} (ha : Parses a) (hb : Parses b) :
    Runs ops ver script (a ++ b) st st'' ↔
      ∃ st', Runs ops ver script a st st' ∧ Runs ops ver script b st' st'' := by
  obtain ⟨xs, hxs⟩ := ha
  obtain ⟨ys, hys⟩ := hb
  rw [runs_iff_of_parse (parseScript_append hxs hys), evalOps_append, Option.bind_eq_some_iff]
  simp only [runs_iff_of_parse hxs, runs_iff_of_parse hys]

theorem Runs.pc {seg : ByteArray} {st st' : ExecState} (h : Runs ops ver script seg st st') :
    st'.pc = st.pc + seg.size := by
  obtain ⟨items, hp, he⟩ := h
  rw [evalOps_pc he, parseScript_rawLen_sum hp]

theorem runs_empty_iff {st st' : ExecState} :
    Runs ops ver script ByteArray.empty st st' ↔ st' = st := by
  rw [runs_iff_of_parse parseScript_empty, evalOps_nil, Option.some.injEq, eq_comm]

theorem parses_concatBytes {segs : List ByteArray} (h : ∀ s ∈ segs, Parses s) :
    Parses (concatBytes segs) := by
  induction segs with
  | nil => exact ⟨[], parseScript_empty⟩
  | cons s segs ih =>
    rw [concatBytes_cons]
    exact (h s (by simp)).append (ih fun t ht => h t (by simp [ht]))

theorem parses_num {v : ℕ} (hv : v < 2 ^ 31) : Parses (encodeSmallInt v) := ⟨_, parse_num hv⟩

theorem parses_ops (os : List UInt8) (hos : ∀ o ∈ os, 0x4f ≤ o) :
    Parses (ByteArray.mk os.toArray) := ⟨_, parse_ops os hos⟩

theorem parses_push {b : ByteArray} (hb : b.size ≤ MAX_PUSH) : Parses (encodePush b) := by
  obtain ⟨op, -, hp⟩ := parseScript_encodePush hb
  exact ⟨_, hp⟩

theorem runs_push_iff {S : Stack} {n pc pb : ℕ} {st' : ExecState} {b : ByteArray}
    (hb : b.size ≤ MAX_PUSH) :
    Runs ops ver script (encodePush b) (mkSt S n pc pb) st' ↔
      n ≤ MAX_OPS ∧ S.length + 1 ≤ MAX_STACK ∧
        st' = mkSt (b :: S) n (pc + (encodePush b).size) pb := by
  obtain ⟨op, hop, hp⟩ := parseScript_encodePush hb
  rw [runs_iff_of_parse hp, evalOps_cons, Option.bind_eq_some_iff]
  simp only [evalOps_nil, Option.some.injEq, step_push_iff hop]
  constructor
  · rintro ⟨st1, ⟨-, h2, h3, rfl⟩, rfl⟩
    exact ⟨h2, h3, rfl⟩
  · rintro ⟨h2, h3, rfl⟩
    exact ⟨_, ⟨hb, h2, h3, rfl⟩, rfl⟩

/-- Running a concatenation of segments, with an invariant indexed by the number of segments
already executed. -/
theorem runs_concat_inv {segs : List ByteArray} (hpar : ∀ s ∈ segs, Parses s)
    (I : ℕ → ExecState → Prop)
    (hstep : ∀ (k : ℕ) (hk : k < segs.length) (st st' : ExecState),
      I k st → Runs ops ver script segs[k] st st' → I (k + 1) st')
    (st st' : ExecState) (h0 : I 0 st) (hrun : Runs ops ver script (concatBytes segs) st st') :
    I segs.length st' := by
  induction segs generalizing I st with
  | nil =>
    rw [concatBytes_nil, runs_empty_iff] at hrun
    subst hrun; exact h0
  | cons s segs ih =>
    rw [concatBytes_cons, Runs.append_iff (hpar s (by simp))
      (parses_concatBytes fun t ht => hpar t (by simp [ht]))] at hrun
    obtain ⟨st1, h1, h2⟩ := hrun
    have hI1 : I 1 st1 := hstep 0 (by simp) st st1 h0 h1
    exact ih (fun t ht => hpar t (by simp [ht])) (fun k => I (k + 1))
      (fun k hk sa sb hsa hr => hstep (k + 1) (by simpa using hk) sa sb hsa (by simpa using hr))
      st1 hI1 h2

/-- Acceptance of a SegWit v0 script: the consensus size limits hold, the script runs from the
witness stack, and it ends with exactly one true item. -/
theorem evalSegwitV0_true_iff {sc : ByteArray} {w : List ByteArray} :
    evalSegwitV0 ops sc w = true ↔
      sc.size ≤ MAX_SCRIPT ∧ w.length ≤ MAX_STACK ∧ (∀ b ∈ w, b.size ≤ MAX_PUSH) ∧
      ∃ st top, Runs ops .witnessV0 sc sc (mkSt w 0 0 0) st ∧ st.ifStack = [] ∧
        st.stack = [top] ∧ castToBool top = true := by
  have hall : (w.all fun b => decide (b.size ≤ MAX_PUSH)) = true ↔ ∀ b ∈ w, b.size ≤ MAX_PUSH := by
    simp
  constructor
  · intro h
    unfold evalSegwitV0 at h
    cases hes : evalScript ops .witnessV0 sc w with
    | none => simp [hes] at h
    | some stk =>
      rw [hes] at h
      rcases stk with _ | ⟨top, _ | ⟨x, rest⟩⟩ <;> simp at h
      unfold evalScript at hes
      split_ifs at hes with h1 h2 h3
      cases hp : parseScript sc with
      | none => simp [hp] at hes
      | some items =>
        simp only [hp] at hes
        cases hev : evalOps ops .witnessV0 sc items (mkSt w 0 0 0) with
        | none => simp [hev] at hes
        | some st =>
          simp only [hev] at hes
          split_ifs at hes with h4
          have hstk : st.stack = [top] := Option.some.inj hes
          refine ⟨by omega, by omega, hall.mp (by simpa using h3), st, top, ⟨items, hp, hev⟩,
            by simpa using h4, hstk, h⟩
  · rintro ⟨h1, h2, h3, st, top, ⟨items, hp, hev⟩, h4, h5, h6⟩
    have h1' : ¬ (sc.size > MAX_SCRIPT) := by omega
    have h2' : ¬ (w.length > MAX_STACK) := by omega
    have h3' : (w.all fun b => decide (b.size ≤ MAX_PUSH)) = true := hall.mpr h3
    have hev' : evalOps ops .witnessV0 sc items
        { stack := w, altStack := [], ifStack := [], nOpCount := 0, pc := 0, pbegincodehash := 0 }
        = some st := hev
    simp [evalSegwitV0, evalScript, h1', h2', h3', hp, hev', h4, h5, h6]

theorem exists_swap_and {α β : Sort*} {P : β → α → Prop} {Q : α → Prop} :
    (∃ a, (∃ x, P x a) ∧ Q a) ↔ ∃ x, ∃ a, P x a ∧ Q a :=
  ⟨fun ⟨a, ⟨x, h⟩, q⟩ => ⟨x, a, h, q⟩, fun ⟨x, a, h, q⟩ => ⟨a, ⟨x, h⟩, q⟩⟩

theorem mkSt_congr {S : Stack} {n n' pc pc' pb : ℕ} (hn : n = n') (hpc : pc = pc') :
    mkSt S n pc pb = mkSt S n' pc' pb := by
  subst hn hpc; rfl

/-- Symbolic execution of an explicit instruction list: turns `evalOps items st = some st'` into
the conjunction of the conditions of the single instructions. -/
local macro "run_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" "at" h:ident : tactic =>
  `(tactic| simp only [evalOps_cons, evalOps_nil, Option.bind_eq_some_iff, Option.some.injEq,
    and_assoc, exists_and_left, exists_eq_left, exists_eq_left', exists_swap_and, List.cons.injEq,
    List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ, Nat.cast_inj,
    step_roll_iff, step_pick_iff, step_hash160_iff, step_ripemd160_iff, step_equalverify_iff,
    step_add_iff, step_2drop_iff, step_drop_iff, step_over_iff, step_size_iff, step_codesep_iff,
    step_checksigverify_iff, step_checksig_iff, $ts,*] at $h:ident)

/-! ### The selection blocks -/

/-- Depth of the index of position `i`, counted from the top of the stack. -/
def pickBase (N p i : ℕ) : ℕ := N - i - min i p + 4 * i

theorem parse_pickStep_free {N p i : ℕ} (hi : ¬ i < p) (hb : pickBase N p i + 1 < 2 ^ 31) :
    parseScript (segwitPickStep N p i) = some
      [numItem (pickBase N p i), opItem OP_ROLL, opItem OP_ROLL,
       numItem (pickBase N p i + 1), opItem OP_PICK, opItem OP_HASH160, opItem OP_EQUALVERIFY] := by
  unfold segwitPickStep
  simp only [hi, ↓reduceIte]
  have hb' : pickBase N p i < 2 ^ 31 := by omega
  exact parse_append'
    (parse_append' (parse_num hb') (parse_ops [OP_ROLL, OP_ROLL] (by decide)) rfl)
    (parse_append' (parse_num hb) (parse_ops [OP_PICK, OP_HASH160, OP_EQUALVERIFY] (by decide)) rfl)
    rfl

theorem pickStep_free_inv {N p i : ℕ} (hi : ¬ i < p) (hb : pickBase N p i + 1 < 2 ^ 31)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (segwitPickStep N p i) (mkSt S n pc pb) st') :
    ∃ y, ∃ d : ℕ, ∃ X Y, S[pickBase N p i]? = some y ∧ decodeNum y = some (d : ℤ) ∧
      (S.eraseIdx (pickBase N p i))[d]? = some X ∧
      ((S.eraseIdx (pickBase N p i)).eraseIdx d)[pickBase N p i]? = some Y ∧
      ops.hash160 Y = X ∧
      st' = mkSt ((S.eraseIdx (pickBase N p i)).eraseIdx d) (n + 5)
        (pc + (segwitPickStep N p i).size) pb := by
  have hpc := hrun.pc
  rw [runs_iff_of_parse (parse_pickStep_free hi hb)] at hrun
  have hdec := decodeNum_encodeNum_nat (n := pickBase N p i) (by omega)
  have hdec1 := decodeNum_encodeNum_nat (n := pickBase N p i + 1) (by omega)
  run_simp [step_num_iff (show pickBase N p i < 2 ^ 31 by omega), step_num_iff hb, hdec, hdec1]
    at hrun
  obtain ⟨-, -, y, hy, -, -, d, hd, X, hX, -, -, -, -, Y, hY, -, -, -, -, hH, -, -, rfl⟩ := hrun
  exact ⟨y, d, X, Y, hy, hd, hX, hY, hH, mkSt_congr (by omega) hpc⟩

/-- Depth of the index of pinned position `i` after its selected commitment has left the pool. -/
def pinDepth (N p i : ℕ) : ℕ := N - i - min i p - 1 + 4 * i

theorem parse_pickStep_pinned {N p i : ℕ} (hi : i < p) (hb : pickBase N p i + 4 < 2 ^ 31) :
    parseScript (segwitPickStep N p i) = some
      ([numItem (pickBase N p i), opItem OP_PICK, opItem OP_ROLL,
        numItem (pickBase N p i + 2), opItem OP_PICK, opItem OP_HASH160, opItem OP_EQUALVERIFY,
        numItem (pinDepth N p i), opItem OP_ROLL] ++
       (if i = 0 then [] else [numItem i, opItem OP_ADD]) ++
       [opItem OP_ROLL, numItem (pinDepth N p i + 4), opItem OP_ROLL, opItem OP_RIPEMD160,
        opItem OP_EQUALVERIFY]) := by
  have hb0 : pickBase N p i < 2 ^ 31 := by omega
  have hb2 : pickBase N p i + 2 < 2 ^ 31 := by omega
  have hle : pinDepth N p i ≤ pickBase N p i := by unfold pinDepth pickBase; omega
  have hile : i ≤ pickBase N p i := by unfold pickBase; omega
  have hs4 : parseScript (if (i == 0) = true then ByteArray.empty
      else encodeSmallInt i ++ ByteArray.mk #[OP_ADD]) =
      some (if i = 0 then [] else [numItem i, opItem OP_ADD]) := by
    by_cases h0 : i = 0
    · simp [h0, parseScript_empty]
    · simp only [beq_iff_eq, h0, ↓reduceIte]
      exact parse_append' (parse_num (by omega)) (parse_ops [OP_ADD] (by decide)) rfl
  unfold segwitPickStep
  simp only [hi, ↓reduceIte]
  refine parse_append' (parse_append' (parse_append' (parse_append'
    (parse_append' (parse_num hb0) (parse_ops [OP_PICK, OP_ROLL] (by decide)) rfl)
    (parse_append' (parse_num hb2) (parse_ops [OP_PICK, OP_HASH160, OP_EQUALVERIFY] (by decide))
      rfl) rfl)
    (parse_append' (parse_num (v := pinDepth N p i) (by omega)) (parse_ops [OP_ROLL] (by decide))
      rfl) rfl) hs4 rfl)
    (parse_append' (parse_append' (parse_ops [OP_ROLL] (by decide))
      (parse_num (v := pinDepth N p i + 4) (by omega)) rfl)
      (parse_ops [OP_ROLL, OP_RIPEMD160, OP_EQUALVERIFY] (by decide)) rfl) ?_
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rfl

/-- What an accepting run of a pinned selection block does to an arbitrary stack `S`. -/
theorem pickStep_pinned_inv {N p i : ℕ} (hi : i < p) (hb : pickBase N p i + 4 < 2 ^ 31)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (segwitPickStep N p i) (mkSt S n pc pb) st') :
    ∃ y, ∃ d : ℕ, ∃ X Y y2 y3, ∃ d2 : ℕ, ∃ X2 T,
      S[pickBase N p i]? = some y ∧ decodeNum y = some (d : ℤ) ∧ S[d]? = some X ∧
      (S.eraseIdx d)[pickBase N p i + 1]? = some Y ∧ ops.hash160 Y = X ∧
      (S.eraseIdx d)[pinDepth N p i]? = some y2 ∧
      (i = 0 → y3 = y2) ∧ (i ≠ 0 → ∃ a, decodeNum y2 = some a ∧ y3 = encodeNum (a + (i : ℤ))) ∧
      decodeNum y3 = some (d2 : ℤ) ∧
      ((S.eraseIdx d).eraseIdx (pinDepth N p i))[d2]? = some X2 ∧
      (((S.eraseIdx d).eraseIdx (pinDepth N p i)).eraseIdx d2)[pinDepth N p i + 3]? = some T ∧
      ops.ripemd160 T = X2 ∧
      st' = mkSt ((((S.eraseIdx d).eraseIdx (pinDepth N p i)).eraseIdx d2).eraseIdx
          (pinDepth N p i + 3)) (n + 10 + (if i = 0 then 0 else 1))
        (pc + (segwitPickStep N p i).size) pb := by
  have hpc := hrun.pc
  rw [runs_iff_of_parse (parse_pickStep_pinned hi hb)] at hrun
  have hb0 : pickBase N p i < 2 ^ 31 := by omega
  have hb2 : pickBase N p i + 2 < 2 ^ 31 := by omega
  have hle : pinDepth N p i ≤ pickBase N p i := by unfold pinDepth pickBase; omega
  have hile : i ≤ pickBase N p i := by unfold pickBase; omega
  have hk3 : pinDepth N p i < 2 ^ 31 := by omega
  have hk5 : pinDepth N p i + 4 < 2 ^ 31 := by omega
  have hdec := decodeNum_encodeNum_nat hb0
  have hdec2 := decodeNum_encodeNum_nat hb2
  have hdec3 := decodeNum_encodeNum_nat hk3
  have hdec5 := decodeNum_encodeNum_nat hk5
  by_cases h0 : i = 0
  · subst h0
    simp only [↓reduceIte, List.append_nil, List.cons_append, List.nil_append] at hrun
    run_simp [step_num_iff hb0, step_num_iff hb2, step_num_iff hk3, step_num_iff hk5,
      hdec, hdec2, hdec3, hdec5] at hrun
    obtain ⟨-, -, y, hy, -, -, d, hd, X, hX, -, -, -, -, Y, hY, -, -, -, -, hH, -, -, -, -,
      y2, hy2, -, -, d2, hd2, X2, hX2, -, -, -, -, T, hT, -, -, -, -, hR, -, -, rfl⟩ := hrun
    refine ⟨y, d, X, Y, y2, y2, d2, X2, T, hy, hd, hX, hY, hH, hy2, fun _ => rfl,
      fun h => absurd rfl h, hd2, hX2, hT, hR, ?_⟩
    simp only [↓reduceIte]
    exact mkSt_congr (by omega) hpc
  · have hi31 : i < 2 ^ 31 := by omega
    have hdeci := decodeNum_encodeNum_nat hi31
    simp only [h0, ↓reduceIte, List.cons_append, List.nil_append] at hrun
    run_simp [step_num_iff hb0, step_num_iff hb2, step_num_iff hk3, step_num_iff hk5,
      step_num_iff hi31, hdec, hdec2, hdec3, hdec5, hdeci] at hrun
    obtain ⟨-, -, y, hy, -, -, d, hd, X, hX, -, -, -, -, Y, hY, -, -, -, -, hH, -, -, -, -,
      y2, hy2, -, -, -, -, a, ha, -, -, d2, hd2, X2, hX2, -, -, -, -, T, hT, -, -, -, -, hR,
      -, -, rfl⟩ := hrun
    refine ⟨y, d, X, Y, y2, encodeNum (a + (i : ℤ)), d2, X2, T, hy, hd, hX, hY, hH, hy2,
      fun h => absurd h h0, fun _ => ⟨a, ha, rfl⟩, hd2, hX2, hT, hR, ?_⟩
    simp only [h0, ↓reduceIte]
    exact mkSt_congr (by omega) hpc

/-! ### Commitment pushes and the cleanup of the pool -/

theorem runs_pushes_inv {bs : List ByteArray} (hbs : ∀ b ∈ bs, b.size ≤ MAX_PUSH)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (concatBytes (bs.map encodePush)) (mkSt S n pc pb) st') :
    st' = mkSt (bs.reverse ++ S) n (pc + (concatBytes (bs.map encodePush)).size) pb := by
  have hpc := hrun.pc
  suffices h : ∃ pc', st' = mkSt (bs.reverse ++ S) n pc' pb by
    obtain ⟨pc', rfl⟩ := h
    exact mkSt_congr rfl hpc
  clear hpc
  induction bs generalizing S pc with
  | nil =>
    rw [List.map_nil, concatBytes_nil, runs_empty_iff] at hrun
    exact ⟨pc, by simpa using hrun⟩
  | cons b bs ih =>
    have hpar : ∀ s ∈ bs.map encodePush, Parses s := by
      intro s hs
      obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hs
      exact parses_push (hbs b' (by simp [hb']))
    rw [List.map_cons, concatBytes_cons,
      Runs.append_iff (parses_push (hbs b (by simp))) (parses_concatBytes hpar)] at hrun
    obtain ⟨st1, h1, h2⟩ := hrun
    rw [runs_push_iff (hbs b (by simp))] at h1
    obtain ⟨-, -, rfl⟩ := h1
    obtain ⟨pc', rfl⟩ := ih (fun b' hb' => hbs b' (by simp [hb'])) h2
    exact ⟨pc', by simp⟩

theorem evalOps_replicate_2drop {a : ℕ} {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (h : evalOps ops ver script ((List.replicate a OP_2DROP).map opItem) (mkSt S n pc pb)
      = some st') :
    2 * a ≤ S.length ∧ st' = mkSt (S.drop (2 * a)) (n + a) (pc + a) pb := by
  induction a generalizing S n pc with
  | zero =>
    simp only [List.replicate_zero, List.map_nil, evalOps_nil, Option.some.injEq] at h
    subst h; simp
  | succ a ih =>
    simp only [List.replicate_succ, List.map_cons] at h
    run_simp [true_and] at h
    obtain ⟨x0, x1, R, rfl, -, -, h⟩ := h
    obtain ⟨hlen, rfl⟩ := ih h
    have hdrop : (x0 :: x1 :: R).drop (2 * (a + 1)) = R.drop (2 * a) := by
      rw [show 2 * (a + 1) = 2 * a + 1 + 1 by omega]; rfl
    rw [hdrop]
    exact ⟨by simp only [List.length_cons]; omega, mkSt_congr (by omega) (by omega)⟩

theorem evalOps_replicate_drop {a : ℕ} {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (h : evalOps ops ver script ((List.replicate a OP_DROP).map opItem) (mkSt S n pc pb)
      = some st') :
    a ≤ S.length ∧ st' = mkSt (S.drop a) (n + a) (pc + a) pb := by
  induction a generalizing S n pc with
  | zero =>
    simp only [List.replicate_zero, List.map_nil, evalOps_nil, Option.some.injEq] at h
    subst h; simp
  | succ a ih =>
    simp only [List.replicate_succ, List.map_cons] at h
    run_simp [true_and] at h
    obtain ⟨x0, R, rfl, -, -, h⟩ := h
    obtain ⟨hlen, rfl⟩ := ih h
    exact ⟨by simp only [List.length_cons]; omega, mkSt_congr (by omega) (by omega)⟩

theorem segwitDropPool_eq (rem : ℕ) : segwitDropPool rem =
    ByteArray.mk (List.replicate (rem / 2) OP_2DROP ++ List.replicate (rem % 2) OP_DROP).toArray := by
  unfold segwitDropPool
  congr 1
  simp

theorem parse_dropPool (rem : ℕ) : parseScript (segwitDropPool rem) = some
    ((List.replicate (rem / 2) OP_2DROP ++ List.replicate (rem % 2) OP_DROP).map opItem) := by
  rw [segwitDropPool_eq]
  apply parse_ops
  intro o ho
  rcases List.mem_append.mp ho with h | h <;> rw [List.eq_of_mem_replicate h] <;> decide

/-- The cleanup removes exactly `rem` items. -/
theorem dropPool_inv {rem : ℕ} {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (segwitDropPool rem) (mkSt S n pc pb) st') :
    rem ≤ S.length ∧ st' = mkSt (S.drop rem) (n + rem / 2 + rem % 2)
      (pc + (segwitDropPool rem).size) pb := by
  have hpc := hrun.pc
  rw [runs_iff_of_parse (parse_dropPool rem), List.map_append, evalOps_append,
    Option.bind_eq_some_iff] at hrun
  obtain ⟨st1, h1, h2⟩ := hrun
  obtain ⟨hl1, rfl⟩ := evalOps_replicate_2drop h1
  obtain ⟨hl2, rfl⟩ := evalOps_replicate_drop h2
  rw [List.length_drop] at hl2
  have hrem : 2 * (rem / 2) + rem % 2 = rem := by omega
  rw [List.drop_drop, hrem]
  exact ⟨by omega, mkSt_congr rfl hpc⟩

/-! ### The ECDSA blocks and the final signature check -/

theorem parseStrictDER_size_le {sig : ByteArray} {x : ℕ × ℕ × Fin 256}
    (h : parseStrictDER sig = some x) : sig.size ≤ 73 := by
  unfold parseStrictDER at h
  dsimp only at h
  by_cases h1 : sig.size < 9 ∨ sig.size > 73
  · rw [ite_eq_left h1] at h; cases h
  · omega

/-- A successful signature check has a strict-DER signature and a valid public key. -/
theorem checkSig_true_parse {sc sig pub : ByteArray}
    (h : checkSig ops ver sc sig pub = some true) :
    (∃ x, parseStrictDER sig = some x) ∧ isValidPubkey pub = true := by
  unfold checkSig at h
  by_cases h0 : sig.size == 0
  · simp [h0] at h
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    cases hder : parseStrictDER sig with
    | none => simp [hder] at h
    | some rsv =>
      obtain ⟨r, s, v⟩ := rsv
      simp only [hder] at h
      by_cases hpub : isValidPubkey pub
      · exact ⟨⟨_, rfl⟩, hpub⟩
      · simp [hpub] at h

theorem isValidPubkey_size {pub : ByteArray} (h : isValidPubkey pub = true) :
    pub.size = 33 ∨ pub.size = 65 := by
  unfold isValidPubkey at h
  by_cases h33 : pub.size = 33
  · exact Or.inl h33
  · by_cases h65 : pub.size = 65
    · exact Or.inr h65
    · simp [h33, h65] at h

theorem parse_gateBeforeSep {limit : ℕ} (hl : limit < 2 ^ 31) :
    parseScript (segwitGateBeforeSep limit) = some
      [opItem OP_OVER, numItem 3, opItem OP_PICK, opItem OP_CHECKSIGVERIFY, numItem 3,
       opItem OP_PICK, opItem OP_SIZE, numItem limit, opItem OP_EQUALVERIFY, opItem OP_OVER,
       opItem OP_CHECKSIGVERIFY] := by
  unfold segwitGateBeforeSep
  exact parse_append' (parse_append' (parse_append' (parse_append' (parse_append' (parse_append'
    (parse_ops [OP_OVER] (by decide)) (parse_num (by norm_num)) rfl)
    (parse_ops [OP_PICK, OP_CHECKSIGVERIFY] (by decide)) rfl)
    (parse_num (by norm_num)) rfl)
    (parse_ops [OP_PICK, OP_SIZE] (by decide)) rfl)
    (parse_num hl) rfl)
    (parse_ops [OP_EQUALVERIFY, OP_OVER, OP_CHECKSIGVERIFY] (by decide)) rfl

theorem gateBeforeSep_inv {limit : ℕ} (hl : limit < 2 ^ 31)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (segwitGateBeforeSep limit) (mkSt S n pc pb) st') :
    ∃ B H A T R, S = B :: H :: A :: T :: R ∧
      checkSig ops ver (singleSigScriptCode ver script pb H) H A = some true ∧
      encodeNum (limit : ℤ) = encodeNum (T.size : ℤ) ∧
      checkSig ops ver (singleSigScriptCode ver script pb T) T B = some true ∧
      st' = mkSt (B :: H :: A :: T :: R) (n + 8) (pc + (segwitGateBeforeSep limit).size) pb := by
  have hpc := hrun.pc
  rw [runs_iff_of_parse (parse_gateBeforeSep hl)] at hrun
  have h3 : (3 : ℕ) < 2 ^ 31 := by norm_num
  have hdec3 := decodeNum_encodeNum_nat h3
  run_simp [step_num_iff h3, step_num_iff hl, hdec3] at hrun
  obtain ⟨B, H, R0, rfl, -, -, -, -, A, hA, -, -, hc1, -, -, -, -, T, hT, -, -, -, -, -, -, hsz,
    -, -, -, -, hc2, -, -, rfl⟩ := hrun
  rcases R0 with _ | ⟨A', _ | ⟨T', R⟩⟩
  · simp at hA
  · simp at hT
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hA hT
  subst hA hT
  exact ⟨B, H, A', T', R, rfl, hc1, hsz, hc2, mkSt_congr (by omega) hpc⟩

theorem parses_gate {limit : ℕ} (hl : limit < 2 ^ 31) : Parses (segwitGate limit) :=
  Parses.append (Parses.append ⟨_, parse_gateBeforeSep hl⟩
    (parses_ops [OP_CODESEPARATOR] (by decide)))
    (parses_ops [OP_CHECKSIGVERIFY, OP_CHECKSIGVERIFY] (by decide))

/-- An accepting run of one ECDSA block on an arbitrary stack: the block consumes `B, H, A, T`,
the two checks before `OP_CODESEPARATOR` use the script code of the block's start, and the two
checks after it use the code that follows the separator. -/
theorem gate_inv {limit : ℕ} (hl : limit < 2 ^ 31) {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (segwitGate limit) (mkSt S n pc pb) st') :
    ∃ B H A T R, S = B :: H :: A :: T :: R ∧
      checkSig ops ver (singleSigScriptCode ver script pb H) H A = some true ∧
      T.size = limit ∧
      checkSig ops ver (singleSigScriptCode ver script pb T) T B = some true ∧
      checkSig ops ver
        (singleSigScriptCode ver script (pc + (segwitGateBeforeSep limit).size + 1) H) H B
          = some true ∧
      checkSig ops ver
        (singleSigScriptCode ver script (pc + (segwitGateBeforeSep limit).size + 1) T) T A
          = some true ∧
      st' = mkSt R (n + 11) (pc + (segwitGate limit).size)
        (pc + (segwitGateBeforeSep limit).size + 1) := by
  have hpc := hrun.pc
  unfold segwitGate at hrun
  have hP1 : Parses (segwitGateBeforeSep limit) := ⟨_, parse_gateBeforeSep hl⟩
  have hP2 : Parses (ByteArray.mk #[OP_CODESEPARATOR]) :=
    parses_ops [OP_CODESEPARATOR] (by decide)
  have hP3 : Parses segwitGateAfterSep :=
    parses_ops [OP_CHECKSIGVERIFY, OP_CHECKSIGVERIFY] (by decide)
  rw [Runs.append_iff (hP1.append hP2) hP3] at hrun
  obtain ⟨st2, h12, h3⟩ := hrun
  rw [Runs.append_iff hP1 hP2] at h12
  obtain ⟨st1, h1, h2⟩ := h12
  obtain ⟨B, H, A, T, R, rfl, hc1, hsz, hc2, rfl⟩ := gateBeforeSep_inv hl h1
  rw [runs_iff_of_parse (parse_ops [OP_CODESEPARATOR] (by decide))] at h2
  simp only [List.map_cons, List.map_nil] at h2
  run_simp [true_and] at h2
  obtain ⟨-, -, rfl⟩ := h2
  have hafter : segwitGateAfterSep =
      ByteArray.mk [OP_CHECKSIGVERIFY, OP_CHECKSIGVERIFY].toArray := rfl
  rw [hafter, runs_iff_of_parse (parse_ops [OP_CHECKSIGVERIFY, OP_CHECKSIGVERIFY] (by decide))]
    at h3
  simp only [List.map_cons, List.map_nil] at h3
  run_simp [true_and] at h3
  obtain ⟨hc3, -, -, hc4, -, -, rfl⟩ := h3
  have hTsz : T.size = limit := by
    have hle := parseStrictDER_size_le (checkSig_true_parse hc2).1.choose_spec
    exact (encodeNum_injective_nat hl (by omega) hsz).symm
  exact ⟨B, H, A, T, R, rfl, hc1, hTsz, hc2, hc3, hc4, mkSt_congr (by omega) hpc⟩

/-- The final `<pub> OP_CHECKSIG` replaces the signature on top by the result of the check. -/
theorem ordTail_inv {pub : ByteArray} (hpub : pub.size ≤ MAX_PUSH)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (segwitOrdTail pub) (mkSt S n pc pb) st') :
    ∃ sig R ok, S = sig :: R ∧
      checkSig ops ver (singleSigScriptCode ver script pb sig) sig pub = some ok ∧
      st' = mkSt (boolBytes ok :: R) (n + 1) (pc + (segwitOrdTail pub).size) pb := by
  have hpc := hrun.pc
  unfold segwitOrdTail at hrun
  rw [Runs.append_iff (parses_push hpub) (parses_ops [OP_CHECKSIG] (by decide))] at hrun
  obtain ⟨st1, h1, h2⟩ := hrun
  rw [runs_push_iff hpub] at h1
  obtain ⟨-, -, rfl⟩ := h1
  rw [runs_iff_of_parse (parse_ops [OP_CHECKSIG] (by decide))] at h2
  simp only [List.map_cons, List.map_nil] at h2
  run_simp [true_and] at h2
  obtain ⟨sig, R, rfl, ok, hok, -, -, rfl⟩ := h2
  exact ⟨sig, R, ok, rfl, hok, mkSt_congr rfl hpc⟩

/-! ### The phases of the PQSB-segwit script -/

section Phases

variable {N h : ℕ} {coms : Fin N → ByteArray} {pub : ByteArray} {limits : Fin h → ℕ} {p : ℕ}

theorem segwitPushComs_eq (coms : Fin N → ByteArray) :
    segwitPushComs coms = concatBytes (((List.finRange N).reverse.map coms).map encodePush) := by
  unfold segwitPushComs
  rw [List.map_map]
  rfl

theorem parses_pushComs (hcoms : ∀ j, (coms j).size = 20) : Parses (segwitPushComs coms) := by
  rw [segwitPushComs_eq]
  apply parses_concatBytes
  intro s hs
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
  exact parses_push (by rw [hcoms]; decide)

theorem parses_pickStep {i : ℕ} (hsmall : N + 4 * i + 4 < 2 ^ 31) :
    Parses (segwitPickStep N p i) := by
  have hb : pickBase N p i + 4 < 2 ^ 31 := by unfold pickBase; omega
  by_cases hi : i < p
  · exact ⟨_, parse_pickStep_pinned hi hb⟩
  · exact ⟨_, parse_pickStep_free hi (by omega)⟩

theorem parses_pickPhase (hsmall : N + 4 * h + 4 < 2 ^ 31) : Parses (segwitPickPhase N h p) := by
  apply parses_concatBytes
  intro s hs
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
  have hi' : i < h := List.mem_range.mp hi
  exact parses_pickStep (by omega)

theorem segwitGatesFrom_zero (limits : Fin h → ℕ) :
    segwitGatesFrom limits 0 = concatBytes ((List.finRange h).map fun i => segwitGate (limits i)) := by
  unfold segwitGatesFrom segwitGatesRange
  have hfull : (List.finRange h).filter (fun i => decide (0 ≤ i.val) && decide (i.val < h)) =
      List.finRange h := by
    apply List.filter_eq_self.mpr
    intro j _; simp [j.isLt]
  rw [hfull]

theorem parses_gatesFrom (hlim : ∀ i, limits i ≤ MAX_PUSH) :
    Parses (segwitGatesFrom limits 0) := by
  rw [segwitGatesFrom_zero]
  apply parses_concatBytes
  intro s hs
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs
  exact parses_gate (lt_of_le_of_lt (hlim i) (by decide))

theorem parses_ordTail (hpub : pub.size ≤ MAX_PUSH) : Parses (segwitOrdTail pub) :=
  (parses_push hpub).append (parses_ops [OP_CHECKSIG] (by decide))

/-- The script runs as its five phases in order: commitment pushes, selections and pins, cleanup
of the pool, ECDSA blocks, and the ordinary signature check. -/
theorem segwit_run_phases (hcoms : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hlim : ∀ i, limits i ≤ MAX_PUSH) (hsmall : N + 4 * h + 4 < 2 ^ 31)
    {st0 st : ExecState} :
    Runs ops ver script (segwitPinScript coms pub limits p) st0 st ↔
      ∃ st1 st2 st3 st4, Runs ops ver script (segwitPushComs coms) st0 st1 ∧
        Runs ops ver script (segwitPickPhase N h p) st1 st2 ∧
        Runs ops ver script (segwitDropPool (N - h - min h p)) st2 st3 ∧
        Runs ops ver script (segwitGatesFrom limits 0) st3 st4 ∧
        Runs ops ver script (segwitOrdTail pub) st4 st := by
  have h1 := parses_pushComs hcoms
  have h2 : Parses (segwitPickPhase N h p) := parses_pickPhase hsmall
  have h3 : Parses (segwitDropPool (N - h - min h p)) := ⟨_, parse_dropPool _⟩
  have h4 := parses_gatesFrom hlim
  have h5 := parses_ordTail hpub
  unfold segwitPinScript segwitPrefix
  rw [Runs.append_iff (((h1.append h2).append h3).append h4) h5,
    ]
  constructor
  · rintro ⟨st4, h, hE⟩
    rw [Runs.append_iff ((h1.append h2).append h3) h4] at h
    obtain ⟨st3, h, hD⟩ := h
    rw [Runs.append_iff (h1.append h2) h3] at h
    obtain ⟨st2, h, hC⟩ := h
    rw [Runs.append_iff h1 h2] at h
    obtain ⟨st1, hA, hB⟩ := h
    exact ⟨st1, st2, st3, st4, hA, hB, hC, hD, hE⟩
  · rintro ⟨st1, st2, st3, st4, hA, hB, hC, hD, hE⟩
    refine ⟨st4, ?_, hE⟩
    rw [Runs.append_iff ((h1.append h2).append h3) h4]
    refine ⟨st3, ?_, hD⟩
    rw [Runs.append_iff (h1.append h2) h3]
    refine ⟨st2, ?_, hC⟩
    rw [Runs.append_iff h1 h2]
    exact ⟨st1, hA, hB⟩

theorem length_eraseIdx_of_getElem? {α : Type*} {l : List α} {k : ℕ} {x : α}
    (h : l[k]? = some x) : (l.eraseIdx k).length + 1 = l.length := by
  have hk : k < l.length := (List.getElem?_eq_some_iff.mp h).1
  simp only [List.length_eraseIdx, hk, ↓reduceIte]
  omega

/-- A selection block removes two items if the position has no pin and four if it is pinned. -/
theorem pickStep_len {i : ℕ} (hsmall : N + 4 * i + 4 < 2 ^ 31)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (segwitPickStep N p i) (mkSt S n pc pb) st') :
    ∃ S' n' pc', st' = mkSt S' n' pc' pb ∧
      S'.length + 2 + (if i < p then 2 else 0) = S.length := by
  have hb : pickBase N p i + 4 < 2 ^ 31 := by unfold pickBase; omega
  by_cases hi : i < p
  · obtain ⟨y, d, X, Y, y2, y3, d2, X2, T, hy, hd, hX, hY, hH, hy2, -, -, hd2, hX2, hT, hR, rfl⟩ :=
      pickStep_pinned_inv hi hb hrun
    refine ⟨_, _, _, rfl, ?_⟩
    have e1 := length_eraseIdx_of_getElem? hX
    have e2 := length_eraseIdx_of_getElem? hy2
    have e3 := length_eraseIdx_of_getElem? hX2
    have e4 := length_eraseIdx_of_getElem? hT
    simp only [hi, ↓reduceIte]
    omega
  · obtain ⟨y, d, X, Y, hy, hd, hX, hY, hH, rfl⟩ := pickStep_free_inv hi (by omega) hrun
    refine ⟨_, _, _, rfl, ?_⟩
    have e1 := length_eraseIdx_of_getElem? hy
    have e2 := length_eraseIdx_of_getElem? hX
    simp only [hi, ↓reduceIte]
    omega

/-- The stack depth after all selection blocks. -/
theorem pickPhase_len (hsmall : N + 4 * h + 4 < 2 ^ 31)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (segwitPickPhase N h p) (mkSt S n pc pb) st') :
    ∃ S' n' pc', st' = mkSt S' n' pc' pb ∧ S'.length + 2 * h + 2 * min h p = S.length := by
  have hpar : ∀ s ∈ (List.range h).map (segwitPickStep N p), Parses s := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    have hi' : i < h := List.mem_range.mp hi
    exact parses_pickStep (by omega)
  have key := runs_concat_inv (ops := ops) (ver := ver) (script := script) hpar
    (fun k st => ∃ S' n' pc', st = mkSt S' n' pc' pb ∧ S'.length + 2 * k + 2 * min k p = S.length)
    (by
      intro k hk st1 st2 ⟨S1, n1, pc1, hst1, hlen⟩ hr
      subst hst1
      have hk' : k < h := by simpa using hk
      rw [List.getElem_map, List.getElem_range] at hr
      obtain ⟨S2, n2, pc2, rfl, hlen2⟩ := pickStep_len (by omega) hr
      refine ⟨S2, n2, pc2, rfl, ?_⟩
      split_ifs at hlen2 with hkp <;> omega)
    (mkSt S n pc pb) st' ⟨S, n, pc, rfl, by simp⟩ hrun
  simpa using key

theorem gates_len (hlim : ∀ i, limits i ≤ MAX_PUSH)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (segwitGatesFrom limits 0) (mkSt S n pc pb) st') :
    ∃ S' n' pc' pb', st' = mkSt S' n' pc' pb' ∧ S'.length + 4 * h = S.length := by
  rw [segwitGatesFrom_zero] at hrun
  have hpar : ∀ s ∈ (List.finRange h).map (fun i => segwitGate (limits i)), Parses s := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs
    exact parses_gate (lt_of_le_of_lt (hlim i) (by decide))
  have key := runs_concat_inv (ops := ops) (ver := ver) (script := script) hpar
    (fun k st => ∃ S' n' pc' pb', st = mkSt S' n' pc' pb' ∧ S'.length + 4 * k = S.length)
    (by
      intro k hk st1 st2 ⟨S1, n1, pc1, pb1, hst1, hlen⟩ hr
      subst hst1
      rw [List.getElem_map] at hr
      obtain ⟨B, H, A, T, R, rfl, -, -, -, -, -, rfl⟩ :=
        gate_inv (lt_of_le_of_lt (hlim _) (by decide)) hr
      refine ⟨R, _, _, _, rfl, ?_⟩
      simp only [List.length_cons] at hlen
      omega)
    (mkSt S n pc pb) st' ⟨S, n, pc, pb, rfl, by simp⟩ hrun
  simpa using key

/-- **The witness of an accepted spend has exactly `1 + 5h + p` items** (Appendix `app:script`:
"an accepting execution leaves `m - 5h - c` items, so the P2WSH single-item requirement forces
`m = 5h + c + 1`"). -/
theorem segwit_run_witness_len (hp : p ≤ h) (hNp : h + p ≤ N)
    (hcoms : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hlim : ∀ i, limits i ≤ MAX_PUSH) (hsmall : N + 4 * h + 4 < 2 ^ 31)
    {w : List ByteArray} {n pc pb : ℕ} {st : ExecState} {top : ByteArray}
    (hrun : Runs ops ver script (segwitPinScript coms pub limits p) (mkSt w n pc pb) st)
    (hstk : st.stack = [top]) :
    w.length = 1 + 5 * h + p := by
  rw [segwit_run_phases hcoms hpub hlim hsmall] at hrun
  obtain ⟨st1, st2, st3, st4, hA, hB, hC, hD, hE⟩ := hrun
  rw [segwitPushComs_eq] at hA
  have hA' := runs_pushes_inv (by
    intro b hb
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
    rw [hcoms]; decide) hA
  subst hA'
  obtain ⟨S2, n2, pc2, rfl, hlen2⟩ := pickPhase_len hsmall hB
  obtain ⟨hrem, rfl⟩ := dropPool_inv hC
  obtain ⟨S4, n4, pc4, pb4, rfl, hlen4⟩ := gates_len hlim hD
  obtain ⟨sig, R, ok, rfl, -, rfl⟩ := ordTail_inv hpub hE
  simp only [List.length_append, List.length_reverse, List.length_map, List.length_finRange,
    List.length_drop, List.length_cons] at hlen2 hlen4
  have hR : R = [] := (List.cons.inj hstk).2
  subst hR
  simp only [List.length_nil] at hlen4
  omega

end Phases

/-! ### List and pool-rule helpers -/

theorem drop_eq_getD_cons {α : Type*} {l : List α} {k : ℕ} (hk : k < l.length) (d : α) :
    l.drop k = l.getD k d :: l.drop (k + 1) := by
  rw [List.drop_eq_getElem_cons hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

theorem getElem?_append_at {α : Type*} {A B : List α} {k j : ℕ} (hk : k = A.length + j) :
    (A ++ B)[k]? = B[j]? := by
  subst hk
  rw [List.getElem?_append_right (by omega)]
  congr 1; omega

theorem eraseIdx_append_at {α : Type*} {A B : List α} {k j : ℕ} (hk : k = A.length + j) :
    (A ++ B).eraseIdx k = A ++ B.eraseIdx j := by
  subst hk
  rw [List.eraseIdx_append_of_length_le (by omega)]
  congr 2; omega

theorem decodeNum_none_of_size {b : ByteArray} (hb : 4 < b.size) : decodeNum b = none := by
  simp [decodeNum, hb]

theorem poolRun_snoc {α : Type*} [DecidableEq α] {p : ℕ} {P0 es tags pool tags' pool' : List α}
    {e : α} (h : PQSB.poolRun p 0 P0 es = some (tags, pool))
    (h' : PQSB.poolRun p es.length pool [e] = some (tags', pool')) :
    PQSB.poolRun p 0 P0 (es ++ [e]) = some (tags ++ tags', pool') := by
  rw [PQSB.poolRun_append, h]
  simp [h']

theorem poolRun_single_free {α : Type*} [DecidableEq α] {p i : ℕ} (hi : p ≤ i) {pool : List α}
    (hnd : pool.Nodup) {d : ℕ} (hd : d < pool.length) :
    PQSB.poolRun p i pool [pool[d]] = some ([], pool.eraseIdx d) := by
  rw [PQSB.poolRun, ite_eq_left (List.getElem_mem hd), ite_eq_right (by omega), hnd.idxOf_getElem d hd,
    PQSB.poolRun_nil]

theorem poolRun_single_pinned {α : Type*} [DecidableEq α] {p i : ℕ} (hi : i < p) {pool : List α}
    (hnd : pool.Nodup) {d : ℕ} (hd : d < pool.length) {t : α}
    (ht : (pool.eraseIdx d)[d + i]? = some t) :
    PQSB.poolRun p i pool [pool[d]] = some ([t], (pool.eraseIdx d).eraseIdx (d + i)) := by
  rw [PQSB.poolRun, ite_eq_left (List.getElem_mem hd), ite_eq_left hi, hnd.idxOf_getElem d hd, ht]
  simp [PQSB.poolRun_nil]

/-! ### The witness layout -/

/-- The four items `B, H, A, T` that position `j` leaves on the stack for its ECDSA block. -/
def witGroup4 (p : ℕ) (w : List ByteArray) (j : ℕ) : List ByteArray :=
  [w.getD (witGroupStart p j + 1) ByteArray.empty, w.getD (witGroupStart p j + 2) ByteArray.empty,
   w.getD (witGroupStart p j + 3) ByteArray.empty, w.getD (witGroupStart p j + 4) ByteArray.empty]

/-- The items `B, H, A, T` of the positions `i, …, i + k - 1`, in this order. -/
def witGroups (p : ℕ) (w : List ByteArray) (i k : ℕ) : List ByteArray :=
  (List.range' i k).flatMap (witGroup4 p w)

theorem witGroups_zero (p : ℕ) (w : List ByteArray) (i : ℕ) : witGroups p w i 0 = [] := rfl

theorem witGroups_cons (p : ℕ) (w : List ByteArray) (i k : ℕ) :
    witGroups p w i (k + 1) = witGroup4 p w i ++ witGroups p w (i + 1) k := by
  simp [witGroups, List.range'_succ]

theorem witGroups_concat (p : ℕ) (w : List ByteArray) (i k : ℕ) :
    witGroups p w i (k + 1) = witGroups p w i k ++ witGroup4 p w (i + k) := by
  simp [witGroups, List.range'_concat]

theorem witGroups_length (p : ℕ) (w : List ByteArray) (i k : ℕ) :
    (witGroups p w i k).length = 4 * k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [witGroups_cons, List.length_append, ih]; simp [witGroup4]; omega

theorem witGroupStart_succ_free {p i : ℕ} (hi : ¬ i < p) :
    witGroupStart p (i + 1) = witGroupStart p i + 5 := by
  unfold witGroupStart; omega

theorem witGroupStart_succ_pinned {p i : ℕ} (hi : i < p) :
    witGroupStart p (i + 1) = witGroupStart p i + 6 := by
  unfold witGroupStart; omega

/-- The part of the witness that belongs to a position without a pin. -/
theorem drop_group_free {p : ℕ} {w : List ByteArray} {i : ℕ}
    (hs : witGroupStart p i + 5 ≤ w.length) :
    w.drop (witGroupStart p i) = w.getD (witGroupStart p i) ByteArray.empty ::
      (witGroup4 p w i ++ w.drop (witGroupStart p i + 5)) := by
  rw [drop_eq_getD_cons (by omega) ByteArray.empty,
    drop_eq_getD_cons (k := witGroupStart p i + 1) (by omega) ByteArray.empty,
    drop_eq_getD_cons (k := witGroupStart p i + 1 + 1) (by omega) ByteArray.empty,
    drop_eq_getD_cons (k := witGroupStart p i + 1 + 1 + 1) (by omega) ByteArray.empty,
    drop_eq_getD_cons (k := witGroupStart p i + 1 + 1 + 1 + 1) (by omega) ByteArray.empty]
  rfl

/-- The part of the witness that belongs to a pinned position: its group and the tag. -/
theorem drop_group_pinned {p : ℕ} {w : List ByteArray} {i : ℕ}
    (hs : witGroupStart p i + 6 ≤ w.length) :
    w.drop (witGroupStart p i) = w.getD (witGroupStart p i) ByteArray.empty ::
      (witGroup4 p w i ++ w.getD (witGroupStart p i + 5) ByteArray.empty ::
        w.drop (witGroupStart p i + 6)) := by
  rw [drop_group_free (by omega),
    drop_eq_getD_cons (k := witGroupStart p i + 5) (by omega) ByteArray.empty]

/-! ### Originals on top of the stack -/

/-- The `k` items on top of the stack exist and have 20 bytes. -/
def BadTop (k : ℕ) (S : Stack) : Prop := ∀ a < k, ∃ x, S[a]? = some x ∧ x.size = 20

theorem BadTop.mono {k k' : ℕ} {S : Stack} (hB : BadTop k S) (hk : k' ≤ k) : BadTop k' S :=
  fun a ha => hB a (by omega)

theorem BadTop.eraseIdx_ge {k j : ℕ} {S : Stack} (hB : BadTop k S) (hk : k ≤ j) :
    BadTop k (S.eraseIdx j) := by
  intro a ha
  rw [List.getElem?_eraseIdx, ite_eq_left (by omega)]
  exact hB a ha

theorem BadTop.eraseIdx {k j : ℕ} {S : Stack} (hB : BadTop (k + 1) S) :
    BadTop k (S.eraseIdx j) := by
  intro a ha
  rw [List.getElem?_eraseIdx]
  split_ifs
  · exact hB a (by omega)
  · exact hB (a + 1) (by omega)

theorem badTop_map_append {N : ℕ} {coms : Fin N → ByteArray} (hcoms : ∀ j, (coms j).size = 20)
    {pool : List (Fin N)} {k : ℕ} (hk : k ≤ pool.length) (R : Stack) :
    BadTop k (pool.map coms ++ R) := by
  intro a ha
  have ha' : a < (pool.map coms).length := by simp; omega
  rw [List.getElem?_append_left ha', List.getElem?_eq_getElem ha']
  exact ⟨_, rfl, by simp [hcoms]⟩

theorem BadTop.pinned_tail {m k d2 : ℕ} {S : Stack} (hB : BadTop (m + 1) S) (hk : m + 1 ≤ k) :
    BadTop m (((S.eraseIdx k).eraseIdx d2).eraseIdx (k + 3)) :=
  ((hB.eraseIdx_ge hk).eraseIdx).eraseIdx_ge (by omega)

theorem getElem?_app3 {α : Type*} {A G W : List α} {k j : ℕ}
    (hk : k = A.length + G.length + j) : (A ++ (G ++ W))[k]? = W[j]? := by
  rw [getElem?_append_at (j := G.length + j) (by omega), getElem?_append_at (j := j) rfl]

theorem eraseIdx_app3 {α : Type*} {A G W : List α} {k j : ℕ}
    (hk : k = A.length + G.length + j) : (A ++ (G ++ W)).eraseIdx k = A ++ (G ++ W.eraseIdx j) := by
  rw [eraseIdx_append_at (j := G.length + j) (by omega), eraseIdx_append_at (j := j) rfl]

/-! ### The invariant of the selection phase

Before the block of position `i`, either every earlier selection stayed in the pool (`PickGood`),
or some variable `OP_ROLL` took an item that is not a commitment of the pool and one more
20-byte commitment than the nominal pool lies on top of the stack (`PickBad`). -/

section Pick

variable {N : ℕ} {coms : Fin N → ByteArray} {p : ℕ} {w : List ByteArray}

/-- Every selection of the positions `< i` stayed in the pool: the stack is the pool that the
pool rule leaves, the blocks of the positions `< i`, and the unread part of the witness. -/
def PickGood (ops : CryptoOps) (coms : Fin N → ByteArray) (p : ℕ) (w : List ByteArray) (i : ℕ)
    (S : Stack) : Prop :=
  ∃ es tags pool : List (Fin N),
    es.length = i ∧ tags.length = min i p ∧ pool.length + i + min i p = N ∧
    PQSB.poolRun p 0 (List.finRange N) es = some (tags, pool) ∧
    S = pool.map coms ++ (witGroups p w 0 i ++ w.drop (witGroupStart p i)) ∧
    es.map coms = (List.range i).map
      (fun j => ops.hash160 (w.getD (witGroupStart p j + 2) ByteArray.empty)) ∧
    tags.map coms = (List.range (min i p)).map
      (fun j => ops.ripemd160 (w.getD (witGroupStart p j + 5) ByteArray.empty))

/-- Some selection left the pool: one commitment more than the nominal pool is on top. -/
def PickBad (N p i : ℕ) (S : Stack) : Prop := 0 < i ∧ BadTop (N - i - min i p + 1) S

/-- The invariant of the selection phase. -/
def PickInv (ops : CryptoOps) (coms : Fin N → ByteArray) (p : ℕ) (w : List ByteArray) (i : ℕ)
    (S : Stack) : Prop :=
  PickGood ops coms p w i S ∨ PickBad N p i S

theorem pickStep_free_good (hcoms : ∀ j, (coms j).size = 20) {i : ℕ} (hi : ¬ i < p)
    (hw : witGroupStart p i + 5 ≤ w.length) (hNi : i + p < N)
    (hsmall : N + 4 * i + 4 < 2 ^ 31) {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hG : PickGood ops coms p w i S)
    (hrun : Runs ops ver script (segwitPickStep N p i) (mkSt S n pc pb) st') :
    ∃ S' n' pc', st' = mkSt S' n' pc' pb ∧ PickInv ops coms p w (i + 1) S' := by
  obtain ⟨es, tags, pool, hes, htags, hpool, hrunp, rfl, hH, hT⟩ := hG
  have hb : pickBase N p i = pool.length + 4 * i := by unfold pickBase; omega
  obtain ⟨y, d, X, Y, hy, hd, hX, hY, hhash, rfl⟩ :=
    pickStep_free_inv hi (by rw [hb]; omega) hrun
  refine ⟨_, _, _, rfl, ?_⟩
  have hnd : pool.Nodup := ((PQSB.poolRun_perm p es 0 _ tags pool hrunp).nodup_iff.mpr
    (List.nodup_finRange N)).of_append_right
  have hGlen := witGroups_length p w 0 i
  have hAlen : (pool.map coms).length = pool.length := List.length_map _
  rw [hb] at hX hY ⊢
  rw [drop_group_free hw] at hX hY ⊢
  have hE : ∀ (x : ByteArray) (R : List ByteArray),
      (pool.map coms ++ (witGroups p w 0 i ++ x :: R)).eraseIdx (pool.length + 4 * i) =
        pool.map coms ++ (witGroups p w 0 i ++ R) :=
    fun x R => eraseIdx_app3 (j := 0) (by omega)
  rw [hE] at hX hY ⊢
  by_cases hdm : d < pool.length
  · have hdm' : d < (pool.map coms).length := by omega
    have hlenE : (pool.eraseIdx d).length = pool.length - 1 := by
      simp only [List.length_eraseIdx, hdm, ↓reduceIte]
    have hlen1 : ((pool.eraseIdx d).map coms).length = pool.length - 1 := by
      rw [List.length_map, hlenE]
    rw [List.getElem?_append_left hdm', List.getElem?_map, List.getElem?_eq_getElem hdm] at hX
    have hXeq : coms pool[d] = X := Option.some.inj hX
    rw [List.eraseIdx_append_of_lt_length hdm', List.eraseIdx_map] at hY ⊢
    have hY' := (getElem?_app3 (j := 1) (by omega)).symm.trans hY
    have hYeq : w.getD (witGroupStart p i + 2) ByteArray.empty = Y := Option.some.inj hY'
    have hrun' := poolRun_snoc hrunp
      (by rw [hes]; exact poolRun_single_free (not_lt.mp hi) hnd hdm)
    rw [List.append_nil] at hrun'
    refine Or.inl ⟨es ++ [pool[d]], tags, pool.eraseIdx d, by simp [hes], by rw [htags]; omega,
      by rw [hlenE]; omega, hrun', ?_, ?_, ?_⟩
    · rw [witGroups_concat, witGroupStart_succ_free hi, Nat.zero_add, List.append_assoc]
    · rw [List.map_append, List.range_succ, List.map_append, hH, List.map_singleton,
        List.map_singleton, hXeq, hYeq, hhash]
    · have hmin : min (i + 1) p = min i p := by omega
      rw [hmin]; exact hT
  · have hB : BadTop pool.length (pool.map coms ++
        (witGroups p w 0 i ++ (witGroup4 p w i ++ w.drop (witGroupStart p i + 5)))) :=
      badTop_map_append hcoms le_rfl _
    exact Or.inr ⟨Nat.succ_pos _, (hB.eraseIdx_ge (j := d) (by omega)).mono (by omega)⟩

theorem pickStep_free_bad {i : ℕ} (hi : ¬ i < p) (hNi : i + p < N)
    (hsmall : N + 4 * i + 4 < 2 ^ 31) {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hB : PickBad N p i S)
    (hrun : Runs ops ver script (segwitPickStep N p i) (mkSt S n pc pb) st') :
    ∃ S' n' pc', st' = mkSt S' n' pc' pb ∧ PickBad N p (i + 1) S' := by
  obtain ⟨hi0, hB⟩ := hB
  obtain ⟨y, d, X, Y, -, -, -, -, -, rfl⟩ :=
    pickStep_free_inv hi (by unfold pickBase; omega) hrun
  refine ⟨_, _, _, rfl, Nat.succ_pos _, ?_⟩
  have h1 : BadTop (N - i - min i p + 1) (S.eraseIdx (pickBase N p i)) :=
    hB.eraseIdx_ge (by unfold pickBase; omega)
  exact (h1.eraseIdx (j := d)).mono (by omega)

theorem pickStep_pinned_good (hcoms : ∀ j, (coms j).size = 20) {i : ℕ} (hi : i < p)
    (hw : witGroupStart p i + 6 ≤ w.length) (hNi : 2 * i + 2 ≤ N)
    (hsmall : N + 4 * i + 4 < 2 ^ 31) {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hG : PickGood ops coms p w i S)
    (hrun : Runs ops ver script (segwitPickStep N p i) (mkSt S n pc pb) st') :
    ∃ S' n' pc', st' = mkSt S' n' pc' pb ∧ PickInv ops coms p w (i + 1) S' := by
  obtain ⟨es, tags, pool, hes, htags, hpool, hrunp, rfl, hH, hT⟩ := hG
  have hmin : min i p = i := by omega
  have hb : pickBase N p i = pool.length + 4 * i := by unfold pickBase; omega
  have hk : pinDepth N p i = pool.length - 1 + 4 * i := by unfold pinDepth; omega
  obtain ⟨y, d, X, Y, y2, y3, d2, X2, T, hy, hd, hX, hY, hhash, hy2, h30, h3, hd2, hX2, hT', hR,
    rfl⟩ := pickStep_pinned_inv hi (by rw [hb]; omega) hrun
  refine ⟨_, _, _, rfl, ?_⟩
  have hnd : pool.Nodup := ((PQSB.poolRun_perm p es 0 _ tags pool hrunp).nodup_iff.mpr
    (List.nodup_finRange N)).of_append_right
  have hGlen := witGroups_length p w 0 i
  have hAlen : (pool.map coms).length = pool.length := List.length_map _
  rw [hb] at hy hY
  rw [hk] at hy2 hX2 hT' ⊢
  rw [drop_group_pinned hw] at hy hX hY hy2 hX2 hT' ⊢
  have hy' := (getElem?_app3 (j := 0) (by omega)).symm.trans hy
  have hyidx : w.getD (witGroupStart p i) ByteArray.empty = y := Option.some.inj hy'
  by_cases hdm : d < pool.length
  · have hdm' : d < (pool.map coms).length := by omega
    have hlenE : (pool.eraseIdx d).length = pool.length - 1 := by
      simp only [List.length_eraseIdx, hdm, ↓reduceIte]
    have hlen1 : ((pool.eraseIdx d).map coms).length = pool.length - 1 := by
      rw [List.length_map, hlenE]
    rw [List.getElem?_append_left hdm', List.getElem?_map, List.getElem?_eq_getElem hdm] at hX
    have hXeq : coms pool[d] = X := Option.some.inj hX
    rw [List.eraseIdx_append_of_lt_length hdm', List.eraseIdx_map] at hY hy2 hX2 hT' ⊢
    have hY' := (getElem?_app3 (j := 2) (by omega)).symm.trans hY
    have hYeq : w.getD (witGroupStart p i + 2) ByteArray.empty = Y := Option.some.inj hY'
    have hy2' := (getElem?_app3 (j := 0) (by omega)).symm.trans hy2
    have hy2y : y = y2 := hyidx.symm.trans (Option.some.inj hy2')
    subst hy2y
    have hd2' : d2 = d + i := by
      by_cases h0 : i = 0
      · rw [h30 h0, hd] at hd2
        have := Option.some.inj hd2
        omega
      · obtain ⟨a, ha, rfl⟩ := h3 h0
        rw [hd] at ha
        have ha' : (d : ℤ) = a := Option.some.inj ha
        subst ha'
        have hcast : ((d : ℤ) + (i : ℤ)) = ((d + i : ℕ) : ℤ) := by push_cast; rfl
        rw [hcast, decodeNum_encodeNum_nat (by omega)] at hd2
        have := Option.some.inj hd2
        omega
    subst hd2'
    have hE : ∀ (x : ByteArray) (R : List ByteArray),
        ((pool.eraseIdx d).map coms ++ (witGroups p w 0 i ++ x :: R)).eraseIdx
            (pool.length - 1 + 4 * i) =
          (pool.eraseIdx d).map coms ++ (witGroups p w 0 i ++ R) :=
      fun x R => eraseIdx_app3 (j := 0) (by omega)
    rw [hE] at hX2 hT' ⊢
    by_cases hdi : d + i < pool.length - 1
    · have hdi' : d + i < (pool.eraseIdx d).length := by omega
      have hdi'' : d + i < ((pool.eraseIdx d).map coms).length := by omega
      have hlenE2 : ((pool.eraseIdx d).eraseIdx (d + i)).length = pool.length - 2 := by
        simp only [List.length_eraseIdx, hdm, hdi, ↓reduceIte]
        omega
      have hlen2 : (((pool.eraseIdx d).eraseIdx (d + i)).map coms).length = pool.length - 2 := by
        rw [List.length_map, hlenE2]
      rw [List.getElem?_append_left hdi'', List.getElem?_map, List.getElem?_eq_getElem hdi']
        at hX2
      have hX2eq : coms (pool.eraseIdx d)[d + i] = X2 := Option.some.inj hX2
      rw [List.eraseIdx_append_of_lt_length hdi'', List.eraseIdx_map] at hT' ⊢
      have hT1 := (getElem?_app3 (j := 4) (by omega)).symm.trans hT'
      have hT2 := (getElem?_append_at (A := witGroup4 p w i) (j := 0) rfl).symm.trans hT1
      have hTeq : w.getD (witGroupStart p i + 5) ByteArray.empty = T := Option.some.inj hT2
      have hfin : ∀ (x : ByteArray) (R : List ByteArray),
          (((pool.eraseIdx d).eraseIdx (d + i)).map coms ++
            (witGroups p w 0 i ++ (witGroup4 p w i ++ x :: R))).eraseIdx
              (pool.length - 1 + 4 * i + 3) =
            ((pool.eraseIdx d).eraseIdx (d + i)).map coms ++
              (witGroups p w 0 i ++ (witGroup4 p w i ++ R)) := by
        intro x R
        rw [eraseIdx_app3 (j := 4) (by omega),
          eraseIdx_append_at (A := witGroup4 p w i) (k := 4) (j := 0) rfl]
        rfl
      rw [hfin]
      have hrun' := poolRun_snoc hrunp
        (by rw [hes]; exact poolRun_single_pinned hi hnd hdm (List.getElem?_eq_getElem hdi'))
      refine Or.inl ⟨es ++ [pool[d]], tags ++ [(pool.eraseIdx d)[d + i]],
        (pool.eraseIdx d).eraseIdx (d + i), by simp [hes],
        by simp only [List.length_append, List.length_singleton, htags]; omega,
        by rw [hlenE2]; omega, hrun', ?_, ?_, ?_⟩
      · rw [witGroups_concat, witGroupStart_succ_pinned hi, Nat.zero_add, List.append_assoc]
      · rw [List.map_append, List.range_succ, List.map_append, hH, List.map_singleton,
          List.map_singleton, hXeq, hYeq, hhash]
      · have hmin' : min (i + 1) p = min i p + 1 := by omega
        rw [hmin', List.map_append, List.range_succ, List.map_append, hT, List.map_singleton,
          List.map_singleton, hX2eq, hmin, hTeq, hR]
    · have hB : BadTop (pool.length - 1) ((pool.eraseIdx d).map coms ++
          (witGroups p w 0 i ++ (witGroup4 p w i ++
            w.getD (witGroupStart p i + 5) ByteArray.empty :: w.drop (witGroupStart p i + 6)))) :=
        badTop_map_append hcoms (by omega) _
      exact Or.inr ⟨Nat.succ_pos _,
        ((hB.eraseIdx_ge (j := d + i) (by omega)).eraseIdx_ge
          (j := pool.length - 1 + 4 * i + 3) (by omega)).mono (by omega)⟩
  · have hB : BadTop pool.length (pool.map coms ++ (witGroups p w 0 i ++
        w.getD (witGroupStart p i) ByteArray.empty :: (witGroup4 p w i ++
          w.getD (witGroupStart p i + 5) ByteArray.empty :: w.drop (witGroupStart p i + 6)))) :=
      badTop_map_append hcoms le_rfl _
    have hB1 := hB.eraseIdx_ge (j := d) (by omega)
    by_cases h0 : i = 0
    · exfalso
      obtain ⟨x, hx, hxs⟩ := hB1 (pool.length - 1) (by omega)
      have hidx : pool.length - 1 + 4 * i = pool.length - 1 := by omega
      rw [hidx, hx] at hy2
      rw [h30 h0, ← Option.some.inj hy2, decodeNum_none_of_size (by rw [hxs]; decide)] at hd2
      cases hd2
    · have hB2 := BadTop.pinned_tail (m := pool.length - 1) (k := pool.length - 1 + 4 * i)
        (d2 := d2) (hB1.mono (by omega)) (by omega)
      exact Or.inr ⟨Nat.succ_pos _, hB2.mono (by omega)⟩

theorem pickStep_pinned_bad {i : ℕ} (hi : i < p) (hNi : 2 * i + 2 ≤ N)
    (hsmall : N + 4 * i + 4 < 2 ^ 31) {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hB : PickBad N p i S)
    (hrun : Runs ops ver script (segwitPickStep N p i) (mkSt S n pc pb) st') :
    ∃ S' n' pc', st' = mkSt S' n' pc' pb ∧ PickBad N p (i + 1) S' := by
  obtain ⟨hi0, hB⟩ := hB
  obtain ⟨y, d, X, Y, y2, y3, d2, X2, T, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ :=
    pickStep_pinned_inv hi (by unfold pickBase; omega) hrun
  refine ⟨_, _, _, rfl, Nat.succ_pos _, ?_⟩
  have h1 : BadTop (N - i - min i p) (S.eraseIdx d) := hB.eraseIdx
  have h2 := BadTop.pinned_tail (m := N - i - min i p - 1) (k := pinDepth N p i) (d2 := d2)
    (h1.mono (by omega)) (by unfold pinDepth; omega)
  exact h2.mono (by omega)

/-- **One selection block preserves the invariant.** -/
theorem pickStep_inv {h : ℕ} (hcoms : ∀ j, (coms j).size = 20) (hNp : h + p ≤ N)
    (hwlen : w.length = 1 + 5 * h + p) {i : ℕ} (hih : i < h)
    (hsmall : N + 4 * h + 4 < 2 ^ 31) {S : Stack} {n pc pb : ℕ} {st' : ExecState}
    (hI : PickInv ops coms p w i S)
    (hrun : Runs ops ver script (segwitPickStep N p i) (mkSt S n pc pb) st') :
    ∃ S' n' pc', st' = mkSt S' n' pc' pb ∧ PickInv ops coms p w (i + 1) S' := by
  by_cases hi : i < p
  · rcases hI with hG | hB
    · exact pickStep_pinned_good hcoms hi (by unfold witGroupStart; omega) (by omega) (by omega)
        hG hrun
    · obtain ⟨S', n', pc', h1, h2⟩ := pickStep_pinned_bad hi (by omega) (by omega) hB hrun
      exact ⟨S', n', pc', h1, Or.inr h2⟩
  · rcases hI with hG | hB
    · exact pickStep_free_good hcoms hi (by unfold witGroupStart; omega) (by omega) (by omega)
        hG hrun
    · obtain ⟨S', n', pc', h1, h2⟩ := pickStep_free_bad hi (by omega) (by omega) hB hrun
      exact ⟨S', n', pc', h1, Or.inr h2⟩

/-- **The selection phase preserves the invariant.** -/
theorem pickPhase_inv {h : ℕ} (hcoms : ∀ j, (coms j).size = 20) (hNp : h + p ≤ N)
    (hwlen : w.length = 1 + 5 * h + p) (hsmall : N + 4 * h + 4 < 2 ^ 31)
    {S : Stack} {n pc pb : ℕ} {st' : ExecState} (hI : PickInv ops coms p w 0 S)
    (hrun : Runs ops ver script (segwitPickPhase N h p) (mkSt S n pc pb) st') :
    ∃ S' n' pc', st' = mkSt S' n' pc' pb ∧ PickInv ops coms p w h S' := by
  have hpar : ∀ s ∈ (List.range h).map (segwitPickStep N p), Parses s := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    have hi' : i < h := List.mem_range.mp hi
    exact parses_pickStep (by omega)
  have key := runs_concat_inv (ops := ops) (ver := ver) (script := script) hpar
    (fun k st => ∃ S' n' pc', st = mkSt S' n' pc' pb ∧ PickInv ops coms p w k S')
    (by
      intro k hk st1 st2 ⟨S1, n1, pc1, hst1, hI1⟩ hr
      subst hst1
      have hk' : k < h := by simpa using hk
      rw [List.getElem_map, List.getElem_range] at hr
      exact pickStep_inv hcoms hNp hwlen hk' hsmall hI1 hr)
    (mkSt S n pc pb) st' ⟨S, n, pc, rfl, hI⟩ hrun
  simpa using key

theorem pickGood_zero (ops : CryptoOps) (coms : Fin N → ByteArray) (p : ℕ) (w : List ByteArray) :
    PickGood ops coms p w 0 ((List.finRange N).map coms ++ w) :=
  ⟨[], [], List.finRange N, rfl, by simp, by simp, PQSB.poolRun_nil _ _ _,
    by simp [witGroups_zero, witGroupStart], by simp, by simp⟩

end Pick

/-! ### The ECDSA blocks -/

theorem mkSt_eq {S S' : Stack} {n n' pc pc' pb pb' : ℕ} (hS : S = S') (hn : n = n')
    (hpc : pc = pc') (hpb : pb = pb') : mkSt S n pc pb = mkSt S' n' pc' pb' := by
  subst hS hn hpc hpb; rfl

theorem finRange_filter_lt (h k : ℕ) :
    (List.finRange h).filter (fun j => decide (0 ≤ j.val) && decide (j.val < k)) =
      (List.finRange h).take k := by
  have hsub : List.finRange h = (List.finRange h).take k ++ (List.finRange h).drop k :=
    (List.take_append_drop k _).symm
  conv_lhs => rw [hsub]
  rw [List.filter_append]
  have hleft : ((List.finRange h).take k).filter
      (fun j => decide (0 ≤ j.val) && decide (j.val < k)) = (List.finRange h).take k := by
    apply List.filter_eq_self.mpr
    intro j hj
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hj
    simp only [List.length_take, List.length_finRange] at hm
    simp [List.getElem_take, List.getElem_finRange]
    omega
  have hright : ((List.finRange h).drop k).filter
      (fun j => decide (0 ≤ j.val) && decide (j.val < k)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j hj
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hj
    simp [List.getElem_drop, List.getElem_finRange]
  rw [hleft, hright, List.append_nil]

theorem getElem_finRange' {h k : ℕ} (hk : k < h) (hk' : k < (List.finRange h).length) :
    (List.finRange h)[k] = ⟨k, hk⟩ := by
  ext; simp

section Gates

variable {N h : ℕ} {coms : Fin N → ByteArray} {pub : ByteArray} {limits : Fin h → ℕ} {p : ℕ}
  {w : List ByteArray}

theorem segwitGatesRange_eq_take (limits : Fin h → ℕ) (k : ℕ) :
    segwitGatesRange limits 0 k =
      concatBytes (((List.finRange h).map fun i => segwitGate (limits i)).take k) := by
  unfold segwitGatesRange
  rw [finRange_filter_lt, List.map_take]

theorem segwitGatesRange_zero_size (limits : Fin h → ℕ) :
    (segwitGatesRange limits 0 0).size = 0 := by
  rw [segwitGatesRange_eq_take, List.take_zero, concatBytes_nil]
  rfl

theorem segwitGatesRange_succ_size (limits : Fin h → ℕ) {k : ℕ} (hk : k < h) :
    (segwitGatesRange limits 0 (k + 1)).size =
      (segwitGatesRange limits 0 k).size + (segwitGate (limits ⟨k, hk⟩)).size := by
  rw [segwitGatesRange_eq_take, segwitGatesRange_eq_take, List.take_add_one, concatBytes_append,
    ByteArray.size_append, List.getElem?_eq_getElem (by simpa using hk), List.getElem_map,
    getElem_finRange' hk, Option.toList_some, concatBytes_cons, concatBytes_nil,
    ByteArray.size_append]
  rfl

theorem segwitSepOffset_succ' (coms : Fin N → ByteArray) (limits : Fin h → ℕ) (p : ℕ) {k : ℕ}
    (hk : k < h) :
    segwitSepOffset coms limits p ⟨k + 1, by omega⟩ =
      (segwitPrefix (h := h) coms p).size + (segwitGatesRange limits 0 k).size +
        (segwitGateBeforeSep (limits ⟨k, hk⟩)).size + 1 := by
  simp [segwitSepOffset]

/-- The four signature checks of the ECDSA block of position `j`: `(H, A)` and `(T, B)` on the
script code of the block's start, `(H, B)` and `(T, A)` on the code after its separator, and
the size of `T`. -/
def GateChecks (ops : CryptoOps) (ver : SigVersion) (script : ByteArray)
    (coms : Fin N → ByteArray) (limits : Fin h → ℕ) (p : ℕ) (w : List ByteArray) (j : Fin h) :
    Prop :=
  checkSig ops ver (singleSigScriptCode ver script (segwitSepOffset coms limits p j.castSucc)
    (witH h p w j)) (witH h p w j) (witA h p w j) = some true ∧
  (witT h p w j).size = limits j ∧
  checkSig ops ver (singleSigScriptCode ver script (segwitSepOffset coms limits p j.castSucc)
    (witT h p w j)) (witT h p w j) (witB h p w j) = some true ∧
  checkSig ops ver (singleSigScriptCode ver script (segwitSepOffset coms limits p j.succ)
    (witH h p w j)) (witH h p w j) (witB h p w j) = some true ∧
  checkSig ops ver (singleSigScriptCode ver script (segwitSepOffset coms limits p j.succ)
    (witT h p w j)) (witT h p w j) (witA h p w j) = some true

/-- **The ECDSA blocks.** Started after the prefix on the blocks `B, H, A, T` of all positions,
an accepting run consumes them, performs the four checks of every position on the script codes
that `OP_CODESEPARATOR` selects, and leaves the code of the last separator in force. -/
theorem gates_inv (hlim : ∀ i, limits i ≤ MAX_PUSH) {R0 : Stack} {n : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (segwitGatesFrom limits 0)
      (mkSt (witGroups p w 0 h ++ R0) n (segwitPrefix (h := h) coms p).size 0) st') :
    (∃ n' pc', st' = mkSt R0 n' pc' (segwitSepOffset coms limits p (Fin.last h))) ∧
      ∀ j : Fin h, GateChecks ops ver script coms limits p w j := by
  rw [segwitGatesFrom_zero] at hrun
  have hpar : ∀ s ∈ (List.finRange h).map (fun i => segwitGate (limits i)), Parses s := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs
    exact parses_gate (lt_of_le_of_lt (hlim i) (by decide))
  have key := runs_concat_inv (ops := ops) (ver := ver) (script := script) hpar
    (fun k st => ∃ (hk : k ≤ h) (n' : ℕ), st = mkSt (witGroups p w k (h - k) ++ R0) n'
        ((segwitPrefix (h := h) coms p).size + (segwitGatesRange limits 0 k).size)
        (segwitSepOffset coms limits p ⟨k, by omega⟩) ∧
      ∀ j : Fin h, j.val < k → GateChecks ops ver script coms limits p w j)
    (by
      intro k hk st1 st2 ⟨hkh, n1, hst1, hch⟩ hr
      subst hst1
      have hk' : k < h := by simpa using hk
      rw [List.getElem_map, getElem_finRange' hk'] at hr
      have hsub : h - k = (h - (k + 1)) + 1 := by omega
      rw [hsub, witGroups_cons] at hr
      obtain ⟨B, H, A, T, R, hS, c1, hsz, c2, c3, c4, rfl⟩ :=
        gate_inv (lt_of_le_of_lt (hlim _) (by decide)) hr
      simp only [witGroup4, List.cons_append, List.nil_append, List.cons.injEq] at hS
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hS
      refine ⟨hk', n1 + 11, mkSt_eq rfl rfl ?_ ?_, ?_⟩
      · rw [segwitGatesRange_succ_size limits hk']; omega
      · exact (segwitSepOffset_succ' coms limits p hk').symm
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
        · exact hch j hj
        · obtain rfl : j = ⟨k, hk'⟩ := Fin.ext hj
          rw [← segwitSepOffset_succ' coms limits p hk'] at c3 c4
          exact ⟨c1, hsz, c2, c3, c4⟩)
    (mkSt (witGroups p w 0 h ++ R0) n (segwitPrefix (h := h) coms p).size 0) st'
    ⟨Nat.zero_le _, n, mkSt_eq (by simp) rfl (by rw [segwitGatesRange_zero_size]; rfl)
      (by simp [segwitSepOffset]), fun j hj => absurd hj (Nat.not_lt_zero _)⟩ hrun
  simp only [List.length_map, List.length_finRange] at key
  obtain ⟨_, n', hst, hch⟩ := key
  refine ⟨⟨n', _, hst.trans (mkSt_eq (by simp [witGroups_zero]) rfl rfl rfl)⟩,
    fun j => hch j j.isLt⟩

/-- **A commitment where a public key is expected.** If the cleanup leaves a 20-byte item on
top, the first ECDSA block takes it as the public key `B` and its `OP_CHECKSIGVERIFY` fails. -/
theorem gates_bad (hlim : ∀ i, limits i ≤ MAX_PUSH) (h0 : 0 < h) {S : Stack} {x : ByteArray}
    (hx : S[0]? = some x) (hxs : x.size = 20) {n pc pb : ℕ} {st' : ExecState}
    (hrun : Runs ops ver script (segwitGatesFrom limits 0) (mkSt S n pc pb) st') : False := by
  rw [segwitGatesFrom_zero] at hrun
  have hpar : ∀ s ∈ (List.finRange h).map (fun i => segwitGate (limits i)), Parses s := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs
    exact parses_gate (lt_of_le_of_lt (hlim i) (by decide))
  have key := runs_concat_inv (ops := ops) (ver := ver) (script := script) hpar
    (fun k st => (k = 0 → st = mkSt S n pc pb) ∧ (0 < k → False))
    (by
      intro k hk st1 st2 ⟨h1, h2⟩ hr
      refine ⟨fun hk0 => absurd hk0 (Nat.succ_ne_zero k), fun _ => ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [h1 rfl, List.getElem_map] at hr
        obtain ⟨B, H, A, T, R, rfl, -, -, c2, -, -, -⟩ :=
          gate_inv (lt_of_le_of_lt (hlim _) (by decide)) hr
        have hB : B = x := Option.some.inj hx
        have hsz := isValidPubkey_size (checkSig_true_parse c2).2
        rw [hB] at hsz
        omega
      · exact h2 hk0)
    (mkSt S n pc pb) st' ⟨fun _ => rfl, fun hk0 => absurd hk0 (lt_irrefl 0)⟩ hrun
  exact key.2 (by simpa using h0)

/-! ### The whole script -/

theorem witOrdSig_of_drop {k : ℕ} {sig : ByteArray} (hd : w.drop k = [sig]) :
    witOrdSig w = sig := by
  have hw : w.take k ++ [sig] = w := by rw [← hd, List.take_append_drop]
  unfold witOrdSig
  rw [← hw]
  simp

/-- **Appendix `app:script`, selection and opening checks, on the level of the interpreter.**
An accepting run of the script on the witness `w` determines entries `es` at the positions and
pins' entries `tags` that the pool rule accepts; the openings and tags in `w` hash to the
commitments of these entries; and every signature check of the ECDSA blocks and the final one
succeeded on the script code that its `OP_CODESEPARATOR` selects. No assumption on the hash
functions is used. -/
theorem segwit_run_core (hp : p ≤ h) (hNp : h + p ≤ N)
    (hcoms : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hlim : ∀ i, limits i ≤ MAX_PUSH) (hsmall : N + 4 * h + 4 < 2 ^ 31)
    {st : ExecState} {top : ByteArray}
    (hrun : Runs ops ver script (segwitPinScript coms pub limits p) (mkSt w 0 0 0) st)
    (hstk : st.stack = [top]) (htop : castToBool top = true) :
    ∃ es tags pool : List (Fin N), es.length = h ∧ tags.length = p ∧
      PQSB.poolRun p 0 (List.finRange N) es = some (tags, pool) ∧
      es.map coms = (List.range h).map
        (fun j => ops.hash160 (w.getD (witGroupStart p j + 2) ByteArray.empty)) ∧
      tags.map coms = (List.range p).map
        (fun j => ops.ripemd160 (w.getD (witGroupStart p j + 5) ByteArray.empty)) ∧
      (∀ j : Fin h, GateChecks ops ver script coms limits p w j) ∧
      checkSig ops ver (singleSigScriptCode ver script
        (segwitSepOffset coms limits p (Fin.last h)) (witOrdSig w)) (witOrdSig w) pub
          = some true := by
  have hwlen := segwit_run_witness_len hp hNp hcoms hpub hlim hsmall hrun hstk
  rw [segwit_run_phases hcoms hpub hlim hsmall] at hrun
  obtain ⟨st1, st2, st3, st4, hA, hB, hC, hD, hE⟩ := hrun
  have hpc1 := hA.pc
  have hpc2 := hB.pc
  have hpc3 := hC.pc
  rw [segwitPushComs_eq] at hA
  have hA' := runs_pushes_inv (by
    intro b hb
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
    rw [hcoms]; decide) hA
  subst hA'
  have hG0 : PickInv ops coms p w 0
      ((List.map coms (List.finRange N).reverse).reverse ++ w) := by
    rw [← List.map_reverse, List.reverse_reverse]
    exact Or.inl (pickGood_zero ops coms p w)
  obtain ⟨S2, n2, pc2, rfl, hI⟩ := pickPhase_inv hcoms hNp hwlen hsmall hG0 hB
  obtain ⟨hrem, rfl⟩ := dropPool_inv hC
  have hpre : (segwitPrefix (h := h) coms p).size = (segwitPushComs coms).size +
      (segwitPickPhase N h p).size + (segwitDropPool (N - h - min h p)).size := by
    simp only [segwitPrefix, ByteArray.size_append]
  dsimp only at hpc1 hpc2 hpc3
  rcases hI with hG | hBad
  · obtain ⟨es, tags, pool, hes, htags, hpool, hrunp, rfl, hH, hT⟩ := hG
    have hmin : min h p = p := by omega
    have hst3 : mkSt ((List.map coms pool ++
          (witGroups p w 0 h ++ List.drop (witGroupStart p h) w)).drop (N - h - min h p))
          (n2 + (N - h - min h p) / 2 + (N - h - min h p) % 2)
          (pc2 + (segwitDropPool (N - h - min h p)).size) 0 =
        mkSt (witGroups p w 0 h ++ List.drop (witGroupStart p h) w)
          (n2 + (N - h - min h p) / 2 + (N - h - min h p) % 2)
          (segwitPrefix (h := h) coms p).size 0 :=
      mkSt_eq (List.drop_left' (by rw [List.length_map]; omega)) rfl (by omega) rfl
    rw [hst3] at hD
    obtain ⟨⟨n4, pc4, rfl⟩, hch⟩ := gates_inv hlim hD
    obtain ⟨sig, R, ok, hdrop, hok, rfl⟩ := ordTail_inv hpub hE
    obtain ⟨htop', hR⟩ := List.cons.inj hstk
    subst hR
    rw [← htop', castToBool_boolBytes] at htop
    subst htop
    rw [← witOrdSig_of_drop hdrop] at hok
    exact ⟨es, tags, pool, hes, by omega, hrunp, hH, by rw [hmin] at hT; exact hT, hch, hok⟩
  · exfalso
    obtain ⟨h0, hBT⟩ := hBad
    obtain ⟨x, hx, hxs⟩ := hBT (N - h - min h p) (Nat.lt_succ_self _)
    exact gates_bad hlim h0 (by rw [List.getElem?_drop]; exact hx) hxs hD

/-- A commitment push has at least one byte. -/
theorem one_le_encodePush_size {b : ByteArray} (hb : b.size = 20) : 1 ≤ (encodePush b).size := by
  have he : encodePush b = ByteArray.mk #[UInt8.ofNat 20] ++ b := by simp [encodePush, hb]
  rw [he, ByteArray.size_append]
  exact Nat.le_add_right 1 _

theorem length_le_concatBytes_size {α : Type*} (f : α → ByteArray) (hf : ∀ a, 1 ≤ (f a).size)
    (l : List α) : l.length ≤ (concatBytes (l.map f)).size := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, concatBytes_cons, ByteArray.size_append, List.length_cons]
    have := hf a
    omega

/-- The script-size limit of the interpreter keeps every depth of the script a small number. -/
theorem segwit_small (hNp : h + p ≤ N) (hcoms : ∀ j, (coms j).size = 20)
    (hsz : (segwitPinScript coms pub limits p).size ≤ MAX_SCRIPT) :
    N + 4 * h + 4 < 2 ^ 31 := by
  have h1 : N ≤ (segwitPushComs coms).size := by
    have := length_le_concatBytes_size (fun j => encodePush (coms j))
      (fun j => one_le_encodePush_size (hcoms j)) (List.finRange N).reverse
    simpa [segwitPushComs] using this
  simp only [segwitPinScript, segwitPrefix, ByteArray.size_append] at hsz
  have hmax : MAX_SCRIPT = 10000 := rfl
  omega

end Gates

/-! ## Layer 1: what an accepted spend proves

No hypothesis on the hash functions enters this layer: the certificate records which
commitments the run selected, and `SegwitExtracted` states hash equalities on the items of the
witness, not preimages. -/

/-- The selection of an accepted spend: the entry opened at each position and the entry taken by
each pin. -/
structure SegwitCert (N h p : ℕ) where
  es   : Fin h → Fin N
  tags : Fin p → Fin N

/-- **What an accepted spend of PQSB-segwit proves about its witness `w`** (Appendix
`app:script`, "Selection and opening checks"). For the selection `c`:

* the witness has `1 + 5h + p` items;
* the entries at the positions are distinct, and the pool rule accepts them with the pins'
  entries `c.tags`;
* the opening of position `i` hashes to the commitment of `c.es i`, and the tag of pin `j`
  hashes to the commitment of `c.tags j`;
* at every position the opening `H` and the short signature `T` are strict DER signatures with
  nonzero scalars, `T` has the size the script fixes, and the four ECDSA verifications hold,
  each on the digest of the script code that the `OP_CODESEPARATOR`s select;
* the ordinary signature verifies on the code after the last separator. -/
structure SegwitExtracted {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (ops : CryptoOps) (C : CurveData q E)
    (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E)
    {N h : ℕ} (coms : Fin N → ByteArray) (pub : ByteArray)
    (limits : Fin h → ℕ) (p : ℕ) (w : List ByteArray) (c : SegwitCert N h p) : Prop where
  w_len        : w.length = 1 + 5 * h + p
  es_inj       : Function.Injective c.es
  picks_eq     : PQSB.picks N p (List.ofFn c.es) = some (List.ofFn c.tags)
  h_commit     : ∀ i : Fin h, ops.hash160 (witH h p w i) = coms (c.es i)
  tag_commit   : ∀ j : Fin p, ops.ripemd160 (witTag h p w j) = coms (c.tags j)
  H_sig        : ∀ i : Fin h, ∃ r s v,
    parseStrictDER (witH h p w i) = some (r, s, v) ∧ 0 < r ∧ r < q ∧ 0 < s ∧ s < q
  T_sig        : ∀ i : Fin h, ∃ x t v,
    parseStrictDER (witT h p w i) = some (x, t, v) ∧
    0 < x ∧ x < q ∧ 0 < t ∧ t < q ∧
    (witT h p w i).size = limits i ∧
    derLen x + derLen t + 7 ≤ limits i
  gate_ecv     : ∀ i : Fin h,
    ∃ (A B : E) (rH sH : ℕ) (vH : Fin 256) (xT tT : ℕ) (vT : Fin 256),
      decodePt (witA h p w i) = some A ∧ decodePt (witB h p w i) = some B ∧
      parseStrictDER (witH h p w i) = some (rH, sH, vH) ∧
      parseStrictDER (witT h p w i) = some (xT, tT, vT) ∧
      0 < rH ∧ rH < q ∧ 0 < sH ∧ sH < q ∧
      0 < xT ∧ xT < q ∧ 0 < tT ∧ tT < q ∧
      derLen xT + derLen tT + 7 ≤ limits i ∧
      ECV C.G C.xc A (dig .witnessV0 (segwitCodeAfterSep coms pub limits p i.castSucc) vH)
        (rH : ZMod q) (sH : ZMod q) ∧
      ECV C.G C.xc B (dig .witnessV0 (segwitCodeAfterSep coms pub limits p i.succ) vH)
        (rH : ZMod q) (sH : ZMod q) ∧
      ECV C.G C.xc B (dig .witnessV0 (segwitCodeAfterSep coms pub limits p i.castSucc) vT)
        (xT : ZMod q) (tT : ZMod q) ∧
      ECV C.G C.xc A (dig .witnessV0 (segwitCodeAfterSep coms pub limits p i.succ) vT)
        (xT : ZMod q) (tT : ZMod q)
  ord_ecv      : ∃ (P : E) (rO sO : ℕ) (vO : Fin 256),
      decodePt pub = some P ∧
      parseStrictDER (witOrdSig w) = some (rO, sO, vO) ∧
      0 < rO ∧ rO < q ∧ 0 < sO ∧ sO < q ∧
      ECV C.G C.xc P (dig .witnessV0 (segwitCodeAfterSep coms pub limits p (Fin.last h)) vO)
        (rO : ZMod q) (sO : ZMod q)

/-- **The witness of an accepted spend has exactly `1 + 5h + p` items.** The bound on the
depths that the script pushes follows from the script-size limit of the interpreter. -/
theorem segwit_accept_witness_len
    (ops : CryptoOps) {N h : ℕ} (coms : Fin N → ByteArray) (pub : ByteArray)
    (limits : Fin h → ℕ) (p : ℕ) (hp : p ≤ h) (hNp : h + p ≤ N)
    (hcoms : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hlim : ∀ i, limits i ≤ MAX_PUSH)
    (w : List ByteArray)
    (hacc : evalSegwitV0 ops (segwitPinScript coms pub limits p) w = true) :
    w.length = 1 + 5 * h + p := by
  rw [evalSegwitV0_true_iff] at hacc
  obtain ⟨hsz, -, -, st, top, hrun, -, hstk, -⟩ := hacc
  exact segwit_run_witness_len hp hNp hcoms hpub hlim (segwit_small hNp hcoms hsz) hrun hstk

section Layer1

variable {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]

/-- The four signature checks of one ECDSA block, read as ECDSA verification conditions. -/
theorem gate_ecv_of_checks {ops : CryptoOps} {C : CurveData q E}
    {dig : SigVersion → ByteArray → Fin 256 → ZMod q} {decodePt : ByteArray → Option E}
    (hspec : CryptoSpec ops C dig decodePt)
    {N h : ℕ} {coms : Fin N → ByteArray} {pub : ByteArray} {limits : Fin h → ℕ} {p : ℕ}
    {w : List ByteArray} (i : Fin h)
    (hch : GateChecks ops .witnessV0 (segwitPinScript coms pub limits p) coms limits p w i) :
    ∃ (A B : E) (rH sH : ℕ) (vH : Fin 256) (xT tT : ℕ) (vT : Fin 256),
      decodePt (witA h p w i) = some A ∧ decodePt (witB h p w i) = some B ∧
      parseStrictDER (witH h p w i) = some (rH, sH, vH) ∧
      parseStrictDER (witT h p w i) = some (xT, tT, vT) ∧
      0 < rH ∧ rH < q ∧ 0 < sH ∧ sH < q ∧
      0 < xT ∧ xT < q ∧ 0 < tT ∧ tT < q ∧
      derLen xT + derLen tT + 7 ≤ limits i ∧
      ECV C.G C.xc A (dig .witnessV0 (segwitCodeAfterSep coms pub limits p i.castSucc) vH)
        (rH : ZMod q) (sH : ZMod q) ∧
      ECV C.G C.xc B (dig .witnessV0 (segwitCodeAfterSep coms pub limits p i.succ) vH)
        (rH : ZMod q) (sH : ZMod q) ∧
      ECV C.G C.xc B (dig .witnessV0 (segwitCodeAfterSep coms pub limits p i.castSucc) vT)
        (xT : ZMod q) (tT : ZMod q) ∧
      ECV C.G C.xc A (dig .witnessV0 (segwitCodeAfterSep coms pub limits p i.succ) vT)
        (xT : ZMod q) (tT : ZMod q) ∧
      (witT h p w i).size = limits i := by
  obtain ⟨c1, hsz, c2, c3, c4⟩ := hch
  have hcode : ∀ (k : Fin (h + 1)) (sig : ByteArray),
      singleSigScriptCode .witnessV0 (segwitPinScript coms pub limits p)
        (segwitSepOffset coms limits p k) sig = segwitCodeAfterSep coms pub limits p k :=
    fun k _ => segwitPinScript_extract_sep coms pub limits p k
  rw [hcode] at c1 c2 c3 c4
  obtain ⟨rH, sH, vH, hpH, -, hr0, hrq, hs0, hsq, A, hA, e1⟩ := checkSig_eq_some_true hspec c1
  obtain ⟨xT, tT, vT, hpT, -, hx0, hxq, ht0, htq, B, hB, e2⟩ := checkSig_eq_some_true hspec c2
  obtain ⟨r', s', v', hp', -, -, -, -, -, B', hB', e3⟩ := checkSig_eq_some_true hspec c3
  obtain ⟨x', t', v'', hp'', -, -, -, -, -, A', hA', e4⟩ := checkSig_eq_some_true hspec c4
  rw [hpH] at hp'
  obtain ⟨rfl, rfl, rfl⟩ : rH = r' ∧ sH = s' ∧ vH = v' := by simpa using hp'
  rw [hpT] at hp''
  obtain ⟨rfl, rfl, rfl⟩ : xT = x' ∧ tT = t' ∧ vT = v'' := by simpa using hp''
  rw [hB] at hB'
  obtain rfl := Option.some.inj hB'
  rw [hA] at hA'
  obtain rfl := Option.some.inj hA'
  have hlen := parseStrictDER_size hpT hx0 ht0
  exact ⟨A, B, rH, sH, vH, xT, tT, vT, hA, hB, hpH, hpT, hr0, hrq, hs0, hsq, hx0, hxq, ht0, htq,
    by omega, e1, e3, e2, e4, hsz⟩

/-- The properties `SegwitExtracted` of a selection, from the facts that a run establishes: the
pool rule, the hash equalities, the four checks of every position and the ordinary check. -/
theorem SegwitExtracted.of_checks {ops : CryptoOps} {C : CurveData q E}
    {dig : SigVersion → ByteArray → Fin 256 → ZMod q} {decodePt : ByteArray → Option E}
    (hspec : CryptoSpec ops C dig decodePt)
    {N h : ℕ} {coms : Fin N → ByteArray} {pub : ByteArray} {limits : Fin h → ℕ} {p : ℕ}
    {w : List ByteArray} {c : SegwitCert N h p}
    (hwlen : w.length = 1 + 5 * h + p)
    (hpicks : PQSB.picks N p (List.ofFn c.es) = some (List.ofFn c.tags))
    (hH : ∀ i : Fin h, ops.hash160 (witH h p w i) = coms (c.es i))
    (hT : ∀ j : Fin p, ops.ripemd160 (witTag h p w j) = coms (c.tags j))
    (hch : ∀ j : Fin h,
      GateChecks ops .witnessV0 (segwitPinScript coms pub limits p) coms limits p w j)
    (hord : checkSig ops .witnessV0
      (singleSigScriptCode .witnessV0 (segwitPinScript coms pub limits p)
        (segwitSepOffset coms limits p (Fin.last h)) (witOrdSig w)) (witOrdSig w) pub = some true) :
    SegwitExtracted ops C dig decodePt coms pub limits p w c := by
  have hgate := fun i : Fin h => gate_ecv_of_checks hspec i (hch i)
  have hcode : ∀ (k : Fin (h + 1)) (sig : ByteArray),
      singleSigScriptCode .witnessV0 (segwitPinScript coms pub limits p)
        (segwitSepOffset coms limits p k) sig = segwitCodeAfterSep coms pub limits p k :=
    fun k _ => segwitPinScript_extract_sep coms pub limits p k
  rw [hcode] at hord
  refine ⟨hwlen, PQSB.injective_of_picks hpicks, hpicks, hH, hT, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨A, B, rH, sH, vH, xT, tT, vT, -, -, hpH, -, hr0, hrq, hs0, hsq, -⟩ := hgate i
    exact ⟨rH, sH, vH, hpH, hr0, hrq, hs0, hsq⟩
  · intro i
    obtain ⟨A, B, rH, sH, vH, xT, tT, vT, -, -, -, hpT, -, -, -, -, hx0, hxq, ht0, htq, hlen,
      -, -, -, -, hsz'⟩ := hgate i
    exact ⟨xT, tT, vT, hpT, hx0, hxq, ht0, htq, hsz', hlen⟩
  · intro i
    obtain ⟨A, B, rH, sH, vH, xT, tT, vT, hA, hB, hpH, hpT, hr0, hrq, hs0, hsq, hx0, hxq, ht0,
      htq, hlen, e1, e2, e3, e4, -⟩ := hgate i
    exact ⟨A, B, rH, sH, vH, xT, tT, vT, hA, hB, hpH, hpT, hr0, hrq, hs0, hsq, hx0, hxq, ht0,
      htq, hlen, e1, e2, e3, e4⟩
  · obtain ⟨rO, sO, vO, hpO, -, hr0, hrq, hs0, hsq, P, hP, e⟩ := checkSig_eq_some_true hspec hord
    exact ⟨P, rO, sO, vO, hP, hpO, hr0, hrq, hs0, hsq, e⟩

/-- **Selection and opening checks of PQSB-segwit** (Appendix `app:script`). If the interpreter
accepts the script of the lock on the witness `w`, then `w` carries a selection `c` with all
the properties of `SegwitExtracted`. The only hypothesis on the primitives is `CryptoSpec`:
the sizes of the hash outputs and the soundness of signature verification with respect to the
abstract verification condition `ECV`. Nothing is assumed about collisions or preimages. -/
theorem segwit_accept_extract
    {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (ops : CryptoOps) (C : CurveData q E)
    (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E)
    (hspec : CryptoSpec ops C dig decodePt)
    {N h : ℕ} (coms : Fin N → ByteArray) (pub : ByteArray)
    (limits : Fin h → ℕ) (p : ℕ) (hp : p ≤ h) (hNp : h + p ≤ N)
    (hcoms : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hlim : ∀ i, limits i ≤ MAX_PUSH)
    (w : List ByteArray)
    (hacc : evalSegwitV0 ops (segwitPinScript coms pub limits p) w = true) :
    ∃ c : SegwitCert N h p, SegwitExtracted ops C dig decodePt coms pub limits p w c := by
  have hwlen := segwit_accept_witness_len ops coms pub limits p hp hNp hcoms hpub hlim w hacc
  rw [evalSegwitV0_true_iff] at hacc
  obtain ⟨hsz, -, -, st, top, hrun, -, hstk, htop⟩ := hacc
  obtain ⟨es, tags, pool, hes, htags, hrunp, hH, hT, hch, hord⟩ :=
    segwit_run_core hp hNp hcoms hpub hlim (segwit_small hNp hcoms hsz) hrun hstk htop
  obtain ⟨c, hce, hct⟩ : ∃ c : SegwitCert N h p,
      (∀ i : Fin h, es[i.val]? = some (c.es i)) ∧ (∀ j : Fin p, tags[j.val]? = some (c.tags j)) :=
    ⟨⟨fun i => es[i.val]'(by rw [hes]; exact i.isLt),
      fun j => tags[j.val]'(by rw [htags]; exact j.isLt)⟩,
      fun i => List.getElem?_eq_getElem _, fun j => List.getElem?_eq_getElem _⟩
  have hces : List.ofFn c.es = es := by
    apply List.ext_getElem?
    intro n
    rw [List.getElem?_ofFn]
    split_ifs with hn
    · exact (hce ⟨n, hn⟩).symm
    · exact (List.getElem?_eq_none (by omega)).symm
  have hctags : List.ofFn c.tags = tags := by
    apply List.ext_getElem?
    intro n
    rw [List.getElem?_ofFn]
    split_ifs with hn
    · exact (hct ⟨n, hn⟩).symm
    · exact (List.getElem?_eq_none (by omega)).symm
  have hpicks : PQSB.picks N p (List.ofFn c.es) = some (List.ofFn c.tags) := by
    rw [hces, hctags, PQSB.picks, hrunp]
    rfl
  refine ⟨c, SegwitExtracted.of_checks hspec hwlen hpicks ?_ ?_ hch hord⟩
  · intro i
    have h1 : (es.map coms)[i.val]? = some (coms (c.es i)) := by
      rw [List.getElem?_map, hce i]
      rfl
    rw [hH, List.getElem?_map, List.getElem?_range i.isLt] at h1
    exact Option.some.inj h1
  · intro j
    have h1 : (tags.map coms)[j.val]? = some (coms (c.tags j)) := by
      rw [List.getElem?_map, hct j]
      rfl
    rw [hT, List.getElem?_map, List.getElem?_range j.isLt] at h1
    exact Option.some.inj h1

end Layer1

/-! ## Layer 2: from the extracted selection to the counted event

The binding of the commitments is a hypothesis of this layer (`SegwitOpeningBound`), stated for
the witness and the selection of one execution. It is not part of `CryptoSpec` and the
interpreter does not know it. -/

section Layer2

variable {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]

/-- **The binding hypothesis for one execution.** Every selected entry is a gate entry of the
disclosure `G`, every pin's entry is in `Tg`, and the opening shown at position `i` is the
authentic one of its entry: the signature `(r, sTable (c.es i))` with hash-type byte `1`. -/
def SegwitOpeningBound {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (C : CurveData q E) {N h p : ℕ}
    (G Tg : Finset (Fin N)) (sTable : Fin N → ZMod q)
    (w : List ByteArray) (c : SegwitCert N h p) : Prop :=
  (∀ i : Fin h, c.es i ∈ G) ∧
  (∀ j : Fin p, c.tags j ∈ Tg) ∧
  (∀ i : Fin h, ∃ r s, parseStrictDER (witH h p w i) = some (r, s, 1) ∧
    (r : ZMod q) = C.r ∧ (s : ZMod q) = sTable (c.es i))

/-- **An accepted spend with bound openings is an arrangement that satisfies the relaxed
predicate at every position.** This connects the extracted selection to `PQSB.IsArrangement`
and `PQSB.RelaxedAccepts`, the objects of the counting bounds: `z k` is the digest of the code
after the `k`-th separator with byte `1`, and `y1 i`, `y0 i` are the digests of the codes
before and after the separator of position `i` with the other bytes. -/
theorem segwit_accept_relaxed
    {q : ℕ} [Fact q.Prime] {E : Type*} [AddCommGroup E] [Module (ZMod q) E]
    (ops : CryptoOps) (C : CurveData q E)
    (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E)
    {N h : ℕ} (coms : Fin N → ByteArray) (pub : ByteArray)
    (limits : Fin h → ℕ) (p : ℕ)
    (G Tg : Finset (Fin N)) (hGcard : G.card = h)
    (sTable : Fin N → ZMod q)
    (y0 y1 : Fin h → Fin 256 → ZMod q)
    (z : Fin (h + 1) → ZMod q)
    (hz : ∀ k : Fin (h + 1), dig .witnessV0 (segwitCodeAfterSep coms pub limits p k) 1 = z k)
    (hy1 : ∀ (i : Fin h) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (segwitCodeAfterSep coms pub limits p i.castSucc) v = y1 i v)
    (hy0 : ∀ (i : Fin h) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (segwitCodeAfterSep coms pub limits p i.succ) v = y0 i v)
    (w : List ByteArray) (c : SegwitCert N h p)
    (hext : SegwitExtracted ops C dig decodePt coms pub limits p w c)
    (hbind : SegwitOpeningBound C G Tg sTable w c) :
    PQSB.IsArrangement N p (h := h) G Tg c.es ∧
    ∀ i : Fin h,
      PQSB.RelaxedAccepts C (limits i) (sTable (c.es i)) (y0 i) (y1 i) (z i.succ)
        (z i.castSucc) := by
  obtain ⟨hG, hTg, hopen⟩ := hbind
  refine ⟨⟨hext.es_inj, ?_, List.ofFn c.tags, ?_, ?_⟩, ?_⟩
  · refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro e he
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
      exact hG i
    · rw [Finset.card_image_of_injective _ hext.es_inj, Finset.card_univ, Fintype.card_fin,
        hGcard]
  · rw [hext.picks_eq]
    rfl
  · intro t ht
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    exact hTg j
  · intro i
    obtain ⟨A, B, rH, sH, vH, xT, tT, vT, -, -, hpH, -, -, -, -, -, hx0, hxq, ht0, htq, hlen,
      e1, e2, e3, e4⟩ := hext.gate_ecv i
    obtain ⟨r, s, hp', hr, hs⟩ := hopen i
    rw [hpH] at hp'
    obtain ⟨rfl, rfl, rfl⟩ : rH = r ∧ sH = s ∧ vH = 1 := by simpa using hp'
    rw [hz, hr, hs] at e1 e2
    refine ⟨A, B, xT, tT, vT, hx0, hxq, ht0, htq, hlen, e1, e2, ?_, ?_⟩
    · by_cases hv : vT = 1
      · rw [PQSB.dig, ite_eq_left hv, ← hz, ← hv]
        exact e3
      · rw [PQSB.dig, ite_eq_right hv, ← hy1 i vT hv]
        exact e3
    · by_cases hv : vT = 1
      · rw [PQSB.dig, ite_eq_left hv, ← hz, ← hv]
        exact e4
      · rw [PQSB.dig, ite_eq_right hv, ← hy0 i vT hv]
        exact e4

/-- **The digest vector `z` is hit by an accepted spend with a bound selection.** Some
primitives that satisfy `CryptoSpec`, whose digests of the script codes are `z` for byte `1`
and the fixed tables `y1`, `y0` for the other bytes, accept the script on some witness whose
extracted selection satisfies the binding hypothesis. The disclosure `(G, Tg)`, the table of
secrets `sTable` and the tables `y0`, `y1` are fixed outside; only `z` varies. -/
def SegwitBoundRun (C : CurveData q E) {N h : ℕ} (coms : Fin N → ByteArray) (pub : ByteArray)
    (limits : Fin h → ℕ) (p : ℕ) (G Tg : Finset (Fin N)) (sTable : Fin N → ZMod q)
    (y0 y1 : Fin h → Fin 256 → ZMod q) (z : Fin (h + 1) → ZMod q) : Prop :=
  ∃ (ops : CryptoOps) (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E) (w : List ByteArray) (c : SegwitCert N h p),
    CryptoSpec ops C dig decodePt ∧
    (∀ k : Fin (h + 1), dig .witnessV0 (segwitCodeAfterSep coms pub limits p k) 1 = z k) ∧
    (∀ (i : Fin h) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (segwitCodeAfterSep coms pub limits p i.castSucc) v = y1 i v) ∧
    (∀ (i : Fin h) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (segwitCodeAfterSep coms pub limits p i.succ) v = y0 i v) ∧
    evalSegwitV0 ops (segwitPinScript coms pub limits p) w = true ∧
    SegwitExtracted ops C dig decodePt coms pub limits p w c ∧
    SegwitOpeningBound C G Tg sTable w c

/-- The same event with the binding hypothesis in the form that a binding argument gives: every
selection that the accepted witness carries is bound. -/
def SegwitBindingRun (C : CurveData q E) {N h : ℕ} (coms : Fin N → ByteArray) (pub : ByteArray)
    (limits : Fin h → ℕ) (p : ℕ) (G Tg : Finset (Fin N)) (sTable : Fin N → ZMod q)
    (y0 y1 : Fin h → Fin 256 → ZMod q) (z : Fin (h + 1) → ZMod q) : Prop :=
  ∃ (ops : CryptoOps) (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (decodePt : ByteArray → Option E) (w : List ByteArray),
    CryptoSpec ops C dig decodePt ∧
    (∀ k : Fin (h + 1), dig .witnessV0 (segwitCodeAfterSep coms pub limits p k) 1 = z k) ∧
    (∀ (i : Fin h) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (segwitCodeAfterSep coms pub limits p i.castSucc) v = y1 i v) ∧
    (∀ (i : Fin h) (v : Fin 256), v ≠ 1 →
      dig .witnessV0 (segwitCodeAfterSep coms pub limits p i.succ) v = y0 i v) ∧
    evalSegwitV0 ops (segwitPinScript coms pub limits p) w = true ∧
    ∀ c : SegwitCert N h p, SegwitExtracted ops C dig decodePt coms pub limits p w c →
      SegwitOpeningBound C G Tg sTable w c

/-- An accepted spend all of whose selections are bound has a bound selection: the interpreter
accepts, so `segwit_accept_extract` produces one. -/
theorem SegwitBindingRun.boundRun {C : CurveData q E} {N h : ℕ} {coms : Fin N → ByteArray}
    {pub : ByteArray} {limits : Fin h → ℕ} {p : ℕ} (hp : p ≤ h) (hNp : h + p ≤ N)
    (hcoms : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hlim : ∀ i, limits i ≤ MAX_PUSH) {G Tg : Finset (Fin N)} {sTable : Fin N → ZMod q}
    {y0 y1 : Fin h → Fin 256 → ZMod q} {z : Fin (h + 1) → ZMod q}
    (hrun : SegwitBindingRun C coms pub limits p G Tg sTable y0 y1 z) :
    SegwitBoundRun C coms pub limits p G Tg sTable y0 y1 z := by
  obtain ⟨ops, dig, decodePt, w, hspec, hz, hy1, hy0, hacc, hall⟩ := hrun
  obtain ⟨c, hext⟩ :=
    segwit_accept_extract ops C dig decodePt hspec coms pub limits p hp hNp hcoms hpub hlim w hacc
  exact ⟨ops, dig, decodePt, w, c, hspec, hz, hy1, hy0, hacc, hext, hall c hext⟩

open scoped Classical in
/-- **The accepted digest vectors lie in the counted event.** With the disclosure `(G, Tg)`,
the secrets `sTable` and the tables `y0`, `y1` fixed, the digest vectors `z` that are hit by an
accepted spend with a bound selection form a subset of the event of
`PQSB.relaxed_alpha_pinned` and `PQSB.relaxed_alpha_pinned_prob`: some arrangement of the
disclosure satisfies the relaxed predicate at every position. -/
theorem segwit_accept_event_subset (C : CurveData q E) {N h : ℕ} (coms : Fin N → ByteArray)
    (pub : ByteArray) (limits : Fin h → ℕ) (p : ℕ) (G Tg : Finset (Fin N)) (hGcard : G.card = h)
    (sTable : Fin N → ZMod q) (y0 y1 : Fin h → Fin 256 → ZMod q) :
    (Finset.univ.filter fun z : Fin (h + 1) → ZMod q =>
        SegwitBoundRun C coms pub limits p G Tg sTable y0 y1 z) ⊆
      Finset.univ.filter fun z : Fin (h + 1) → ZMod q =>
        ∃ f : Fin h → Fin N, PQSB.IsArrangement N p G Tg f ∧
          ∀ i, PQSB.RelaxedAccepts C (limits i) (sTable (f i)) (y0 i) (y1 i) (z i.succ)
            (z i.castSucc) := by
  intro z hz
  rw [Finset.mem_filter] at hz ⊢
  obtain ⟨-, ops, dig, decodePt, w, c, -, hzd, hy1d, hy0d, -, hext, hbind⟩ := hz
  exact ⟨Finset.mem_univ _, c.es, segwit_accept_relaxed ops C dig decodePt coms pub limits p
    G Tg hGcard sTable y0 y1 z hzd hy1d hy0d w c hext hbind⟩

open scoped Classical in
/-- The event with the binding hypothesis on every selection is a subset of the same counted
event. Here the acceptance by the interpreter is used: it supplies the selection. -/
theorem segwit_accept_event_subset_of_binding (C : CurveData q E) {N h : ℕ}
    (coms : Fin N → ByteArray) (pub : ByteArray) (limits : Fin h → ℕ) (p : ℕ) (hp : p ≤ h)
    (hNp : h + p ≤ N) (hcoms : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hlim : ∀ i, limits i ≤ MAX_PUSH) (G Tg : Finset (Fin N)) (hGcard : G.card = h)
    (sTable : Fin N → ZMod q) (y0 y1 : Fin h → Fin 256 → ZMod q) :
    (Finset.univ.filter fun z : Fin (h + 1) → ZMod q =>
        SegwitBindingRun C coms pub limits p G Tg sTable y0 y1 z) ⊆
      Finset.univ.filter fun z : Fin (h + 1) → ZMod q =>
        ∃ f : Fin h → Fin N, PQSB.IsArrangement N p G Tg f ∧
          ∀ i, PQSB.RelaxedAccepts C (limits i) (sTable (f i)) (y0 i) (y1 i) (z i.succ)
            (z i.castSucc) := by
  refine Finset.Subset.trans ?_
    (segwit_accept_event_subset C coms pub limits p G Tg hGcard sTable y0 y1)
  intro z hz
  rw [Finset.mem_filter] at hz ⊢
  exact ⟨hz.1, hz.2.boundRun hp hNp hcoms hpub hlim⟩

open scoped Classical in
/-- **The forgery bound of the pinned lock for accepted spends, as a probability** (Section
`sec:segwit-params`). For a uniform digest vector `z_0, …, z_h`, the probability that an
accepted spend with a bound selection exists is at most

  `A ∏ p_i + ∑_i (h)_{i+1} (∏_{j<i} p_j) Δ_i`,

with `A = arrangementCount N p h G Tg`, `p_i = pD C (limits i)` and `Δ_i = DeltaD C (limits i)`.
This is `PQSB.relaxed_alpha_pinned_prob` applied to the event of `segwit_accept_event_subset`. -/
theorem segwit_accept_prob (C : CurveData q E) (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) {N h : ℕ} (coms : Fin N → ByteArray) (pub : ByteArray)
    (limits : Fin h → ℕ) (p : ℕ)
    (hL : ∀ i, 2 * Lmax (limits i - 7 - derLen C.r.val) < q)
    (G Tg : Finset (Fin N)) (hGcard : G.card = h)
    (sTable : Fin N → ZMod q) (y0 y1 : Fin h → Fin 256 → ZMod q) :
    ((Finset.univ.filter fun z : Fin (h + 1) → ZMod q =>
        SegwitBoundRun C coms pub limits p G Tg sTable y0 y1 z).card : ℚ) / (q : ℚ) ^ (h + 1)
      ≤ arrangementCount N p h G Tg * ∏ i, pD C (limits i)
        + ∑ i : Fin h, (h.descFactorial (i + 1) : ℚ)
            * (∏ j : Fin h, if j < i then pD C (limits j) else 1) * DeltaD C (limits i) :=
  le_trans
    (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card
        (segwit_accept_event_subset C coms pub limits p G Tg hGcard sTable y0 y1)))
      (by positivity))
    (PQSB.relaxed_alpha_pinned_prob C hq hfr hneg limits hL sTable y0 y1 G Tg)

open scoped Classical in
/-- The same bound for the event with the binding hypothesis on every selection. -/
theorem segwit_accept_prob_of_binding (C : CurveData q E) (hq : q ≠ 2)
    (hfr : ∀ U : E, U ≠ 0 → C.xc U = C.r → U = C.R ∨ U = -C.R)
    (hneg : C.c ≤ (-C.r).val) {N h : ℕ} (coms : Fin N → ByteArray) (pub : ByteArray)
    (limits : Fin h → ℕ) (p : ℕ) (hp : p ≤ h) (hNp : h + p ≤ N)
    (hcoms : ∀ j, (coms j).size = 20) (hpub : pub.size ≤ MAX_PUSH)
    (hlim : ∀ i, limits i ≤ MAX_PUSH)
    (hL : ∀ i, 2 * Lmax (limits i - 7 - derLen C.r.val) < q)
    (G Tg : Finset (Fin N)) (hGcard : G.card = h)
    (sTable : Fin N → ZMod q) (y0 y1 : Fin h → Fin 256 → ZMod q) :
    ((Finset.univ.filter fun z : Fin (h + 1) → ZMod q =>
        SegwitBindingRun C coms pub limits p G Tg sTable y0 y1 z).card : ℚ) / (q : ℚ) ^ (h + 1)
      ≤ arrangementCount N p h G Tg * ∏ i, pD C (limits i)
        + ∑ i : Fin h, (h.descFactorial (i + 1) : ℚ)
            * (∏ j : Fin h, if j < i then pD C (limits j) else 1) * DeltaD C (limits i) :=
  le_trans
    (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card
        (segwit_accept_event_subset_of_binding C coms pub limits p hp hNp hcoms hpub hlim G Tg
          hGcard sTable y0 y1)))
      (by positivity))
    (PQSB.relaxed_alpha_pinned_prob C hq hfr hneg limits hL sTable y0 y1 G Tg)

end Layer2

/-! ## Accepting runs

The converse direction for the pieces of the script: conditions under which a piece runs. They
serve to exhibit an accepted spend at the end of this file. -/

section Forward

local macro "run_goal" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [evalOps_cons, evalOps_nil, Option.bind_eq_some_iff, Option.some.injEq,
    and_assoc, exists_and_left, exists_eq_left, exists_eq_left', exists_swap_and, List.cons.injEq,
    List.getElem?_cons_succ, List.getElem?_cons_zero, List.eraseIdx_cons_succ, Nat.cast_inj,
    step_roll_iff, step_pick_iff, step_hash160_iff, step_ripemd160_iff, step_equalverify_iff,
    step_add_iff, step_2drop_iff, step_drop_iff, step_over_iff, step_size_iff, step_codesep_iff,
    step_checksigverify_iff, step_checksig_iff, $ts,*])

theorem Runs.of_exists_pc {seg : ByteArray} {S S' : Stack} {n n' pc pb pb' : ℕ}
    (h : ∃ pc', Runs ops ver script seg (mkSt S n pc pb) (mkSt S' n' pc' pb')) :
    Runs ops ver script seg (mkSt S n pc pb) (mkSt S' n' (pc + seg.size) pb') := by
  obtain ⟨pc', h⟩ := h
  have hpc : pc' = pc + seg.size := h.pc
  subst hpc
  exact h

local macro "side" : tactic => `(tactic| first
  | trivial
  | assumption
  | omega
  | (simp only [List.length_cons]; omega)
  | exact mkSt_eq rfl (by omega) (by omega) rfl)

theorem runs_pushes {bs : List ByteArray} (hbs : ∀ b ∈ bs, b.size ≤ MAX_PUSH)
    {S : Stack} {n pc pb : ℕ} (hn : n ≤ MAX_OPS) (hlen : S.length + bs.length ≤ MAX_STACK) :
    Runs ops ver script (concatBytes (bs.map encodePush)) (mkSt S n pc pb)
      (mkSt (bs.reverse ++ S) n (pc + (concatBytes (bs.map encodePush)).size) pb) := by
  apply Runs.of_exists_pc
  induction bs generalizing S pc with
  | nil => exact ⟨pc, by rw [List.map_nil, concatBytes_nil, runs_empty_iff]; rfl⟩
  | cons b bs ih =>
    have hpar : ∀ s ∈ bs.map encodePush, Parses s := by
      intro s hs
      obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hs
      exact parses_push (hbs b' (by simp [hb']))
    obtain ⟨pc', h⟩ := ih (S := b :: S) (pc := pc + (encodePush b).size)
      (fun b' hb' => hbs b' (by simp [hb'])) (by simp only [List.length_cons] at hlen ⊢; omega)
    refine ⟨pc', ?_⟩
    rw [List.map_cons, concatBytes_cons,
      Runs.append_iff (parses_push (hbs b (by simp))) (parses_concatBytes hpar)]
    refine ⟨_, (runs_push_iff (hbs b (by simp))).mpr
      ⟨hn, by simp only [List.length_cons] at hlen; omega, rfl⟩, ?_⟩
    have hrev : (b :: bs).reverse ++ S = bs.reverse ++ b :: S := by simp
    rw [hrev]
    exact h

/-- A selection block without a pin runs when the index selects a commitment that the opening
hashes to. -/
theorem pickStep_free_run {N p i : ℕ} (hi : ¬ i < p) (hb : pickBase N p i + 1 < 2 ^ 31)
    {S : Stack} {n pc pb : ℕ} {y X Y : ByteArray} {d : ℕ}
    (hy : S[pickBase N p i]? = some y) (hd : decodeNum y = some (d : ℤ))
    (hX : (S.eraseIdx (pickBase N p i))[d]? = some X)
    (hY : ((S.eraseIdx (pickBase N p i)).eraseIdx d)[pickBase N p i]? = some Y)
    (hH : ops.hash160 Y = X) (hn : n + 5 ≤ MAX_OPS) (hlen : S.length + 1 ≤ MAX_STACK) :
    Runs ops ver script (segwitPickStep N p i) (mkSt S n pc pb)
      (mkSt ((S.eraseIdx (pickBase N p i)).eraseIdx d) (n + 5)
        (pc + (segwitPickStep N p i).size) pb) := by
  apply Runs.of_exists_pc
  refine ⟨pc + (encodeSmallInt (pickBase N p i)).size + 2 +
    (encodeSmallInt (pickBase N p i + 1)).size + 3, ?_⟩
  rw [runs_iff_of_parse (parse_pickStep_free hi hb)]
  have hdec := decodeNum_encodeNum_nat (n := pickBase N p i) (by omega)
  have hdec1 := decodeNum_encodeNum_nat (n := pickBase N p i + 1) (by omega)
  have e1 := length_eraseIdx_of_getElem? hy
  have e2 := length_eraseIdx_of_getElem? hX
  run_goal [step_num_iff (show pickBase N p i < 2 ^ 31 by omega), step_num_iff hb, hdec, hdec1]
  refine ⟨?_, ?_, y, hy, ?_, ?_, d, hd, X, hX, ?_, ?_, ?_, ?_, Y, hY, ?_, ?_, ?_, ?_, hH, ?_, ?_,
    ?_⟩ <;> side

/-- A pinned selection block runs when the index selects a commitment that the opening hashes
to and the shifted index selects a commitment that the tag hashes to. -/
theorem pickStep_pinned_run {N p i : ℕ} (hi : i < p) (hb : pickBase N p i + 4 < 2 ^ 31)
    {S : Stack} {n pc pb : ℕ} {y X Y y2 y3 X2 T : ByteArray} {d d2 : ℕ}
    (hy : S[pickBase N p i]? = some y) (hd : decodeNum y = some (d : ℤ)) (hX : S[d]? = some X)
    (hY : (S.eraseIdx d)[pickBase N p i + 1]? = some Y) (hH : ops.hash160 Y = X)
    (hy2 : (S.eraseIdx d)[pinDepth N p i]? = some y2)
    (h30 : i = 0 → y3 = y2)
    (h3 : i ≠ 0 → ∃ a, decodeNum y2 = some a ∧ y3 = encodeNum (a + (i : ℤ)))
    (hd2 : decodeNum y3 = some (d2 : ℤ))
    (hX2 : ((S.eraseIdx d).eraseIdx (pinDepth N p i))[d2]? = some X2)
    (hT : (((S.eraseIdx d).eraseIdx (pinDepth N p i)).eraseIdx d2)[pinDepth N p i + 3]? = some T)
    (hR : ops.ripemd160 T = X2)
    (hn : n + 11 ≤ MAX_OPS) (hlen : S.length + 2 ≤ MAX_STACK) :
    Runs ops ver script (segwitPickStep N p i) (mkSt S n pc pb)
      (mkSt ((((S.eraseIdx d).eraseIdx (pinDepth N p i)).eraseIdx d2).eraseIdx
          (pinDepth N p i + 3)) (n + 10 + (if i = 0 then 0 else 1))
        (pc + (segwitPickStep N p i).size) pb) := by
  apply Runs.of_exists_pc
  have hb0 : pickBase N p i < 2 ^ 31 := by omega
  have hb2 : pickBase N p i + 2 < 2 ^ 31 := by omega
  have hle : pinDepth N p i ≤ pickBase N p i := by unfold pinDepth pickBase; omega
  have hile : i ≤ pickBase N p i := by unfold pickBase; omega
  have hk3 : pinDepth N p i < 2 ^ 31 := by omega
  have hk5 : pinDepth N p i + 4 < 2 ^ 31 := by omega
  have hdec := decodeNum_encodeNum_nat hb0
  have hdec2 := decodeNum_encodeNum_nat hb2
  have hdec3 := decodeNum_encodeNum_nat hk3
  have hdec5 := decodeNum_encodeNum_nat hk5
  have e1 := length_eraseIdx_of_getElem? hX
  have e2 := length_eraseIdx_of_getElem? hy2
  have e3 := length_eraseIdx_of_getElem? hX2
  have e4 := length_eraseIdx_of_getElem? hT
  by_cases h0 : i = 0
  · subst h0
    obtain rfl := h30 rfl
    refine ⟨pc + (encodeSmallInt (pickBase N p 0)).size + 2 +
      (encodeSmallInt (pickBase N p 0 + 2)).size + 3 + (encodeSmallInt (pinDepth N p 0)).size +
      2 + (encodeSmallInt (pinDepth N p 0 + 4)).size + 3, ?_⟩
    rw [runs_iff_of_parse (parse_pickStep_pinned hi hb)]
    simp only [↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
    run_goal [step_num_iff hb0, step_num_iff hb2, step_num_iff hk3, step_num_iff hk5,
      hdec, hdec2, hdec3, hdec5]
    refine ⟨?_, ?_, y, hy, ?_, ?_, d, hd, X, hX, ?_, ?_, ?_, ?_, Y, hY, ?_, ?_, ?_, ?_, hH, ?_, ?_,
      ?_, ?_, y3, hy2, ?_, ?_, d2, hd2, X2, hX2, ?_, ?_, ?_, ?_, T, hT, ?_, ?_, ?_, ?_, hR, ?_, ?_,
      ?_⟩ <;> side
  · obtain ⟨a, ha, rfl⟩ := h3 h0
    have hi31 : i < 2 ^ 31 := by omega
    have hdeci := decodeNum_encodeNum_nat hi31
    refine ⟨pc + (encodeSmallInt (pickBase N p i)).size + 2 +
      (encodeSmallInt (pickBase N p i + 2)).size + 3 + (encodeSmallInt (pinDepth N p i)).size +
      1 + (encodeSmallInt i).size + 2 + (encodeSmallInt (pinDepth N p i + 4)).size + 3, ?_⟩
    rw [runs_iff_of_parse (parse_pickStep_pinned hi hb)]
    simp only [h0, ↓reduceIte, List.cons_append, List.nil_append]
    run_goal [step_num_iff hb0, step_num_iff hb2, step_num_iff hk3, step_num_iff hk5,
      step_num_iff hi31, hdec, hdec2, hdec3, hdec5, hdeci]
    refine ⟨?_, ?_, y, hy, ?_, ?_, d, hd, X, hX, ?_, ?_, ?_, ?_, Y, hY, ?_, ?_, ?_, ?_, hH, ?_, ?_,
      ?_, ?_, y2, hy2, ?_, ?_, ?_, ?_, a, ha, ?_, ?_, d2, hd2, X2, hX2, ?_, ?_, ?_, ?_, T, hT,
      ?_, ?_, ?_, ?_, hR, ?_, ?_, ?_⟩ <;> side

theorem gateBeforeSep_run {limit : ℕ} (hl : limit < 2 ^ 31) {B H A T : ByteArray} {R : Stack}
    {n pc pb : ℕ}
    (c1 : checkSig ops ver (singleSigScriptCode ver script pb H) H A = some true)
    (hsz : T.size = limit)
    (c2 : checkSig ops ver (singleSigScriptCode ver script pb T) T B = some true)
    (hn : n + 8 ≤ MAX_OPS) (hlen : R.length + 7 ≤ MAX_STACK) :
    Runs ops ver script (segwitGateBeforeSep limit) (mkSt (B :: H :: A :: T :: R) n pc pb)
      (mkSt (B :: H :: A :: T :: R) (n + 8) (pc + (segwitGateBeforeSep limit).size) pb) := by
  apply Runs.of_exists_pc
  refine ⟨pc + 1 + (encodeSmallInt 3).size + 2 + (encodeSmallInt 3).size + 2 +
    (encodeSmallInt limit).size + 3, ?_⟩
  subst hsz
  rw [runs_iff_of_parse (parse_gateBeforeSep hl)]
  have h3 : (3 : ℕ) < 2 ^ 31 := by norm_num
  have hdec3 := decodeNum_encodeNum_nat h3
  run_goal [step_num_iff h3, step_num_iff hl, hdec3]
  repeat' apply And.intro
  all_goals side

/-- An ECDSA block runs when its four signature checks succeed and `T` has the fixed size. -/
theorem gate_run {limit : ℕ} (hl : limit < 2 ^ 31) {B H A T : ByteArray} {R : Stack}
    {n pc pb : ℕ}
    (c1 : checkSig ops ver (singleSigScriptCode ver script pb H) H A = some true)
    (hsz : T.size = limit)
    (c2 : checkSig ops ver (singleSigScriptCode ver script pb T) T B = some true)
    (c3 : checkSig ops ver
      (singleSigScriptCode ver script (pc + (segwitGateBeforeSep limit).size + 1) H) H B
        = some true)
    (c4 : checkSig ops ver
      (singleSigScriptCode ver script (pc + (segwitGateBeforeSep limit).size + 1) T) T A
        = some true)
    (hn : n + 11 ≤ MAX_OPS) (hlen : R.length + 7 ≤ MAX_STACK) :
    Runs ops ver script (segwitGate limit) (mkSt (B :: H :: A :: T :: R) n pc pb)
      (mkSt R (n + 11) (pc + (segwitGate limit).size)
        (pc + (segwitGateBeforeSep limit).size + 1)) := by
  apply Runs.of_exists_pc
  refine ⟨pc + (segwitGateBeforeSep limit).size + 1 + 2, ?_⟩
  unfold segwitGate
  have hP1 : Parses (segwitGateBeforeSep limit) := ⟨_, parse_gateBeforeSep hl⟩
  have hP2 : Parses (ByteArray.mk #[OP_CODESEPARATOR]) :=
    parses_ops [OP_CODESEPARATOR] (by decide)
  have hP3 : Parses segwitGateAfterSep :=
    parses_ops [OP_CHECKSIGVERIFY, OP_CHECKSIGVERIFY] (by decide)
  rw [Runs.append_iff (hP1.append hP2) hP3]
  refine ⟨mkSt (B :: H :: A :: T :: R) (n + 9) (pc + (segwitGateBeforeSep limit).size + 1)
    (pc + (segwitGateBeforeSep limit).size + 1), ?_, ?_⟩
  · rw [Runs.append_iff hP1 hP2]
    refine ⟨_, gateBeforeSep_run hl c1 hsz c2 (by omega) hlen, ?_⟩
    rw [runs_iff_of_parse (parse_ops [OP_CODESEPARATOR] (by decide))]
    simp only [List.map_cons, List.map_nil]
    run_goal [true_and]
    repeat' apply And.intro
    all_goals side
  · have hafter : segwitGateAfterSep =
        ByteArray.mk [OP_CHECKSIGVERIFY, OP_CHECKSIGVERIFY].toArray := rfl
    rw [hafter, runs_iff_of_parse (parse_ops [OP_CHECKSIGVERIFY, OP_CHECKSIGVERIFY] (by decide))]
    simp only [List.map_cons, List.map_nil]
    run_goal [true_and]
    repeat' apply And.intro
    all_goals side

/-- The final `<pub> OP_CHECKSIG` runs on a signature and leaves the result of the check. -/
theorem ordTail_run {pub : ByteArray} (hpub : pub.size ≤ MAX_PUSH) {sig : ByteArray} {R : Stack}
    {n pc pb : ℕ} {ok : Bool}
    (hok : checkSig ops ver (singleSigScriptCode ver script pb sig) sig pub = some ok)
    (hn : n + 1 ≤ MAX_OPS) (hlen : R.length + 2 ≤ MAX_STACK) :
    Runs ops ver script (segwitOrdTail pub) (mkSt (sig :: R) n pc pb)
      (mkSt (boolBytes ok :: R) (n + 1) (pc + (segwitOrdTail pub).size) pb) := by
  apply Runs.of_exists_pc
  refine ⟨pc + (encodePush pub).size + 1, ?_⟩
  unfold segwitOrdTail
  rw [Runs.append_iff (parses_push hpub) (parses_ops [OP_CHECKSIG] (by decide))]
  refine ⟨_, (runs_push_iff hpub).mpr
    ⟨by omega, by simp only [List.length_cons]; omega, rfl⟩, ?_⟩
  rw [runs_iff_of_parse (parse_ops [OP_CHECKSIG] (by decide))]
  simp only [List.map_cons, List.map_nil]
  run_goal [true_and]
  exact ⟨ok, hok, hn, by omega, rfl⟩

/-- Running a concatenation of segments forward, with an invariant indexed by the number of
segments already executed. -/
theorem runs_concat_run {segs : List ByteArray} (hpar : ∀ s ∈ segs, Parses s)
    (I : ℕ → ExecState → Prop)
    (hstep : ∀ (k : ℕ) (hk : k < segs.length) (st : ExecState),
      I k st → ∃ st', Runs ops ver script segs[k] st st' ∧ I (k + 1) st')
    (st : ExecState) (h0 : I 0 st) :
    ∃ st', Runs ops ver script (concatBytes segs) st st' ∧ I segs.length st' := by
  induction segs generalizing I st with
  | nil => exact ⟨st, by rw [concatBytes_nil, runs_empty_iff], h0⟩
  | cons s segs ih =>
    obtain ⟨st1, h1, hI1⟩ := hstep 0 (by simp) st h0
    obtain ⟨st', h2, hI'⟩ := ih (fun t ht => hpar t (by simp [ht])) (fun k => I (k + 1))
      (fun k hk sa hsa => hstep (k + 1) (by simpa using hk) sa hsa) st1 hI1
    refine ⟨st', ?_, hI'⟩
    rw [concatBytes_cons, Runs.append_iff (hpar s (by simp))
      (parses_concatBytes fun t ht => hpar t (by simp [ht]))]
    exact ⟨st1, h1, h2⟩

section GatesForward

variable {N h : ℕ} {coms : Fin N → ByteArray} {limits : Fin h → ℕ} {p : ℕ} {w : List ByteArray}

/-- **The ECDSA blocks run** when the four checks of every position succeed on the script codes
that the separators select. This is the converse of `gates_inv`. -/
theorem gates_run (hlim : ∀ i, limits i ≤ MAX_PUSH) {R0 : Stack} {n : ℕ}
    (hch : ∀ j : Fin h, GateChecks ops ver script coms limits p w j)
    (hn : n + 11 * h ≤ MAX_OPS) (hlen : R0.length + 4 * h + 3 ≤ MAX_STACK) :
    ∃ pc', Runs ops ver script (segwitGatesFrom limits 0)
      (mkSt (witGroups p w 0 h ++ R0) n (segwitPrefix (h := h) coms p).size 0)
      (mkSt R0 (n + 11 * h) pc' (segwitSepOffset coms limits p (Fin.last h))) := by
  rw [segwitGatesFrom_zero]
  have hpar : ∀ s ∈ (List.finRange h).map (fun i => segwitGate (limits i)), Parses s := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs
    exact parses_gate (lt_of_le_of_lt (hlim i) (by decide))
  have key := runs_concat_run (ops := ops) (ver := ver) (script := script) hpar
    (fun k st => ∃ (hk : k ≤ h), st = mkSt (witGroups p w k (h - k) ++ R0) (n + 11 * k)
        ((segwitPrefix (h := h) coms p).size + (segwitGatesRange limits 0 k).size)
        (segwitSepOffset coms limits p ⟨k, by omega⟩))
    (by
      intro k hk st ⟨hkh, hst⟩
      subst hst
      have hk' : k < h := by simpa using hk
      rw [List.getElem_map, getElem_finRange' hk']
      have hsub : h - k = (h - (k + 1)) + 1 := by omega
      rw [hsub, witGroups_cons]
      simp only [witGroup4, List.cons_append, List.nil_append]
      obtain ⟨c1, hsz, c2, c3, c4⟩ := hch ⟨k, hk'⟩
      have hoff := segwitSepOffset_succ' coms limits p hk'
      have c3' : checkSig ops ver (singleSigScriptCode ver script
          ((segwitPrefix (h := h) coms p).size + (segwitGatesRange limits 0 k).size +
            (segwitGateBeforeSep (limits ⟨k, hk'⟩)).size + 1)
          (witH h p w ⟨k, hk'⟩)) (witH h p w ⟨k, hk'⟩) (witB h p w ⟨k, hk'⟩) = some true := by
        rw [← hoff]; exact c3
      have c4' : checkSig ops ver (singleSigScriptCode ver script
          ((segwitPrefix (h := h) coms p).size + (segwitGatesRange limits 0 k).size +
            (segwitGateBeforeSep (limits ⟨k, hk'⟩)).size + 1)
          (witT h p w ⟨k, hk'⟩)) (witT h p w ⟨k, hk'⟩) (witA h p w ⟨k, hk'⟩) = some true := by
        rw [← hoff]; exact c4
      have hGl := witGroups_length p w (k + 1) (h - (k + 1))
      refine ⟨_, gate_run (lt_of_le_of_lt (hlim _) (by decide)) c1 hsz c2 c3' c4' (by omega)
        (by rw [List.length_append, hGl]; omega), hk', ?_⟩
      exact mkSt_eq rfl (by omega) (by rw [segwitGatesRange_succ_size limits hk']; omega)
        hoff.symm)
    (mkSt (witGroups p w 0 h ++ R0) n (segwitPrefix (h := h) coms p).size 0)
    ⟨Nat.zero_le _, mkSt_eq (by simp) (by omega) (by rw [segwitGatesRange_zero_size]; rfl)
      (by simp [segwitSepOffset])⟩
  obtain ⟨st', hrun, hI⟩ := key
  simp only [List.length_map, List.length_finRange] at hI
  obtain ⟨_, hst⟩ := hI
  have e : st' = mkSt R0 (n + 11 * h)
      ((segwitPrefix (h := h) coms p).size + (segwitGatesRange limits 0 h).size)
      (segwitSepOffset coms limits p (Fin.last h)) :=
    hst.trans (mkSt_eq (by simp [witGroups_zero]) rfl rfl rfl)
  exact ⟨_, e ▸ hrun⟩

end GatesForward

end Forward

/-! ## The toy primitives on concrete data -/

section ToyHelpers

/-- The toy hash reads only the first 31 bytes of its input. -/
theorem toySha256_of_prefix {b : ByteArray} {L tl : List UInt8} (hL : L.length = 31)
    (hb : b.data.toList = L ++ tl) : toySha256 b = ByteArray.mk (0x22 :: L).toArray := by
  apply byteArray_eq_of_data_eq
  unfold toySha256 toyHashBytes
  simp only [Array.toList_ofFn]
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_ofFn]
  rcases i with _ | j
  · rfl
  · by_cases hj : j < 31
    · have hbs : j < b.size := by
        rw [← byteArray_data_toList_length, hb, List.length_append]; omega
      have hget : b.data.toList[j]? = L[j]? := by
        rw [hb, List.getElem?_append_left (by omega)]
      rw [List.getElem?_eq_getElem (by rw [byteArray_data_toList_length]; exact hbs),
        List.getElem?_eq_getElem (by omega)] at hget
      have hj1 : j + 1 < 32 := by omega
      have hjL : j < L.length := by omega
      show _ = (0x22 :: L)[j + 1]?
      rw [List.getElem?_cons_succ, List.getElem?_eq_getElem hjL]
      simp only [hj1, ↓reduceDIte, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hbs]
      rw [byteArray_getElem_eq_toList]
      exact hget
    · have hj1 : ¬ j + 1 < 32 := by omega
      show _ = (0x22 :: L)[j + 1]?
      rw [List.getElem?_cons_succ]
      simp only [hj1, ↓reduceDIte]
      exact (List.getElem?_eq_none (by omega)).symm

/-- The default toy digest of a SegWit script code reads the hash-type byte and the first 29
bytes of the code. -/
theorem defaultToyDig_of_prefix (q : ℕ) {sc : ByteArray} {L tl : List UInt8}
    (hL : L.length = 29) (hsc : sc.data.toList = L ++ tl) (v : Fin 256) :
    defaultToyDig q .witnessV0 sc v =
      ((bigEndianNatAux 0 (0x22 :: 0x02 :: v.toUInt8 :: L) : ℕ) : ZMod q) := by
  unfold defaultToyDig
  dsimp only
  rw [toySha256_of_prefix (L := UInt8.ofNat 2 :: v.toUInt8 :: L) (tl := tl) (by simp [hL])
    (by rw [byteArray_append_data_toList, hsc]; rfl)]
  rfl

/-- A verification point makes the toy ECDSA condition hold. -/
theorem toy_ecv {Q y r s U : ZMod defaultToyPrime} (hQ : Q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hU : U ≠ 0) (hx : U * U = r) (h : y + r * Q = s * U) :
    ECV (toyCurve defaultToyPrime).G (toyCurve defaultToyPrime).xc Q y r s :=
  ECV.of_point hQ hr hs hU hx (by simpa [toyCurve, smul_eq_mul] using h)

/-- A signature check of the default toy primitives succeeds on an encoded signature and an
encoded key that satisfy the toy ECDSA condition at the digest of the script code. -/
theorem toy_checkSig {sc : ByteArray} {r s : ℕ} {Q : ZMod defaultToyPrime} (v : Fin 256)
    (hr0 : 0 < r) (hr : r < defaultToyPrime) (hs0 : 0 < s) (hs : s < defaultToyPrime)
    (hecv : ECV (toyCurve defaultToyPrime).G (toyCurve defaultToyPrime).xc Q
      (defaultToyDig defaultToyPrime .witnessV0 sc v) (r : ZMod defaultToyPrime)
      (s : ZMod defaultToyPrime)) :
    checkSig defaultToyOps .witnessV0 sc (encodeStrictDER r s v)
      (toyEncodePt defaultToyPrime Q) = some true := by
  have hq := defaultToyPrime_le
  have : NeZero defaultToyPrime := ⟨(Fact.out : defaultToyPrime.Prime).ne_zero⟩
  have hder := parseStrictDER_encodeStrictDER hr0 (lt_of_lt_of_le hr hq) hs0
    (lt_of_lt_of_le hs hq) v
  have hsz := parseStrictDER_size hder hr0 hs0
  have hsz0 : ((encodeStrictDER r s v).size == 0) = false := by
    rw [hsz]; simp
  have hver := (toyEcdsaVerify_eq_true_iff defaultToyPrime hq (defaultToyDig defaultToyPrime)
    (ver := .witnessV0) (sc := sc) hder (toyDecodePt_encodePt hq Q)).mpr
    ⟨hr0, hr, hs0, hs, hecv⟩
  unfold checkSig
  simp only [hsz0, Bool.false_eq_true, ↓reduceIte, hder, isValidPubkey_toyEncodePt]
  exact congrArg some hver

end ToyHelpers

/-! ## An accepted spend on the toy primitives

A concrete lock with `N = 5` commitments, `h = 2` positions and `p = 1` pin on the default toy
primitives over `toyCurve 257`. The interpreter accepts it on an explicit witness, and that
witness satisfies every hypothesis of `segwit_accept_extract` and `segwit_accept_relaxed` at
once. So the theorems of this file have content. All the computations are checked by the
kernel on small numbers. -/

section ToyInstance

/-- A push of `1` to `75` bytes is the length byte followed by the data. -/
theorem encodePush_data {b : ByteArray} (h0 : 0 < b.size) (h75 : b.size ≤ 75) :
    (encodePush b).data.toList = UInt8.ofNat b.size :: b.data.toList := by
  unfold encodePush
  have hne : (b.size == 0) = false := by
    rw [beq_eq_false_iff_ne]; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte, h75, byteArray_append_data_toList]
  rfl

/-- A strict DER signature with both scalars below `128` has nine bytes. -/
theorem encodeStrictDER_size_small {r s : ℕ} (hr0 : 0 < r) (hr : r < 128) (hs0 : 0 < s)
    (hs : s < 128) (v : Fin 256) : (encodeStrictDER r s v).size = 9 := by
  have hder := parseStrictDER_encodeStrictDER hr0 (lt_trans hr (by norm_num)) hs0
    (lt_trans hs (by norm_num)) v
  have hsz := parseStrictDER_size hder hr0 hs0
  have h1 : Nat.size r ≤ 7 := Nat.size_le.mpr (lt_of_lt_of_eq hr (by norm_num))
  have h2 : Nat.size s ≤ 7 := Nat.size_le.mpr (lt_of_lt_of_eq hs (by norm_num))
  unfold derLen at hsz
  omega

/-- An encoded signature fits in a push. -/
theorem encodeStrictDER_size_le {r s : ℕ} (hr0 : 0 < r) (hr : r < defaultToyPrime) (hs0 : 0 < s)
    (hs : s < defaultToyPrime) (v : Fin 256) : (encodeStrictDER r s v).size ≤ MAX_PUSH := by
  have hq := defaultToyPrime_le
  have hder := parseStrictDER_encodeStrictDER hr0 (lt_of_lt_of_le hr hq) hs0
    (lt_of_lt_of_le hs hq) v
  exact le_trans (parseStrictDER_size_le hder) (by decide)

/-- A signature check on the toy primitives, from the value of the digest and a verification
point. -/
theorem toy_check {sc : ByteArray} {y : ZMod defaultToyPrime}
    (hy : defaultToyDig defaultToyPrime .witnessV0 sc 1 = y) (r s : ℕ)
    (Q U : ZMod defaultToyPrime)
    (h : 0 < r ∧ r < defaultToyPrime ∧ 0 < s ∧ s < defaultToyPrime ∧ Q ≠ 0 ∧
      (r : ZMod defaultToyPrime) ≠ 0 ∧ (s : ZMod defaultToyPrime) ≠ 0 ∧ U ≠ 0 ∧
      U * U = (r : ZMod defaultToyPrime) ∧ y + (r : ZMod defaultToyPrime) * Q = s * U) :
    checkSig defaultToyOps .witnessV0 sc (encodeStrictDER r s 1)
      (toyEncodePt defaultToyPrime Q) = some true := by
  obtain ⟨hr0, hr, hs0, hs, hQ, hrz, hsz, hU, hx, he⟩ := h
  exact toy_checkSig 1 hr0 hr hs0 hs (by rw [hy]; exact toy_ecv hQ hrz hsz hU hx he)

/-- Two fixed commitments that no selection uses. -/
def toyC3 : ByteArray := ByteArray.mk (List.replicate 20 (0x03 : UInt8)).toArray

@[inherit_doc toyC3]
def toyC4 : ByteArray := ByteArray.mk (List.replicate 20 (0x04 : UInt8)).toArray

/-- The openings of the two selected entries: signatures `(r, 2)` and `(r, 3)` with
`r = 193`, the first component of `R = 2⁻¹ G` on `toyCurve 257`. -/
def toySigH0 : ByteArray := encodeStrictDER 193 2 1

@[inherit_doc toySigH0]
def toySigH1 : ByteArray := encodeStrictDER 193 3 1

/-- The short signatures of the two positions. -/
def toySigT0 : ByteArray := encodeStrictDER 64 93 1

@[inherit_doc toySigT0]
def toySigT1 : ByteArray := encodeStrictDER 64 16 1

/-- The recovered keys of the two positions. -/
def toyKeyA0 : ByteArray := toyEncodePt defaultToyPrime 124

@[inherit_doc toyKeyA0]
def toyKeyB0 : ByteArray := toyEncodePt defaultToyPrime 245

@[inherit_doc toyKeyA0]
def toyKeyA1 : ByteArray := toyEncodePt defaultToyPrime 247

@[inherit_doc toyKeyA0]
def toyKeyB1 : ByteArray := toyEncodePt defaultToyPrime 14

/-- The tag of the pin. -/
def toyTag : ByteArray := ByteArray.mk #[0x07]

/-- The ordinary key and its signature. -/
def toyPub : ByteArray := toyEncodePt defaultToyPrime 130

@[inherit_doc toyPub]
def toySigOrd : ByteArray := encodeStrictDER 4 2 1

/-- The five commitments: entries `0` and `2` commit to the openings, entry `1` to the tag. -/
def toyComs : Fin 5 → ByteArray := fun j =>
  match j.val with
  | 0 => defaultToyOps.hash160 toySigH0
  | 1 => defaultToyOps.ripemd160 toyTag
  | 2 => defaultToyOps.hash160 toySigH1
  | 3 => toyC3
  | _ => toyC4

/-- Both short signatures have nine bytes. -/
def toyLimits : Fin 2 → ℕ := fun _ => 9

/-- The witness, top of the stack first: the pinned position `0` with its tag, position `1`,
and the ordinary signature. Both indexes are `0`. -/
def toyWit : List ByteArray :=
  [ByteArray.empty, toyKeyB0, toySigH0, toyKeyA0, toySigT0, toyTag,
   ByteArray.empty, toyKeyB1, toySigH1, toyKeyA1, toySigT1, toySigOrd]

/-- The selection of the toy spend: positions open entries `0` and `2`, the pin takes entry
`1`. -/
def toyCert : SegwitCert 5 2 1 := ⟨![0, 2], ![1]⟩

/-- The secrets of the two gate entries. -/
def toySTable : Fin 5 → ZMod defaultToyPrime := ![2, 0, 3, 0, 0]

theorem toyComs_size (j : Fin 5) : (toyComs j).size = 20 := by
  fin_cases j
  · exact toyRipemd160_size _
  · exact toyRipemd160_size _
  · exact toyRipemd160_size _
  · rfl
  · rfl

theorem toyPub_size : toyPub.size ≤ MAX_PUSH := by
  rw [toyPub, toyEncodePt_size]; decide

theorem toyLimits_le (i : Fin 2) : toyLimits i ≤ MAX_PUSH := by
  show 9 ≤ MAX_PUSH
  decide

/-- The first 29 bytes of the script: the pushes of commitments `4` and `3`. -/
theorem toyCode0_prefix : ∃ tl, (segwitPinScript toyComs toyPub toyLimits 1).data.toList =
    [0x14, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04,
     0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x14, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03] ++ tl := by
  have hrev : (List.finRange 5).reverse = [4, 3, 2, 1, 0] := by decide
  have h4 : (encodePush (toyComs 4)).data.toList = 0x14 :: List.replicate 20 0x04 :=
    encodePush_data (b := toyC4) (by decide) (by decide)
  have h3 : (encodePush (toyComs 3)).data.toList = 0x14 :: List.replicate 20 0x03 :=
    encodePush_data (b := toyC3) (by decide) (by decide)
  have key : ∀ rest : List UInt8, ∃ tl,
      (0x14 :: List.replicate 20 (0x04 : UInt8)) ++ ((0x14 :: List.replicate 20 0x03) ++ rest) =
      [0x14, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x04,
       0x04, 0x04, 0x04, 0x04, 0x04, 0x04, 0x14, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03, 0x03] ++ tl :=
    fun rest => ⟨List.replicate 13 0x03 ++ rest, rfl⟩
  simp only [segwitPinScript, segwitPrefix, segwitPushComs, hrev, List.map_cons, concatBytes_cons,
    byteArray_append_data_toList, h4, h3, List.append_assoc]
  exact key _

end ToyInstance

section ToyChecks

theorem toyPub_data : toyPub.data.toList = 0x02 :: (List.replicate 31 0x00 ++ [0x82]) := by
  rw [toyPub, toyEncodePt, byteArray_append_data_toList]
  rfl

theorem toyOrdTail_data : (segwitOrdTail toyPub).data.toList =
    0x21 :: 0x02 :: (List.replicate 31 0x00 ++ [0x82, 0xac]) := by
  have hsz : toyPub.size = 33 := toyEncodePt_size _ _
  rw [segwitOrdTail, byteArray_append_data_toList, encodePush_data (by omega) (by omega), hsz,
    toyPub_data]
  rfl

/-- The script code after the separator of position `0`. -/
theorem toyCode1_data : (segwitCodeAfterSep toyComs toyPub toyLimits 1 1).data.toList =
    [0xad, 0xad, 0x78, 0x53, 0x79, 0xad, 0x53, 0x79, 0x82, 0x59, 0x88, 0x78, 0xad, 0xab, 0xad,
     0xad, 0x21, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] ++
    (List.replicate 20 0x00 ++ [0x82, 0xac]) := by
  have hf : (List.finRange 2).filter (fun i => decide (1 ≤ i.val) && decide (i.val < 2)) = [1] := by
    decide
  have he3 : encodeSmallInt 3 = ByteArray.mk #[0x53] := rfl
  have he9 : encodeSmallInt 9 = ByteArray.mk #[0x59] := rfl
  show (segwitGateAfterSep ++ segwitGatesFrom toyLimits 1 ++ segwitOrdTail toyPub).data.toList = _
  simp only [segwitGatesFrom, segwitGatesRange, hf, List.map_cons, List.map_nil, concatBytes_cons,
    concatBytes_nil, segwitGate, segwitGateBeforeSep, segwitGateAfterSep, toyLimits, he3, he9,
    byteArray_append_data_toList, toyOrdTail_data]
  rfl

/-- The script code after the separator of position `1`. -/
theorem toyCode2_data : (segwitCodeAfterSep toyComs toyPub toyLimits 1 2).data.toList =
    [0xad, 0xad, 0x21, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
     0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] ++
    (List.replicate 6 0x00 ++ [0x82, 0xac]) := by
  have hf : (List.finRange 2).filter (fun i => decide (2 ≤ i.val) && decide (i.val < 2)) = [] := by
    decide
  show (segwitGateAfterSep ++ segwitGatesFrom toyLimits 2 ++ segwitOrdTail toyPub).data.toList = _
  simp only [segwitGatesFrom, segwitGatesRange, hf, List.map_nil, concatBytes_nil,
    segwitGateAfterSep, byteArray_append_data_toList, toyOrdTail_data]
  rfl

/-- The digests of the three script codes with hash-type byte `1`. -/
theorem toyDig0 : defaultToyDig defaultToyPrime .witnessV0
    (segwitCodeAfterSep toyComs toyPub toyLimits 1 0) 1 = 227 := by
  obtain ⟨tl, h⟩ := toyCode0_prefix
  rw [segwitCodeAfterSep_zero, defaultToyDig_of_prefix defaultToyPrime (by rfl) h 1]
  decide

@[inherit_doc toyDig0]
theorem toyDig1 : defaultToyDig defaultToyPrime .witnessV0
    (segwitCodeAfterSep toyComs toyPub toyLimits 1 1) 1 = 4 := by
  rw [defaultToyDig_of_prefix defaultToyPrime (by rfl) toyCode1_data 1]
  decide

@[inherit_doc toyDig0]
theorem toyDig2 : defaultToyDig defaultToyPrime .witnessV0
    (segwitCodeAfterSep toyComs toyPub toyLimits 1 2) 1 = 255 := by
  rw [defaultToyDig_of_prefix defaultToyPrime (by rfl) toyCode2_data 1]
  decide

/-- A signature check of the toy script on the code after the `k`-th separator. -/
theorem toy_gate_check (k : Fin 3) {y : ZMod defaultToyPrime}
    (hy : defaultToyDig defaultToyPrime .witnessV0
      (segwitCodeAfterSep toyComs toyPub toyLimits 1 k) 1 = y) (r s : ℕ)
    (Q U : ZMod defaultToyPrime)
    (h : 0 < r ∧ r < defaultToyPrime ∧ 0 < s ∧ s < defaultToyPrime ∧ Q ≠ 0 ∧
      (r : ZMod defaultToyPrime) ≠ 0 ∧ (s : ZMod defaultToyPrime) ≠ 0 ∧ U ≠ 0 ∧
      U * U = (r : ZMod defaultToyPrime) ∧ y + (r : ZMod defaultToyPrime) * Q = s * U) :
    checkSig defaultToyOps .witnessV0
      (singleSigScriptCode .witnessV0 (segwitPinScript toyComs toyPub toyLimits 1)
        (segwitSepOffset toyComs toyLimits 1 k) (encodeStrictDER r s 1))
      (encodeStrictDER r s 1) (toyEncodePt defaultToyPrime Q) = some true := by
  have hcode : singleSigScriptCode .witnessV0 (segwitPinScript toyComs toyPub toyLimits 1)
      (segwitSepOffset toyComs toyLimits 1 k) (encodeStrictDER r s 1) =
      segwitCodeAfterSep toyComs toyPub toyLimits 1 k :=
    segwitPinScript_extract_sep toyComs toyPub toyLimits 1 k
  rw [hcode]
  exact toy_check hy r s Q U h

/-- The four checks of position `0`. -/
theorem toyGate0 : GateChecks defaultToyOps .witnessV0 (segwitPinScript toyComs toyPub toyLimits 1)
    toyComs toyLimits 1 toyWit 0 :=
  ⟨toy_gate_check 0 toyDig0 193 2 124 129 (by decide),
    encodeStrictDER_size_small (by decide) (by decide) (by decide) (by decide) 1,
    toy_gate_check 0 toyDig0 64 93 245 8 (by decide),
    toy_gate_check 1 toyDig1 193 2 245 129 (by decide),
    toy_gate_check 1 toyDig1 64 93 124 8 (by decide)⟩

/-- The four checks of position `1`. -/
theorem toyGate1 : GateChecks defaultToyOps .witnessV0 (segwitPinScript toyComs toyPub toyLimits 1)
    toyComs toyLimits 1 toyWit 1 :=
  ⟨toy_gate_check 1 toyDig1 193 3 247 129 (by decide),
    encodeStrictDER_size_small (by decide) (by decide) (by decide) (by decide) 1,
    toy_gate_check 1 toyDig1 64 16 14 249 (by decide),
    toy_gate_check 2 toyDig2 193 3 14 129 (by decide),
    toy_gate_check 2 toyDig2 64 16 247 249 (by decide)⟩

theorem toyGates (j : Fin 2) : GateChecks defaultToyOps .witnessV0
    (segwitPinScript toyComs toyPub toyLimits 1) toyComs toyLimits 1 toyWit j :=
  Fin.forall_fin_two.mpr ⟨toyGate0, toyGate1⟩ j

/-- The ordinary signature check, on the code after the last separator. -/
theorem toyOrdCheck : checkSig defaultToyOps .witnessV0
    (singleSigScriptCode .witnessV0 (segwitPinScript toyComs toyPub toyLimits 1)
      (segwitSepOffset toyComs toyLimits 1 (Fin.last 2)) toySigOrd) toySigOrd toyPub = some true :=
  toy_gate_check 2 toyDig2 4 2 130 2 (by decide)

end ToyChecks

section ToyRun

theorem toyPushComs_size : (segwitPushComs toyComs).size = 105 := by
  have hrev : (List.finRange 5).reverse = [4, 3, 2, 1, 0] := by decide
  have he : ∀ j, (encodePush (toyComs j)).size = 21 := fun j => by
    rw [← byteArray_data_toList_length,
      encodePush_data (by rw [toyComs_size]; decide) (by rw [toyComs_size]; decide),
      List.length_cons, byteArray_data_toList_length, toyComs_size]
  simp only [segwitPushComs, hrev, List.map_cons, List.map_nil, concatBytes_cons, concatBytes_nil,
    ByteArray.size_append, he]
  rfl

theorem toyScript_size : (segwitPinScript toyComs toyPub toyLimits 1).size ≤ MAX_SCRIPT := by
  have h1 := toyPushComs_size
  have h2 : (segwitPickPhase 5 2 1).size ≤ 100 := by decide
  have h3 : (segwitDropPool (5 - 2 - min 2 1)).size ≤ 100 := by decide
  have h4 : (segwitGatesFrom toyLimits 0).size ≤ 100 := by decide
  have h5 : (segwitOrdTail toyPub).size ≤ 100 := by
    rw [← byteArray_data_toList_length, toyOrdTail_data]; decide
  have hmax : MAX_SCRIPT = 10000 := rfl
  simp only [segwitPinScript, segwitPrefix, ByteArray.size_append]
  omega

theorem toyWit_sizes : ∀ b ∈ toyWit, b.size ≤ MAX_PUSH := by
  intro b hb
  have hkey : ∀ Q, (toyEncodePt defaultToyPrime Q).size ≤ MAX_PUSH := fun Q => by
    rw [toyEncodePt_size]; decide
  have hsig : ∀ r s : ℕ, (0 < r ∧ r < defaultToyPrime ∧ 0 < s ∧ s < defaultToyPrime) →
      (encodeStrictDER r s 1).size ≤ MAX_PUSH := fun r s h =>
    encodeStrictDER_size_le h.1 h.2.1 h.2.2.1 h.2.2.2 1
  simp only [toyWit, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · exact hkey _
  · exact hsig 193 2 (by decide)
  · exact hkey _
  · exact hsig 64 93 (by decide)
  · decide
  · decide
  · exact hkey _
  · exact hsig 193 3 (by decide)
  · exact hkey _
  · exact hsig 64 16 (by decide)
  · exact hsig 4 2 (by decide)

/-- **The toy script runs** from the witness and leaves a single true item: the pushes of the
commitments, the pinned selection of position `0`, the selection of position `1`, the cleanup
of the two unused commitments, the two ECDSA blocks and the ordinary signature check. -/
theorem toy_run : ∃ pc pb, Runs defaultToyOps .witnessV0 (segwitPinScript toyComs toyPub toyLimits 1)
    (segwitPinScript toyComs toyPub toyLimits 1) (mkSt toyWit 0 0 0)
    (mkSt [boolBytes true] 39 pc pb) := by
  have hpc : (segwitPrefix (h := 2) toyComs 1).size =
      0 + (segwitPushComs toyComs).size + (segwitPickPhase 5 2 1).size +
        (segwitDropPool (5 - 2 - min 2 1)).size := by
    simp only [segwitPrefix, ByteArray.size_append]
    omega
  have hA : Runs defaultToyOps .witnessV0 (segwitPinScript toyComs toyPub toyLimits 1)
      (segwitPushComs toyComs) (mkSt toyWit 0 0 0)
      (mkSt [toyComs 0, toyComs 1, toyComs 2, toyComs 3, toyComs 4,
          ByteArray.empty, toyKeyB0, toySigH0, toyKeyA0, toySigT0, toyTag,
          ByteArray.empty, toyKeyB1, toySigH1, toyKeyA1, toySigT1, toySigOrd] 0
        (0 + (segwitPushComs toyComs).size) 0) := by
    have h := runs_pushes (ops := defaultToyOps) (ver := .witnessV0)
      (script := segwitPinScript toyComs toyPub toyLimits 1)
      (bs := (List.finRange 5).reverse.map toyComs) (S := toyWit) (n := 0) (pc := 0) (pb := 0)
      (fun b hb => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
        rw [toyComs_size]; decide)
      (Nat.zero_le _) (by decide)
    rw [← segwitPushComs_eq] at h
    exact h
  have hp0 : Parses (segwitPickStep 5 1 0) := parses_pickStep (by norm_num)
  have hp1 : Parses (segwitPickStep 5 1 1) := parses_pickStep (by norm_num)
  have hpe : Parses ByteArray.empty := ⟨[], parseScript_empty⟩
  have hph : segwitPickPhase 5 2 1 =
      segwitPickStep 5 1 0 ++ (segwitPickStep 5 1 1 ++ ByteArray.empty) := by
    show concatBytes [segwitPickStep 5 1 0, segwitPickStep 5 1 1] = _
    rw [concatBytes_cons, concatBytes_cons, concatBytes_nil]
  have s0 := pickStep_pinned_run (ops := defaultToyOps) (ver := .witnessV0)
    (script := segwitPinScript toyComs toyPub toyLimits 1) (N := 5) (p := 1) (i := 0)
    (S := [toyComs 0, toyComs 1, toyComs 2, toyComs 3, toyComs 4,
      ByteArray.empty, toyKeyB0, toySigH0, toyKeyA0, toySigT0, toyTag,
      ByteArray.empty, toyKeyB1, toySigH1, toyKeyA1, toySigT1, toySigOrd])
    (n := 0) (pc := 0 + (segwitPushComs toyComs).size) (pb := 0)
    (y := ByteArray.empty) (X := toyComs 0) (Y := toySigH0) (y2 := ByteArray.empty)
    (y3 := ByteArray.empty) (X2 := toyComs 1) (T := toyTag) (d := 0) (d2 := 0)
    (by decide) (by decide) rfl decodeNum_empty rfl rfl rfl rfl (fun _ => rfl)
    (fun h => absurd rfl h) decodeNum_empty rfl rfl rfl (by decide) (by decide)
  have s1 := pickStep_free_run (ops := defaultToyOps) (ver := .witnessV0)
    (script := segwitPinScript toyComs toyPub toyLimits 1) (N := 5) (p := 1) (i := 1)
    (S := [toyComs 2, toyComs 3, toyComs 4, toyKeyB0, toySigH0, toyKeyA0, toySigT0,
      ByteArray.empty, toyKeyB1, toySigH1, toyKeyA1, toySigT1, toySigOrd])
    (n := 10) (pc := 0 + (segwitPushComs toyComs).size + (segwitPickStep 5 1 0).size) (pb := 0)
    (y := ByteArray.empty) (X := toyComs 2) (Y := toySigH1) (d := 0)
    (by decide) (by decide) rfl decodeNum_empty rfl rfl rfl (by decide) (by decide)
  have hB : Runs defaultToyOps .witnessV0 (segwitPinScript toyComs toyPub toyLimits 1)
      (segwitPickPhase 5 2 1)
      (mkSt [toyComs 0, toyComs 1, toyComs 2, toyComs 3, toyComs 4,
          ByteArray.empty, toyKeyB0, toySigH0, toyKeyA0, toySigT0, toyTag,
          ByteArray.empty, toyKeyB1, toySigH1, toyKeyA1, toySigT1, toySigOrd] 0
        (0 + (segwitPushComs toyComs).size) 0)
      (mkSt [toyComs 3, toyComs 4, toyKeyB0, toySigH0, toyKeyA0, toySigT0,
          toyKeyB1, toySigH1, toyKeyA1, toySigT1, toySigOrd] 15
        (0 + (segwitPushComs toyComs).size + (segwitPickPhase 5 2 1).size) 0) := by
    apply Runs.of_exists_pc
    rw [hph]
    exact ⟨_, (Runs.append_iff hp0 (hp1.append hpe)).mpr
      ⟨_, s0, (Runs.append_iff hp1 hpe).mpr ⟨_, s1, runs_empty_iff.mpr rfl⟩⟩⟩
  have hC : Runs defaultToyOps .witnessV0 (segwitPinScript toyComs toyPub toyLimits 1)
      (segwitDropPool (5 - 2 - min 2 1))
      (mkSt [toyComs 3, toyComs 4, toyKeyB0, toySigH0, toyKeyA0, toySigT0,
          toyKeyB1, toySigH1, toyKeyA1, toySigT1, toySigOrd] 15
        (0 + (segwitPushComs toyComs).size + (segwitPickPhase 5 2 1).size) 0)
      (mkSt [toyKeyB0, toySigH0, toyKeyA0, toySigT0,
          toyKeyB1, toySigH1, toyKeyA1, toySigT1, toySigOrd] 16
        (0 + (segwitPushComs toyComs).size + (segwitPickPhase 5 2 1).size +
          (segwitDropPool (5 - 2 - min 2 1)).size) 0) := by
    apply Runs.of_exists_pc
    refine ⟨0 + (segwitPushComs toyComs).size + (segwitPickPhase 5 2 1).size + 1, ?_⟩
    rw [runs_iff_of_parse (parse_dropPool _)]
    show evalOps defaultToyOps .witnessV0 _ [opItem OP_2DROP] _ = _
    rw [evalOps_cons, Option.bind_eq_some_iff]
    exact ⟨_, step_2drop_iff.mpr ⟨_, _, _, rfl, by decide, by decide, rfl⟩, rfl⟩
  obtain ⟨pcD, hD⟩ := gates_run (ops := defaultToyOps) (ver := .witnessV0)
    (script := segwitPinScript toyComs toyPub toyLimits 1) (coms := toyComs)
    (limits := toyLimits) (p := 1) (w := toyWit) toyLimits_le (R0 := [toySigOrd]) (n := 16)
    toyGates (by decide) (by decide)
  rw [hpc] at hD
  have hE := ordTail_run (ops := defaultToyOps) (ver := .witnessV0)
    (script := segwitPinScript toyComs toyPub toyLimits 1) toyPub_size (sig := toySigOrd)
    (R := []) (n := 38) (pc := pcD) (pb := segwitSepOffset toyComs toyLimits 1 (Fin.last 2))
    (ok := true) toyOrdCheck (by decide) (by decide)
  exact ⟨_, _, (segwit_run_phases toyComs_size toyPub_size toyLimits_le (by norm_num)).mpr
    ⟨_, _, _, _, hA, hB, hC, hD, hE⟩⟩

/-- **The interpreter accepts the toy spend.** -/
theorem toy_segwit_accept :
    evalSegwitV0 defaultToyOps (segwitPinScript toyComs toyPub toyLimits 1) toyWit = true := by
  obtain ⟨pc, pb, hrun⟩ := toy_run
  rw [evalSegwitV0_true_iff]
  exact ⟨toyScript_size, by decide, toyWit_sizes, _, _, hrun, rfl, rfl, castToBool_boolBytes true⟩

/-- The selection `toyCert` of the toy spend has all the properties `SegwitExtracted`. -/
theorem toy_segwit_extracted :
    SegwitExtracted defaultToyOps (toyCurve defaultToyPrime) (defaultToyDig defaultToyPrime)
      (toyDecodePt defaultToyPrime) toyComs toyPub toyLimits 1 toyWit toyCert :=
  SegwitExtracted.of_checks defaultToyCryptoSpec rfl (by decide)
    (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩) (Fin.forall_fin_one.mpr rfl) toyGates toyOrdCheck

/-- The first scalar of the openings is the constant `r` of the toy curve. -/
theorem toy_r : ((193 : ℕ) : ZMod defaultToyPrime) = (toyCurve defaultToyPrime).r := by
  have h2 : (2 : ZMod defaultToyPrime)⁻¹ = 129 := inv_eq_of_mul_eq_one_right (by decide)
  show ((193 : ℕ) : ZMod defaultToyPrime) =
    ((2 : ZMod defaultToyPrime)⁻¹ • (1 : ZMod defaultToyPrime)) *
      ((2 : ZMod defaultToyPrime)⁻¹ • (1 : ZMod defaultToyPrime))
  rw [h2, smul_eq_mul, mul_one]
  decide

/-- **The binding hypothesis holds for the toy spend**, with the gate entries `{0, 2}`, the pin
entries `{1}` and the secrets `toySTable`. -/
theorem toy_segwit_bound :
    SegwitOpeningBound (toyCurve defaultToyPrime) ({0, 2} : Finset (Fin 5)) {1} toySTable
      toyWit toyCert := by
  have hder : ∀ s : ℕ, (0 < s ∧ s < defaultToyPrime) →
      parseStrictDER (encodeStrictDER 193 s 1) = some (193, s, 1) := fun s h =>
    parseStrictDER_encodeStrictDER (by decide) (by norm_num) h.1
      (lt_of_lt_of_le h.2 defaultToyPrime_le) 1
  exact ⟨by decide, by decide, Fin.forall_fin_two.mpr
    ⟨⟨193, 2, hder 2 (by decide), toy_r, by decide⟩,
      ⟨193, 3, hder 3 (by decide), toy_r, by decide⟩⟩⟩

/-- The digests of the three script codes of the toy spend with hash-type byte `1`. -/
def toyZ : Fin 3 → ZMod defaultToyPrime := ![227, 4, 255]

/-- The digests of the code before the separator of a position, by hash-type byte. -/
def toyY1 (i : Fin 2) (v : Fin 256) : ZMod defaultToyPrime :=
  defaultToyDig defaultToyPrime .witnessV0 (segwitCodeAfterSep toyComs toyPub toyLimits 1 i.castSucc) v

/-- The digests of the code after the separator of a position, by hash-type byte. -/
def toyY0 (i : Fin 2) (v : Fin 256) : ZMod defaultToyPrime :=
  defaultToyDig defaultToyPrime .witnessV0 (segwitCodeAfterSep toyComs toyPub toyLimits 1 i.succ) v

theorem toy_hz (k : Fin 3) : defaultToyDig defaultToyPrime .witnessV0
    (segwitCodeAfterSep toyComs toyPub toyLimits 1 k) 1 = toyZ k := by
  fin_cases k
  · exact toyDig0
  · exact toyDig1
  · exact toyDig2

/-- **The theorems of this file are not vacuous.** For the lock with `N = 5`, `h = 2`, `p = 1`
on the default toy primitives and the witness `toyWit`:

* every hypothesis of `segwit_accept_extract` holds, the acceptance by the interpreter
  included;
* every hypothesis of `segwit_accept_relaxed` holds, with the selection `toyCert`, the
  disclosure `({0, 2}, {1})`, the secrets `toySTable` and the digest vector `(227, 4, 255)`;
* so the selection is an arrangement that satisfies the relaxed predicate at both positions. -/
theorem toy_segwit_nonvacuous :
    (CryptoSpec defaultToyOps (toyCurve defaultToyPrime) (defaultToyDig defaultToyPrime)
        (toyDecodePt defaultToyPrime) ∧
      1 ≤ 2 ∧ 2 + 1 ≤ 5 ∧ (∀ j, (toyComs j).size = 20) ∧ toyPub.size ≤ MAX_PUSH ∧
      (∀ i, toyLimits i ≤ MAX_PUSH) ∧
      evalSegwitV0 defaultToyOps (segwitPinScript toyComs toyPub toyLimits 1) toyWit = true) ∧
    (({0, 2} : Finset (Fin 5)).card = 2 ∧
      (∀ k : Fin 3, defaultToyDig defaultToyPrime .witnessV0
        (segwitCodeAfterSep toyComs toyPub toyLimits 1 k) 1 = toyZ k) ∧
      (∀ (i : Fin 2) (v : Fin 256), v ≠ 1 → defaultToyDig defaultToyPrime .witnessV0
        (segwitCodeAfterSep toyComs toyPub toyLimits 1 i.castSucc) v = toyY1 i v) ∧
      (∀ (i : Fin 2) (v : Fin 256), v ≠ 1 → defaultToyDig defaultToyPrime .witnessV0
        (segwitCodeAfterSep toyComs toyPub toyLimits 1 i.succ) v = toyY0 i v) ∧
      SegwitExtracted defaultToyOps (toyCurve defaultToyPrime) (defaultToyDig defaultToyPrime)
        (toyDecodePt defaultToyPrime) toyComs toyPub toyLimits 1 toyWit toyCert ∧
      SegwitOpeningBound (toyCurve defaultToyPrime) ({0, 2} : Finset (Fin 5)) {1} toySTable
        toyWit toyCert) ∧
    (PQSB.IsArrangement 5 1 ({0, 2} : Finset (Fin 5)) {1} toyCert.es ∧
      ∀ i : Fin 2, PQSB.RelaxedAccepts (toyCurve defaultToyPrime) (toyLimits i)
        (toySTable (toyCert.es i)) (toyY0 i) (toyY1 i) (toyZ i.succ) (toyZ i.castSucc)) :=
  ⟨⟨defaultToyCryptoSpec, by decide, by decide, toyComs_size, toyPub_size, toyLimits_le,
      toy_segwit_accept⟩,
    ⟨by decide, toy_hz, fun _ _ _ => rfl, fun _ _ _ => rfl, toy_segwit_extracted,
      toy_segwit_bound⟩,
    segwit_accept_relaxed defaultToyOps (toyCurve defaultToyPrime) (defaultToyDig defaultToyPrime)
      (toyDecodePt defaultToyPrime) toyComs toyPub toyLimits 1 {0, 2} {1} (by decide) toySTable
      toyY0 toyY1 toyZ toy_hz (fun _ _ _ => rfl) (fun _ _ _ => rfl) toyWit toyCert
      toy_segwit_extracted toy_segwit_bound⟩

/-- The digest vector `(227, 4, 255)` lies in the event of `segwit_accept_event_subset`: that
event is inhabited. -/
theorem toy_segwit_boundRun :
    SegwitBoundRun (toyCurve defaultToyPrime) toyComs toyPub toyLimits 1
      ({0, 2} : Finset (Fin 5)) {1} toySTable toyY0 toyY1 toyZ :=
  ⟨defaultToyOps, defaultToyDig defaultToyPrime, toyDecodePt defaultToyPrime, toyWit, toyCert,
    defaultToyCryptoSpec, toy_hz, fun _ _ _ => rfl, fun _ _ _ => rfl, toy_segwit_accept,
    toy_segwit_extracted, toy_segwit_bound⟩

end ToyRun

end PQSB.Script
