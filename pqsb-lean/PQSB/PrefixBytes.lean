/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Parsing of the serialized prefix. `parse_serialize` shows that the supported instructions parse
back from their bytes (shortest pushes of at most 75 bytes, the small-number opcodes and the
instructions of the prefix). `byte_prefix_correspondence` and `byte_prefix_success_iff` state
`prefix_run` for the script bytes, under the resource limits.
-/
module

public import PQSB.PrefixLimits

@[expose] public section

namespace PQSB.Prefix

/-- Decode just the push forms and opcodes used by this prefix. -/
def parseOne : Bytes → Option (Op × Bytes)
  | [] => none
  | b :: tail =>
    let v := b.val
    if v = 0 then some (.push [], tail)
    else if v ≤ 75 then
      let payload := tail.take v
      if v ≤ tail.length ∧ pushCode payload = b :: payload
      then some (.push payload, tail.drop v) else none
    else if v = 79 then some (.push [129], tail)
    else if 81 ≤ v ∧ v ≤ 96 then some (.push [octet (v-80)], tail)
    else
      match v with
      | 121 => some (.pick, tail) | 122 => some (.roll, tail) | 147 => some (.add, tail)
      | 169 => some (.hash160, tail) | 166 => some (.ripemd160, tail)
      | 136 => some (.equalVerify, tail) | 117 => some (.drop, tail) | 109 => some (.drop2, tail)
      | _ => none

def Op.supported : Op → Prop
  | .push data => data.length ≤ 75
  | _ => True

private theorem parse_direct (data tail : Bytes) (hp : 0 < data.length)
    (hl : data.length ≤ 75) (code : pushCode data = octet data.length :: data) :
    parseOne (pushCode data ++ tail) = some (.push data, tail) := by
  have gl : (octet data.length).val = data.length := by
    simp [Nat.mod_eq_of_lt (by omega : data.length < 256)]
  rw [show pushCode data ++ tail = octet data.length :: (data ++ tail) by simp [code]]
  simp [parseOne, -octet_val, gl, Nat.ne_of_gt hp, hl, code]

theorem parseOne_code (op : Op) (tail : Bytes) (ok : op.supported) :
    parseOne (op.code ++ tail) = some (op, tail) := by
  cases op with
  | pick | roll | add | hash160 | ripemd160 | equalVerify | drop | drop2 => rfl
  | push data =>
    cases data with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil =>
        by_cases h : 1 ≤ x.val ∧ x.val ≤ 16
        · have hv : (octet (80+x.val)).val = 80+x.val := by
            simp [Nat.mod_eq_of_lt (by omega : 80+x.val < 256)]
          have hx : octet x.val = x := Fin.ext (by simp [Nat.mod_eq_of_lt x.isLt])
          simp [Op.code, pushCode, h, parseOne, -octet_val, hv, hx,
            show ¬ 80+x.val ≤ 75 by omega,
            show 80+x.val ≠ 79 by omega, show 81 ≤ 80+x.val ∧ 80+x.val ≤ 96 by omega]
        · by_cases hx : x.val = 129
          · have he : x = (129 : Byte) := Fin.ext hx
            subst x
            rfl
          · change parseOne (pushCode [x] ++ tail) = _
            apply parse_direct
            · simp
            · simp
            · simp [pushCode, h, hx]; rfl
      | cons y ys =>
        exact parse_direct _ tail (by simp) ok (by
          change (x :: y :: ys).length ≤ 75 at ok
          simp only [pushCode, ite_eq_left ok])

def parse : Nat → Bytes → Option (List Op)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel+1, b :: bs => do
      let (op, tail) ← parseOne (b :: bs)
      let rest ← parse fuel tail
      pure (op :: rest)

private theorem code_nonempty (op : Op) : op.code ≠ [] := by
  cases op with
  | push data =>
    cases data with
    | nil => decide
    | cons a data =>
      cases data <;> simp [Op.code, pushCode]
      all_goals repeat' split
      all_goals simp
  | _ => decide

private theorem parse_cons (fuel : Nat) (op : Op) (tail : Bytes) (ok : op.supported) :
    parse (fuel+1) (op.code ++ tail) = (parse fuel tail).map (op :: ·) := by
  have he := parseOne_code op tail ok
  generalize hx : op.code ++ tail = raw at he ⊢
  cases raw with
  | nil => exact False.elim (code_nonempty op (List.append_eq_nil_iff.mp hx).1)
  | cons b bs => simp [parse, he]; cases parse fuel tail <;> rfl

theorem parse_serialize (ops : List Op) (fuel : Nat)
    (ok : ∀ op ∈ ops, Op.supported op) (room : ops.length ≤ fuel) :
    parse fuel (serialize ops) = some ops := by
  induction ops generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons op ops ih =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      simp only [serialize, List.flatMap_cons]
      rw [parse_cons fuel op _ (ok _ (by simp))]
      change (parse fuel (serialize ops)).map (op :: ·) = _
      rw [ih fuel (fun x hx => ok x (by simp [hx])) (by simpa using room)]
      rfl

private theorem serialize_room (ops : List Op) : ops.length ≤ (serialize ops).length := by
  induction ops with
  | nil => decide
  | cons op ops ih =>
    have h : 0 < op.code.length := List.length_pos_iff.mpr (code_nonempty op)
    simp only [serialize, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

def executeBytes (H : Hashes) (script : Bytes) (s : Stack) : Option Stack :=
  (parse script.length script).bind fun ops => execute H ops s

theorem execute_serialized (H : Hashes) (ops : List Op) (s : Stack)
    (ok : ∀ op ∈ ops, Op.supported op) :
    executeBytes H (serialize ops) s = execute H ops s := by
  rw [executeBytes, parse_serialize _ _ ok (serialize_room _)]
  rfl

private theorem supported_num (n : Nat) : (num n).supported := by
  change (encode n).length ≤ 75
  have h := encode_length n
  omega

private theorem supported_cleanup (n : Nat) : ∀ op ∈ cleanup n, Op.supported op := by
  match n with
  | 0 => simp [cleanup]
  | 1 => simp [cleanup, Op.supported]
  | n+2 =>
    simp only [cleanup, List.forall_mem_cons]
    exact ⟨trivial, supported_cleanup n⟩

private theorem supported_blocks (h k i m : Nat) : ∀ op ∈ blocks h k i m, Op.supported op := by
  induction h generalizing k i m with
  | zero => exact supported_cleanup m
  | succ h ih =>
    cases k with
    | zero =>
      simp only [blocks, selection, fixed, Bool.not_false, ite_true, List.cons_append,
        List.nil_append, List.forall_mem_cons]
      exact ⟨supported_num _, trivial, trivial, supported_num _, trivial, trivial, trivial,
        ih _ _ _⟩
    | succ k =>
      by_cases hz : i = 0
      all_goals
        simp only [blocks, pinnedBlock, selection, pinTail, offset, hz, ite_true, ite_false, fixed,
          Bool.not_true, Bool.false_eq_true, List.cons_append, List.nil_append,
          List.forall_mem_cons]
        repeat' first | apply And.intro | apply supported_num | exact trivial | apply ih

theorem supported_compile (p : List α) (f : α → Digest) (h k : Nat) :
    ∀ op ∈ compile p (fun x => (f x).val) h k, Op.supported op := by
  intro op mem
  simp only [compile, List.mem_append] at mem
  rcases mem with hp | hb
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
    change (f x).val.length ≤ 75
    rw [(f x).property]
    decide
  · exact supported_blocks h k 0 p.length op hb

theorem byte_prefix_correspondence (H : Hashes) (f : α → Digest) (s : Schedule α 0 h k p)
    (frame : Stack) (hh : 0 < h)
    (element : (s.witness ++ frame).all (fun b => decide (b.length ≤ 520)) = true)
    (size : (serialize (compile p (fun x => (f x).val) h k)).length ≤ 10000)
    (ops : (compile p (fun x => (f x).val) h k).countP Op.counted ≤ 201)
    (stack : frame.length+5*h+k+p.length+1 ≤ 1000) :
    executeBytes H (serialize (compile p (fun x => (f x).val) h k)) (s.witness ++ frame) =
      if s.matches H (fun x => (f x).val) then some (s.retained ++ frame) else none := by
  have ok := supported_compile p f h k
  rw [execute_serialized H _ _ ok]
  apply prefix_correspondence H f s frame hh element _ size ops stack
  apply List.all_eq_true.mpr
  intro op mem
  have hh := ok op mem
  cases op <;> simp_all [Op.elementOK, Op.supported] <;> omega

theorem byte_prefix_success_iff (H : Hashes) (f : α → Digest) (s : Schedule α 0 h k p)
    (frame : Stack) (hh : 0 < h)
    (element : (s.witness ++ frame).all (fun b => decide (b.length ≤ 520)) = true)
    (size : (serialize (compile p (fun x => (f x).val) h k)).length ≤ 10000)
    (ops : (compile p (fun x => (f x).val) h k).countP Op.counted ≤ 201)
    (stack : frame.length+5*h+k+p.length+1 ≤ 1000) :
    (executeBytes H (serialize (compile p (fun x => (f x).val) h k))
      (s.witness ++ frame)).isSome = true ↔ s.matches H (fun x => (f x).val) := by
  rw [byte_prefix_correspondence H f s frame hh element size ops stack]
  split <;> simp_all

end PQSB.Prefix
