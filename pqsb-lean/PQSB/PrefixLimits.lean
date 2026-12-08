/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Serialization of the instructions and the resource limits of Script for the prefix: 10,000
script bytes, 201 counted operations, 1,000 stack items and 520-byte elements. `execute` checks
these limits on the straight-line instruction list before running it; `successful_peak` shows that
the static height bound used there is the largest height that a successful run reaches.
`prefix_counts`, `prefix_peak` and `prefix_bytes` count the operations, the hash checks, the
height and the bytes of the prefix, and `prefix_correspondence` is `prefix_run` under the limits.
The limits are checked for the prefix only; the rest of the script is not modelled.
-/
module

public import PQSB.Prefix

@[expose] public section

namespace PQSB.Prefix

def pushCode (data : Bytes) : Bytes :=
  match data with
  | [] => [0]
  | [b] =>
    if 1 ≤ b.val ∧ b.val ≤ 16 then [octet (80+b.val)]
    else if b.val = 129 then [79] else [1,b]
  | _ =>
    if data.length ≤ 75 then octet data.length :: data
    else if data.length ≤ 255 then 76 :: octet data.length :: data
    else 77 :: octet data.length :: octet (data.length/256) :: data

def Op.code : Op → Bytes
  | .push data => pushCode data
  | .pick => [121] | .roll => [122] | .add => [147]
  | .hash160 => [169] | .ripemd160 => [166] | .equalVerify => [136]
  | .drop => [117] | .drop2 => [109]

def serialize (ops : List Op) : Bytes := ops.flatMap Op.code

def Op.counted : Op → Bool
  | .push _ => false
  | _ => true

def Op.isHash160 : Op → Bool | .hash160 => true | _ => false
def Op.isRipemd160 : Op → Bool | .ripemd160 => true | _ => false

def Op.delta : Op → Int
  | .push _ => 1
  | .pick | .hash160 | .ripemd160 => 0
  | .roll | .add | .drop => -1
  | .equalVerify | .drop2 => -2

/-- Maximum net height increase over the entire straight-line stream, including entry. -/
def peak : List Op → Int
  | [] => 0
  | op :: ops => max 0 (op.delta + peak ops)

theorem peak_nonneg (ops : List Op) : 0 ≤ peak ops := by
  cases ops with
  | nil => decide
  | cons op ops => exact Int.le_max_left _ _

theorem peak_append (ops rest : List Op) :
    peak (ops ++ rest) = max (peak ops) ((ops.map Op.delta).sum + peak rest) := by
  induction ops with
  | nil => simp [peak, Int.max_eq_right (peak_nonneg rest)]
  | cons op ops ih =>
    simp only [List.cons_append, peak, List.map_cons, List.sum_cons, ih]
    have hh : ∀ a b c : Int, max 0 (a + max b c) = max (max 0 (a+b)) (a+c) := by
      intro a b c
      simp only [Int.max_def]
      repeat' split
      all_goals omega
    rw [hh, Int.add_assoc]

/-- Connects the static height accounting to each successful interpreter transition. -/
theorem step_height (H : Hashes) (op : Op) (s t : Stack) (ok : step H op s = some t) :
    (t.length : Int) = (s.length : Int) + op.delta := by
  cases op with
  | push x => cases ok; simp [Op.delta]
  | hash160 | ripemd160 | drop =>
    cases s <;> simp [step] at ok
    subst t
    simp [Op.delta] <;> omega
  | add =>
    cases s with
    | nil => simp [step] at ok
    | cons x s =>
      cases s with
      | nil => simp [step] at ok
      | cons y s =>
        cases hx : decode x <;> cases hy : decode y <;> simp [step, hx, hy] at ok
        subst t
        simp [Op.delta] <;> omega
  | drop2 | equalVerify =>
    cases s with
    | nil => simp [step] at ok
    | cons x s =>
      cases s with
      | nil => simp [step] at ok
      | cons y s =>
        simp only [step] at ok
        repeat' first | split at ok
        all_goals first | contradiction | (injection ok with eq; subst t; simp [Op.delta]; omega)
  | pick | roll =>
    cases s with
    | nil => simp [step] at ok
    | cons x s =>
      simp only [step, Option.bind] at ok
      split at ok
      · simp at ok
      · rename_i d _
        simp only [access, Option.map] at ok
        split at ok
        · rename_i y hy
          have hd := (List.getElem?_eq_some_iff.mp hy).choose
          injection ok with ht
          subst t
          simp [Op.delta, List.length_eraseIdx, hd] <;> omega
        · simp at ok

theorem cleanup_accounting (n : Nat) :
    (cleanup n).length = (n+1)/2 ∧ peak (cleanup n) = 0 ∧
    (cleanup n).countP Op.counted = (n+1)/2 ∧
    (cleanup n).countP Op.isHash160 = 0 ∧ (cleanup n).countP Op.isRipemd160 = 0 := by
  match n with
  | 0 => decide
  | 1 => decide
  | n+2 =>
    obtain ⟨l, p, o, h, r⟩ := cleanup_accounting n
    simp [cleanup, peak, Op.delta, Op.counted, Op.isHash160, Op.isRipemd160, List.countP_cons,
      l, p, o, h, r, Int.max_def]
    omega

private theorem selection_peak (a : Nat) : peak (selection false a) = 1 ∧
    ((selection false a).map Op.delta).sum = -2 := ⟨rfl, rfl⟩

private theorem pinned_peak (i a : Nat) : peak (pinnedBlock i a) = 1 ∧
    ((pinnedBlock i a).map Op.delta).sum = -4 := by
  by_cases h : i = 0
  all_goals simp only [pinnedBlock, pinTail, offset, h, ite_true, ite_false]
  all_goals exact ⟨rfl, rfl⟩

theorem blocks_peak (s : Schedule α i h k p) :
    peak (blocks h k i p.length) = if h = 0 then 0 else 1 := by
  induction s with
  | done => exact (cleanup_accounting _).2.1
  | @free i h p d w hd rest ih =>
    have len : (p.eraseIdx d).length = p.length-1 := by simp [List.length_eraseIdx, hd]
    simp only [blocks, peak_append, selection_peak, Nat.succ_ne_zero, ite_false, len] at ih ⊢
    rw [ih]
    split <;> decide
  | @pin i h k p d w z hd hp rest ih =>
    have len : ((p.eraseIdx d).eraseIdx (d+i)).length = p.length-2 := by
      rw [List.length_eraseIdx, ite_eq_left hp, List.length_eraseIdx, ite_eq_left hd]; omega
    simp only [blocks, peak_append, Nat.succ_ne_zero, ite_false, len] at ih ⊢
    rw [(pinned_peak _ _).1, (pinned_peak _ _).2, ih]
    split <;> decide

private theorem pushes_peak (xs : List α) (f : α → Bytes) :
    peak (xs.map (fun x => .push (f x))) = xs.length ∧
    ((xs.map (fun x => Op.push (f x))).map Op.delta).sum = xs.length := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    simp only [List.map_cons, List.length_cons, List.sum_cons, peak, Op.delta, ih.1, ih.2,
      Int.natCast_succ]
    rw [Int.max_eq_right (by omega), Int.add_comm 1]
    exact ⟨rfl, rfl⟩

theorem prefix_peak (s : Schedule α 0 h k p) (f : α → Bytes) (hh : 0 < h) :
    peak (compile p f h k) = (p.length : Int) + 1 := by
  rw [compile, peak_append, blocks_peak s, ite_eq_right (by omega)]
  simp only [commitments, (pushes_peak p.reverse f).1, (pushes_peak p.reverse f).2,
    List.length_reverse, Int.max_eq_right (by omega : (p.length : Int) ≤ (p.length : Int) + 1)]

theorem blocks_counts (s : Schedule α i h k p) :
    let ops := blocks h k i p.length
    ops.countP Op.counted + (if k > 0 ∧ i = 0 then 1 else 0) =
      5*h+6*k+(p.length-h-k+1)/2 ∧
    ops.countP Op.isHash160 = h ∧ ops.countP Op.isRipemd160 = k := by
  induction s with
  | @done i p => simpa [blocks] using (cleanup_accounting p.length).2.2
  | @free i h p d w hd rest ih =>
    have len : (p.eraseIdx d).length = p.length-1 := by simp [List.length_eraseIdx, hd]
    obtain ⟨io, ihash, iripe⟩ := ih
    simp only [len, Nat.lt_irrefl, false_and, ite_false, Nat.add_zero] at io ihash iripe
    simp [blocks, selection, fixed, num, Op.counted, Op.isHash160, Op.isRipemd160, List.countP_cons,
      ihash, iripe, io]
    omega
  | @pin i h k p d w z hd hp rest ih =>
    have len : ((p.eraseIdx d).eraseIdx (d+i)).length = p.length-2 := by
      rw [List.length_eraseIdx, ite_eq_left hp, List.length_eraseIdx, ite_eq_left hd]; omega
    obtain ⟨io, ihash, iripe⟩ := ih
    simp only [len, Nat.add_one_ne_zero, and_false, ite_false, Nat.add_zero] at io ihash iripe
    by_cases hz : i = 0
    all_goals
      try simp only [hz, Nat.zero_add] at io ihash iripe
      simp [blocks, pinnedBlock, selection, pinTail, offset, fixed, num, hz, Op.counted,
        Op.isHash160, Op.isRipemd160, List.countP_cons, ihash, iripe, io]
      omega

/-- Peak recorded over the actual successful stack states, including entry and exit. -/
def runWithPeak (H : Hashes) : List Op → Stack → Option (Stack × Int)
  | [], s => some (s, s.length)
  | op :: ops, s => (step H op s).bind fun next =>
      (runWithPeak H ops next).map fun (out, later) => (out, max (s.length : Int) later)

theorem successful_peak (H : Hashes) (ops : List Op) (s : Stack) :
    runWithPeak H ops s = (run H ops s).map (fun out => (out, (s.length : Int) + peak ops)) := by
  induction ops generalizing s with
  | nil => simp [runWithPeak, run, peak]
  | cons op ops ih =>
    cases he : step H op s with
    | none => simp [runWithPeak, run, he]
    | some t =>
      have ht := step_height H op s t he
      simp only [runWithPeak, run, he, Option.bind_some, ih]
      cases hr : run H ops t with
      | none => rfl
      | some out =>
        simp only [Option.map_some, peak]
        rw [ht]
        simp only [Int.max_def]
        repeat' split
        all_goals try congr 2
        all_goals omega

theorem prefix_counts (s : Schedule α 0 h k p) (f : α → Bytes) :
    let ops := compile p f h k
    ops.countP Op.counted = 5*h+6*k+(p.length-h-k+1)/2-(if 0 < k then 1 else 0) ∧
    ops.countP Op.isHash160 = h ∧ ops.countP Op.isRipemd160 = k := by
  obtain ⟨ho, hh, hr⟩ := blocks_counts s
  simp only [eq_self, and_true, gt_iff_lt] at ho
  simp [compile, commitments, List.countP_append, List.countP_map, Function.comp_def,
    Op.counted, Op.isHash160, Op.isRipemd160, hh, hr]
  omega

theorem commitment_bytes (p : List α) (f : α → Digest) :
    (serialize (commitments p (fun x => (f x).val))).length = 21*p.length := by
  unfold commitments
  rw [← List.length_reverse (as := p)]
  generalize p.reverse = q
  induction q with
  | nil => rfl
  | cons a q ih =>
    simp only [List.map_cons, serialize, List.flatMap_cons, List.length_append,
      List.length_cons] at ih ⊢
    have ha : (pushCode (f a).val).length = 21 := by
      generalize he : (f a).val = b
      have len : b.length = 20 := he ▸ (f a).property
      cases b with
      | nil => simp at len
      | cons b bs =>
        cases bs with
        | nil => simp at len
        | cons c cs =>
          have hs : (20 : Nat) ≤ 75 := by decide
          simp only [pushCode, ite_eq_left hs, List.length_cons, len]
    change (pushCode (f a).val).length + _ = _
    omega

def numberBytes (n : Nat) : Nat := ((num n).code).length

def blockBytes (i k a : Nat) : Nat :=
  if k = 0 then 5 + numberBytes a + numberBytes (a+1)
  else
    10 + numberBytes a + numberBytes (a+2) + numberBytes (a-1) + numberBytes (a+3) +
      (if i = 0 then 0 else 1 + numberBytes i)

private theorem cleanup_bytes (n : Nat) : (serialize (cleanup n)).length = (n+1)/2 := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n+2 =>
    have ih := cleanup_bytes n
    simp only [cleanup, serialize, List.flatMap_cons, Op.code, List.length_append,
      List.length_cons, List.length_nil] at ih ⊢
    omega

theorem blocks_bytes (h k i m : Nat) :
    (serialize (blocks h k i m)).length =
      match h with
      | 0 => (m+1)/2
      | h+1 => blockBytes i k (m+4*i) +
          (serialize (blocks h (k-1) (i+1) (m-(if k = 0 then 1 else 2)))).length := by
  cases h with
  | zero => exact cleanup_bytes m
  | succ h =>
    cases k with
    | zero =>
      simp [blocks, serialize, selection, fixed, Op.code, blockBytes, numberBytes]
      omega
    | succ k =>
      by_cases hz : i = 0
      all_goals
        simp [blocks, serialize, pinnedBlock, selection, pinTail, offset, fixed, Op.code,
          blockBytes, numberBytes, hz]
        omega

theorem prefix_bytes (p : List α) (f : α → Digest) (h k : Nat) :
    (serialize (compile p (fun x => (f x).val) h k)).length =
      21*p.length + (serialize (blocks h k 0 p.length)).length := by
  have hc := commitment_bytes p f
  simpa only [compile, serialize, List.flatMap_append, List.length_append] using
    congrArg (· + (serialize (blocks h k 0 p.length)).length) hc

def Op.elementOK : Op → Bool
  | .push b => decide (b.length ≤ 520)
  | _ => true

def execute (H : Hashes) (ops : List Op) (s : Stack) : Option Stack :=
  if (serialize ops).length ≤ 10000 ∧ ops.countP Op.counted ≤ 201 ∧
      (s.length : Int) + peak ops ≤ 1000 ∧
      s.all (fun b => decide (b.length ≤ 520)) = true ∧ ops.all Op.elementOK = true
  then run H ops s else none

theorem prefix_correspondence (H : Hashes) (f : α → Digest) (s : Schedule α 0 h k p)
    (frame : Stack) (hh : 0 < h)
    (element : (s.witness ++ frame).all (fun b => decide (b.length ≤ 520)) = true)
    (pushes : (compile p (fun x => (f x).val) h k).all Op.elementOK = true)
    (size : (serialize (compile p (fun x => (f x).val) h k)).length ≤ 10000)
    (ops : (compile p (fun x => (f x).val) h k).countP Op.counted ≤ 201)
    (stack : frame.length+5*h+k+p.length+1 ≤ 1000) :
    execute H (compile p (fun x => (f x).val) h k) (s.witness ++ frame) =
      if s.matches H (fun x => (f x).val) then some (s.retained ++ frame) else none := by
  have height : ((s.witness ++ frame).length : Int) +
      peak (compile p (fun x => (f x).val) h k) ≤ 1000 := by
    simp [prefix_peak s _ hh]
    omega
  simp only [execute, size, ops, height, element, pushes, and_self, ite_true]
  apply prefix_run
  unfold numLimit
  omega

end PQSB.Prefix
