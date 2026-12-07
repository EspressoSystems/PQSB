/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

The prefix as `script_of` lays it out: the commitment pushes, one block per position with the
first `k` positions pinned, and the `OP_2DROP`/`OP_DROP` cleanup of the pool. A `Schedule` lists,
position by position, a depth that is in the pool (and, for a pin, a pin depth that is in the
shortened pool), the opening and the tag. `prefix_run`: on the canonical witness of a schedule,
above any bottom frame, the prefix succeeds exactly when every opening and tag check holds, and
then leaves the items `B`, opening, `A`, `T` of each position, in order, above the frame.
-/
module

public import PQSB.PrefixMacros

@[expose] public section

namespace PQSB.Prefix

def cleanup : Nat → List Op
  | 0 => []
  | 1 => [.drop]
  | n+2 => .drop2 :: cleanup n

theorem cleanup_run (H : Hashes) (p s : Stack) :
    run H (cleanup p.length) (p ++ s) = some s := by
  match p with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: p => exact cleanup_run H p s

/-- The arguments are positions left, pins left, position number and pool size. -/
def blocks : Nat → Nat → Nat → Nat → List Op
  | 0, _, _, m => cleanup m
  | h+1, 0, i, m => selection false (m+4*i) ++ blocks h 0 (i+1) (m-1)
  | h+1, k+1, i, m => pinnedBlock i (m+4*i) ++ blocks h k (i+1) (m-2)

def commitments (p : List α) (f : α → Bytes) : List Op :=
  p.reverse.map (fun id => .push (f id))

def compile (p : List α) (f : α → Bytes) (h k : Nat) : List Op :=
  commitments p f ++ blocks h k 0 p.length

theorem commitments_run (H : Hashes) (p : List α) (f : α → Bytes) (s : Stack) :
    run H (commitments p f) s = some (p.map f ++ s) := by
  induction p generalizing s with
  | nil => rfl
  | cons a p ih =>
    have hr := ih s
    simp [commitments] at hr
    simp [commitments, run_append, run, step, hr]

/-- A schedule records admissible depth choices against positional identities.
    The indices encode the position, remaining positions, remaining pins and pool. -/
inductive Schedule (α : Type) : Nat → Nat → Nat → List α → Type
  | done : Schedule α i 0 0 p
  | free (d : Nat) (w : Payload) (hd : d < p.length)
      (rest : Schedule α (i+1) h 0 (p.eraseIdx d)) : Schedule α i (h+1) 0 p
  | pin (d : Nat) (w : Payload) (tag : Bytes) (hd : d < p.length)
      (hp : d+i < (p.eraseIdx d).length)
      (rest : Schedule α (i+1) h k ((p.eraseIdx d).eraseIdx (d+i))) :
      Schedule α i (h+1) (k+1) p

def Schedule.witness : Schedule α i h k p → Stack
  | .done => []
  | .free d w _ rest => group d w none ++ rest.witness
  | .pin d w z _ _ rest => group d w (some z) ++ rest.witness

def Schedule.retained : Schedule α i h k p → Stack
  | .done => []
  | .free _ w _ rest | .pin _ w _ _ _ rest => w.retained ++ rest.retained

def Schedule.matches (H : Hashes) (f : α → Bytes) : Schedule α i h k p → Prop
  | .done => True
  | @Schedule.free _ _ _ p d w hd rest =>
    (H.hash160 w.opening).val = f p[d] ∧ rest.matches H f
  | @Schedule.pin _ i _ _ p d w z hd hp rest =>
    ((H.hash160 w.opening).val = f p[d] ∧
      (H.ripemd160 z).val = f (p.eraseIdx d)[d+i]) ∧ rest.matches H f

instance matchesDecidable (H : Hashes) (f : α → Bytes) (s : Schedule α i h k p) :
    Decidable (s.matches H f) :=
  match s with
  | .done => isTrue trivial
  | .free _ _ _ rest => by
    letI := matchesDecidable H f rest
    unfold Schedule.matches
    infer_instance
  | .pin _ _ _ _ _ rest => by
    letI := matchesDecidable H f rest
    unfold Schedule.matches
    infer_instance

@[simp] theorem Schedule.witness_length (s : Schedule α i h k p) :
    s.witness.length = 5*h+k := by
  induction s <;> simp [Schedule.witness, group, Payload.retained, *] <;> omega

@[simp] theorem Schedule.retained_length (s : Schedule α i h k p) :
    s.retained.length = 4*h := by
  induction s <;> simp [Schedule.retained, Payload.retained, *] <;> omega

theorem Schedule.feasible (s : Schedule α i h k p) : k ≤ h ∧ h+k ≤ p.length := by
  induction s with
  | done => simp
  | free d w hd rest ih =>
    simp [List.length_eraseIdx, hd] at ih
    omega
  | @pin i h k p d w z hd hp rest ih =>
    have hg : (p.eraseIdx d).length = p.length - 1 := by simp [List.length_eraseIdx, hd]
    rw [List.length_eraseIdx, ite_eq_left hp, hg] at ih
    omega

theorem blocks_run (H : Hashes) (f : α → Bytes) (s : Schedule α i h k p)
    (r frame : Stack) (hr : r.length = 4*i) (bound : p.length + 4*i + 4*h < numLimit) :
    run H (blocks h k i p.length) (p.map f ++ r ++ s.witness ++ frame) =
      if s.matches H f then some (r ++ s.retained ++ frame) else none := by
  induction s generalizing r with
  | @done i p =>
    simp only [blocks, Schedule.witness, List.append_nil, Schedule.matches, Schedule.retained,
      ite_true]
    simpa [List.append_assoc] using cleanup_run H (p.map f) (r ++ frame)
  | @free i h p d w hd rest ih =>
    have len : (p.eraseIdx d).length = p.length - 1 := by simp [List.length_eraseIdx, hd]
    have hm := unpinned_run H f r (rest.witness ++ frame) d w hd (by omega) (by omega)
    have ht := ih (r ++ w.retained) (by simp [Payload.retained, hr]; omega) (by rw [len]; omega)
    simp only [blocks, Schedule.witness, Schedule.matches, Schedule.retained, run_append,
      List.append_assoc, hr, len] at hm ht ⊢
    rw [hm]
    by_cases e : (H.hash160 w.opening).val = f p[d] <;> simp [e, ht]
  | @pin i h k p d w z hd hp rest ih =>
    have hpin : (p.eraseIdx d).length = p.length - 1 := by simp [List.length_eraseIdx, hd]
    have len : ((p.eraseIdx d).eraseIdx (d+i)).length = p.length - 2 := by
      rw [List.length_eraseIdx, ite_eq_left hp, hpin]; omega
    have hm := pinned_run H f r (rest.witness ++ frame) d i w z hd hp (by omega) (by omega)
    have ht := ih (r ++ w.retained) (by simp [Payload.retained, hr]; omega) (by rw [len]; omega)
    simp only [blocks, Schedule.witness, Schedule.matches, Schedule.retained, run_append,
      List.append_assoc, hr, len] at hm ht ⊢
    rw [hm]
    by_cases e : (H.hash160 w.opening).val = f p[d] ∧
        (H.ripemd160 z).val = f (p.eraseIdx d)[d+i]
    · simp only [e, true_and, ite_true, Option.bind_some, ht]
    · simp [e]

theorem prefix_run (H : Hashes) (f : α → Bytes) (s : Schedule α 0 h k p)
    (frame : Stack) (bound : p.length + 4*h < numLimit) :
    run H (compile p f h k) (s.witness ++ frame) =
      if s.matches H f then some (s.retained ++ frame) else none := by
  rw [compile, run_append, commitments_run, Option.bind_some]
  simpa using blocks_run H f s [] frame (by rfl) (by simpa using bound)

end PQSB.Prefix
