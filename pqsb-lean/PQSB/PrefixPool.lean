/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

The depth choices of a `Schedule` against the pool rule of `Pins.lean`. `schedule_picks`: on
the pool of `N` commitments, `picks` (and so the pool rule of the reference implementation, by
`picks_eq_strict`) accepts the gate entries of any schedule and returns its pin entries, so the
openings and tags that `prefix_run` checks are those of the pool rule. `positional_nodup`: the
gate entries, the pin entries and the rest of the pool are distinct positions, even when
commitments have equal bytes.
-/
module

public import PQSB.Prefix
public import PQSB.Pins

@[expose] public section

namespace PQSB.Prefix

def Schedule.gates : Schedule α i h k p → List α
  | .done => []
  | @Schedule.free _ _ _ p d _ hd rest => p[d] :: rest.gates
  | @Schedule.pin _ _ _ _ p d _ _ hd _ rest => p[d] :: rest.gates

def Schedule.pins : Schedule α i h k p → List α
  | .done => []
  | .free _ _ _ rest => rest.pins
  | @Schedule.pin _ i _ _ p d _ _ _ hp rest =>
    (p.eraseIdx d)[d+i] :: rest.pins

def Schedule.remaining : Schedule α i h k p → List α
  | @Schedule.done _ _ p => p
  | .free _ _ _ rest | .pin _ _ _ _ _ rest => rest.remaining

private theorem selected_index [DecidableEq α] {p : List α} (nd : p.Nodup)
    {d : Nat} (hd : d < p.length) : p.idxOf p[d] = d := by
  induction p generalizing d with
  | nil => simp at hd
  | cons a p ih =>
    cases d with
    | zero => simp
    | succ d =>
      have hd' : d < p.length := by simpa using hd
      have ne : p[d] ≠ a := fun e => (List.nodup_cons.mp nd).1
        (e ▸ List.getElem_mem hd')
      simp [Ne.symm ne, ih (List.nodup_cons.mp nd).2 hd']

private theorem schedule_poolRunAt [DecidableEq α] (s : Schedule α i h k p)
    (nd : p.Nodup) (cutoff : Nat) (left : k = cutoff-i) :
    PQSB.poolRun cutoff i p s.gates = some (s.pins, s.remaining) := by
  induction s with
  | done => exact PQSB.poolRun_nil _ _ _
  | @free i h p d w hd rest ih =>
    have hr := ih (nd.eraseIdx d) (by omega)
    have he := List.erase_eq_eraseIdx_of_idxOf (selected_index nd hd)
    rw [Schedule.gates, PQSB.poolRun_cons_free (by omega), ite_eq_left (List.getElem_mem hd), he]
    exact hr
  | @pin i h k p d w z hd hp rest ih =>
    have hr := ih ((nd.eraseIdx d).eraseIdx (d+i)) (by omega)
    have hpk : i < cutoff := by omega
    have hi := selected_index nd hd
    have he := List.erase_eq_eraseIdx_of_idxOf hi
    rw [Schedule.gates, PQSB.poolRun_cons_pinned hpk, ite_eq_left (List.getElem_mem hd), he, hi,
      List.getElem?_eq_getElem hp, hr]
    rfl

theorem schedule_poolRun [DecidableEq α] (s : Schedule α i h k p) (nd : p.Nodup) :
    PQSB.poolRun (i+k) i p s.gates = some (s.pins, s.remaining) :=
  schedule_poolRunAt s nd (i+k) (by omega)

theorem schedule_poolRunStrict [DecidableEq α] (s : Schedule α i h k p) (nd : p.Nodup) :
    PQSB.poolRunStrict (i+k) i p s.gates = some (s.pins, s.remaining) := by
  rw [PQSB.poolRunStrict_eq _ _ _ _ nd, schedule_poolRun s nd]

theorem schedule_picks (s : Schedule (Fin n) 0 h k (List.finRange n)) :
    PQSB.picks n k s.gates = some s.pins := by
  rw [PQSB.picks_eq_strict]
  simpa using congrArg (fun x => x.map Prod.fst) (schedule_poolRunStrict s (List.nodup_finRange n))

theorem positional_nodup [DecidableEq α] (s : Schedule α i h k p) (nd : p.Nodup) :
    (s.gates ++ s.pins ++ s.remaining).Nodup :=
  (PQSB.poolRun_perm _ _ _ _ _ _ (schedule_poolRun s nd)).nodup_iff.mpr nd

end PQSB.Prefix
