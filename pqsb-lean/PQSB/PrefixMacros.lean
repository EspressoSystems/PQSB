/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

One position of the prefix. `selection` copies the position's index (pinned) or moves it (not
pinned), takes the commitment at that depth out of the pool with `OP_ROLL`, and checks `HASH160`
of the opening against it. `pinTail` then takes the pin's commitment, `d + i` places below in the
shortened pool, and checks `RIPEMD160` of the tag against it. `pinned_run` and `unpinned_run`
state the result of a whole position as an equation: the remaining stack, or failure exactly
when a check fails.
-/
module

public import PQSB.PrefixMachine

@[expose] public section

namespace PQSB.Prefix

def fixed (remove : Bool) (d : Nat) : List Op :=
  [num d, if remove then .roll else .pick]

def selection (pinned : Bool) (a : Nat) : List Op :=
  fixed (!pinned) a ++ [.roll] ++ fixed false (a + if pinned then 2 else 1) ++
    [.hash160, .equalVerify]

def offset (i : Nat) : List Op := if i = 0 then [] else [num i, .add]

def pinTail (i a : Nat) : List Op :=
  fixed true (a-1) ++ offset i ++ [.roll] ++ fixed true (a+3) ++
    [.ripemd160, .equalVerify]

def pinnedBlock (i a : Nat) : List Op := selection true a ++ pinTail i a

structure Payload where
  t : Bytes
  a : Bytes
  opening : Bytes
  b : Bytes

def Payload.retained (w : Payload) : Stack := [w.b, w.opening, w.a, w.t]

def group (d : Nat) (w : Payload) (tag : Option Bytes) : Stack :=
  encode d :: (w.retained ++ tag.toList)

private theorem step_roll (h : Hashes) {p : List α} (f : α → Bytes)
    (s : Stack) {d : Nat} (hd : d < p.length) (hn : d < numLimit) :
    step h .roll (encode d :: (p.map f ++ s)) =
      some (f p[d] :: ((p.eraseIdx d).map f ++ s)) := by
  simp [step, decode_encode _ hn, access_pool true f s hd]

private theorem run_offset (h : Hashes) (s : Stack) (d i : Nat)
    (hd : d < numLimit) (hi : i < numLimit) :
    run h (offset i) (encode d :: s) = some (encode (d+i) :: s) := by
  by_cases hz : i = 0
  · simp [hz, offset, run]
  · simp [offset, hz, run, num, step, decode_encode _ hd, decode_encode _ hi]

private theorem run_compare (h : Hashes) (pin : Bool) (x c : Bytes) (s : Stack) :
    run h [if pin then .ripemd160 else .hash160, .equalVerify] (x :: c :: s) =
    if (if pin then h.ripemd160 x else h.hash160 x).val = c then some s else none := by
  cases pin <;> simp [run, step]

private theorem selection_run (h : Hashes) (keep : Bool) {p : List α} (f : α → Bytes)
    (r tail : Stack) (d : Nat) (w : Payload) (hd : d < p.length)
    (dn : d < numLimit) (bound : p.length + r.length + 2 < numLimit) :
    run h (selection keep (p.length + r.length))
      (p.map f ++ r ++ encode d :: w.retained ++ tail) =
    if (h.hash160 w.opening).val = f p[d] then
      some ((p.eraseIdx d).map f ++ r ++
        (if keep then [encode d] else []) ++ w.retained ++ tail)
    else none := by
  have hfix := fixed_address h (!keep) (p.map f ++ r)
    (w.retained ++ tail) (encode d) (by simp; omega)
  change run h (fixed (!keep) _) _ = _ at hfix
  rw [show (p.map f ++ r).length = p.length + r.length by simp] at hfix
  have hlen : (p.eraseIdx d).length = p.length - 1 := by
    simp [List.length_eraseIdx, hd]
  cases keep <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true,
      List.append_assoc] at hfix <;>
    simp only [selection, run_append, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ite_false, ite_true, List.append_assoc, List.cons_append, List.nil_append, hfix,
      Option.bind_some]
  · rw [run, step_roll h f _ hd dn, Option.bind_some, run_append]
    let above := f p[d] :: ((p.eraseIdx d).map f ++ r ++ [w.b])
    have ha : above.length = p.length + r.length + 1 := by
      simp [above, hlen]
      omega
    have he := fixed_address h false above (w.a :: w.t :: tail) w.opening (by omega)
    rw [ha] at he
    simp only [Bool.false_eq_true, ite_false] at he
    change run h (fixed false _) _ = _ at he
    simp only [above, Payload.retained, List.append_assoc, List.cons_append,
      List.nil_append] at he ⊢
    rw [he, Option.bind_some]
    exact run_compare h false _ _ _
  · rw [run, step_roll h f _ hd dn, Option.bind_some, run_append]
    let above := f p[d] :: ((p.eraseIdx d).map f ++ r ++ [encode d, w.b])
    have ha : above.length = p.length + r.length + 2 := by
      simp [above, hlen]
      omega
    have he := fixed_address h false above (w.a :: w.t :: tail) w.opening (by omega)
    rw [ha] at he
    simp only [Bool.false_eq_true, ite_false] at he
    change run h (fixed false _) _ = _ at he
    simp only [above, Payload.retained, List.append_assoc, List.cons_append,
      List.nil_append] at he ⊢
    rw [he, Option.bind_some]
    exact run_compare h false _ _ _

private theorem pin_tail_run (h : Hashes) {p : List α} (f : α → Bytes) (r tail : Stack)
    (d i : Nat) (w : Payload) (z : Bytes) (hd : d+i < p.length)
    (dn : d < numLimit) (sn : d+i < numLimit)
    (bound : p.length + r.length + 4 < numLimit) :
    run h (pinTail i (p.length + r.length + 1))
      (p.map f ++ r ++ encode d :: w.retained ++ z :: tail) =
    if (h.ripemd160 z).val = f p[d+i] then
      some ((p.eraseIdx (d+i)).map f ++ r ++ w.retained ++ tail)
    else none := by
  have hfix := fixed_address h true (p.map f ++ r)
    (w.retained ++ z :: tail) (encode d) (by simp; omega)
  change run h (fixed true _) _ = _ at hfix
  rw [show (p.map f ++ r).length = p.length + r.length by simp] at hfix
  simp only [List.append_assoc, ite_true] at hfix
  simp only [pinTail, Nat.add_sub_cancel, run_append, List.append_assoc, List.cons_append,
    hfix, Option.bind_some]
  rw [run_offset h _ d i dn (by omega), Option.bind_some]
  rw [run, step_roll h f _ hd sn, Option.bind_some, List.nil_append, run_append]
  let above := f p[d+i] :: ((p.eraseIdx (d+i)).map f ++ r ++ w.retained)
  have ha : above.length = p.length + r.length + 1 + 3 := by
    simp [above, Payload.retained, List.length_eraseIdx, hd]
    omega
  have he := fixed_address h true above tail z (by omega)
  rw [ha] at he
  change run h (fixed true _) _ = _ at he
  simp only [ite_true, above, Payload.retained, List.append_assoc, List.cons_append,
    List.nil_append] at he ⊢
  rw [he, Option.bind_some]
  exact run_compare h true _ _ _

/-- Two positional removals, two byte checks, untouched suffix (including the frame). -/
theorem pinned_run (h : Hashes) {p : List α} (f : α → Bytes) (r tail : Stack)
    (d i : Nat) (w : Payload) (z : Bytes) (hd : d < p.length)
    (hi : d+i < (p.eraseIdx d).length) (sn : d+i < numLimit)
    (bound : p.length + r.length + 3 < numLimit) :
    run h (pinnedBlock i (p.length + r.length))
      (p.map f ++ r ++ group d w (some z) ++ tail) =
    if (h.hash160 w.opening).val = f p[d] ∧
        (h.ripemd160 z).val = f (p.eraseIdx d)[d+i] then
      some (((p.eraseIdx d).eraseIdx (d+i)).map f ++ r ++ w.retained ++ tail)
    else none := by
  have hs := selection_run h true f r (z :: tail) d w hd (by omega) (by omega)
  have ht := pin_tail_run h (p := p.eraseIdx d) f r tail d i w z hi (by omega) sn
    (by simp [List.length_eraseIdx, hd]; omega)
  rw [show (p.eraseIdx d).length + r.length + 1 = p.length + r.length by
    simp [List.length_eraseIdx, hd]; omega] at ht
  simp only [pinnedBlock, group, List.cons_append, List.append_assoc, Option.toList_some,
    List.nil_append, run_append] at hs ht ⊢
  rw [hs]
  split
  · rename_i hg
    simp only [Option.bind_some, ite_true, List.cons_append, List.nil_append, hg, true_and]
    exact ht
  · rename_i hg
    simp [hg]

theorem unpinned_run (h : Hashes) {p : List α} (f : α → Bytes) (r tail : Stack)
    (d : Nat) (w : Payload) (hd : d < p.length) (dn : d < numLimit)
    (bound : p.length + r.length + 2 < numLimit) :
    run h (selection false (p.length + r.length))
      (p.map f ++ r ++ group d w none ++ tail) =
    if (h.hash160 w.opening).val = f p[d] then
      some ((p.eraseIdx d).map f ++ r ++ w.retained ++ tail)
    else none := by
  simpa [group, List.append_assoc] using selection_run h false f r tail d w hd dn bound

end PQSB.Prefix
