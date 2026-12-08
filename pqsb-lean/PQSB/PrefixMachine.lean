/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

A restricted model of the Script interpreter for the prefix of the witness script of the earlier
single-position-pin PQSB-segwit layouts: the part of `script_of(..., gates=True)` in
`qsb2/p2wsh_pins.py` from its start to the first `OP_OVER`, which takes each position's
commitments out of the pool and checks the openings and tags (Appendix C of earlier versions of
the paper; the current paper measures these layouts in Section 8.1). The 113-commitment lock of
`qsb2/p2wsh_tags.py` (`MultiPins113.lean`) is a different script, not covered here. Stack
elements are byte strings and the top of the stack is the head of the list. Only the
instructions of the prefix are modelled: pushes, `OP_PICK`, `OP_ROLL`, `OP_ADD`, `OP_HASH160`,
`OP_RIPEMD160`, `OP_EQUALVERIFY`, `OP_DROP` and `OP_2DROP`. Script numbers are accepted only in
their shortest nonnegative form of at most four bytes (`decode_canonical`). `HASH160` and
`RIPEMD160` are arbitrary functions with 20-byte results; nothing else is assumed about them.
The model is not Bitcoin Core's interpreter, and nothing is proved here about that interpreter.
-/
module

@[expose] public section

namespace PQSB.Prefix

abbrev Byte := Fin 256
abbrev Bytes := List Byte
abbrev Stack := List Bytes -- top first
abbrev Digest := { data : Bytes // data.length = 20 }

structure Hashes where
  hash160 : Bytes → Digest
  ripemd160 : Bytes → Digest

def octet (n : Nat) : Byte := Fin.ofNat 256 n

@[simp] theorem octet_val (n : Nat) : (octet n).val = n % 256 := rfl

def unsigned : Bytes → Nat
  | [] => 0
  | b :: bs => b.val + 256 * unsigned bs

/-- Keep the final sign bit clear, including the extra zero byte when needed. -/
def digits : Nat → Nat → Bytes
  | 0, _ => []
  | fuel + 1, n =>
    if n < 128 then [octet n] else octet n :: digits fuel (n / 256)

/-- Five slots suffice for a sum of two nonnegative four-byte operands. -/
def encode (n : Nat) : Bytes := if n = 0 then [] else digits 5 n

def numLimit : Nat := 2147483648

def decode (data : Bytes) : Option Nat :=
  if data.length ≤ 4 ∧ encode (unsigned data) = data then some (unsigned data) else none

theorem digits_length (fuel n : Nat) : (digits fuel n).length ≤ fuel := by
  induction fuel generalizing n with
  | zero => simp [digits]
  | succ f ih =>
    unfold digits
    split <;> simp [ih]

theorem digits_correct (f n : Nat) (hn : n < 128 * 256 ^ f) :
    unsigned (digits (f+1) n) = n := by
  induction f generalizing n with
  | zero =>
    have h : n < 128 := by simpa using hn
    simp [digits, h, unsigned, Nat.mod_eq_of_lt (by omega : n < 256)]
  | succ f ih =>
    unfold digits
    split
    · simp [unsigned, Nat.mod_eq_of_lt (by omega : n < 256)]
    · have h : n / 256 < 128 * 256 ^ f := by
        apply (Nat.div_lt_iff_lt_mul (by decide)).2
        simpa [Nat.pow_succ, Nat.mul_assoc] using hn
      rw [unsigned, ih _ h, octet_val, Nat.mod_add_div]

theorem digits_extra (f n : Nat) (hn : n < 128 * 256 ^ f) :
    digits (f+2) n = digits (f+1) n := by
  induction f generalizing n with
  | zero =>
    have h : n < 128 := by simpa using hn
    simp [digits, h]
  | succ f ih =>
    by_cases h : n < 128
    · simp only [digits, h, ite_true]
    · have hq : n / 256 < 128 * 256 ^ f := by
        apply (Nat.div_lt_iff_lt_mul (by decide)).2
        simpa [Nat.pow_succ, Nat.mul_assoc] using hn
      change digits ((f+2)+1) n = digits ((f+1)+1) n
      rw [digits.eq_2 n (f+2), digits.eq_2 n (f+1), ite_eq_right h, ite_eq_right h, ih _ hq]

theorem encode_length (n : Nat) : (encode n).length ≤ 5 := by
  by_cases h : n = 0 <;> simp [encode, h, digits_length]

theorem decode_encode (n : Nat) (hn : n < numLimit) : decode (encode n) = some n := by
  have h4 : n < 128 * 256 ^ 3 := hn
  have hu : unsigned (encode n) = n := by
    by_cases hz : n = 0
    · simp [hz, encode, unsigned]
    · rw [encode, ite_eq_right hz, digits_extra 3 _ h4, digits_correct 3 _ h4]
  have hl : (encode n).length ≤ 4 := by
    by_cases hz : n = 0
    · simp [hz, encode]
    · rw [encode, ite_eq_right hz, digits_extra 3 _ h4]
      exact digits_length 4 n
  simp [decode, hu, hl]

private theorem digits_long (f n : Nat) (hn : 128 * 256 ^ f ≤ n) :
    (digits (f+2) n).length = f+2 := by
  induction f generalizing n with
  | zero =>
    have hn' : ¬n < 128 := by simpa using hn
    rw [digits.eq_2 n 1, ite_eq_right hn']
    simp only [List.length_cons]
    unfold digits
    split <;> rfl
  | succ f ih =>
    have hq : 128 * 256 ^ f ≤ n / 256 := by
      apply (Nat.le_div_iff_mul_le (by decide)).2
      simpa [Nat.pow_succ, Nat.mul_assoc] using hn
    have hn' : ¬n < 128 := by
      have : 0 < 256 ^ f := Nat.pow_pos (by decide)
      simp only [Nat.pow_succ] at hn
      have hmul : 128 * 256 ^ f * 256 = 128 * (256 ^ f * 256) := Nat.mul_assoc ..
      omega
    rw [show f+1+2 = (f+2)+1 by omega, digits.eq_2 n (f+2), ite_eq_right hn',
      List.length_cons, ih _ hq]

theorem decode_canonical (b : Bytes) (n : Nat) :
    decode b = some n ↔ n < numLimit ∧ b = encode n := by
  constructor
  · intro h
    unfold decode at h
    split at h
    · rename_i valid
      have en := Option.some.inj h
      rw [en] at valid
      obtain ⟨len, eq⟩ := valid
      refine ⟨?_, eq.symm⟩
      apply Nat.lt_of_not_ge
      intro large
      have nz : n ≠ 0 := by unfold numLimit at large; omega
      have key := digits_long 3 n large
      rw [← eq, encode, ite_eq_right nz, key] at len
      omega
    · contradiction
  · rintro ⟨hn, rfl⟩
    exact decode_encode _ hn

inductive Op where
  | push (data : Bytes)
  | pick | roll | add | hash160 | ripemd160 | equalVerify | drop | drop2
  deriving DecidableEq, Repr

def num (n : Nat) : Op := .push (encode n)

def access (remove : Bool) (s : Stack) (d : Nat) : Option Stack :=
  s[d]?.map fun x => x :: (if remove then s.eraseIdx d else s)

def step (h : Hashes) : Op → Stack → Option Stack
  | .push x, s => some (x :: s)
  | .pick, d :: s => (decode d).bind (access false s)
  | .roll, d :: s => (decode d).bind (access true s)
  | .add, b :: a :: s => do
      let x ← decode a
      let y ← decode b
      pure (encode (x+y) :: s)
  | .hash160, x :: s => some ((h.hash160 x).val :: s)
  | .ripemd160, x :: s => some ((h.ripemd160 x).val :: s)
  | .equalVerify, b :: a :: s => if b = a then some s else none
  | .drop, _ :: s | .drop2, _ :: _ :: s => some s
  | _, _ => none

def run (h : Hashes) : List Op → Stack → Option Stack
  | [], s => some s
  | op :: ops, s => (step h op s).bind (run h ops)

theorem run_append (h : Hashes) (xs ys : List Op) (s : Stack) :
    run h (xs ++ ys) s = (run h xs s).bind (run h ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, run]
    cases step h x s <;> simp [ih]

theorem access_frame (remove : Bool) (above below : Stack) (x : Bytes) :
    access remove (above ++ x :: below) above.length =
    some (x :: (if remove then above ++ below else above ++ x :: below)) := by
  have hg : (above ++ x :: below)[above.length]? = some x := by simp
  have he : (above ++ x :: below).eraseIdx above.length = above ++ below := by
    induction above with
    | nil => rfl
    | cons a as ih => simp [ih]
  simp [access, he]

theorem access_pool (remove : Bool) {p : List α} (f : α → Bytes) (s : Stack)
    {d : Nat} (hd : d < p.length) :
    access remove (p.map f ++ s) d =
    some (f p[d] :: (if remove then (p.eraseIdx d).map f ++ s else p.map f ++ s)) := by
  induction p generalizing d with
  | nil => simp at hd
  | cons a p ih =>
    cases d with
    | zero => cases remove <;> rfl
    | succ d =>
      have hd' : d < p.length := by simpa using hd
      have hg : (p.map f ++ s)[d]? = some (f p[d]) := by
        rw [List.getElem?_append_left (by simpa using hd'), List.getElem?_map]
        simp [hd']
      have he : (p.map f ++ s).eraseIdx d = (p.eraseIdx d).map f ++ s := by
        clear ih hg hd
        induction p generalizing d with
        | nil => simp at hd'
        | cons b p ih =>
          cases d with
          | zero => rfl
          | succ d => simp [List.eraseIdx, ih d (by simpa using hd')]
      cases remove <;> simp [access, hg, he, List.eraseIdx]

theorem fixed_address (h : Hashes) (remove : Bool) (above below : Stack) (x : Bytes)
    (bound : above.length < numLimit) :
    run h [num above.length, if remove then .roll else .pick] (above ++ x :: below) =
      some (x :: (if remove then above ++ below else above ++ x :: below)) := by
  cases remove <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, run, num, step,
      Option.bind_some, decode_encode _ bound] <;>
    rw [access_frame] <;> rfl

end PQSB.Prefix
