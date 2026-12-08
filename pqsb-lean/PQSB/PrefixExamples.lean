/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Checks by evaluation: number encodings at their boundaries; a synthetic lock with six
commitments, two pins (one with a nonzero offset), identical commitment bytes at distinct
positions, a free position, an odd remainder of the pool and a nonempty bottom frame; and
rejections for a wrong opening, a wrong tag, a missing index, an index that is not in shortest
form, a five-byte index, malformed pushes, and each resource limit.
-/
module

public import PQSB.PrefixBytes
public import PQSB.PrefixPool

@[expose] public section

namespace PQSB.Prefix

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem encoding_boundaries :
    encode 0 = [] ∧ encode 1 = [1] ∧ encode 16 = [16] ∧ encode 17 = [17] ∧
    encode 127 = [127] ∧ encode 128 = [128, 0] ∧
    (num 0).code = [0] ∧ (num 1).code = [81] ∧ (num 16).code = [96] ∧
    (num 17).code = [1, 17] ∧ (num 127).code = [1, 127] ∧
    (num 128).code = [2, 128, 0] := by decide

namespace Examples

def digest (b : Byte) : Digest := ⟨List.replicate 20 b, by simp⟩

def fixtureHashes : Hashes where
  hash160 b := if b = [41] ∨ b = [51] ∨ b = [61] then digest 7 else digest 8
  ripemd160 b := if b = [42] ∨ b = [52] then digest 7 else digest 8

def payload (b h a t : Byte) : Payload := ⟨[t], [a], [h], [b]⟩

-- Five needed commitments and one leftover. Pin 1 adds its nonzero offset.
def fixtureSchedule : Schedule (Fin 6) 0 3 2 (List.finRange 6) :=
  .pin 1 (payload 40 41 43 44) [42] (by decide) (by decide) <|
    .pin 1 (payload 50 51 53 54) [52] (by decide) (by decide) <|
      .free 0 (payload 60 61 63 64) (by decide) .done

def syntheticCode : Bytes :=
  serialize (compile (List.finRange 6) (fun _ => (digest 7).val) 3 2)

def inert : Stack := [[91, 92], [], [93]]

def w : Stack := fixtureSchedule.witness ++ inert

end Examples

open Examples

theorem duplicate_bytes_distinct_positions :
    fixtureSchedule.gates = [1, 3, 0] ∧ fixtureSchedule.pins = [2, 5] ∧
      fixtureSchedule.remaining = [4] := by decide

theorem framed_success :
    executeBytes fixtureHashes syntheticCode w =
      some ([[40], [41], [43], [44], [50], [51], [53], [54],
        [60], [61], [63], [64]] ++ inert) := by decide

theorem bad_opening : executeBytes fixtureHashes syntheticCode (w.set 2 [0]) = none := by decide
theorem bad_tag : executeBytes fixtureHashes syntheticCode (w.set 5 [0]) = none := by decide
theorem missing_index : executeBytes fixtureHashes syntheticCode (w.drop 1) = none := by decide
theorem nonminimal_index :
    executeBytes fixtureHashes syntheticCode (w.set 0 [1, 0]) = none := by decide
theorem five_byte_index :
    executeBytes fixtureHashes syntheticCode (w.set 0 [1, 0, 0, 0, 0]) = none := by decide
theorem numeric_rejections :
    decode [128] = none ∧ decode [129] = none ∧ decode [0] = none ∧
    decode (encode (2^31)) = none ∧ decode (encode (2^31-1)) = some (2^31-1) := by decide
theorem nonminimal_push : parse 2 [1, 1] = none := by decide
theorem truncated_push : parse 2 [2, 128] = none := by decide
theorem stack_limit_control :
    execute fixtureHashes [num 1] (List.replicate 1000 []) = none := by decide
theorem element_limit_control :
    execute fixtureHashes [] [List.replicate 521 0] = none := by decide
theorem operation_limit_control :
    execute fixtureHashes (List.replicate 202 .drop) (List.replicate 202 []) = none := by decide
private theorem repeated_size (n : Nat) (op : Op) :
    (serialize (List.replicate n op)).length = n * op.code.length := by
  induction n with
  | zero => simp [serialize]
  | succ n ih =>
    simp only [List.replicate_succ, serialize, List.flatMap_cons, List.length_append,
      Nat.succ_mul] at ih ⊢
    omega

theorem script_limit_control :
    execute fixtureHashes (List.replicate 20 (.push (List.replicate 500 0))) [] = none := by
  have hlen : (Op.push (List.replicate 500 0)).code.length = 503 := by
    change (pushCode (0 :: 0 :: List.replicate 498 0)).length = 503
    simp [pushCode]
  unfold execute
  rw [repeated_size, hlen, ite_eq_right]
  omega
theorem numeric_resource_control :
    step fixtureHashes .roll (encode (2^31) :: []) = none := by decide

end PQSB.Prefix
