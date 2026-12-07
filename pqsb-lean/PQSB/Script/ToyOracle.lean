/-
Practical Quantum Safe Bitcoin: Lean 4 formalization.

Concrete, kernel-proved `CryptoOps` + `CryptoSpec` inhabitant over `PQSB.toyCurve`.
Provides:
* fixed-size deterministic hash functions (`toySha1`, `toySha256`, `toyRipemd160`),
* lossless 32-byte big-endian encoding (`natToBE32`) and 33-byte point encoding
  (`toyEncodePt` / `toyDecodePt`) for any prime `q ≤ 2^256`,
* computable ECDSA verification (`toyEcdsaVerify`) over `toyCurve q`,
* `toyCryptoSpec : CryptoSpec (toyOps q dig) (toyCurve q) dig (toyDecodePt q)`, and
* iff / roundtrip lemmas (`toyEcdsaVerify_eq_true_iff`, `toyDecodePt_encodePt`,
  `parseStrictDER_encodeStrictDER`) for constructing non-vacuity witnesses.
-/
module

public import PQSB.Script.Core
public import PQSB.Toy
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace PQSB.Script

/-! ### Fixed-size deterministic toy hash functions -/

/-- Fixed-size byte array of length `len`: byte `0` is `tag`, subsequent bytes copy `b`
(zero-padded). -/
def toyHashBytes (tag : UInt8) (len : ℕ) (b : ByteArray) : ByteArray :=
  ByteArray.mk (Array.ofFn fun i : Fin len =>
    if i.val = 0 then tag
    else if h : i.val - 1 < b.size then b[i.val - 1]'h
    else 0x00)

theorem toyHashBytes_size (tag : UInt8) (len : ℕ) (b : ByteArray) :
    (toyHashBytes tag len b).size = len := by
  change (Array.ofFn _).size = len
  simp

/-- Toy SHA-1: always 20 bytes, prefixed by `0x11` (never a strict-DER `0x30` prefix). -/
def toySha1 (b : ByteArray) : ByteArray := toyHashBytes 0x11 20 b

/-- Toy SHA-256: always 32 bytes, prefixed by `0x22`. -/
def toySha256 (b : ByteArray) : ByteArray := toyHashBytes 0x22 32 b

/-- Toy RIPEMD-160: always 20 bytes, prefixed by `0x33` (never a strict-DER `0x30` prefix). -/
def toyRipemd160 (b : ByteArray) : ByteArray := toyHashBytes 0x33 20 b

@[simp] theorem toySha1_size (b : ByteArray) : (toySha1 b).size = 20 := toyHashBytes_size _ 20 b
@[simp] theorem toySha256_size (b : ByteArray) : (toySha256 b).size = 32 := toyHashBytes_size _ 32 b
@[simp] theorem toyRipemd160_size (b : ByteArray) : (toyRipemd160 b).size = 20 := toyHashBytes_size _ 20 b

/-! ### Fixed-width big-endian integer encoding (`natToBE32`) -/

/-- Exact `k`-byte big-endian unsigned encoding of `n mod 256^k`. -/
def natToBEList : ℕ → ℕ → List UInt8
  | 0, _ => []
  | k + 1, n => natToBEList k (n / 256) ++ [UInt8.ofNat (n % 256)]

theorem natToBEList_length (k n : ℕ) : (natToBEList k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [natToBEList, ih]

theorem bigEndianNatAux_append (acc : ℕ) (xs ys : List UInt8) :
    bigEndianNatAux acc (xs ++ ys) = bigEndianNatAux (bigEndianNatAux acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp [bigEndianNatAux, ih]

theorem bigEndianNatAux_natToBEList (k n : ℕ) :
    bigEndianNatAux 0 (natToBEList k n) = n % 256 ^ k := by
  induction k generalizing n with
  | zero => simp [natToBEList, bigEndianNatAux, Nat.mod_one]
  | succ k ih =>
    rw [natToBEList, bigEndianNatAux_append, ih, bigEndianNatAux, bigEndianNatAux]
    have hbyte : (UInt8.ofNat (n % 256)).toNat = n % 256 := by simp
    rw [hbyte, pow_succ']
    have hdiv : n = 256 * (n / 256) + n % 256 := (Nat.div_add_mod n 256).symm
    have hmod : (n / 256) % 256 ^ k * 256 + n % 256 < 256 * 256 ^ k := by
      have h1 : (n / 256) % 256 ^ k < 256 ^ k := Nat.mod_lt _ (by positivity)
      have h2 : n % 256 < 256 := Nat.mod_lt _ (by norm_num)
      nlinarith
    have hcong : ((n / 256) % 256 ^ k * 256 + n % 256) % (256 * 256 ^ k) =
        n % (256 * 256 ^ k) := by
      have : n = 256 * (256 ^ k * (n / 256 / 256 ^ k) + (n / 256) % 256 ^ k) + n % 256 := by
        rw [Nat.div_add_mod (n / 256) (256 ^ k)]; exact hdiv
      conv_rhs => rw [this]
      have hmul : 256 * (256 ^ k * (n / 256 / 256 ^ k) + (n / 256) % 256 ^ k) + n % 256 =
          (256 * 256 ^ k) * (n / 256 / 256 ^ k) + ((n / 256) % 256 ^ k * 256 + n % 256) := by ring
      rw [hmul, Nat.mul_add_mod]
    rw [← hcong, Nat.mod_eq_of_lt hmod]

/-- Exact 32-byte big-endian encoding of `n mod 2^256`. -/
def natToBE32 (n : ℕ) : ByteArray :=
  ByteArray.mk (Array.mk (natToBEList 32 n))

@[simp] theorem natToBE32_size (n : ℕ) : (natToBE32 n).size = 32 := by
  change (Array.mk (natToBEList 32 n)).size = 32
  simp [natToBEList_length]

theorem bigEndianNat_natToBE32 {n : ℕ} (hn : n < 2 ^ 256) :
    bigEndianNat (natToBE32 n) = n := by
  unfold bigEndianNat natToBE32
  change bigEndianNatAux 0 (natToBEList 32 n) = n
  rw [bigEndianNatAux_natToBEList]
  have hpow : (256 : ℕ) ^ 32 = 2 ^ 256 := by norm_num
  rw [hpow, Nat.mod_eq_of_lt hn]

/-! ### Toy curve point encoding and ECDSA oracle on `PQSB.toyCurve q` -/

/-- Encode a point `Q : ZMod q` as a 33-byte compressed-format public key `0x02 || BE32(Q.val)`. -/
def toyEncodePt (q : ℕ) (Q : ZMod q) : ByteArray :=
  ByteArray.mk #[0x02] ++ natToBE32 Q.val

@[simp] theorem toyEncodePt_size (q : ℕ) (Q : ZMod q) : (toyEncodePt q Q).size = 33 := by
  unfold toyEncodePt
  rw [ByteArray.size_append, natToBE32_size]
  rfl

@[simp] theorem isValidPubkey_toyEncodePt (q : ℕ) (Q : ZMod q) :
    isValidPubkey (toyEncodePt q Q) = true := by
  unfold isValidPubkey
  have hsz : (toyEncodePt q Q).size = 33 := toyEncodePt_size q Q
  have h0 : (toyEncodePt q Q)[0]'(by omega) = 0x02 := by
    unfold toyEncodePt
    exact ByteArray.getElem_append_left (a := ByteArray.mk #[0x02]) (b := natToBE32 Q.val) (i := 0) (by decide)
  simp [hsz, h0]

/-- Decode any consensus-valid public key `ByteArray` into a point of `ZMod q`. -/
def toyDecodePt (q : ℕ) (pub : ByteArray) : Option (ZMod q) :=
  if isValidPubkey pub then
    some ((bigEndianNat (pub.extract 1 pub.size) : ℕ) : ZMod q)
  else
    none

theorem toyDecodePt_encodePt {q : ℕ} [NeZero q] (hq : q ≤ 2 ^ 256) (Q : ZMod q) :
    toyDecodePt q (toyEncodePt q Q) = some Q := by
  unfold toyDecodePt
  simp only [isValidPubkey_toyEncodePt, ↓reduceIte]
  have hext : (toyEncodePt q Q).extract 1 (toyEncodePt q Q).size = natToBE32 Q.val := by
    unfold toyEncodePt
    exact byteArray_extract_suffix_append (ByteArray.mk #[0x02]) (natToBE32 Q.val)
  rw [hext, bigEndianNat_natToBE32 (lt_of_lt_of_le (ZMod.val_lt Q) hq), ZMod.natCast_zmod_val]

/-- Toy `sigHash`: encodes `dig ver sc v` as 32 big-endian bytes. -/
def toySigHash (q : ℕ) (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    (ver : SigVersion) (sc : ByteArray) (v : UInt8) : ByteArray :=
  natToBE32 (dig ver sc ⟨v.toNat, v.toNat_lt⟩).val

/-- Computable ECDSA verification over `PQSB.toyCurve q` (`E = ZMod q`, `G = 1`, `xc U = U * U`). -/
def toyEcdsaVerify (q : ℕ) [Fact q.Prime] (sig pub digest : ByteArray) : Bool :=
  match parseStrictDER sig, toyDecodePt q pub with
  | some (r, s, _), some Q =>
    if 0 < r ∧ r < q ∧ 0 < s ∧ s < q then
      let y : ZMod q := (bigEndianNat digest : ZMod q)
      let rZ : ZMod q := (r : ZMod q)
      let sZ : ZMod q := (s : ZMod q)
      let U : ZMod q := sZ⁻¹ * (y + rZ * Q)
      decide (Q ≠ 0 ∧ rZ ≠ 0 ∧ sZ ≠ 0 ∧ U ≠ 0 ∧ U * U = rZ)
    else false
  | _, _ => false

/-- Concrete computable `CryptoOps` over `PQSB.toyCurve q` with digest oracle `dig`. -/
def toyOps (q : ℕ) [Fact q.Prime]
    (dig : SigVersion → ByteArray → Fin 256 → ZMod q) : CryptoOps where
  sha1 := toySha1
  sha256 := toySha256
  ripemd160 := toyRipemd160
  sigHash := toySigHash q dig
  ecdsaVerify := toyEcdsaVerify q

/-- Complete characterization of `toyEcdsaVerify` on strict-DER signatures and valid pubkeys. -/
theorem toyEcdsaVerify_eq_true_iff (q : ℕ) [Fact q.Prime] (hq : q ≤ 2 ^ 256)
    (dig : SigVersion → ByteArray → Fin 256 → ZMod q)
    {ver : SigVersion} {sc sig pub : ByteArray} {r s : ℕ} {v : Fin 256} {Q : ZMod q}
    (hder : parseStrictDER sig = some (r, s, v))
    (hdec : toyDecodePt q pub = some Q) :
    (toyOps q dig).ecdsaVerify sig pub ((toyOps q dig).sigHash ver sc v.toUInt8) = true ↔
      0 < r ∧ r < q ∧ 0 < s ∧ s < q ∧
      ECV (toyCurve q).G (toyCurve q).xc Q (dig ver sc v) (r : ZMod q) (s : ZMod q) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hv : (⟨v.toUInt8.toNat, v.toUInt8.toNat_lt⟩ : Fin 256) = v := by
    ext; simp
  have hdig : (bigEndianNat (toySigHash q dig ver sc v.toUInt8) : ZMod q) = dig ver sc v := by
    unfold toySigHash
    rw [hv, bigEndianNat_natToBE32 (lt_of_lt_of_le (ZMod.val_lt _) hq), ZMod.natCast_zmod_val]
  unfold toyOps toyEcdsaVerify
  dsimp only
  rw [hder, hdec, hdig]
  dsimp only
  constructor
  · intro h
    by_cases hb : 0 < r ∧ r < q ∧ 0 < s ∧ s < q
    · rw [ite_eq_left hb] at h
      have hdec' := of_decide_eq_true h
      obtain ⟨hQ, hrZ, hsZ, hU, hxc⟩ := hdec'
      refine ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, ?_⟩
      unfold ECV toyCurve
      simpa [smul_eq_mul, mul_one] using And.intro hQ (And.intro hrZ (And.intro hsZ (And.intro hU hxc)))
    · rw [ite_eq_right hb] at h; cases h
  · rintro ⟨hr0, hrq, hs0, hsq, hecv⟩
    have hb : 0 < r ∧ r < q ∧ 0 < s ∧ s < q := ⟨hr0, hrq, hs0, hsq⟩
    rw [ite_eq_left hb]
    apply decide_eq_true
    unfold ECV toyCurve at hecv
    simpa [smul_eq_mul, mul_one] using hecv

/-- `toyOps q dig` satisfies `CryptoSpec` over `PQSB.toyCurve q` for every prime `q ≤ 2^256`
and every digest oracle `dig`. -/
theorem toyCryptoSpec (q : ℕ) [Fact q.Prime] (hq : q ≤ 2 ^ 256)
    (dig : SigVersion → ByteArray → Fin 256 → ZMod q) :
    CryptoSpec (toyOps q dig) (toyCurve q) dig (toyDecodePt q) where
  sha1_size := toySha1_size
  sha256_size := toySha256_size
  ripemd160_size := toyRipemd160_size
  sigHash_size := fun ver sc v => natToBE32_size _
  ecdsa_sound := fun ver sc sig pub r s v hder hpub hev => by
    have hdec : ∃ Q, toyDecodePt q pub = some Q := by
      unfold toyDecodePt
      simp only [hpub, ↓reduceIte]
      exact ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ := hdec
    have hiff := (toyEcdsaVerify_eq_true_iff q hq dig hder hQ).mp hev
    exact ⟨hiff.1, hiff.2.1, hiff.2.2.1, hiff.2.2.2.1, Q, hQ, hiff.2.2.2.2⟩

/-! ### Roundtrip lemma for `encodeStrictDER` (helper for witness construction) -/

theorem bigEndianNatAux_natToBEBytes (n : ℕ) : bigEndianNatAux 0 (natToBEBytes n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [natToBEBytes, natToLEBytes, bigEndianNatAux]
    | succ k =>
      unfold natToBEBytes
      rw [natToLEBytes, List.reverse_cons, bigEndianNatAux_append]
      have hlt : (k + 1) / 256 < k + 1 := by omega
      have hrec := ih _ hlt
      unfold natToBEBytes at hrec
      rw [hrec, bigEndianNatAux, bigEndianNatAux]
      simp
      omega

theorem bigEndianNat_encodeDERInt (v : ℕ) : bigEndianNat (encodeDERInt v) = v := by
  unfold encodeDERInt bigEndianNat
  cases hbe : natToBEBytes v with
  | nil =>
    have h0 : v = 0 := by
      have := bigEndianNatAux_natToBEBytes v
      rw [hbe] at this; simpa [bigEndianNatAux] using this.symm
    subst h0; rfl
  | cons b0 rest =>
    have hval := bigEndianNatAux_natToBEBytes v
    rw [hbe] at hval
    by_cases hbit : (b0 &&& 0x80) != 0
    · simp only [hbit, ↓reduceIte]
      change bigEndianNatAux 0 (0x00 :: b0 :: rest) = v
      rw [bigEndianNatAux]
      simpa using hval
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
      exact hval

theorem encodeDERInt_pos (v : ℕ) : 0 < (encodeDERInt v).size := by
  unfold encodeDERInt
  cases natToBEBytes v with
  | nil => decide
  | cons b0 rest =>
    dsimp only
    split_ifs
    · change 0 < (Array.mk (0x00 :: b0 :: rest)).size; simp
    · change 0 < (Array.mk (b0 :: rest)).size; simp

theorem encodeDERInt_props {v : ℕ} (hv0 : 0 < v) (hv : v < 2 ^ 256) :
    1 ≤ (encodeDERInt v).size ∧ (encodeDERInt v).size ≤ 33 ∧
    ((encodeDERInt v)[0]'(encodeDERInt_pos v) &&& 0x80) = 0 ∧
    (∀ hgt : 1 < (encodeDERInt v).size,
      (encodeDERInt v)[0]'(by omega) = 0x00 →
      ((encodeDERInt v)[1]'hgt &&& 0x80) ≠ 0) := by
  have hne : natToBEBytes v ≠ [] := by
    intro hnil
    have := bigEndianNatAux_natToBEBytes v
    rw [hnil] at this
    simp [bigEndianNatAux] at this
    omega
  obtain ⟨b0, rest, hbe⟩ := List.exists_cons_of_ne_nil hne
  have hlen32 : (b0 :: rest).length ≤ 32 := by
    have : (b0 :: rest).length = (natToLEBytes v).length := by
      rw [← hbe, natToBEBytes, List.length_reverse]
    rw [this]
    apply natToLEBytes_length_le_of_lt
    have : (2 : ℕ) ^ 256 = 256 ^ 32 := by norm_num
    omega
  have hb0_ne0 : b0 ≠ 0x00 := by
    intro hb0z
    have hle_eq : natToLEBytes v = rest.reverse ++ [b0] := by
      have := congrArg List.reverse hbe
      simpa [natToBEBytes] using this
    have hlast_ne : ∀ m : ℕ, 0 < m → ∀ xs last, natToLEBytes m = xs ++ [last] → last ≠ 0x00 := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro hm xs last hml
        cases m with
        | zero => omega
        | succ k =>
          rw [natToLEBytes] at hml
          cases hdiv : (k + 1) / 256 with
          | zero =>
            rw [hdiv] at hml
            simp only [natToLEBytes] at hml
            cases xs with
            | nil =>
              simp only [List.nil_append, List.cons.injEq, and_true] at hml
              subst hml
              intro hz
              have htonat : (UInt8.ofNat ((k + 1) % 256)).toNat = 0 := by rw [hz]; rfl
              simp at htonat
              omega
            | cons x xs' =>
              have hlen := congrArg List.length hml
              simp at hlen
          | succ q' =>
            rw [hdiv] at hml
            cases xs with
            | nil =>
              simp only [List.nil_append, List.cons.injEq] at hml
              have hnil2 := hml.2
              rw [natToLEBytes] at hnil2
              simp at hnil2
            | cons x xs' =>
              simp only [List.cons_append, List.cons.injEq] at hml
              exact ih (q' + 1) (by omega) (by omega) xs' last hml.2
    exact hlast_ne v hv0 rest.reverse b0 hle_eq hb0z
  unfold encodeDERInt
  simp only [hbe]
  by_cases hbit : (b0 &&& 0x80) != 0
  · simp only [hbit, ↓reduceIte]
    have hsz : (ByteArray.mk (Array.mk (0x00 :: b0 :: rest))).size = rest.length + 2 := by
      change (Array.mk (0x00 :: b0 :: rest)).size = _; simp
    refine ⟨by omega, by simp at hlen32; omega, ?_, ?_⟩
    · change (0x00 &&& 0x80 : UInt8) = 0; decide
    · intro hgt _
      have hb1 : (ByteArray.mk (Array.mk (0x00 :: b0 :: rest)))[1]'hgt = b0 := rfl
      rw [hb1]
      intro h0; simp [h0] at hbit
  · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
    have hsz : (ByteArray.mk (Array.mk (b0 :: rest))).size = rest.length + 1 := by
      change (Array.mk (b0 :: rest)).size = _; simp
    refine ⟨by omega, by simp at hlen32; omega, ?_, ?_⟩
    · change (b0 &&& 0x80 : UInt8) = 0; simpa using hbit
    · intro hgt h0z
      exact absurd h0z hb0_ne0

/-- `parseStrictDER` cleanly inverts `encodeStrictDER` for any `0 < r, s < 2^256`. -/
theorem parseStrictDER_encodeStrictDER {r s : ℕ} (hr0 : 0 < r) (hr : r < 2 ^ 256)
    (hs0 : 0 < s) (hs : s < 2 ^ 256) (v : Fin 256) :
    parseStrictDER (encodeStrictDER r s v) = some (r, s, v) := by
  obtain ⟨hr1, hr33, hrhi, hrmin⟩ := encodeDERInt_props hr0 hr
  obtain ⟨hs1, hs33, hshi, hsmin⟩ := encodeDERInt_props hs0 hs
  set rb := encodeDERInt r
  set sb := encodeDERInt s
  set sig := encodeStrictDER r s v
  have hbaL : ∀ (a b : ByteArray) (i : ℕ), i < a.size → byteAt (a ++ b) i = byteAt a i := by
    intro a b i hi
    rw [byteAt_eq (by rw [ByteArray.size_append]; omega), byteAt_eq hi,
      ByteArray.getElem_append_left hi]
  have hbaR : ∀ (a b : ByteArray) (i : ℕ), a.size ≤ i → i < a.size + b.size →
      byteAt (a ++ b) i = byteAt b (i - a.size) := by
    intro a b i hle hlt
    rw [byteAt_eq (by rw [ByteArray.size_append]; omega), byteAt_eq (by omega),
      ByteArray.getElem_append_right hle]
  set p1 := ByteArray.mk #[0x30, UInt8.ofNat (rb.size + sb.size + 4), 0x02, UInt8.ofNat rb.size]
  set p2 := ByteArray.mk #[0x02, UInt8.ofNat sb.size]
  set p3 := ByteArray.mk #[v.toUInt8]
  have hsig_eq : sig = p1 ++ rb ++ p2 ++ sb ++ p3 := by
    apply byteArray_eq_of_data_eq
    have hbody_sz : (ByteArray.mk #[0x02, UInt8.ofNat rb.size] ++ rb ++
        ByteArray.mk #[0x02, UInt8.ofNat sb.size] ++ sb).size = rb.size + sb.size + 4 := by
      simp only [ByteArray.size_append]
      have h2 : (ByteArray.mk #[0x02, UInt8.ofNat rb.size]).size = 2 := rfl
      have h2' : (ByteArray.mk #[0x02, UInt8.ofNat sb.size]).size = 2 := rfl
      rw [h2, h2']; omega
    change (ByteArray.mk #[0x30, UInt8.ofNat (ByteArray.mk #[0x02, UInt8.ofNat rb.size] ++ rb ++
      ByteArray.mk #[0x02, UInt8.ofNat sb.size] ++ sb).size] ++
      (ByteArray.mk #[0x02, UInt8.ofNat rb.size] ++ rb ++
      ByteArray.mk #[0x02, UInt8.ofNat sb.size] ++ sb) ++ p3).data.toList = _
    rw [hbody_sz]
    simp [p1, p2, p3]
  have hp1 : p1.size = 4 := rfl
  have hp2 : p2.size = 2 := rfl
  have hp3 : p3.size = 1 := rfl
  have hsz : sig.size = rb.size + sb.size + 7 := by
    rw [hsig_eq]; simp only [ByteArray.size_append, hp1, hp2, hp3]; omega
  have hg0 : byteAt sig 0 = 0x30 := by
    rw [hsig_eq, hbaL _ _ 0 (by simp only [ByteArray.size_append, hp1, hp2]; omega),
      hbaL _ _ 0 (by simp only [ByteArray.size_append, hp1, hp2]; omega),
      hbaL _ _ 0 (by simp only [ByteArray.size_append, hp1]; omega),
      hbaL _ _ 0 (by omega)]; rfl
  have hg1 : byteAt sig 1 = UInt8.ofNat (rb.size + sb.size + 4) := by
    rw [hsig_eq, hbaL _ _ 1 (by simp only [ByteArray.size_append, hp1, hp2]; omega),
      hbaL _ _ 1 (by simp only [ByteArray.size_append, hp1, hp2]; omega),
      hbaL _ _ 1 (by simp only [ByteArray.size_append, hp1]; omega),
      hbaL _ _ 1 (by omega)]; rfl
  have hg2 : byteAt sig 2 = 0x02 := by
    rw [hsig_eq, hbaL _ _ 2 (by simp only [ByteArray.size_append, hp1, hp2]; omega),
      hbaL _ _ 2 (by simp only [ByteArray.size_append, hp1, hp2]; omega),
      hbaL _ _ 2 (by simp only [ByteArray.size_append, hp1]; omega),
      hbaL _ _ 2 (by omega)]; rfl
  have hg3 : byteAt sig 3 = UInt8.ofNat rb.size := by
    rw [hsig_eq, hbaL _ _ 3 (by simp only [ByteArray.size_append, hp1, hp2]; omega),
      hbaL _ _ 3 (by simp only [ByteArray.size_append, hp1, hp2]; omega),
      hbaL _ _ 3 (by simp only [ByteArray.size_append, hp1]; omega),
      hbaL _ _ 3 (by omega)]; rfl
  have hg4 : byteAt sig 4 = rb[0]'(by omega) := by
    rw [hsig_eq, hbaL _ _ 4 (by simp only [ByteArray.size_append, hp1, hp2]; omega),
      hbaL _ _ 4 (by simp only [ByteArray.size_append, hp1, hp2]; omega),
      hbaL _ _ 4 (by simp only [ByteArray.size_append, hp1]; omega),
      hbaR _ _ 4 (by omega) (by omega), hp1, Nat.sub_self, byteAt_eq (by omega)]
  have hg5 : ∀ hgt : 1 < rb.size, byteAt sig 5 = rb[1]'hgt := by
    intro hgt
    rw [hsig_eq, hbaL _ _ 5 (by simp only [ByteArray.size_append, hp1, hp2]; omega),
      hbaL _ _ 5 (by simp only [ByteArray.size_append, hp1, hp2]; omega),
      hbaL _ _ 5 (by simp only [ByteArray.size_append, hp1]; omega),
      hbaR _ _ 5 (by omega) (by omega), hp1, show 5 - 4 = 1 by omega, byteAt_eq hgt]
  have hgr4 : byteAt sig (rb.size + 4) = 0x02 := by
    rw [hsig_eq, hbaL _ _ (rb.size + 4) (by simp only [ByteArray.size_append, hp1, hp2]; omega),
      hbaL _ _ (rb.size + 4) (by simp only [ByteArray.size_append, hp1, hp2]; omega),
      hbaR _ _ (rb.size + 4) (by simp only [ByteArray.size_append, hp1]; omega)
        (by simp only [ByteArray.size_append, hp1, hp2]; omega),
      show rb.size + 4 - (p1 ++ rb).size = 0 by simp only [ByteArray.size_append, hp1]; omega]; rfl
  have hgr5 : byteAt sig (5 + rb.size) = UInt8.ofNat sb.size := by
    rw [hsig_eq, hbaL _ _ (5 + rb.size) (by simp only [ByteArray.size_append, hp1, hp2]; omega),
      hbaL _ _ (5 + rb.size) (by simp only [ByteArray.size_append, hp1, hp2]; omega),
      hbaR _ _ (5 + rb.size) (by simp only [ByteArray.size_append, hp1]; omega)
        (by simp only [ByteArray.size_append, hp1, hp2]; omega),
      show 5 + rb.size - (p1 ++ rb).size = 1 by simp only [ByteArray.size_append, hp1]; omega]; rfl
  have hgr6 : byteAt sig (rb.size + 6) = sb[0]'(by omega) := by
    rw [hsig_eq, hbaL _ _ (rb.size + 6) (by simp only [ByteArray.size_append, hp1, hp2]; omega),
      hbaR _ _ (rb.size + 6) (by simp only [ByteArray.size_append, hp1, hp2]; omega)
        (by simp only [ByteArray.size_append, hp1, hp2]; omega),
      show rb.size + 6 - (p1 ++ rb ++ p2).size = 0 by simp only [ByteArray.size_append, hp1, hp2]; omega,
      byteAt_eq (by omega)]
  have hgr7 : ∀ hgt : 1 < sb.size, byteAt sig (rb.size + 7) = sb[1]'hgt := by
    intro hgt
    rw [hsig_eq, hbaL _ _ (rb.size + 7) (by simp only [ByteArray.size_append, hp1, hp2]; omega),
      hbaR _ _ (rb.size + 7) (by simp only [ByteArray.size_append, hp1, hp2]; omega)
        (by simp only [ByteArray.size_append, hp1, hp2]; omega),
      show rb.size + 7 - (p1 ++ rb ++ p2).size = 1 by simp only [ByteArray.size_append, hp1, hp2]; omega,
      byteAt_eq hgt]
  have hglast : byteAt sig (sig.size - 1) = v.toUInt8 := by
    rw [hsig_eq, hbaR _ _ _ (by simp only [ByteArray.size_append, hp1, hp2, hp3]; omega)
      (by simp only [ByteArray.size_append, hp1, hp2, hp3]; omega),
      show (p1 ++ rb ++ p2 ++ sb ++ p3).size - 1 - (p1 ++ rb ++ p2 ++ sb).size = 0 by
        simp only [ByteArray.size_append, hp1, hp2, hp3]; omega]; rfl
  have hextR : sig.extract 4 (4 + rb.size) = rb := by
    rw [hsig_eq,
      byteArray_extract_append_left _ p3 4 (4 + rb.size) (by simp only [ByteArray.size_append, hp1, hp2]; omega),
      byteArray_extract_append_left _ sb 4 (4 + rb.size) (by simp only [ByteArray.size_append, hp1, hp2]; omega),
      byteArray_extract_append_left _ p2 4 (4 + rb.size) (by simp only [ByteArray.size_append, hp1]; omega)]
    have := byteArray_extract_suffix_append p1 rb
    rwa [ByteArray.size_append, hp1] at this
  have hextS : sig.extract (6 + rb.size) (6 + rb.size + sb.size) = sb := by
    rw [hsig_eq,
      byteArray_extract_append_left _ p3 (6 + rb.size) (6 + rb.size + sb.size)
        (by simp only [ByteArray.size_append, hp1, hp2]; omega)]
    have hpre : (p1 ++ rb ++ p2).size = 6 + rb.size := by simp only [ByteArray.size_append, hp1, hp2]; omega
    have h1 := byteArray_extract_suffix_append (p1 ++ rb ++ p2) sb
    rw [ByteArray.size_append (a := p1 ++ rb ++ p2) (b := sb), hpre] at h1
    exact h1
  have hr_nat : (byteAt sig 3).toNat = rb.size := by rw [hg3]; simp; omega
  have hs_nat : (byteAt sig (5 + rb.size)).toNat = sb.size := by rw [hgr5]; simp; omega
  have h1_nat : (byteAt sig 1).toNat = sig.size - 3 := by rw [hg1]; simp; omega
  have hrmin_f : (decide (rb.size > 1) && (byteAt sig 4 == 0x00) && ((byteAt sig 5 &&& 0x80) == 0)) = false := by
    by_cases hgt : 1 < rb.size
    · by_cases hz : rb[0]'(by omega) = 0x00
      · have hne : (rb[1]'hgt &&& 0x80) ≠ 0 := hrmin hgt hz
        rw [hg4, hg5 hgt, hz]
        simp [hne]
      · rw [hg4]; simp [hz]
    · simp [show ¬ (rb.size > 1) by omega]
  have hsmin_f : (decide (sb.size > 1) && (byteAt sig (rb.size + 6) == 0x00) && ((byteAt sig (rb.size + 7) &&& 0x80) == 0)) = false := by
    by_cases hgt : 1 < sb.size
    · by_cases hz : sb[0]'(by omega) = 0x00
      · have hne : (sb[1]'hgt &&& 0x80) ≠ 0 := hsmin hgt hz
        rw [hgr6, hgr7 hgt, hz]
        simp [hne]
      · rw [hgr6]; simp [hz]
    · simp [show ¬ (sb.size > 1) by omega]
  have hrhi_f : (byteAt sig 4 &&& 0x80 != 0) = false := by rw [hg4]; simp [show rb[0]'(by omega) &&& 0x80 = 0 from hrhi]
  have hshi_f : (byteAt sig (rb.size + 6) &&& 0x80 != 0) = false := by rw [hgr6]; simp [show sb[0]'(by omega) &&& 0x80 = 0 from hshi]
  unfold parseStrictDER
  dsimp only
  have hn9 : ¬ (sig.size < 9 ∨ sig.size > 73) := by omega
  have h5r : ¬ (5 + rb.size ≥ sig.size) := by omega
  have hsum : ¬ (rb.size + sb.size + 7 ≠ sig.size) := by omega
  have hrne0 : rb.size ≠ 0 := by omega
  have hsne0 : sb.size ≠ 0 := by omega
  rw [ite_eq_right hn9, hg0, show (0x30 != (0x30 : UInt8)) = false by decide, ite_eq_right (by decide),
    h1_nat, show (sig.size - 3 != sig.size - 3) = false by simp, ite_eq_right (by decide),
    hr_nat, ite_eq_right h5r, hs_nat, ite_eq_right hsum,
    hg2, show (0x02 != (0x02 : UInt8)) = false by decide, ite_eq_right (by decide),
    ite_eq_right hrne0, hrhi_f, ite_eq_right (by decide),
    hrmin_f, ite_eq_right (by decide),
    hgr4, show (0x02 != (0x02 : UInt8)) = false by decide, ite_eq_right (by decide),
    ite_eq_right hsne0, hshi_f, ite_eq_right (by decide),
    hsmin_f, ite_eq_right (by decide),
    hextR, hextS]
  simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff]
  exact ⟨bigEndianNat_encodeDERInt r, bigEndianNat_encodeDERInt s, by rw [hglast]; simp⟩

/-! ### Default concrete toy instance (`q = 257`) -/

/-- A concrete small odd prime for default `ToyOracle` instantiations (`257`). -/
def defaultToyPrime : ℕ := 257

instance : Fact defaultToyPrime.Prime := ⟨by unfold defaultToyPrime; norm_num⟩

theorem defaultToyPrime_le : defaultToyPrime ≤ 2 ^ 256 := by
  unfold defaultToyPrime; norm_num

/-- Default deterministic digest oracle mapping `(ver, sc, v)` into `ZMod q`. -/
def defaultToyDig (q : ℕ) : SigVersion → ByteArray → Fin 256 → ZMod q :=
  fun ver sc v =>
    let tag : ℕ := match ver with | .base => 1 | .witnessV0 => 2
    ((bigEndianNat (toySha256 (ByteArray.mk #[UInt8.ofNat tag, v.toUInt8] ++ sc)) : ℕ) : ZMod q)

/-- Default concrete `CryptoOps` on `q = 257`. -/
def defaultToyOps : CryptoOps := toyOps defaultToyPrime (defaultToyDig defaultToyPrime)

/-- Default concrete `CryptoSpec` inhabitant on `PQSB.toyCurve 257`. -/
theorem defaultToyCryptoSpec :
    CryptoSpec defaultToyOps (toyCurve defaultToyPrime)
      (defaultToyDig defaultToyPrime) (toyDecodePt defaultToyPrime) :=
  toyCryptoSpec defaultToyPrime defaultToyPrime_le (defaultToyDig defaultToyPrime)

end PQSB.Script
