import ScriptConformance.Hex

namespace ScriptConformance.Secp256k1

open ScriptConformance.Hex

def p : Nat := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
def n : Nat := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
def Gx : Nat := 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
def Gy : Nat := 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

@[inline] private def addMod (a b m : Nat) : Nat := (a + b) % m

@[inline] private def subMod (a b m : Nat) : Nat :=
  let a' := a % m
  let b' := b % m
  if a' ≥ b' then a' - b' else m - (b' - a')

@[inline] private def mulMod (a b m : Nat) : Nat := (a * b) % m

def powMod (base exp m : Nat) : Nat := Id.run do
  let mut res := 1 % m
  let mut b := base % m
  let mut e := exp
  while e > 0 do
    if e % 2 == 1 then
      res := (res * b) % m
    b := (b * b) % m
    e := e >>> 1
  return res

def invMod (a m : Nat) : Nat := Id.run do
  let a' := a % m
  if a' == 0 then return 0
  let mut oldR : Int := m
  let mut r : Int := a'
  let mut oldS : Int := 0
  let mut s : Int := 1
  while r != 0 do
    let q := oldR / r
    let nextR := oldR - q * r
    oldR := r
    r := nextR
    let nextS := oldS - q * s
    oldS := s
    s := nextS
  let res := oldS % (m : Int)
  return (if res < 0 then res + m else res).toNat

structure JPoint where
  x : Nat
  y : Nat
  z : Nat
  deriving BEq, Repr, Inhabited

def jInf : JPoint := ⟨1, 1, 0⟩

def jDouble (pt : JPoint) : JPoint :=
  if pt.z == 0 || pt.y == 0 then jInf
  else
    let yy := mulMod pt.y pt.y p
    let s := mulMod 4 (mulMod pt.x yy p) p
    let m := mulMod 3 (mulMod pt.x pt.x p) p
    let x3 := subMod (mulMod m m p) (mulMod 2 s p) p
    let y3 := subMod (mulMod m (subMod s x3 p) p) (mulMod 8 (mulMod yy yy p) p) p
    let z3 := mulMod 2 (mulMod pt.y pt.z p) p
    ⟨x3, y3, z3⟩

def jAdd (p1 p2 : JPoint) : JPoint :=
  if p1.z == 0 then p2
  else if p2.z == 0 then p1
  else
    let z1z1 := mulMod p1.z p1.z p
    let z2z2 := mulMod p2.z p2.z p
    let u1 := mulMod p1.x z2z2 p
    let u2 := mulMod p2.x z1z1 p
    let s1 := mulMod p1.y (mulMod p2.z z2z2 p) p
    let s2 := mulMod p2.y (mulMod p1.z z1z1 p) p
    let h := subMod u2 u1 p
    let r := subMod s2 s1 p
    if h == 0 then
      if r == 0 then jDouble p1 else jInf
    else
      let hh := mulMod h h p
      let hhh := mulMod h hh p
      let v := mulMod u1 hh p
      let x3 := subMod (subMod (mulMod r r p) hhh p) (mulMod 2 v p) p
      let y3 := subMod (mulMod r (subMod v x3 p) p) (mulMod s1 hhh p) p
      let z3 := mulMod h (mulMod p1.z p2.z p) p
      ⟨x3, y3, z3⟩

def jMul (k : Nat) (pt : JPoint) : JPoint := Id.run do
  let k' := k % n
  if k' == 0 || pt.z == 0 then return jInf
  -- Build 4-bit window table [0*pt, 1*pt, ..., 15*pt]
  let mut tbl : Array JPoint := Array.replicate 16 jInf
  tbl := tbl.set! 1 pt
  for d in [2:16] do
    if d % 2 == 0 then
      tbl := tbl.set! d (jDouble tbl[d / 2]!)
    else
      tbl := tbl.set! d (jAdd tbl[d - 1]! pt)
  let mut acc := jInf
  for idx in [:64] do
    let shift := (63 - idx) * 4
    acc := jDouble (jDouble (jDouble (jDouble acc)))
    let nib := (k' >>> shift) &&& 0x0f
    if nib != 0 then
      acc := jAdd acc tbl[nib]!
  return acc

def toAffine (pt : JPoint) : Option (Nat × Nat) :=
  if pt.z == 0 then none
  else
    let zi := invMod pt.z p
    let zz := mulMod zi zi p
    let x := mulMod pt.x zz p
    let y := mulMod pt.y (mulMod zz zi p) p
    some (x, y)

def decodePubkey (pub : ByteArray) : Option (Nat × Nat) :=
  if pub.size == 33 then
    let pfx := pub.get! 0
    if pfx != 0x02 && pfx != 0x03 then none
    else
      let x := toNatBE (pub.extract 1 33)
      if x ≥ p then none
      else
        let ysq := addMod (mulMod (mulMod x x p) x p) 7 p
        let y := powMod ysq ((p + 1) / 4) p
        if mulMod y y p != ysq then none
        else
          let yOdd := (y % 2 == 1)
          let wantOdd := (pfx == 0x03)
          let yFinal := if yOdd == wantOdd then y else (if y == 0 then 0 else p - y)
          some (x, yFinal)
  else if pub.size == 65 then
    let pfx := pub.get! 0
    if pfx != 0x04 && pfx != 0x06 && pfx != 0x07 then none
    else
      let x := toNatBE (pub.extract 1 33)
      let y := toNatBE (pub.extract 33 65)
      if x ≥ p || y ≥ p then none
      else if mulMod y y p != addMod (mulMod (mulMod x x p) x p) 7 p then none
      else if pfx == 0x04 then some (x, y)
      else
        let yOdd := (y % 2 == 1)
        let wantOdd := (pfx == 0x07)
        if yOdd == wantOdd then some (x, y) else none
  else none

def parseStrictDER (sig : ByteArray) : Option (Nat × Nat × UInt8) := do
  let len := sig.size
  if len < 9 || len > 73 then none
  if sig.get! 0 != 0x30 then none
  if (sig.get! 1).toNat != len - 3 then none
  let lenR := (sig.get! 3).toNat
  if 5 + lenR ≥ len then none
  let lenS := (sig.get! (5 + lenR)).toNat
  if lenR + lenS + 7 != len then none
  if sig.get! 2 != 0x02 || lenR == 0 then none
  if (sig.get! 4 &&& 0x80) != 0 then none
  if lenR > 1 && sig.get! 4 == 0x00 && (sig.get! 5 &&& 0x80) == 0 then none
  if sig.get! (lenR + 4) != 0x02 || lenS == 0 then none
  if (sig.get! (lenR + 6) &&& 0x80) != 0 then none
  if lenS > 1 && sig.get! (lenR + 6) == 0x00 && (sig.get! (lenR + 7) &&& 0x80) == 0 then none
  let r := toNatBE (sig.extract 4 (4 + lenR))
  let s := toNatBE (sig.extract (6 + lenR) (6 + lenR + lenS))
  let ht := sig.get! (len - 1)
  some (r, s, ht)

/-- Lax DER parser matching Bitcoin Core's `ecdsa_signature_parse_der_lax`
    (ignoring the trailing sighash byte). -/
def parseLaxDER (sig : ByteArray) : Option (Nat × Nat) := Id.run do
  if sig.size < 1 then return none
  let bodyLen := sig.size - 1
  let mut pos := 0
  -- Sequence tag 0x30
  if pos ≥ bodyLen || sig.get! pos != 0x30 then return none
  pos := pos + 1
  -- Sequence length
  if pos ≥ bodyLen then return none
  let b0 := (sig.get! pos).toNat
  pos := pos + 1
  if (b0 &&& 0x80) != 0 then
    let nBytes := b0 &&& 0x7f
    if pos + nBytes > bodyLen then return none
    pos := pos + nBytes
  -- Integer r
  if pos ≥ bodyLen || sig.get! pos != 0x02 then return none
  pos := pos + 1
  if pos ≥ bodyLen then return none
  let mut rLen := (sig.get! pos).toNat
  pos := pos + 1
  if (rLen &&& 0x80) != 0 then
    let nBytes := rLen &&& 0x7f
    if pos + nBytes > bodyLen then return none
    let mut lenAcc := 0
    for _ in [:nBytes] do
      lenAcc := (lenAcc <<< 8) ||| (sig.get! pos).toNat
      pos := pos + 1
    rLen := lenAcc
  if pos + rLen > bodyLen then return none
  let mut rStart := pos
  let rEnd := pos + rLen
  while rStart < rEnd && sig.get! rStart == 0x00 do
    rStart := rStart + 1
  let r := if rEnd - rStart > 32 then 0 else toNatBE (sig.extract rStart rEnd)
  pos := rEnd
  -- Integer s
  if pos ≥ bodyLen || sig.get! pos != 0x02 then return none
  pos := pos + 1
  if pos ≥ bodyLen then return none
  let mut sLen := (sig.get! pos).toNat
  pos := pos + 1
  if (sLen &&& 0x80) != 0 then
    let nBytes := sLen &&& 0x7f
    if pos + nBytes > bodyLen then return none
    let mut lenAcc := 0
    for _ in [:nBytes] do
      lenAcc := (lenAcc <<< 8) ||| (sig.get! pos).toNat
      pos := pos + 1
    sLen := lenAcc
  if pos + sLen > bodyLen then return none
  let mut sStart := pos
  let sEnd := pos + sLen
  while sStart < sEnd && sig.get! sStart == 0x00 do
    sStart := sStart + 1
  let s := if sEnd - sStart > 32 then 0 else toNatBE (sig.extract sStart sEnd)
  return some (r, s)

def ecdsaVerify (sig pub digest32 : ByteArray) : Bool :=
  if digest32.size != 32 then false
  else match decodePubkey pub, parseLaxDER sig with
  | some (qx, qy), some (r, s) =>
    if r == 0 || r ≥ n || s == 0 || s ≥ n then false
    else
      let sNorm := if s > n / 2 then n - s else s
      let z := toNatBE digest32 % n
      let w := invMod sNorm n
      let u1 := (z * w) % n
      let u2 := (r * w) % n
      let ptG := jMul u1 ⟨Gx, Gy, 1⟩
      let ptQ := jMul u2 ⟨qx, qy, 1⟩
      match toAffine (jAdd ptG ptQ) with
      | none => false
      | some (rx, _) => rx % n == r
  | _, _ => false

end ScriptConformance.Secp256k1
