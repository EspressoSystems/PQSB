namespace ScriptConformance.Hex

def hexNibble (c : Char) : Option UInt8 :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat).toUInt8
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10).toUInt8
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10).toUInt8
  else none

def fromHex (s : String) : Option ByteArray := do
  let bytes := s.toUTF8
  if bytes.size % 2 != 0 then none
  let mut out := ByteArray.emptyWithCapacity (bytes.size / 2)
  for i in [:bytes.size / 2] do
    let hi ← hexNibble (Char.ofNat (bytes.get! (2 * i)).toNat)
    let lo ← hexNibble (Char.ofNat (bytes.get! (2 * i + 1)).toNat)
    out := out.push ((hi <<< 4) ||| lo)
  return out

private def nibbleChar (n : UInt8) : Char :=
  let v := n.toNat
  if v < 10 then Char.ofNat ('0'.toNat + v)
  else Char.ofNat ('a'.toNat + v - 10)

def toHex (b : ByteArray) : String :=
  Id.run do
    let mut s := ""
    for i in [:b.size] do
      let byte := b.get! i
      s := s.push (nibbleChar (byte >>> 4))
      s := s.push (nibbleChar (byte &&& 0x0f))
    return s

def readU16LE (b : ByteArray) (off : Nat) : Option UInt16 :=
  if off + 2 > b.size then none
  else
    let b0 := (b.get! off).toUInt16
    let b1 := (b.get! (off + 1)).toUInt16
    some (b0 ||| (b1 <<< 8))

def readU32LE (b : ByteArray) (off : Nat) : Option UInt32 :=
  if off + 4 > b.size then none
  else
    let b0 := (b.get! off).toUInt32
    let b1 := (b.get! (off + 1)).toUInt32
    let b2 := (b.get! (off + 2)).toUInt32
    let b3 := (b.get! (off + 3)).toUInt32
    some (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24))

def readU64LE (b : ByteArray) (off : Nat) : Option UInt64 :=
  if off + 8 > b.size then none
  else Id.run do
    let mut v : UInt64 := 0
    for i in [:8] do
      v := v ||| ((b.get! (off + i)).toUInt64 <<< (8 * i).toUInt64)
    return some v

def writeU16LE (v : UInt16) : ByteArray :=
  ByteArray.mk #[v.toUInt8, (v >>> 8).toUInt8]

def writeU32LE (v : UInt32) : ByteArray :=
  ByteArray.mk #[
    v.toUInt8,
    (v >>> 8).toUInt8,
    (v >>> 16).toUInt8,
    (v >>> 24).toUInt8
  ]

def writeU64LE (v : UInt64) : ByteArray :=
  ByteArray.mk #[
    v.toUInt8,
    (v >>> 8).toUInt8,
    (v >>> 16).toUInt8,
    (v >>> 24).toUInt8,
    (v >>> 32).toUInt8,
    (v >>> 40).toUInt8,
    (v >>> 48).toUInt8,
    (v >>> 56).toUInt8
  ]

def writeU32BE (v : UInt32) : ByteArray :=
  ByteArray.mk #[
    (v >>> 24).toUInt8,
    (v >>> 16).toUInt8,
    (v >>> 8).toUInt8,
    v.toUInt8
  ]

def writeU64BE (v : UInt64) : ByteArray :=
  ByteArray.mk #[
    (v >>> 56).toUInt8,
    (v >>> 48).toUInt8,
    (v >>> 40).toUInt8,
    (v >>> 32).toUInt8,
    (v >>> 24).toUInt8,
    (v >>> 16).toUInt8,
    (v >>> 8).toUInt8,
    v.toUInt8
  ]

def writeVarInt (n : Nat) : ByteArray :=
  if n < 0xfd then
    ByteArray.mk #[n.toUInt8]
  else if n <= 0xffff then
    ByteArray.mk #[0xfd] ++ writeU16LE n.toUInt16
  else if n <= 0xffffffff then
    ByteArray.mk #[0xfe] ++ writeU32LE n.toUInt32
  else
    ByteArray.mk #[0xff] ++ writeU64LE n.toUInt64

def readVarInt (b : ByteArray) (off : Nat) : Option (Nat × Nat) := do
  if off ≥ b.size then none
  let first := b.get! off
  if first < 0xfd then
    some (first.toNat, off + 1)
  else if first == 0xfd then
    let v ← readU16LE b (off + 1)
    if v.toNat < 0xfd then none
    some (v.toNat, off + 3)
  else if first == 0xfe then
    let v ← readU32LE b (off + 1)
    if v.toNat <= 0xffff then none
    some (v.toNat, off + 5)
  else
    let v ← readU64LE b (off + 1)
    if v.toNat <= 0xffffffff then none
    some (v.toNat, off + 9)

def toNatBE (b : ByteArray) : Nat :=
  Id.run do
    let mut acc : Nat := 0
    for i in [:b.size] do
      acc := (acc <<< 8) ||| (b.get! i).toNat
    return acc

def reverseBytes (b : ByteArray) : ByteArray :=
  Id.run do
    let mut out := ByteArray.emptyWithCapacity b.size
    for i in [:b.size] do
      out := out.push (b.get! (b.size - 1 - i))
    return out

end ScriptConformance.Hex
