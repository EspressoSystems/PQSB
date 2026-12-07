import ScriptConformance.Hex

namespace ScriptConformance.Hash

open ScriptConformance.Hex

@[inline] private def rotl32 (x n : UInt32) : UInt32 :=
  if n == 0 then x else (x <<< n) ||| (x >>> (32 - n))

@[inline] private def rotr32 (x n : UInt32) : UInt32 :=
  if n == 0 then x else (x >>> n) ||| (x <<< (32 - n))

private def readU32BE (b : ByteArray) (off : Nat) : UInt32 :=
  let b0 := (b.get! off).toUInt32
  let b1 := (b.get! (off + 1)).toUInt32
  let b2 := (b.get! (off + 2)).toUInt32
  let b3 := (b.get! (off + 3)).toUInt32
  (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3

private def readU32LE! (b : ByteArray) (off : Nat) : UInt32 :=
  let b0 := (b.get! off).toUInt32
  let b1 := (b.get! (off + 1)).toUInt32
  let b2 := (b.get! (off + 2)).toUInt32
  let b3 := (b.get! (off + 3)).toUInt32
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

private def padMD (b : ByteArray) (bigEndianLen : Bool) : ByteArray := Id.run do
  let bitLen : UInt64 := b.size.toUInt64 * 8
  let rem := (b.size + 1) % 64
  let zeros := if rem ≤ 56 then 56 - rem else 64 + 56 - rem
  let mut out := ByteArray.emptyWithCapacity (b.size + 1 + zeros + 8)
  out := out ++ b
  out := out.push 0x80
  for _ in [:zeros] do
    out := out.push 0x00
  if bigEndianLen then
    out := out ++ writeU64BE bitLen
  else
    out := out ++ writeU64LE bitLen
  return out

-- ============================================================================
-- SHA-1
-- ============================================================================

def sha1 (input : ByteArray) : ByteArray := Id.run do
  let padded := padMD input true
  let mut h0 : UInt32 := 0x67452301
  let mut h1 : UInt32 := 0xEFCDAB89
  let mut h2 : UInt32 := 0x98BADCFE
  let mut h3 : UInt32 := 0x10325476
  let mut h4 : UInt32 := 0xC3D2E1F0

  let numBlocks := padded.size / 64
  let mut w : Array UInt32 := Array.replicate 80 0

  for blk in [:numBlocks] do
    let base := blk * 64
    for i in [:16] do
      w := w.set! i (readU32BE padded (base + i * 4))
    for i in [16:80] do
      let x := w[i - 3]! ^^^ w[i - 8]! ^^^ w[i - 14]! ^^^ w[i - 16]!
      w := w.set! i (rotl32 x 1)

    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4

    for i in [:80] do
      let (f, k) : UInt32 × UInt32 :=
        if i < 20 then
          ((b &&& c) ||| ((~~~ b) &&& d), 0x5A827999)
        else if i < 40 then
          (b ^^^ c ^^^ d, 0x6ED9EBA1)
        else if i < 60 then
          ((b &&& c) ||| (b &&& d) ||| (c &&& d), 0x8F1BBCDC)
        else
          (b ^^^ c ^^^ d, 0xCA62C1D6)
      let temp := rotl32 a 5 + f + e + k + w[i]!
      e := d
      d := c
      c := rotl32 b 30
      b := a
      a := temp

    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e

  return writeU32BE h0 ++ writeU32BE h1 ++ writeU32BE h2 ++ writeU32BE h3 ++ writeU32BE h4

-- ============================================================================
-- SHA-256
-- ============================================================================

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

def sha256 (input : ByteArray) : ByteArray := Id.run do
  let padded := padMD input true
  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19

  let numBlocks := padded.size / 64
  let mut w : Array UInt32 := Array.replicate 64 0

  for blk in [:numBlocks] do
    let base := blk * 64
    for i in [:16] do
      w := w.set! i (readU32BE padded (base + i * 4))
    for i in [16:64] do
      let w15 := w[i - 15]!
      let w2 := w[i - 2]!
      let s0 := rotr32 w15 7 ^^^ rotr32 w15 18 ^^^ (w15 >>> 3)
      let s1 := rotr32 w2 17 ^^^ rotr32 w2 19 ^^^ (w2 >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)

    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut h := h7

    for i in [:64] do
      let s1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
      let ch := (e &&& f) ^^^ ((~~~ e) &&& g)
      let temp1 := h + s1 + ch + sha256K[i]! + w[i]!
      let s0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let temp2 := s0 + maj
      h := g
      g := f
      f := e
      e := d + temp1
      d := c
      c := b
      b := a
      a := temp1 + temp2

    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
    h5 := h5 + f
    h6 := h6 + g
    h7 := h7 + h

  return writeU32BE h0 ++ writeU32BE h1 ++ writeU32BE h2 ++ writeU32BE h3 ++
         writeU32BE h4 ++ writeU32BE h5 ++ writeU32BE h6 ++ writeU32BE h7

-- ============================================================================
-- RIPEMD-160
-- ============================================================================

private def rmdRL : Array Nat := #[
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
  7, 4, 13, 1, 10, 6, 15, 3, 12, 0, 9, 5, 2, 14, 11, 8,
  3, 10, 14, 4, 9, 15, 8, 1, 2, 7, 0, 6, 13, 11, 5, 12,
  1, 9, 11, 10, 0, 8, 12, 4, 13, 3, 7, 15, 14, 5, 6, 2,
  4, 0, 5, 9, 7, 12, 2, 10, 14, 1, 3, 8, 11, 6, 15, 13
]

private def rmdRR : Array Nat := #[
  5, 14, 7, 0, 9, 2, 11, 4, 13, 6, 15, 8, 1, 10, 3, 12,
  6, 11, 3, 7, 0, 13, 5, 10, 14, 15, 8, 12, 4, 9, 1, 2,
  15, 5, 1, 3, 7, 14, 6, 9, 11, 8, 12, 2, 10, 0, 4, 13,
  8, 6, 4, 1, 3, 11, 15, 0, 5, 12, 2, 13, 9, 7, 10, 14,
  12, 15, 10, 4, 1, 5, 8, 7, 6, 2, 13, 14, 0, 3, 9, 11
]

private def rmdSL : Array UInt32 := #[
  11, 14, 15, 12, 5, 8, 7, 9, 11, 13, 14, 15, 6, 7, 9, 8,
  7, 6, 8, 13, 11, 9, 7, 15, 7, 12, 15, 9, 11, 7, 13, 12,
  11, 13, 6, 7, 14, 9, 13, 15, 14, 8, 13, 6, 5, 12, 7, 5,
  11, 12, 14, 15, 14, 15, 9, 8, 9, 14, 5, 6, 8, 6, 5, 12,
  9, 15, 5, 11, 6, 8, 13, 12, 5, 12, 13, 14, 11, 8, 5, 6
]

private def rmdSR : Array UInt32 := #[
  8, 9, 9, 11, 13, 15, 15, 5, 7, 7, 8, 11, 14, 14, 12, 6,
  9, 13, 15, 7, 12, 8, 9, 11, 7, 7, 12, 7, 6, 15, 13, 11,
  9, 7, 15, 11, 8, 6, 6, 14, 12, 13, 5, 14, 13, 13, 7, 5,
  15, 5, 8, 11, 14, 14, 6, 14, 6, 9, 12, 9, 12, 5, 15, 8,
  8, 5, 12, 9, 12, 5, 14, 6, 8, 13, 6, 5, 15, 13, 11, 11
]

@[inline] private def rmdF (j : Nat) (x y z : UInt32) : UInt32 :=
  if j < 16 then x ^^^ y ^^^ z
  else if j < 32 then (x &&& y) ||| ((~~~ x) &&& z)
  else if j < 48 then (x ||| (~~~ y)) ^^^ z
  else if j < 64 then (x &&& z) ||| (y &&& (~~~ z))
  else x ^^^ (y ||| (~~~ z))

@[inline] private def rmdKL (j : Nat) : UInt32 :=
  if j < 16 then 0x00000000
  else if j < 32 then 0x5A827999
  else if j < 48 then 0x6ED9EBA1
  else if j < 64 then 0x8F1BBCDC
  else 0xA953FD4E

@[inline] private def rmdKR (j : Nat) : UInt32 :=
  if j < 16 then 0x50A28BE6
  else if j < 32 then 0x5C4DD124
  else if j < 48 then 0x6D703EF3
  else if j < 64 then 0x7A6D76E9
  else 0x00000000

def ripemd160 (input : ByteArray) : ByteArray := Id.run do
  let padded := padMD input false
  let mut h0 : UInt32 := 0x67452301
  let mut h1 : UInt32 := 0xEFCDAB89
  let mut h2 : UInt32 := 0x98BADCFE
  let mut h3 : UInt32 := 0x10325476
  let mut h4 : UInt32 := 0xC3D2E1F0

  let numBlocks := padded.size / 64
  let mut x : Array UInt32 := Array.replicate 16 0

  for blk in [:numBlocks] do
    let base := blk * 64
    for i in [:16] do
      x := x.set! i (readU32LE! padded (base + i * 4))

    let mut al := h0; let mut bl := h1; let mut cl := h2; let mut dl := h3; let mut el := h4
    let mut ar := h0; let mut br := h1; let mut cr := h2; let mut dr := h3; let mut er := h4

    for j in [:80] do
      let tl := rotl32 (al + rmdF j bl cl dl + x[rmdRL[j]!]! + rmdKL j) rmdSL[j]! + el
      al := el; el := dl; dl := rotl32 cl 10; cl := bl; bl := tl

      let tr := rotl32 (ar + rmdF (79 - j) br cr dr + x[rmdRR[j]!]! + rmdKR j) rmdSR[j]! + er
      ar := er; er := dr; dr := rotl32 cr 10; cr := br; br := tr

    let t := h1 + cl + dr
    h1 := h2 + dl + er
    h2 := h3 + el + ar
    h3 := h4 + al + br
    h4 := h0 + bl + cr
    h0 := t

  return writeU32LE h0 ++ writeU32LE h1 ++ writeU32LE h2 ++ writeU32LE h3 ++ writeU32LE h4

def hash160 (b : ByteArray) : ByteArray :=
  ripemd160 (sha256 b)

def hash256 (b : ByteArray) : ByteArray :=
  sha256 (sha256 b)

end ScriptConformance.Hash
