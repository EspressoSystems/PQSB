import ScriptConformance.Hex
import ScriptConformance.Hash
import ScriptConformance.Secp256k1
import ScriptConformance.Tx
import ScriptConformance.SigHash
import PQSB.Script.Core
import PQSB.Script.SegwitBytecode
import PQSB.Script.LegacyBytecode

open ScriptConformance.Hex
open ScriptConformance.Hash
open ScriptConformance.Secp256k1
open ScriptConformance.Tx
open ScriptConformance.SigHash

private def assertEq {α : Type} [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  if actual != expected then
    throw <| IO.userError s!"FAIL [{label}]:\n  actual:   {repr actual}\n  expected: {repr expected}"

private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"FAIL [{label}]: expected true, got false"

private def hex! (s : String) : ByteArray :=
  match fromHex s with
  | some b => b
  | none => panic! s!"invalid hex literal: {s}"

private def strBytes (s : String) : ByteArray :=
  s.toUTF8

private def repeatByte (b : UInt8) (count : Nat) : ByteArray :=
  ByteArray.mk (Array.replicate count b)

private def testHashes : IO Unit := do
  -- SHA-1 standard vectors (empty, "abc", 55B, 56B, 64B, multi-block)
  assertEq "sha1 empty"
    (toHex (sha1 ByteArray.empty))
    "da39a3ee5e6b4b0d3255bfef95601890afd80709"
  assertEq "sha1 abc"
    (toHex (sha1 (strBytes "abc")))
    "a9993e364706816aba3e25717850c26c9cd0d89d"
  assertEq "sha1 55B"
    (toHex (sha1 (repeatByte 0x61 55)))
    "c1c8bbdc22796e28c0e15163d20899b65621d65a"
  assertEq "sha1 56B"
    (toHex (sha1 (repeatByte 0x61 56)))
    "c2db330f6083854c99d4b5bfb6e8f29f201be699"
  assertEq "sha1 64B"
    (toHex (sha1 (repeatByte 0x61 64)))
    "0098ba824b5c16427bd7a1122a5a442a25ec644d"
  assertEq "sha1 multiblock"
    (toHex (sha1 (strBytes "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")))
    "84983e441c3bd26ebaae4aa1f95129e5e54670f1"

  -- SHA-256 standard vectors (empty, "abc", 55B, 56B, 64B, multi-block)
  assertEq "sha256 empty"
    (toHex (sha256 ByteArray.empty))
    "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
  assertEq "sha256 abc"
    (toHex (sha256 (strBytes "abc")))
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
  assertEq "sha256 55B"
    (toHex (sha256 (repeatByte 0x61 55)))
    "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318"
  assertEq "sha256 56B"
    (toHex (sha256 (repeatByte 0x61 56)))
    "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a"
  assertEq "sha256 64B"
    (toHex (sha256 (repeatByte 0x61 64)))
    "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb"
  assertEq "sha256 multiblock"
    (toHex (sha256 (strBytes "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")))
    "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"

  -- RIPEMD-160 standard vectors
  assertEq "ripemd160 empty"
    (toHex (ripemd160 ByteArray.empty))
    "9c1185a5c5e9fc54612808977ee8f548b2258d31"
  assertEq "ripemd160 abc"
    (toHex (ripemd160 (strBytes "abc")))
    "8eb208f7e05d987a9b044a8e98c6b087f15a0bfc"
  assertEq "ripemd160 message digest"
    (toHex (ripemd160 (strBytes "message digest")))
    "5d0689ef49d2fae572b881b123a85ffa21595f36"
  assertEq "ripemd160 56B"
    (toHex (ripemd160 (repeatByte 0x61 56)))
    "e72334b46c83cc70bef979e15453706c95b888be"
  assertEq "ripemd160 64B"
    (toHex (ripemd160 (repeatByte 0x61 64)))
    "9dfb7d374ad924f3f88de96291c33e9abed53e32"

  -- HASH160 / HASH256
  assertEq "hash160 empty"
    (toHex (hash160 ByteArray.empty))
    "b472a266d0bd89c13706a4132ccfb16f7c3b9fcb"
  assertEq "hash256 empty"
    (toHex (hash256 ByteArray.empty))
    "5df6e0e2761359d30a8275058e299fcc0381534545f55cf43e41983f5d4c9456"

private def testSecp256k1 : IO Unit := do
  -- Generator G (even y: ...d4b8)
  let pubComp := hex! "0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798"
  let pubUncomp := hex! "0479be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8"
  let pubHybridValid := hex! "0679be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8"
  let pubHybridWrong := hex! "0779be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8"

  assertTrue "decode compressed G" (decodePubkey pubComp == some (Gx, Gy))
  assertTrue "decode uncompressed G" (decodePubkey pubUncomp == some (Gx, Gy))
  assertTrue "decode hybrid 0x06 G" (decodePubkey pubHybridValid == some (Gx, Gy))
  assertTrue "reject hybrid 0x07 G (wrong parity)" (decodePubkey pubHybridWrong == none)

  -- -G (odd y: p - Gy)
  let negGy := p - Gy
  let negGHybridValid := hex! "0779be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798b7c52588d95c3b9aa25b0403f1eef75702e84bb7597aabe663b82f6f04ef2777"
  let negGHybridWrong := hex! "0679be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798b7c52588d95c3b9aa25b0403f1eef75702e84bb7597aabe663b82f6f04ef2777"
  assertTrue "decode hybrid 0x07 -G" (decodePubkey negGHybridValid == some (Gx, negGy))
  assertTrue "reject hybrid 0x06 -G (wrong parity)" (decodePubkey negGHybridWrong == none)

  -- Reject 20-byte hash and 0x30 DER prefix
  assertTrue "reject 20B hash" (decodePubkey (repeatByte 0x11 20) == none)
  assertTrue "reject 0x30 DER" (decodePubkey (ByteArray.mk #[0x30] ++ repeatByte 0x11 32) == none)

  -- ECDSA signature for privkey = 1 (pubkey = G), digest = sha256("abc"), k = 1:
  -- R = 1*G -> r = Gx
  -- s = 1^-1 * (z + r * 1) mod n = (z + Gx) mod n
  let digest := sha256 (strBytes "abc")
  let z := toNatBE digest % n
  let r := Gx % n
  let sLow := (z + r) % n
  let sLow := if sLow > n / 2 then n - sLow else sLow
  let sHigh := n - sLow
  -- Both sLow and sHigh verify because ecdsaVerify normalizes s -> min(s, n - s).
  let sigLow := PQSB.Script.encodeStrictDER r sLow ⟨1, by decide⟩
  let sigHigh := PQSB.Script.encodeStrictDER r sHigh ⟨1, by decide⟩

  assertTrue "parseStrictDER sigLow" (PQSB.Script.parseStrictDER sigLow == some (r, sLow, ⟨1, by decide⟩))
  assertTrue "parseStrictDER sigHigh" (PQSB.Script.parseStrictDER sigHigh == some (r, sHigh, ⟨1, by decide⟩))
  assertTrue "ecdsaVerify compressed low-S" (ecdsaVerify sigLow pubComp digest)
  assertTrue "ecdsaVerify compressed high-S" (ecdsaVerify sigHigh pubComp digest)
  assertTrue "ecdsaVerify uncompressed" (ecdsaVerify sigLow pubUncomp digest)
  assertTrue "ecdsaVerify hybrid 0x06" (ecdsaVerify sigLow pubHybridValid digest)
  assertTrue "ecdsaVerify hybrid 0x07 wrong parity fails" (!ecdsaVerify sigLow pubHybridWrong digest)
  assertTrue "ecdsaVerify wrong digest fails" (!ecdsaVerify sigLow pubComp (sha256 (strBytes "abd")))

private def testTxAndSigHash : IO Unit := do
  -- Minimal legacy tx: 1 in, 1 out
  let rawLegacy := hex! (
    "01000000" ++ -- version 1
    "01" ++       -- 1 input
    "1111111111111111111111111111111111111111111111111111111111111111" ++
    "00000000" ++ -- vout 0
    "00" ++       -- empty scriptSig
    "ffffffff" ++ -- sequence
    "01" ++       -- 1 output
    "e803000000000000" ++ -- 1000 sats
    "0151" ++     -- scriptPubKey OP_1
    "00000000"    -- locktime
  )
  let tx ← match parseTx rawLegacy with
    | some t => pure t
    | none => throw <| IO.userError "FAIL: parseTx rawLegacy"
  assertEq "legacy vin" tx.inputs.size 1
  assertEq "legacy vout" tx.outputs.size 1

  -- Reject truncated and trailing-garbage
  assertTrue "reject truncated" (parseTx (rawLegacy.extract 0 (rawLegacy.size - 1))).isNone
  assertTrue "reject trailing" (parseTx (rawLegacy ++ ByteArray.mk #[0x00])).isNone

  -- Legacy SIGHASH_SINGLE bug: inputIndex (1) >= outputs.size (1) -> 0x01 || 0x00*31
  let raw2In1Out := hex! (
    "01000000" ++
    "02" ++
    "11111111111111111111111111111111111111111111111111111111111111110000000000ffffffff" ++
    "22222222222222222222222222222222222222222222222222222222222222220100000000ffffffff" ++
    "01" ++
    "e8030000000000000151" ++
    "00000000"
  )
  let tx2 ← match parseTx raw2In1Out with
    | some t => pure t
    | none => throw <| IO.userError "FAIL: parseTx raw2In1Out"
  let shBug := signatureHashLegacy tx2 1 (hex! "51") 0x03
  assertEq "legacy SIGHASH_SINGLE bug"
    (toHex shBug)
    "0100000000000000000000000000000000000000000000000000000000000000"
  -- Non-canonical 0x83 (SINGLE | ANYONECANPAY) also triggers the bug
  let shBugAcp := signatureHashLegacy tx2 1 (hex! "51") 0x83
  assertEq "legacy SIGHASH_SINGLE|ANYONECANPAY bug"
    (toHex shBugAcp)
    "0100000000000000000000000000000000000000000000000000000000000000"

  -- Non-canonical sighash byte 0x00 vs 0x7f: both have baseType != 2,3 so behave as ALL
  -- except the 4-byte hashType at the end differs.
  let sh00 := signatureHashBip143 tx2 0 1000 (hex! "51") 0x00
  let sh7f := signatureHashBip143 tx2 0 1000 (hex! "51") 0x7f
  assertTrue "bip143 0x00 size" (sh00.size == 32)
  assertTrue "bip143 0x7f size" (sh7f.size == 32)
  assertTrue "bip143 0x00 != 0x7f" (sh00 != sh7f)

private def findMainnetDir : IO (Option System.FilePath) := do
  let candidates : List System.FilePath := [
    "../pqai-btc-everything/implementation-app/mainnet",
    "pqai-btc-everything/implementation-app/mainnet",
    "../../pqai-btc-everything/implementation-app/mainnet"
  ]
  for c in candidates do
    if ← c.pathExists then
      return some c
  return none

private def readHexFile (path : System.FilePath) : IO ByteArray := do
  let content ← IO.FS.readFile path
  let trimmed := content.trimAscii.toString
  match fromHex trimmed with
  | some b => return b
  | none => throw <| IO.userError s!"FAIL: invalid hex in {path}"

/-- Find the byte offset immediately after the last OP_CODESEPARATOR (0xab) in `script`. -/
private def lastCodeSeparatorAfter (script : ByteArray) : Option Nat := Id.run do
  let mut i := 0
  let mut lastAfter : Option Nat := none
  while i < script.size do
    let op := (script.get! i).toNat
    i := i + 1
    if 1 ≤ op && op ≤ 0x4b then
      i := i + op
    else if op == 0x4c then
      if i ≥ script.size then return none
      let len := (script.get! i).toNat
      i := i + 1 + len
    else if op == 0x4d then
      if i + 2 > script.size then return none
      let len := (script.get! i).toNat + ((script.get! (i + 1)).toNat <<< 8)
      i := i + 2 + len
    else if op == 0x4e then
      if i + 4 > script.size then return none
      let len := (script.get! i).toNat + ((script.get! (i + 1)).toNat <<< 8) +
                 ((script.get! (i + 2)).toNat <<< 16) + ((script.get! (i + 3)).toNat <<< 24)
      i := i + 4 + len
    else if op == 0xab then
      lastAfter := some i
    if i > script.size then return none
  return lastAfter

/-- Parse all push items from a push-only `scriptSig`. -/
private def parsePushes (script : ByteArray) : Option (Array ByteArray) := Id.run do
  let mut i := 0
  let mut items : Array ByteArray := #[]
  while i < script.size do
    let op := (script[i]!).toNat
    i := i + 1
    if op == 0 then
      items := items.push ByteArray.empty
    else if 1 ≤ op && op ≤ 0x4b then
      if i + op > script.size then return none
      items := items.push (script.extract i (i + op))
      i := i + op
    else if op == 0x4c then
      if i ≥ script.size then return none
      let len := (script[i]!).toNat
      i := i + 1
      if i + len > script.size then return none
      items := items.push (script.extract i (i + len))
      i := i + len
    else if op == 0x4d then
      if i + 2 > script.size then return none
      let len := (script[i]!).toNat + ((script[i + 1]!).toNat <<< 8)
      i := i + 2
      if i + len > script.size then return none
      items := items.push (script.extract i (i + len))
      i := i + len
    else if op == 0x4e then
      if i + 4 > script.size then return none
      let len := (script[i]!).toNat + ((script[i + 1]!).toNat <<< 8) +
                 ((script[i + 2]!).toNat <<< 16) + ((script[i + 3]!).toNat <<< 24)
      i := i + 4
      if len > script.size - i then return none
      items := items.push (script.extract i (i + len))
      i := i + len
    else if op == 0x4f then
      items := items.push (ByteArray.mk #[0x81])
    else if 0x51 ≤ op && op ≤ 0x60 then
      items := items.push (ByteArray.mk #[(op - 0x50).toUInt8])
    else
      return none
  return some items

private def testMainnetSpends : IO Unit := do
  let some dir ← findMainnetDir
    | throw <| IO.userError "FAIL: mainnet directory not found"

  -- 3 P2WSH spends: pins-88-1, p2wsh, p2wsh-2
  for name in ["pins-88-1", "p2wsh", "p2wsh-2"] do
    let fBytes ← readHexFile (dir / s!"{name}-funding.hex")
    let sBytes ← readHexFile (dir / s!"{name}-spend.hex")
    let ftx ← match parseTx fBytes with
      | some t => pure t
      | none => throw <| IO.userError s!"FAIL: parse {name}-funding.hex"
    let stx ← match parseTx sBytes with
      | some t => pure t
      | none => throw <| IO.userError s!"FAIL: parse {name}-spend.hex"
    assertTrue s!"{name} has input" (stx.inputs.size ≥ 1)
    let inp := stx.inputs[0]!
    let vout := inp.prevVout.toNat
    assertTrue s!"{name} vout in range" (vout < ftx.outputs.size)
    let fout := ftx.outputs[vout]!
    assertTrue s!"{name} P2WSH spk" (fout.scriptPubKey.size == 34 && fout.scriptPubKey.get! 0 == 0x00 && fout.scriptPubKey.get! 1 == 0x20)
    let wit := inp.witness
    assertTrue s!"{name} non-empty witness" (!wit.isEmpty)
    let witScript := wit.getLast!
    let prog := fout.scriptPubKey.extract 2 34
    assertEq s!"{name} witnessScript sha256" (toHex (sha256 witScript)) (toHex prog)

    -- Ordinary signature is witness[0], pubkey is last 35 bytes of witScript (0x21 <33B pub> 0xac)
    assertTrue s!"{name} witScript ends with 33B pub + OP_CHECKSIG"
      (witScript.size ≥ 35 && witScript.get! (witScript.size - 35) == 0x21 && witScript.get! (witScript.size - 1) == 0xac)
    let ordPub := witScript.extract (witScript.size - 34) (witScript.size - 1)
    let ordSig := wit.head!
    let ht := ordSig.get! (ordSig.size - 1)
    let sepAfter ← match lastCodeSeparatorAfter witScript with
      | some off => pure off
      | none => throw <| IO.userError s!"FAIL: {name} missing OP_CODESEPARATOR"
    let scriptCode := witScript.extract sepAfter witScript.size
    let dig := signatureHashBip143 stx 0 fout.value scriptCode ht
    assertTrue s!"{name} ordinary sig ecdsaVerify" (ecdsaVerify ordSig ordPub dig)

    -- Verify commitment hash in pins-88-1 witnessScript
    if name == "pins-88-1" then
      -- wit[3] is H_{h-1} (after ordSig, T_{h-1}, A_{h-1}); its hash160 must appear in witScript
      let hOpening := wit[3]!
      let com := hash160 hOpening
      let mut found := false
      for off in [:witScript.size - 20] do
        if witScript.extract off (off + 20) == com then
          found := true
          break
      assertTrue "pins-88-1 hash160 commitment in witnessScript" found

  -- Legacy spend: legacy-124-1
  let lfBytes ← readHexFile (dir / "legacy-124-1-funding.hex")
  let lsBytes ← readHexFile (dir / "legacy-124-1-spend.hex")
  let lftx ← match parseTx lfBytes with
    | some t => pure t
    | none => throw <| IO.userError "FAIL: parse legacy-124-1-funding.hex"
  let lstx ← match parseTx lsBytes with
    | some t => pure t
    | none => throw <| IO.userError "FAIL: parse legacy-124-1-spend.hex"
  let linp := lstx.inputs[0]!
  let lvout := linp.prevVout.toNat
  assertTrue "legacy-124-1 vout" (lvout < lftx.outputs.size)
  let lspk := (lftx.outputs[lvout]!).scriptPubKey
  -- First 39 bytes of lspk: 74 01 39 88 21 <33B pub> ad
  assertTrue "legacy-124-1 header" (lspk.size ≥ 39 && lspk.get! 4 == 0x21 && lspk.get! 38 == 0xad)
  let lOrdPub := lspk.extract 5 38
  let lPushes ← match parsePushes linp.scriptSig with
    | some ps => pure ps
    | none => throw <| IO.userError "FAIL: legacy-124-1 parsePushes"
  assertTrue "legacy-124-1 non-empty pushes" (!lPushes.isEmpty)
  let lOrdSig := lPushes[lPushes.size - 1]!
  assertTrue "legacy-124-1 ordSig non-empty" (lOrdSig.size ≥ 1)
  let lht := lOrdSig.get! (lOrdSig.size - 1)
  -- Note: legacyFourScript has no OP_CODESEPARATOR before slot 0's OP_CHECKSIGVERIFY,
  -- and FindAndDelete removes push(lOrdSig) from lspk, and stripSeparators removes 0xab.
  -- Since ordSig is ~71 bytes and lspk only has 33-byte pubkeys and 20-byte hashes, push(ordSig) is not in lspk,
  -- and we strip 0xab opcodes to form scriptCode.
  let ldig := signatureHashLegacy lstx 0 (PQSB.Script.stripSeparators lspk) lht
  assertTrue "legacy-124-1 ordinary sig ecdsaVerify" (ecdsaVerify lOrdSig lOrdPub ldig)

  -- Verify SHA-1 commitment of scalar openings appears in lspk
  let mut sha1Found := false
  for item in lPushes do
    if item.size ≥ 20 then
      let cHex := toHex (sha1 item)
      for off in [:lspk.size - 20] do
        if toHex (lspk.extract off (off + 20)) == cHex then
          sha1Found := true
          break
    if sha1Found then break
  assertTrue "legacy-124-1 sha1 commitment in funding spk" sha1Found

def runSelfTest : IO UInt32 := do
  testHashes
  testSecp256k1
  testTxAndSigHash
  testMainnetSpends
  IO.println "ScriptConformance --self-test: ALL PASSED"
  return 0

private def mkCryptoOps (tx : Tx) (inputIndex : Nat) (amount : UInt64) : PQSB.Script.CryptoOps where
  sha1 := sha1
  sha256 := sha256
  ripemd160 := ripemd160
  sigHash := fun ver sc ht =>
    let isWit := match ver with
      | .witnessV0 => true
      | .base => false
    signatureHash tx inputIndex amount isWit sc ht
  ecdsaVerify := ecdsaVerify

private def isWitnessProgram (spk : ByteArray) : Option (Nat × ByteArray) :=
  if spk.size < 4 || spk.size > 42 then none
  else
    let b0 := spk[0]!
    let verOpt : Option Nat :=
      if b0 == 0x00 then some 0
      else if 0x51 ≤ b0 && b0 ≤ 0x60 then some (b0.toNat - 0x50)
      else none
    match verOpt with
    | none => none
    | some ver =>
      let progLen := spk[1]!.toNat
      if progLen + 2 == spk.size then
        some (ver, spk.extract 2 spk.size)
      else none

private def evalWitnessProgram (ops : PQSB.Script.CryptoOps) (amount : UInt64) (ver : Nat) (prog : ByteArray)
    (witness : List ByteArray) : Bool :=
  -- Bitcoin Core runs EvalScript(spk/redeem) and checks CastToBool(prog) BEFORE VerifyWitnessProgram.
  if !PQSB.Script.castToBool prog then false
  else if ver == 0 then
    -- Bitcoin Core interpreter.cpp:1662 fails every v0 signature check when amount < 0 as int64 (amount >= 2^63).
    let opsWit :=
      if amount.toNat ≥ (1 <<< 63) then
        { ops with ecdsaVerify := fun _ _ _ => false }
      else
        ops
    if prog.size == 20 then
      -- P2WPKH: witness must be [sig, pub], both ≤ MAX_PUSH
      match witness with
      | [sig, pub] =>
        if sig.size > PQSB.Script.MAX_PUSH || pub.size > PQSB.Script.MAX_PUSH then false
        else
          let p2wpkhScript := ByteArray.mk #[0x76, 0xa9, 0x14] ++ prog ++ ByteArray.mk #[0x88, 0xac]
          PQSB.Script.evalSegwitV0 opsWit p2wpkhScript [pub, sig]
      | _ => false
    else if prog.size == 32 then
      -- P2WSH
      if witness.isEmpty then false
      else
        let witScript := witness.getLast!
        let witArgs := witness.dropLast
        if sha256 witScript != prog then false
        else if witScript.size > PQSB.Script.MAX_SCRIPT then false
        else if witArgs.any (fun item => item.size > PQSB.Script.MAX_PUSH) then false
        else PQSB.Script.evalSegwitV0 opsWit witScript witArgs.reverse
    else
      false
  else
    -- Pre-Taproot (VERIFY_ALL_PRE_TAPROOT): witness v1..v16 are anyone-can-spend
    true

private def isP2SH (spk : ByteArray) : Bool :=
  spk.size == 23 && spk[0]! == 0xa9 && spk[1]! == 0x14 && spk[22]! == 0x87

private def evalSpendRecord (spk : ByteArray) (amount : UInt64) (tx : Tx) (inputIndex : Nat) : Bool :=
  if inputIndex ≥ tx.inputs.size then false
  else
    let inp := tx.inputs[inputIndex]!
    let ops := mkCryptoOps tx inputIndex amount
    match isWitnessProgram spk with
    | some (ver, prog) =>
      if inp.scriptSig.size != 0 then false
      else evalWitnessProgram ops amount ver prog inp.witness
    | none =>
      if isP2SH spk then
        if !PQSB.Script.evalLegacySpend ops inp.scriptSig spk then false
        else match parsePushes inp.scriptSig with
          | none => false
          | some pushes =>
            if pushes.isEmpty then false
            else
              let redeem := pushes[pushes.size - 1]!
              let stTail := (pushes.toList.dropLast).reverse
              match isWitnessProgram redeem with
              | some (ver, prog) =>
                -- SCRIPT_ERR_WITNESS_MALLEATED_P2SH: scriptSig must be the exact minimal push of redeem
                if inp.scriptSig != PQSB.Script.encodePush redeem then false
                else evalWitnessProgram ops amount ver prog inp.witness
              | none =>
                -- SCRIPT_ERR_WITNESS_UNEXPECTED
                if !inp.witness.isEmpty then false
                else PQSB.Script.evalLegacyScript ops redeem stTail
      else
        -- Bare Legacy: SCRIPT_ERR_WITNESS_UNEXPECTED
        if !inp.witness.isEmpty then false
        else PQSB.Script.evalLegacySpend ops inp.scriptSig spk

private def runBatch : IO UInt32 := do
  let stdin ← IO.getStdin
  let mut line ← stdin.getLine
  while !line.isEmpty do
    let trimmed := line.trimAscii.toString
    if !trimmed.isEmpty then
      let parts := (trimmed.splitOn " ").filter (fun s => !s.isEmpty)
      if parts.length != 4 then
        IO.println "?"
      else
        let spkOpt := fromHex parts[0]!
        let amtOpt := parts[1]!.toNat?
        let txBytesOpt := fromHex parts[2]!
        let idxOpt := parts[3]!.toNat?
        match spkOpt, amtOpt, txBytesOpt, idxOpt with
        | some spk, some amt, some txBytes, some idx =>
          if amt ≥ (1 <<< 64) then
            IO.println "?"
          else
            match parseTx txBytes with
            | none => IO.println "0"
            | some tx =>
              let ok := evalSpendRecord spk amt.toUInt64 tx idx
              IO.println (if ok then "1" else "0")
        | _, _, _, _ => IO.println "?"
    line ← stdin.getLine
  return 0

private def runEmitSegwit : IO UInt32 := do
  let stdin ← IO.getStdin
  let mut line ← stdin.getLine
  while !line.isEmpty do
    let trimmed := line.trimAscii.toString
    if !trimmed.isEmpty then
      let parts := (trimmed.splitOn " ").filter (fun s => !s.isEmpty)
      if parts.length != 6 then
        IO.eprintln s!"emit-segwit: expected 6 fields, got {parts.length}"
        return 1
      let some n := parts[0]!.toNat? | do IO.eprintln "bad N"; return 1
      let some h := parts[1]!.toNat? | do IO.eprintln "bad h"; return 1
      let some p := parts[2]!.toNat? | do IO.eprintln "bad p"; return 1
      let some pub := fromHex parts[3]! | do IO.eprintln "bad pub"; return 1
      let comStrs := if parts[4]! == "-" then [] else parts[4]!.splitOn ","
      let limStrs := if parts[5]! == "-" then [] else parts[5]!.splitOn ","
      if comStrs.length != n || limStrs.length != h then
        IO.eprintln s!"emit-segwit: count mismatch (coms={comStrs.length}/{n}, lims={limStrs.length}/{h})"
        return 1
      let mut comArr : Array ByteArray := Array.mkEmpty n
      for cs in comStrs do
        match fromHex cs with
        | some cb => comArr := comArr.push cb
        | none => IO.eprintln "bad com hex"; return 1
      let mut limArr : Array Nat := Array.mkEmpty h
      for ls in limStrs do
        match ls.toNat? with
        | some ln => limArr := limArr.push ln
        | none => IO.eprintln "bad limit nat"; return 1
      let coms : Fin n → ByteArray := fun j => comArr[j.val]!
      let limits : Fin h → Nat := fun i => limArr[i.val]!
      let script := PQSB.Script.segwitPinScript coms pub limits p
      IO.println (toHex script)
    line ← stdin.getLine
  return 0

private def parseNatList (s : String) : Option (Array Nat) :=
  (s.splitOn ",").foldl (fun acc x => acc.bind fun a => x.toNat?.map a.push) (some #[])

private def parseHexList (s : String) : Option (Array ByteArray) :=
  if s == "-" then some #[]
  else (s.splitOn ",").foldl (fun acc x => acc.bind fun a => (fromHex x).map a.push) (some #[])

/-- One line per lock: `D0,D1,D2,D3 t1,t2,t3 K N0,N1,N2,N3 pub scalarComs auxComs dummySigs`,
with the scalar commitments of the four lists concatenated in order. -/
private def runEmitLegacy : IO UInt32 := do
  let stdin ← IO.getStdin
  let mut line ← stdin.getLine
  while !line.isEmpty do
    let trimmed := line.trimAscii.toString
    if !trimmed.isEmpty then
      let parts := (trimmed.splitOn " ").filter (fun s => !s.isEmpty)
      if parts.length != 8 then
        IO.eprintln s!"emit-legacy: expected 8 fields, got {parts.length}"
        return 1
      let some ds := parseNatList parts[0]! | do IO.eprintln "bad D"; return 1
      let some ts := parseNatList parts[1]! | do IO.eprintln "bad t"; return 1
      let some k := parts[2]!.toNat? | do IO.eprintln "bad K"; return 1
      let some ns := parseNatList parts[3]! | do IO.eprintln "bad Ns"; return 1
      let some pub := fromHex parts[4]! | do IO.eprintln "bad pub"; return 1
      let some scalars := parseHexList parts[5]! | do IO.eprintln "bad scalar commitments"; return 1
      let some auxs := parseHexList parts[6]! | do IO.eprintln "bad aux commitments"; return 1
      let some dummies := parseHexList parts[7]! | do IO.eprintln "bad dummy signatures"; return 1
      if ds.size != 4 || ts.size != 3 || ns.size != 4 || auxs.size != k || dummies.size != k ||
          scalars.size != ns.foldl (· + ·) 0 then
        IO.eprintln "emit-legacy: count mismatch"
        return 1
      let nsF : Fin 4 → Nat := fun i => ns[i.val]!
      let offset (i : Fin 4) : Nat := ((List.finRange 4).filter (· < i)).foldl (fun a m => a + nsF m) 0
      let params : PQSB.Script.LegacyParams := {
        D := fun i => ds[i.val]!
        t := fun j => ts[j.val]!
        K := k
        Ns := nsF
        scalarCom := fun i j => scalars[offset i + j.val]!
        auxCom := fun e => auxs[e.val]!
        dummySig := fun e => dummies[e.val]!
        pub := pub }
      IO.println (toHex (PQSB.Script.legacyFourScript params))
    line ← stdin.getLine
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--self-test"] => runSelfTest
  | ["--batch"] => runBatch
  | ["--emit-segwit"] => runEmitSegwit
  | ["--emit-legacy"] => runEmitLegacy
  | _ =>
    IO.eprintln "Usage: pqsb-script-check [--self-test | --batch | --emit-segwit | --emit-legacy]"
    return 1
