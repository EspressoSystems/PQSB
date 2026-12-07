import ScriptConformance.Hex

namespace ScriptConformance.Tx

open ScriptConformance.Hex

structure TxIn where
  prevTxid  : ByteArray   -- 32 bytes (wire order)
  prevVout  : UInt32
  scriptSig : ByteArray
  sequence  : UInt32
  witness   : List ByteArray
  deriving Inhabited

structure TxOut where
  value        : UInt64
  scriptPubKey : ByteArray
  deriving Inhabited

structure Tx where
  version  : UInt32
  inputs   : Array TxIn
  outputs  : Array TxOut
  locktime : UInt32
  deriving Inhabited

def TxIn.outpoint (inp : TxIn) : ByteArray :=
  inp.prevTxid ++ writeU32LE inp.prevVout

def TxOut.serialize (out : TxOut) : ByteArray :=
  writeU64LE out.value ++ writeVarInt out.scriptPubKey.size ++ out.scriptPubKey

def parseTx (raw : ByteArray) : Option Tx := do
  if raw.size < 10 then none
  let version ← readU32LE raw 0
  let isSegwit := raw.get! 4 == 0x00 && raw.get! 5 == 0x01
  let mut off := if isSegwit then 6 else 4

  let (vinCount, off1) ← readVarInt raw off
  off := off1
  if isSegwit && vinCount == 0 then none
  -- Sanity bound to prevent OOM on malformed varint
  if vinCount > raw.size then none

  let mut inputs : Array TxIn := Array.mkEmpty vinCount
  for _ in [:vinCount] do
    if off + 36 > raw.size then none
    let prevTxid := raw.extract off (off + 32)
    let prevVout ← readU32LE raw (off + 32)
    off := off + 36
    let (scriptLen, off2) ← readVarInt raw off
    off := off2
    if off + scriptLen + 4 > raw.size then none
    let scriptSig := raw.extract off (off + scriptLen)
    off := off + scriptLen
    let sequence ← readU32LE raw off
    off := off + 4
    inputs := inputs.push ⟨prevTxid, prevVout, scriptSig, sequence, []⟩

  let (voutCount, off3) ← readVarInt raw off
  off := off3
  if voutCount > raw.size then none

  let mut outputs : Array TxOut := Array.mkEmpty voutCount
  for _ in [:voutCount] do
    if off + 8 > raw.size then none
    let value ← readU64LE raw off
    off := off + 8
    let (spkLen, off4) ← readVarInt raw off
    off := off4
    if off + spkLen > raw.size then none
    let spk := raw.extract off (off + spkLen)
    off := off + spkLen
    outputs := outputs.push ⟨value, spk⟩

  if isSegwit then
    for idx in [:vinCount] do
      let (witCount, off5) ← readVarInt raw off
      off := off5
      if witCount > raw.size then none
      let mut witRev : List ByteArray := []
      for _ in [:witCount] do
        let (itemLen, off6) ← readVarInt raw off
        off := off6
        if off + itemLen > raw.size then none
        let item := raw.extract off (off + itemLen)
        off := off + itemLen
        witRev := item :: witRev
      let inp := inputs[idx]!
      inputs := inputs.set! idx { inp with witness := witRev.reverse }
    -- BIP 144: reject SegWit marker/flag when every input has an empty witness
    if inputs.all (fun inp => inp.witness.isEmpty) then none

  let locktime ← readU32LE raw off
  off := off + 4
  if off != raw.size then none
  some ⟨version, inputs, outputs, locktime⟩

end ScriptConformance.Tx
