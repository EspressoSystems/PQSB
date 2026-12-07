import ScriptConformance.Hex
import ScriptConformance.Hash
import ScriptConformance.Tx

namespace ScriptConformance.SigHash

open ScriptConformance.Hex
open ScriptConformance.Hash
open ScriptConformance.Tx

private def zero32 : ByteArray :=
  ByteArray.mk (Array.replicate 32 0x00)

private def uint256One : ByteArray :=
  ByteArray.mk (#[0x01] ++ Array.replicate 31 0x00)

def signatureHashBip143 (tx : Tx) (inputIndex : Nat) (amount : UInt64)
    (scriptCode : ByteArray) (hashType : UInt8) : ByteArray := Id.run do
  if inputIndex ≥ tx.inputs.size then return zero32
  let baseType := hashType &&& 0x1f
  let anyoneCanPay := (hashType &&& 0x80) != 0

  let hashPrevouts :=
    if anyoneCanPay then zero32
    else Id.run do
      let mut buf := ByteArray.emptyWithCapacity (tx.inputs.size * 36)
      for inp in tx.inputs do
        buf := buf ++ inp.outpoint
      return hash256 buf

  let hashSequence :=
    if anyoneCanPay || baseType == 2 || baseType == 3 then zero32
    else Id.run do
      let mut buf := ByteArray.emptyWithCapacity (tx.inputs.size * 4)
      for inp in tx.inputs do
        buf := buf ++ writeU32LE inp.sequence
      return hash256 buf

  let hashOutputs :=
    if baseType != 2 && baseType != 3 then Id.run do
      let mut buf := ByteArray.empty
      for out in tx.outputs do
        buf := buf ++ out.serialize
      return hash256 buf
    else if baseType == 3 && inputIndex < tx.outputs.size then
      hash256 (tx.outputs[inputIndex]!).serialize
    else
      zero32

  let inp := tx.inputs[inputIndex]!
  let preimage :=
    writeU32LE tx.version ++
    hashPrevouts ++
    hashSequence ++
    inp.outpoint ++
    writeVarInt scriptCode.size ++
    scriptCode ++
    writeU64LE amount ++
    writeU32LE inp.sequence ++
    hashOutputs ++
    writeU32LE tx.locktime ++
    writeU32LE hashType.toUInt32
  return hash256 preimage

def signatureHashLegacy (tx : Tx) (inputIndex : Nat)
    (scriptCode : ByteArray) (hashType : UInt8) : ByteArray := Id.run do
  if inputIndex ≥ tx.inputs.size then return zero32
  let baseType := hashType &&& 0x1f
  let anyoneCanPay := (hashType &&& 0x80) != 0

  -- Bitcoin Core SIGHASH_SINGLE bug: returns uint256::ONE = 0x01 || 0x00*31
  if baseType == 3 && inputIndex ≥ tx.outputs.size then
    return uint256One

  let mut buf := writeU32LE tx.version

  if anyoneCanPay then
    buf := buf ++ writeVarInt 1
    let inp := tx.inputs[inputIndex]!
    buf := buf ++ inp.outpoint ++ writeVarInt scriptCode.size ++ scriptCode ++ writeU32LE inp.sequence
  else
    buf := buf ++ writeVarInt tx.inputs.size
    for i in [:tx.inputs.size] do
      let inp := tx.inputs[i]!
      let ss := if i == inputIndex then scriptCode else ByteArray.empty
      let seq := if i != inputIndex && (baseType == 2 || baseType == 3) then 0 else inp.sequence
      buf := buf ++ inp.outpoint ++ writeVarInt ss.size ++ ss ++ writeU32LE seq

  if baseType == 2 then
    buf := buf ++ writeVarInt 0
  else if baseType == 3 then
    let nOut := inputIndex + 1
    buf := buf ++ writeVarInt nOut
    for i in [:inputIndex] do
      let _ := i
      buf := buf ++ writeU64LE 0xffffffffffffffff ++ writeVarInt 0
    buf := buf ++ (tx.outputs[inputIndex]!).serialize
  else
    buf := buf ++ writeVarInt tx.outputs.size
    for out in tx.outputs do
      buf := buf ++ out.serialize

  buf := buf ++ writeU32LE tx.locktime ++ writeU32LE hashType.toUInt32
  return hash256 buf

def signatureHash (tx : Tx) (inputIndex : Nat) (amount : UInt64)
    (isWitnessV0 : Bool) (scriptCode : ByteArray) (hashType : UInt8) : ByteArray :=
  if isWitnessV0 then
    signatureHashBip143 tx inputIndex amount scriptCode hashType
  else
    signatureHashLegacy tx inputIndex scriptCode hashType

end ScriptConformance.SigHash
