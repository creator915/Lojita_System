import LojitaCtx.Posix.Types
import Eye.Types
namespace Eye.Arrow
open Eye.Types

-- A metadata value named ARROW:schema carries the serialized IPC message,
-- not the Parquet schema tree itself.
def digit (b : Nat) : Option Nat :=
  if 65 ≤ b && b ≤ 90 then some (b-65)
  else if 97 ≤ b && b ≤ 122 then some (b-71)
  else if 48 ≤ b && b ≤ 57 then some (b+4)
  else if b == 43 then some 62 else if b == 47 then some 63 else none

def base64 (s : ByteArray) : Except String ByteArray := do
  let mut accum := 0
  let mut bits := 0
  let mut pad := 0
  let mut bytes := ByteArray.empty
  for i in [:s.size] do
    let b := byte s i
    if b == 61 then
      if i%4 < 2 then throw s!"InvalidByte({i}, 61)"
      pad := pad+1
    else
      if pad > 0 then throw s!"InvalidByte({i-pad}, 61)"
      let some n := digit b | throw s!"InvalidByte({i}, {b})"
      accum := accum * 64 + n
      bits := bits+6
      if bits ≥ 8 then
        bits := bits-8
        bytes := bytes.push (accum >>> bits).toUInt8
        accum := accum % (1 <<< bits)
  if s.size%4 == 1 then throw s!"InvalidLength({s.size})"
  if s.size%4 != 0 then throw "InvalidPadding"
  if accum != 0 then
    let i := s.size-pad-1
    throw s!"InvalidLastSymbol({i}, {byte s i})"
  return bytes

inductive Problem where
  | message (msg : String)
  | short (loc detail : String)

def scanError (msg : String) :=
  Problem.message (msg ++ ": 'parquet scan': 'slice': 'sink'")

def ipcError (kind : String) :=
  scanError ("out-of-spec: Unable deserialize message: Error { source_location: ErrorLocation { type_: \"[MessageRef]\", method: \"read_as_root\", byte_offset: 0 }, error_kind: " ++ kind ++ " }")

def validate (encoded : Value) : Except Problem Unit := do
  if encoded.absent then return
  let bs ← (base64 encoded.bytes).mapError fun e =>
    scanError ("unable to decode the encoded schema stored in ARROW:schema, " ++ e)
  if bs.size < 4 then
    throw (.short "109:33" s!"range end index 4 out of range for slice of length {bs.size}")
  let start := if le bs 0 4 == 0xffffffff then 8 else 0
  if bs.size < start then
    throw (.short "110:23" s!"range start index 8 out of range for slice of length {bs.size}")
  let root := start + le bs start 4
  if root+4 > bs.size then throw (ipcError "InvalidOffset")
  let table := (root : Int) - signed (le bs root 4) 32
  if table < start || table.toNat+2 > bs.size then throw (ipcError "InvalidOffset")
  let len := le bs table.toNat 2
  if len < 4 || len%2 == 1 then
    throw (ipcError ("InvalidVtableLength { length: " ++ toString len ++ " }"))
  if table.toNat+len > bs.size then throw (ipcError "InvalidOffset")

end Eye.Arrow
