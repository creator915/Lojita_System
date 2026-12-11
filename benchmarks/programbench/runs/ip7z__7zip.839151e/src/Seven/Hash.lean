import LojitaCtx.Posix.Types
import Seven.Types
import Seven.HashCore
namespace Seven.Hash
open LojitaCtx.Posix Seven.Types

inductive Method where
  | crc32 | crc64 | sha256 | sha1 | xxh64
  deriving Inhabited, DecidableEq

def methods : List Method := [.crc32, .crc64, .sha256, .sha1, .xxh64]

def Method.name : Method → String
  | .crc32 => "CRC32"
  | .crc64 => "CRC64"
  | .sha256 => "SHA256"
  | .sha1 => "SHA1"
  | .xxh64 => "XXH64"

def Method.width : Method → Nat
  | .crc32 => 4
  | .crc64 | .xxh64 => 8
  | .sha1 => 20
  | .sha256 => 32

-- Return the raw binary digest, not the bytes of its printed hex string.
def Method.digest (m : Method) (a : Array UInt8) : Bytes :=
  match m with
  | .crc32 => HashCore.bytes32LE (HashCore.crc32Word a)
  | .crc64 => HashCore.bytes64LE (HashCore.crc64Word a)
  | .sha1 => HashCore.sha1 a
  | .sha256 => HashCore.sha256 a
  | .xxh64 => HashCore.bytes64LE (HashCore.xxh64Word a)

def littleValue (ds : Bytes) : Nat :=
  ds.foldr (fun b n => b.toNat ||| (n <<< 8)) 0

def Method.hex (m : Method) (n : Nat) (withCarry : Bool := false) : String :=
  let lo := match m with
    | .crc32 | .crc64 | .xxh64 => hexN (2*m.width) n
    | .sha1 | .sha256 => (String.join ((le m.width n).map fun x => hexN 2 x.toNat)).toLower
  if withCarry then lo ++ "-" ++ hexN 8 (n >>> (8*m.width)) else lo

-- Path payload for the name checksum: UTF-16LE, no BOM or final NUL.
def utf16LE (s : String) : Bytes :=
  s.toList.flatMap fun c =>
    let n := c.toNat
    if n < 0x10000 then le 2 n
    else
      let v := n - 0x10000
      le 2 (0xd800 + (v >>> 10)) ++ le 2 (0xdc00 + (v &&& 0x3ff))

def pathForHash (e : Entry) : String :=
  if e.isDir && e.name.endsWith "/" then (e.name.dropEnd 1).toString else e.name

-- A folder contributes to the name checksum only. Its digest slot in the
-- name record is all zero bytes (not the digest of an empty file).
def nameValue (m : Method) (isDir : Bool) (raw path : Bytes) : Nat :=
  littleValue (m.digest ((le 16 (if isDir then 1 else 0) ++ raw ++ path).toArray))

structure Column where
  method : Method
  dataSum : Nat := 0
  nameSum : Nat := 0

def spaces (n : Nat) : String := String.ofList (List.replicate n ' ')

-- Compute each file digest once and use those same bytes for both totals.
def Column.step (c : Column) (isDir : Bool) (a : Array UInt8)
    (wantSum : Bool) (path : Option Bytes) : String × Column :=
  let m := c.method
  let raw := if isDir then List.replicate m.width 0 else m.digest a
  let n := littleValue raw
  let field := if isDir then spaces (2*m.width) else m.hex n
  let c' := if wantSum then {c with dataSum := c.dataSum + n} else c
  let c'' := match path with
    | none => c'
    | some p => {c' with nameSum := c'.nameSum + nameValue m isDir raw p}
  (field, c'')

-- The caller may already have removed the switch prefix.
def switches (o : Options) : List String :=
  o.switches.map fun s =>
    if s.startsWith "-" || s.startsWith "/" then (s.drop 1).toString else s

def briefMode (ss : List String) := ss.any (fun s => s.toLower == "ba")

def stdinName? (ss : List String) : Option String :=
  ((ss.filter fun s => s.toLower.startsWith "si").getLast?).map fun s =>
    let label := (s.drop 2).toString
    if label.isEmpty then "[Content]" else label

def selectMethods (ss : List String) : Option (List Method) := do
  let mut picked := []
  for s in ss do
    let key := s.toLower
    if key.startsWith "scrc" then
      let arg := (key.drop 4).toString
      let add ← if arg == "*" then pure methods
        else if arg == "" then pure [.crc32]
        else do
          let m ← methods.find? fun m => m.name.toLower == arg
          pure [m]
      for m in add do
        if !picked.contains m then picked := picked ++ [m]
  return if picked.isEmpty then [.crc32] else picked

def padRight (width : Nat) (s : String) := s ++ spaces (width - s.length)
def padLeft (width : Nat) (s : String) := spaces (width - s.length) ++ s
def dashes (n : Nat) := String.ofList (List.replicate n '-')

def ruler (ms : List Method) :=
  String.intercalate " " (ms.map fun m => dashes (2*m.width)) ++ " -------------  ------------\n"

def line (digests : List String) (size name : String) :=
  String.intercalate " " digests ++ " " ++ padLeft 13 size ++ "  " ++ name ++ "\n"

def header (ms : List Method) :=
  line (ms.map fun m => padRight (2*m.width) m.name) "Size" "Name" ++ ruler ms

-- No banner: only the part written after the caller's title. This is
-- separately available so the caller can route diagnostics to stderr.
def preamble (es : List Entry) (o : Options) : String :=
  let ss := switches o
  if briefMode ss then ""
  else if (stdinName? ss).isSome then "\n"
  else
    let xs := es.map fun e =>
      { e with size := if e.isDir then 0 else if e.size == 0 then e.data.length else e.size }
    "\nScanning\n" ++ tally xs ++ "\n\n"

def systemError := "\n\nSystem ERROR:\nE_NOTIMPL : Not implemented\n"

def summary (c : Column) (fileCarry nameCarry showNames : Bool) : String :=
  let label := padRight 6 c.method.name
  label ++ " for data:              " ++ c.method.hex c.dataSum fileCarry ++
    (if showNames then "\n" ++ label ++ " for data and names:    " ++
      c.method.hex c.nameSum nameCarry else "")

def table (es : List Entry) (ms : List Method) (brief : Bool) : String := Id.run do
  let nd := dirs es
  let nf := es.length - nd
  let showNames := nd > 0 || nf != 1
  let mut cs : List Column := ms.map fun m => { method := m }
  let mut total := 0
  let mut out := if brief then "" else header ms
  for e in es do
    let a := if e.isDir then #[] else e.data.toArray
    let name := pathForHash e
    let path := if !brief && showNames then some (utf16LE name) else none
    let pairs := cs.map fun c => c.step e.isDir a (!brief) path
    let size := if e.isDir then "" else toString a.size
    out := out ++ line (pairs.map Prod.fst) size (if e.isDir then name ++ "/" else name)
    cs := pairs.map Prod.snd
    total := total + a.size
  if brief then return out
  let fileCarry := nf != 1
  let nameCarry := es.length != 1
  out := out ++ ruler ms ++ line (cs.map fun c => c.method.hex c.dataSum fileCarry) (toString total) "" ++ "\n"
  if nd != 0 then out := out ++ "Folders: " ++ toString nd ++ "\n"
  if nf != 1 || nd != 0 then out := out ++ "Files: " ++ toString nf ++ "\n"
  out := out ++ "Size: " ++ toString total ++ "\n\n"
  let reports := cs.map fun c => summary c fileCarry nameCarry showNames
  return out ++ String.intercalate "\n\n" reports ++ "\n\nEverything is Ok\n"

-- The digest source is the actual bytes in Entry.data. Paths, switches and
-- row order come from the caller; this module does no file or stream I/O.
def render (es : List Entry) (o : Options) : Except String String :=
  let ss := switches o
  let pre := preamble es o
  match selectMethods ss with
  | none => .error (pre ++ systemError)
  | some ms =>
    let xs := match stdinName? ss with
      | none => es
      | some label => match es with
        | [] => [{ name := label }]
        | _ => es.map fun e => { e with name := label, isDir := false }
    .ok (pre ++ table xs ms (briefMode ss))

end Seven.Hash
