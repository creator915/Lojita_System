import LojitaCtx.Posix.Types
import Tiny.Types
namespace Tiny.Archive
open Tiny.Types LojitaCtx.Posix

def magic : Bytes := bytes "!<arch>\n"

def usage : Result := {
  err := "usage: tcc -ar [crstvx] lib [files]\ncreate library ([abdiopN] not supported).\n"
  rc := 1
}

def arError (msg : String) (out : String := "") : Result :=
  { out, err := "tcc: ar: " ++ msg ++ "\n", rc := 2 }

-- Reader. Each fixed header occupies 60 bytes including the final grave and LF.
-- The payload length excludes the single alignment byte after an odd member.
def field (bs : Bytes) : String :=
  (str (bs.takeWhile (· != 0))).trimAsciiEnd.toString

def shortName (s : String) : String :=
  if s.endsWith "/" then (s.dropEnd 1).toString else s

def isMeta (s : String) : Bool :=
  s == "" || s == "/" || s == "/SYM64/" || s == "__.SYMDEF" ||
  s == "__.SYMDEF SORTED" || s == "__.SYMDEF_64" || s == "__.SYMDEF_64 SORTED"

def decodeMember (table : Bytes) (name : String) (data : Bytes) : String × Bytes :=
  if name.startsWith "#1/" then
    -- BSD inline name: counted in the recorded payload size.
    let n := (name.drop 3).toString.toNat?.getD 0
    (field (data.take n), data.drop n)
  else if name.startsWith "/" then
    -- GNU name-table offset, in bytes (not Unicode code points).
    match (name.drop 1).toString.toNat? with
    | some n => (shortName (field ((table.drop n).takeWhile (· != 10))), data)
    | none => (name, data)
  else
    (shortName name, data)

def readMembers (table bs : Bytes) (acc : Inputs) : Nat → Inputs
  | 0 => acc.reverse
  | fuel + 1 =>
    let h := bs.take 60
    if h.drop 58 != [96, 10] then acc.reverse else
    match (trim (field ((h.drop 48).take 10))).toNat? with
    | none => acc.reverse
    | some n =>
      let tail := bs.drop 60
      let payload := tail.take n
      if payload.length != n then acc.reverse else
      let rest := tail.drop (n + n % 2)
      let raw := field (h.take 16)
      if raw == "//" then readMembers payload rest acc fuel else
      let item := decodeMember table raw payload
      readMembers table rest (if isMeta item.1 then acc else item :: acc) fuel

-- The same projection is useful when reading libraries as linker inputs.
def members? (archive : Bytes) : Option Inputs :=
  if archive.take 8 == magic then
    some (readMembers [] (archive.drop 8) [] (archive.length / 60))
  else none

-- Restrict extraction to a single relative filename. In particular, an
-- extended name must not be able to point outside the working directory.
def safeName (s : String) : Bool :=
  s != "" && s != "." && s != ".." && !s.contains '/' && !s.contains '\\' &&
  !s.contains ':' && !s.contains (Char.ofNat 0)

def readArchive (lib : String) (wanted : List String) (inputs : Inputs)
    (listOnly verbose : Bool) : Result := Id.run do
  let some (_, archive) := inputs.find? (fun p => p.1 == lib)
    | return arError ("can't open file " ++ lib)
  let some members := members? archive
    | return arError ("not an ar archive " ++ lib)
  let mut out := ""
  let mut files : List ProductFile := []
  for (name, data) in members do
    if wanted.isEmpty || wanted.contains name then
      if listOnly then
        out := out ++ name ++ "\n"
      else if safeName name then
        if verbose then out := out ++ "x - " ++ name ++ "\n"
        files := { name, data } :: files
  return { out, files := files.reverse }

-- Read little-endian fields of native ELF64 objects. ByteArray gives indexed
-- access even when the section table follows all the actual section contents.
def word (b : ByteArray) (pos : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (b[pos]?.getD 0).toNat + 256 * word b (pos + 1) n

def symbolName (b : ByteArray) (start stop : Nat) : Bytes := Id.run do
  let mut chars := []
  for i in [start:stop] do
    let c := b[i]?.getD 0
    if c == 0 then return chars.reverse
    chars := c :: chars
  return []

-- SHT_SYMTAB.sh_link selects the corresponding string table. Only defined
-- externally visible names belong in the ar symbol-to-member offset map.
def definedNames (b : ByteArray) (shoff step count symtab : Nat) : List Bytes := Id.run do
  let link := word b (symtab + 40) 4
  if link >= count then return []
  let strings := shoff + step * link
  let strStart := word b (strings + 24) 8
  let strEnd := strStart + word b (strings + 32) 8
  let start := word b (symtab + 24) 8
  let len := word b (symtab + 32) 8
  let size := word b (symtab + 56) 8
  if size < 24 || start + len > b.size || strEnd > b.size then return []
  let mut acc := []
  for i in [0:len / size] do
    let p := start + size * i
    let binding := word b (p + 4) 1 / 16
    if (binding == 1 || binding == 2) && word b (p + 6) 2 != 0 then
      let name := symbolName b (strStart + word b p 4) strEnd
      if !name.isEmpty then acc := name :: acc
  return acc.reverse

def objectSymbols? (data : Bytes) : Option (List Bytes) := Id.run do
  if data.take 5 != [127, 69, 76, 70, 2] then return none
  let b := data.toByteArray
  if b.size < 64 then return none
  let shoff := word b 40 8
  let step := word b 58 2
  let count := word b 60 2
  if step < 64 || shoff + count * step > b.size then return some []
  let mut tables := []
  for i in [0:count] do
    let pos := shoff + i * step
    if word b (pos + 4) 4 == 2 then
      tables := definedNames b shoff step count pos :: tables
  return some tables.reverse.flatten

structure Member where
  tag : Bytes
  data : Bytes
  symbols : List Bytes

def padField (v : Bytes) (width : Nat) : Bytes :=
  v.take width ++ List.replicate (width - v.length) 32

def header (tag : Bytes) (size : Nat) (special : Bool := false) : Bytes :=
  padField tag 16 ++ bytes "0           0     0     " ++
  bytes (if special then "0       " else "100644  ") ++
  padField (bytes (toString size)) 10 ++ [96, 10]

def evenBytes (v : Bytes) (pad : UInt8) : Bytes :=
  if v.length % 2 == 0 then v else v ++ [pad]

-- The ar index uses network byte order, unlike the object files it describes.
def be32 (n : Nat) : Bytes :=
  [UInt8.ofNat (n / 16777216), UInt8.ofNat (n / 65536), UInt8.ofNat (n / 256), UInt8.ofNat n]

def encode (members : List Member) (table : Bytes) : Bytes := Id.run do
  let syms := members.flatMap Member.symbols
  let names := evenBytes (syms.flatMap fun s => s ++ [0]) 0
  let symSize := 4 + 4 * syms.length + names.length
  let tableData := evenBytes table 10
  let longNames := if tableData.isEmpty then [] else
    padField (bytes "//") 48 ++ padField (bytes (toString tableData.length)) 10 ++ [96, 10] ++ tableData
  let mut pos := 8 + (if syms.isEmpty then 0 else 60 + symSize) + longNames.length
  let mut offsets := []
  let mut pieces := []
  for m in members do
    let size := m.data.length
    for _ in m.symbols do offsets := be32 pos :: offsets
    pieces := m.data :: header m.tag size :: pieces
    if size % 2 != 0 then pieces := [10] :: pieces
    pos := pos + 60 + size + size % 2
  let index := if syms.isEmpty then [] else
    header [47] symSize true ++ be32 syms.length ++ offsets.reverse.flatten ++ names
  return magic ++ index ++ longNames ++ pieces.reverse.flatten

def createArchive (lib : String) (paths : List String) (inputs : Inputs)
    (verbose : Bool) : Result := Id.run do
  let mut out := ""
  let mut members := []
  let mut table := []
  let mut offset := 0
  for path in paths do
    if verbose then out := out ++ "a - " ++ path ++ "\n"
    let some (_, data) := inputs.find? (fun p => p.1 == path)
      | return arError ("can't open file " ++ path ++ " ") out
    let some symbols := objectSymbols? data
      | return arError ("Unsupported Elf Class: " ++ path) out
    let name := bytes (baseName path)
    let mut tag := name ++ [47]
    if name.length > 15 then
      tag := bytes ("/" ++ toString offset)
      table := (name ++ [47, 10]) :: table
      offset := offset + name.length + 2
    members := { tag, data, symbols : Member } :: members
  let archive := encode members.reverse table.reverse.flatten
  return { out, files := [{ name := lib, data := archive }] }

-- The option word can be dashed or bare. An archive path such as lib.a
-- can also come first, in which case the default action is creation.
def dispatch (inputs : Inputs) (opts : String) : List String → Result
  | [] => usage
  | a :: tail =>
    if a.startsWith "-" || (opts.isEmpty && !a.contains '.' && !a.contains '/') then
      let flags := if a.startsWith "-" then (a.drop 1).toString else a
      if flags.isEmpty || flags.toList.any (fun c => "abdiopN".contains c) then usage
      else dispatch inputs (opts ++ flags) tail
    else if opts.contains 't' || opts.contains 'x' then
      readArchive a tail inputs (opts.contains 't') (opts.contains 'v')
    else
      createArchive a tail inputs (opts.contains 'v')

def run (args : List String) (inputs : Inputs) : Result :=
  dispatch inputs "" args

end Tiny.Archive

