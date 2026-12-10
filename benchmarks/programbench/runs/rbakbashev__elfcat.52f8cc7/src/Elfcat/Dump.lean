import Elfcat.Types
namespace Elfcat.Dump

open Elfcat.Types

/-- Start inclusive, end exclusive; both ends are in the file. -/
private structure Mark where
  first : Nat
  last : Nat
  opening : String
  deriving BEq, Inhabited

private abbrev Layout := List (String × Nat)

private def addMark (ms : Array Mark) (limit start size : Nat) (cls : String) : Array Mark :=
  let stop := min limit (start + size)
  if start < stop then ms.push ⟨start, stop, "<span class='" ++ cls ++ "'>"⟩ else ms

private def addFields (ms : Array Mark) (limit start : Nat) (layout : Layout) : Array Mark := Id.run do
  let mut pos := start
  let mut acc := ms
  for (cls, size) in layout do
    acc := addMark acc limit pos size cls
    pos := pos + size
  return acc

private def addRecord (ms : Array Mark) (limit start size : Nat) (cls : String) (layout : Layout) :
    Array Mark :=
  let stop := min limit (start + size)
  if start < stop then addFields (addMark ms stop start size cls) stop start layout else ms

private def identLayout : Layout :=
  [("magic", 4), ("class", 1), ("data", 1), ("ver", 1), ("abi", 1), ("abi_ver", 1), ("pad", 7)]

private def ehLayout (w : Nat) : Layout :=
  [("e_type", 2), ("e_machine", 2), ("e_version", 4), ("e_entry", w),
   ("e_phoff", w), ("e_shoff", w), ("e_flags", 4), ("e_ehsize", 2),
   ("e_phentsize", 2), ("e_phnum", 2), ("e_shentsize", 2), ("e_shnum", 2), ("e_shstrndx", 2)]

private def phLayout (wide : Bool) : Layout :=
  let w := if wide then 8 else 4
  let body := [("p_offset", w), ("p_vaddr", w), ("p_paddr", w), ("p_filesz", w), ("p_memsz", w)]
  if wide then [("p_type", 4), ("p_flags", 4)] ++ body ++ [("p_align", w)]
  else [("p_type", 4)] ++ body ++ [("p_flags", 4), ("p_align", w)]

private def shLayout (w : Nat) : Layout :=
  [("sh_name", 4), ("sh_type", 4), ("sh_flags", w), ("sh_addr", w), ("sh_offset", w),
   ("sh_size", w), ("sh_link", 4), ("sh_info", 4), ("sh_addralign", w), ("sh_entsize", w)]

private def indexClass (stem : String) (i : Nat) (classes : String) : String :=
  "bin_" ++ stem ++ toString i ++ " " ++ classes

private def marks (e : Elf) : List Mark := Id.run do
  let h := e.h
  let n := e.bytes.size
  let w := if h.wide then 8 else 4
  let mut ms := addMark #[] n 0 h.ehsize "ehdr"
  ms := addFields ms n 16 (ehLayout w)
  let phFields := phLayout h.wide
  let pw := if h.wide then 56 else 32
  for hi : i in [:e.ph.size] do
    let p := e.ph[i]
    if p.offset != 0 then
      ms := addMark ms n p.offset p.filesz (indexClass "segment" i "segment")
    ms := addRecord ms n (h.phoff + i*pw) pw (indexClass "phdr" i "phdr") phFields
  let shFields := shLayout w
  let sw := if h.wide then 64 else 40
  for hi : i in [:e.sh.size] do
    let s := e.sh[i]
    if s.offset != 0 && s.typ != 8 then
      ms := addMark ms n s.offset s.size (indexClass "section" i "section hover")
    ms := addRecord ms n (h.shoff + i*sw) sw (indexClass "shdr" i "shdr") shFields
  for note in e.notes do
    ms := addMark ms n note.offset note.size "segment_subrange hover"
  return (addRecord ms n 0 16 "ident" identLayout).toList

private def graphic (b : UInt8) : Bool := 32 < b.toNat && b.toNat < 127

/-- The reference ASCII gutter uses a dot for space and the named apostrophe entity. -/
private def putAscii (s : String) (b : UInt8) : String :=
  match b.toNat with
  | 34 => s ++ "&quot;"
  | 38 => s ++ "&amp;"
  | 39 => s ++ "&apos;"
  | 60 => s ++ "&lt;"
  | 62 => s ++ "&gt;"
  | n => s.push (if graphic b then Char.ofNat n else '.')

private def byteStrings : Array String :=
  (List.range 256).toArray.map fun n => hexByte n.toUInt8

private def putByte (s : String) (i : Nat) (b : UInt8) : String :=
  if 0 < i && i < 4 && graphic b then putAscii (s ++ "&nbsp;") b
  else s ++ byteStrings[b.toNat]?.getD ""

private def offsets (n : Nat) : String := Id.run do
  let mut s := ""
  for row in [:n / 16] do
    s := (s ++ hex (16*row)).push '\n'
  if n % 16 != 0 then s := s ++ hex (n - n % 16)
  return s

private def ascii (bs : ByteArray) : String := Id.run do
  let mut s := ""
  for hi : i in [:bs.size] do
    s := putAscii s bs[i]
    if i % 16 == 15 then s := s.push '\n'
  return s

-- Opening and closing tags are independently keyed by byte boundaries. Same-start
-- marks preserve their ELF traversal order. A byte separator itself is not in a
-- range ending before it or a range beginning after it.
private def bytes (e : Elf) : String := Id.run do
  let ms := marks e
  let mut opens := ms.mergeSort fun x y => x.first ≤ y.first
  let mut ends := (ms.map Mark.last).mergeSort
  let mut first := (opens.head?.map Mark.first).getD e.bytes.size
  let mut stop := ends.head?.getD (e.bytes.size+1)
  let mut s := ""
  for hi : i in [:e.bytes.size] do
    if i != 0 then s := s.push (if i%16 == 0 then '\n' else ' ')
    if i == first then
      let atStart := fun (m : Mark) => m.first == i
      s := (opens.takeWhile atStart).foldl (fun out m => out ++ m.opening) s
      opens := opens.dropWhile atStart
      first := (opens.head?.map Mark.first).getD e.bytes.size
    s := putByte s i e.bytes[i]
    if i+1 == stop then
      let atStop := fun t => t == stop
      s := (ends.takeWhile atStop).foldl (fun out _ => out ++ "</span>") s
      ends := ends.dropWhile atStop
      stop := ends.head?.getD (e.bytes.size+1)
  return s

/-- Render the three dump columns; values and byte order come from the original bytes. -/
def dump (e : Elf) : String :=
  "    <div id='offsets'>" ++ offsets e.bytes.size ++ "</div>\n" ++
  "    <div id='bytes'>" ++ bytes e ++ "</div>\n" ++
  "    <div id='ascii'>" ++ ascii e.bytes ++ "</div>\n"

end Elfcat.Dump
