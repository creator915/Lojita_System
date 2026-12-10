import Elfcat.Types
namespace Elfcat.Parser

open Elfcat.Types

private def readHeader (b : ByteArray) (cls enc w : Nat) : Header :=
  let u := uintAt b (enc == 1)
  let f := 24 + 3 * w
  { cls := cls, encoding := enc, identVersion := byteAt b 6
    osabi := byteAt b 7, abiVersion := byteAt b 8
    fileType := u 16 2, machine := u 18 2, version := u 20 4
    entry := u 24 w, phoff := u (24 + w) w, shoff := u (24 + 2*w) w
    flags := u f 4, ehsize := u (f+4) 2
    phentsize := u (f+6) 2, phnum := u (f+8) 2
    shentsize := u (f+10) 2, shnum := u (f+12) 2, shstrndx := u (f+14) 2 }

private def readSegment (b : ByteArray) (le : Bool) (w pos i : Nat) : Segment :=
  let u := fun d => uintAt b le (pos + d)
  { index := i, headerOffset := pos, pType := u 0 4
    flags := u (if w == 4 then 24 else 4) 4
    offset := u w w, vaddr := u (2*w) w, paddr := u (3*w) w
    filesz := u (4*w) w, memsz := u (5*w) w, align := u (8+5*w) w }

private def readSection (b : ByteArray) (le : Bool) (w pos i : Nat) : Section :=
  let u := fun d => uintAt b le (pos + d)
  { index := i, headerOffset := pos, nameOffset := u 0 4, name := ""
    shType := u 4 4, flags := u 8 w, addr := u (8+w) w
    offset := u (8+2*w) w, size := u (8+3*w) w
    link := u (8+4*w) 4, info := u (12+4*w) 4
    addralign := u (16+4*w) w, entsize := u (16+5*w) w }

/-- Bound the full table before starting its loop, including any padding in
    each entry's declared stride. All offset arithmetic here is on Nat. -/
private def checkTable (kind : String) (limit pos stride count minStride : Nat) :
    Except String Unit := do
  if count == 0 then return ()
  if pos == 0 then throw (kind ++ " header table has zero offset")
  if stride < minStride then throw (kind ++ " header entry is too small")
  if pos + count * stride > limit then throw (kind ++ " header table exceeds file size")

private def decodeName (value : ByteArray) : String :=
  match String.fromUTF8? value with
  | some s => s
  | none => Id.run do
    let mut s := ""
    for i in [:value.size] do
      let c := byteAt value i
      if c == 92 then s := s ++ "\\\\"
      else if 32 <= c && c < 127 then s := s.push (Char.ofNat c)
      else s := s ++ "\\x" ++ hexPad 2 c
    return s

/-- Only look inside the validated section-name table, never beyond its end.
    Missing and unterminated names are left empty; non-UTF-8 bytes remain
    inspectable as hex escapes. -/
private def nameAt (b : ByteArray) (table : Section) (idx : Nat) : String := Id.run do
  if idx == 0 || idx >= table.size then return ""
  let start := table.offset + idx
  for p in [start:table.offset + table.size] do
    if byteAt b p == 0 then
      return decodeName (b.extract start p)
  return ""

def parse (b : ByteArray) : Except String ElfFile := do
  if b.size < 16 then throw "file is smaller than ELF header's e_ident"
  unless byteAt b 0 == 0x7f && byteAt b 1 == 0x45 &&
      byteAt b 2 == 0x4c && byteAt b 3 == 0x46 do
    throw "mismatched magic: not an ELF file"
  let cls := byteAt b 4
  let w ← match cls with
    | 1 => pure 4
    | 2 => pure 8
    | _ => throw ("Unknown bitness: " ++ toString cls)
  let enc := byteAt b 5
  unless enc == 1 || enc == 2 do throw ("Unknown endianness: " ++ toString enc)
  if b.size < 40 + 3*w then throw "file is smaller than ELF file header"
  let le := enc == 1
  let h := readHeader b cls enc w
  if h.ehsize < 40 + 3*w then throw "invalid ELF file header size"
  if h.ehsize > b.size then throw "file is smaller than ELF file header"
  let phMin := 8 + 6*w
  let shMin := 16 + 6*w

  -- In the extended numbering scheme, section zero supplies the real table
  -- sizes/indices. Preserve the original encoded fields in the public header.
  let mut phnum := h.phnum
  let mut shnum := h.shnum
  let mut stridx := h.shstrndx
  if (shnum == 0 && h.shoff != 0) || phnum == 0xffff || stridx == 0xffff then
    checkTable "section" b.size h.shoff h.shentsize 1 shMin
    let zero := readSection b le w h.shoff 0
    if shnum == 0 then shnum := zero.size
    if phnum == 0xffff then phnum := zero.info
    if stridx == 0xffff then stridx := zero.link

  checkTable "program" b.size h.phoff h.phentsize phnum phMin
  checkTable "section" b.size h.shoff h.shentsize shnum shMin
  let mut segments := #[]
  for i in [:phnum] do
    let p := readSegment b le w (h.phoff + i * h.phentsize) i
    if p.pType != 0 && p.filesz != 0 && p.offset + p.filesz > b.size then
      throw "segment data exceeds file size"
    segments := segments.push p
  let mut sections := #[]
  for i in [:shnum] do
    let s := readSection b le w (h.shoff + i * h.shentsize) i
    -- SHT_NULL and SHT_NOBITS do not designate any bytes in the file.
    if s.shType != 0 && s.shType != 8 && s.size != 0 && s.offset + s.size > b.size then
      throw "section data exceeds file size"
    sections := sections.push s
  if stridx != 0 then
    if let some table := sections[stridx]? then
      if table.shType == 3 && !table.flags.testBit 11 then
        sections := sections.map fun s => { s with name := nameAt b table s.nameOffset }
  return { data := b, header := h, segments := segments, sections := sections }

end Elfcat.Parser
