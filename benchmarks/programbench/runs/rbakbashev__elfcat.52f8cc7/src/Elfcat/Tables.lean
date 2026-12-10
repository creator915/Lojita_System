import Elfcat.Types
namespace Elfcat.Tables

open Elfcat.Types

private def boundedSlice (b : ByteArray) (off len : Nat) : ByteArray :=
  let start := min off b.size
  b.extract start (min (start + len) b.size)

private def cStringEnd (b : ByteArray) (start stop : Nat) : Nat := Id.run do
  let stop := min stop b.size
  for i in [start:stop] do
    if b[i]? == some 0 then return i
  return stop

private def typeName (names : List (Nat × String)) (n : Nat) : String :=
  match names.find? (fun p => p.1 == n) with
  | some (_, name) => name
  | none => "Unknown: " ++ toString n

private def phType := typeName [
  (0, "NULL"),
  (1, "LOAD"),
  (2, "DYNAMIC"),
  (3, "INTERP"),
  (4, "NOTE"),
  (5, "SHLIB"),
  (6, "PHDR"),
  (7, "TLS"),
  (0x60000000, "LOOS"),
  (0x6fffffff, "HIOS"),
  (0x6474e550, "GNU_EH_FRAME (OS-specific)"),
  (0x6474e551, "GNU_STACK (OS-specific)"),
  (0x6474e552, "GNU_RELRO (OS-specific)"),
  (0x70000000, "LOPROC"),
  (0x7fffffff, "HIPROC")]

private def shType := typeName [
  (0, "NULL"),
  (1, "PROGBITS"),
  (2, "SYMTAB"),
  (3, "STRTAB"),
  (4, "RELA"),
  (5, "HASH"),
  (6, "DYNAMIC"),
  (7, "NOTE"),
  (8, "NOBITS"),
  (9, "REL"),
  (10, "SHLIB"),
  (11, "DYNSYM"),
  (14, "INIT_ARRAY"),
  (15, "FINI_ARRAY"),
  (0x60000000, "LOOS"),
  (0x6ffffff6, "GNU_HASH (OS-specific)"),
  (0x6ffffffe, "VER_NEED (OS-specific)"),
  (0x6fffffff, "HIOS"),
  (0x70000000, "LOPROC"),
  (0x7fffffff, "HIPROC")]

private def letters (n : Nat) (bits : List (Nat × String)) : String :=
  bits.foldl (fun acc p => if n.testBit p.1 then acc ++ p.2 else acc) ""

private def phFlags (n : Nat) : String :=
  letters n [(2, "R"), (1, "W"), (0, "X")]

private def shFlags (n : Nat) : String :=
  let s := letters n [(0, "W"), (1, "A"), (2, "X")]
  if s.isEmpty then "0" else s

private def number (title body : String) : String :=
  "<span class='number' title='" ++ title ++ "'>" ++ body ++ "</span>"

private def hexNumber (n : Nat) : String := number (toString n) (hex0 n)
private def sizeNumber (n : Nat) : String :=
  number (hex0 n) (toString n ++ (if n < 1024 then "" else " (" ++ humanSize n ++ ")"))

private def decNumber (n : Nat) : String := number (hex0 n) (toString n)

-- Labels/kinds are literals. Callers supply either escaped cell data or generated markup.
private def row (label valueHtml : String) : String :=
  "            <tr> <td>" ++ label ++ ":</td> <td>" ++ valueHtml ++ "</td> </tr>\n"

private def spacer := "            <tr><td><br></td></tr>\n"

private def box (kind : String) (i : Nat) (body : String) : String :=
  "          <table class='conceal itable' id='info_" ++ kind ++ toString i ++ "'>\n" ++
  "          <th colspan='2' class='" ++ kind ++ "_itable'></th>\n" ++
  body ++ "          </table>\n"

-- A binary field, unlike a C string, displays even its terminating zero.
private def byteHtml (bs : ByteArray) : String := Id.run do
  let mut s := ""
  for b in bs.data do
    let n := b.toNat
    if 32 < n ∧ n < 127 then
      s := s ++ literalText (String.singleton (Char.ofNat n))
    else
      s := s ++ "<b>" ++ hexByte b ++ "</b> "
  return s

private def textHtml (bs : ByteArray) : String :=
  literalText ((String.fromUTF8? bs).getD "")

private def cStringHtml (b : ByteArray) (off : Nat) : String :=
  let start := min off b.size
  textHtml (b.extract start (cStringEnd b start b.size))

private def nameTable (e : Elf) : ByteArray :=
  let i := e.h.shstrndx
  if i == 0 then ByteArray.empty else
    match e.sh[i]? with
    | none => ByteArray.empty
    | some s => boundedSlice e.bytes s.offset s.size

private def phdr (i : Nat) (p : Phdr) : String :=
  box "phdr" i <|
    row "Type" (phType p.typ) ++ row "Flags" (phFlags p.flags) ++
    row "Offset in file" (hexNumber p.offset) ++ row "Size in file" (sizeNumber p.filesz) ++
    row "Vaddr in memory" (hexNumber p.vaddr) ++ row "Size in memory" (sizeNumber p.memsz) ++
    row "Alignment" (hexNumber p.align)

private def shdr (names : ByteArray) (i : Nat) (s : Shdr) : String :=
  box "shdr" i <|
    row "Index" (toString i) ++ row "Name" (cStringHtml names s.name) ++
    row "Type" (shType s.typ) ++ row "Flags" (shFlags s.flags) ++
    row "Vaddr in memory" (hexNumber s.addr) ++ row "Offset in file" (hexNumber s.offset) ++
    row "Size in file" (sizeNumber s.size) ++ row "Linked section" (toString s.link) ++
    row "Extra info" (decNumber s.info) ++ row "Alignment" (hexNumber s.addralign) ++
    row "Size of entries" (sizeNumber s.entsize)

private def noteRows (n : Note) : String :=
  let name := byteHtml (n.name.extract 0 (n.name.size-1))
  row "Name" name ++ row "Type" (hex0 n.typ) ++
    (if n.typ == 3 then
      row "Build ID" (n.desc.data.foldl (fun acc b => acc ++ hexByte b) "")
    else row "Desc" (byteHtml n.desc))

private def notesHtml (notes : Array Note) : String := Id.run do
  let mut s := spacer
  for hi : i in [:notes.size] do
    if i != 0 then s := s ++ "            <tr> <td><br></td> </tr>\n"
    s := s ++ noteRows notes[i]
  return s

private def segment (e : Elf) (i : Nat) (p : Phdr) : String :=
  let extra := match p.typ with
    | 3 => spacer ++ row "Interpreter" (byteHtml (boundedSlice e.bytes p.offset (p.filesz-1)))
    | 4 => notesHtml e.notes
    | _ => ""
  box "segment" i <|
    row "Type" (phType p.typ) ++ row "Size in file" (sizeNumber p.filesz) ++
    row "Size in memory" (sizeNumber p.memsz) ++ extra

private def strtabRows (b : ByteArray) : String := Id.run do
  let line := fun (i j : Nat) => "                  " ++ textHtml (b.extract i j) ++ "\n"
  let mut s := spacer ++ "            <tr>\n              <td></td>\n" ++
    "              <td>\n                <div>\n"
  let mut start := 0
  for i in [:b.size] do
    if b[i]? == some 0 then
      if start < i then
        let stop := if start == 0 then min 1 i else i
        let part := b.extract start stop
        if (String.fromUTF8? part).isSome then s := s ++ line start stop
      start := i + 1
  return s ++ "                </div>\n              </td>\n            </tr>\n"

private def sectionBox (e : Elf) (i : Nat) (s : Shdr) : String :=
  let extra := match s.typ with
    | 3 => strtabRows (boundedSlice e.bytes s.offset s.size)
    | _ => ""
  box "section" i <| row "Type" (shType s.typ) ++ row "Size" (sizeNumber s.size) ++ extra

private def boxes (entries : Array α) (emit : Nat → α → String) : String := Id.run do
  let mut i := 0
  let mut s := ""
  for entry in entries do
    s := s ++ emit i entry
    i := i + 1
  return s

def tables (e : Elf) : String :=
  "    <table id='sticky_table' cellspacing='0'>\n      <tr>\n        <td id='desc'></td>\n" ++
  "        <td class='infotables'>\n" ++ boxes e.ph phdr ++ boxes e.sh (shdr (nameTable e)) ++
  "        </td>\n        <td class='infotables'>\n" ++
  boxes e.ph (segment e) ++ boxes e.sh (sectionBox e) ++
  "        </td>\n      </tr>\n    </table>\n"

end Elfcat.Tables
