import Elfcat.Types
namespace Elfcat.Parser
open Elfcat.Types

-- All numeric reads are total; we validate the enclosing record before decoding it.
inductive Failure where
  | format (detail : String)
  | bounds (site message : String)
  deriving Inhabited

def Failure.code : Failure → UInt32
  | .format _ => 1
  | .bounds _ _ => 101

-- Preserve the CLI diagnostic for a rejected range, without making an out-of-range read.
def Failure.message (pid : Nat) : Failure → String
  | .format detail => "Failed to parse ELF: " ++ detail ++ "\n"
  | .bounds site detail =>
    "\nthread 'main' (" ++ toString pid ++ ") panicked at " ++ site ++ ":\n" ++ detail ++
      "\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n"

def readHeader (b : ByteArray) : Except Failure Header := do
  if b.size < 16 then throw (.format "file is smaller than ELF header's e_ident")
  if b[0]? != some 127 || b[1]? != some 69 || b[2]? != some 76 || b[3]? != some 70 then
    throw (.format "mismatched magic: not an ELF file")
  let cls := byteAt b 4
  let data := byteAt b 5
  if cls != 1 && cls != 2 then throw (.format ("Unknown bitness: " ++ toString cls))
  if data != 1 && data != 2 then throw (.format ("Unknown endianness: " ++ toString data))
  let wide := cls == 2
  let big := data == 2
  let w := if wide then 8 else 4
  if b.size < 40+3*w then throw (.format "file is smaller than ELF file header")
  let r := fun i n => uintAt b i n big
  let u := 24+3*w
  return {
    wide, big, identVersion := byteAt b 6, abi := byteAt b 7, abiVersion := byteAt b 8
    typ := r 16 2, machine := r 18 2, version := r 20 4, entry := r 24 w
    phoff := r (24+w) w, shoff := r (24+2*w) w, flags := r u 4
    ehsize := r (u+4) 2, phentsize := r (u+6) 2, phnum := r (u+8) 2
    shentsize := r (u+10) 2, shnum := r (u+12) 2, shstrndx := r (u+14) 2
  }

def readPh (b : ByteArray) (h : Header) (i : Nat) : Phdr :=
  let r := fun di n => uintAt b (i+di) n h.big
  if h.wide then
    {typ := r 0 4, flags := r 4 4, offset := r 8 8, vaddr := r 16 8, paddr := r 24 8
     filesz := r 32 8, memsz := r 40 8, align := r 48 8}
  else
    {typ := r 0 4, offset := r 4 4, vaddr := r 8 4, paddr := r 12 4
     filesz := r 16 4, memsz := r 20 4, flags := r 24 4, align := r 28 4}

def readSh (b : ByteArray) (h : Header) (i : Nat) : Shdr :=
  let r := fun di n => uintAt b (i+di) n h.big
  let w := if h.wide then 8 else 4
  let u := 8+4*w
  {name := r 0 4, typ := r 4 4, flags := r 8 w, addr := r (8+w) w
   offset := r (8+2*w) w, size := r (8+3*w) w, link := r u 4, info := r (u+4) 4
   addralign := r (u+8) w, entsize := r (u+8+w) w}

def align4 (n : Nat) : Nat := (n+3)/4*4

def readNotes (b : ByteArray) (big : Bool) (p : Phdr) (init : Array Note) : Array Note := Id.run do
  let stop := min b.size (p.offset + p.filesz)
  let mut pos := p.offset
  let mut notes := init
  for _ in [:((stop-pos)/12)] do
    if pos+12 > stop then break
    let namesz := uintAt b pos 4 big
    let descsz := uintAt b (pos+4) 4 big
    let kind := uintAt b (pos+8) 4 big
    let namePos := pos+12
    let descPos := namePos + align4 namesz
    if descPos+descsz > stop then break
    let next := min stop (descPos + align4 descsz)
    notes := notes.push ⟨pos, next-pos, b.extract namePos (namePos+namesz), kind,
                          b.extract descPos (descPos+descsz)⟩
    pos := next
  return notes

def checkSlice (limit stop : Nat) (site : String) : Except Failure Unit :=
  if stop > limit then
    .error (.bounds site s!"range end index {stop} out of range for slice of length {limit}")
  else .ok ()

def checkMark (limit off len : Nat) : Except Failure Unit :=
  if len != 0 && off + len > limit then
    let idx := if off >= limit then off else off+len-1
    let site := if off >= limit then "src/elf/parser.rs:116:18" else "src/elf/parser.rs:117:18"
    .error (.bounds site s!"index out of bounds: the len is {limit} but the index is {idx}")
  else .ok ()

-- The slice guard used before each table record guarantees every field byte
-- of that record is in the original file.
theorem checkedRecord_index {limit off width i : Nat} {site : String}
    (ok : checkSlice limit (off + width) site = .ok ()) (field : i < width) :
    off + i < limit := by
  by_cases h : off + width > limit
  · simp [checkSlice, h] at ok
  · omega

theorem checkedMark_end {limit off len : Nat} (nonempty : len ≠ 0)
    (ok : checkMark limit off len = .ok ()) : off + len ≤ limit := by
  by_cases h : off + len > limit
  · simp [checkMark, nonempty, h] at ok
  · omega

def parse (b : ByteArray) : Except Failure Elf := do
  let h ← readHeader b
  if h.ehsize == 0 then
    throw (.bounds "src/elf/parser.rs:117:18" s!"index out of bounds: the len is {b.size} but the index is {(2^64 - 1 : Nat)}")
  checkMark b.size 0 h.ehsize
  let pw := if h.wide then 56 else 32
  let sw := if h.wide then 64 else 40
  let mut ph := #[]
  let mut sh := #[]
  let mut notes := #[]
  for i in [:h.phnum] do
    let off := h.phoff + i*pw
    checkSlice b.size (off+pw) "src/elf/elfxx.rs:174:46"
    let p := readPh b h off
    if p.offset != 0 then checkMark b.size p.offset p.filesz
    if p.typ == 4 then notes := readNotes b h.big p notes
    ph := ph.push p
  for i in [:h.shnum] do
    let off := h.shoff + i*sw
    checkSlice b.size (off+sw) "src/elf/elfxx.rs:227:46"
    let s := readSh b h off
    if s.typ != 8 && s.size != 0 && s.offset != 0 then checkMark b.size s.offset s.size
    sh := sh.push s
  return {bytes := b, h, ph, sh, notes}

end Elfcat.Parser
