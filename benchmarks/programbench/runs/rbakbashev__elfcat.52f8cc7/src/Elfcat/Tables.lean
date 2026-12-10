import Elfcat.Types
namespace Elfcat.Tables

open Elfcat.Types

-- The only attribute values constructed from the ELF are decimal naturals.
-- A byte target must exist in the input; sizes in highlight attributes are
-- clipped, but the *declared* values in the tables are never changed.
private def rangeAttrs (limit pos len : Nat) : String :=
  let n := min len (limit - pos)
  if n == 0 then ""
  else " data-start=\"" ++ toString pos ++ "\" data-size=\"" ++ toString n ++ "\""

private def byteLink (limit pos len : Nat) (html : String) : String :=
  if pos < limit && len != 0 then
    "<a class=\"elf-byte-link\" href=\"#byte-" ++ toString pos ++ "\"" ++
    rangeAttrs limit pos len ++ ">" ++ html ++ "</a>"
  else html

private def entryLink (stem : String) (i : Nat) (html : String) : String :=
  "<a href=\"#" ++ stem ++ "-" ++ toString i ++ "\">" ++ html ++ "</a>"

private def labelled (n : Nat) (label : String) : String :=
  label ++ " (" ++ toString n ++ ", " ++ hex0x n ++ ")"

private def bytesLabel (n : Nat) : String := toString n ++ " B"

private def wordBytes (h : Header) : Nat := if h.cls == 2 then 8 else 4
private def knownLayout (h : Header) : Bool := h.cls == 1 || h.cls == 2
private def canDecode (h : Header) : Bool := knownLayout h && (h.encoding == 1 || h.encoding == 2)

-- Keep names readable even with control characters; bound previews *before*
-- escaping. All ordinary Unicode text (including multibyte names) is retained.
private def nameHtml (s : String) : String := Id.run do
  let mut out := ""
  let mut count := 0
  for c in s do
    if count == 128 then
      out := out ++ "…"
      break
    let n := c.toNat
    if n < 32 || (n >= 127 && n <= 159) || (n >= 8234 && n <= 8238) ||
        (n >= 8294 && n <= 8297) then
      out := out ++ "\\u{" ++ hex n ++ "}"
    else
      out := out.push c
    count := count + 1
  return escapeHtml out

private def className : Nat → String
  | 0 => "ELFCLASSNONE — unspecified"
  | 1 => "ELFCLASS32 — 32-bit"
  | 2 => "ELFCLASS64 — 64-bit"
  | _ => "Unknown class"

private def encodingName : Nat → String
  | 0 => "ELFDATANONE — unspecified"
  | 1 => "ELFDATA2LSB — little-endian"
  | 2 => "ELFDATA2MSB — big-endian"
  | _ => "Unknown encoding"

private def versionName : Nat → String
  | 0 => "EV_NONE — invalid"
  | 1 => "EV_CURRENT — current"
  | _ => "Unknown version"

private def abiName (machine : Nat) : Nat → String
  | 0 => "UNIX System V"
  | 1 => "HP-UX"
  | 2 => "NetBSD"
  | 3 => "GNU / Linux"
  | 4 => "GNU Hurd"
  | 6 => "Solaris"
  | 7 => "AIX"
  | 8 => "IRIX"
  | 9 => "FreeBSD"
  | 10 => "Tru64 UNIX"
  | 11 => "Novell Modesto"
  | 12 => "OpenBSD"
  | 13 => "OpenVMS"
  | 14 => "NonStop Kernel"
  | 15 => "AROS"
  | 16 => "FenixOS"
  | 17 => "CloudABI"
  | 18 => "OpenVOS"
  | 64 => if machine == 40 then "ARM EABI" else if machine == 224 then "AMD HSA" else "Processor-specific ABI"
  | 97 => if machine == 40 then "ARM" else "Processor-specific ABI"
  | 255 => "Standalone / embedded"
  | n => if n >= 64 then "Processor-specific ABI" else "Unknown OS/ABI"

private def fileTypeName : Nat → String
  | 0 => "ET_NONE — no file type"
  | 1 => "ET_REL — relocatable object"
  | 2 => "ET_EXEC — executable"
  | 3 => "ET_DYN — shared object or position-independent executable"
  | 4 => "ET_CORE — core file"
  | n => if 0xfe00 <= n && n <= 0xfeff then "OS-specific file type"
         else if 0xff00 <= n && n <= 0xffff then "Processor-specific file type"
         else "Unknown file type"

private def machineName : Nat → String
  | 0 => "EM_NONE — unspecified"
  | 1 => "EM_M32 — AT&amp;T WE 32100"
  | 2 => "EM_SPARC — SPARC"
  | 3 => "EM_386 — Intel 80386 (x86)"
  | 4 => "EM_68K — Motorola 68000"
  | 5 => "EM_88K — Motorola 88000"
  | 7 => "EM_860 — Intel 80860"
  | 8 => "EM_MIPS — MIPS"
  | 15 => "EM_PARISC — PA-RISC"
  | 18 => "EM_SPARC32PLUS — SPARC v8+"
  | 20 => "EM_PPC — PowerPC"
  | 21 => "EM_PPC64 — PowerPC64"
  | 22 => "EM_S390 — IBM S/390"
  | 40 => "EM_ARM — ARM"
  | 42 => "EM_SH — SuperH"
  | 43 => "EM_SPARCV9 — SPARC v9"
  | 46 => "EM_H8_300 — H8/300"
  | 50 => "EM_IA_64 — Intel Itanium"
  | 62 => "EM_X86_64 — AMD64 / x86-64"
  | 75 => "EM_VAX — VAX"
  | 83 => "EM_AVR — Atmel AVR"
  | 92 => "EM_OPENRISC — OpenRISC"
  | 94 => "EM_XTENSA — Xtensa"
  | 105 => "EM_MSP430 — MSP430"
  | 183 => "EM_AARCH64 — AArch64 (64-bit ARM)"
  | 190 => "EM_CUDA — NVIDIA CUDA"
  | 224 => "EM_AMDGPU — AMD GPU"
  | 243 => "EM_RISCV — RISC-V"
  | 247 => "EM_BPF — BPF"
  | 252 => "EM_CSKY — C-SKY"
  | 258 => "EM_LOONGARCH — LoongArch"
  | 0x9026 => "DEC Alpha"
  | _ => "Unknown machine"

private def extensionType (n : Nat) (kind : String) : String :=
  let label := if 0x60000000 <= n && n <= 0x6fffffff then "OS-specific"
    else if 0x70000000 <= n && n <= 0x7fffffff then "Processor-specific"
    else "Unknown"
  label ++ " " ++ kind ++ " type"

private def phTypeName (machine : Nat) : Nat → String
  | 0 => "PT_NULL — unused"
  | 1 => "PT_LOAD — loadable segment"
  | 2 => "PT_DYNAMIC — dynamic linking information"
  | 3 => "PT_INTERP — program interpreter"
  | 4 => "PT_NOTE — notes"
  | 5 => "PT_SHLIB — reserved"
  | 6 => "PT_PHDR — program header table"
  | 7 => "PT_TLS — thread-local storage template"
  | 0x6474e550 => "PT_GNU_EH_FRAME — exception frame header"
  | 0x6474e551 => "PT_GNU_STACK — stack permissions"
  | 0x6474e552 => "PT_GNU_RELRO — read-only after relocation"
  | 0x6474e553 => "PT_GNU_PROPERTY — GNU property notes"
  | 0x6474e554 => "PT_GNU_SFRAME — SFrame stack traces"
  | n => if machine == 40 && n == 0x70000001 then "PT_ARM_EXIDX — ARM unwind index"
         else extensionType n "segment"

private def shTypeName (machine : Nat) : Nat → String
  | 0 => "SHT_NULL — unused"
  | 1 => "SHT_PROGBITS — program data"
  | 2 => "SHT_SYMTAB — symbol table"
  | 3 => "SHT_STRTAB — string table"
  | 4 => "SHT_RELA — relocations with explicit addends"
  | 5 => "SHT_HASH — symbol hash table"
  | 6 => "SHT_DYNAMIC — dynamic linking information"
  | 7 => "SHT_NOTE — notes"
  | 8 => "SHT_NOBITS — no bytes in file"
  | 9 => "SHT_REL — relocations with implicit addends"
  | 10 => "SHT_SHLIB — reserved"
  | 11 => "SHT_DYNSYM — dynamic symbol table"
  | 14 => "SHT_INIT_ARRAY — initialization functions"
  | 15 => "SHT_FINI_ARRAY — finalization functions"
  | 16 => "SHT_PREINIT_ARRAY — pre-initialization functions"
  | 17 => "SHT_GROUP — section group"
  | 18 => "SHT_SYMTAB_SHNDX — extended section indices"
  | 19 => "SHT_RELR — packed relative relocations"
  | 0x6ffffff5 => "SHT_GNU_ATTRIBUTES — object attributes"
  | 0x6ffffff6 => "SHT_GNU_HASH — GNU symbol hash table"
  | 0x6ffffff7 => "SHT_GNU_LIBLIST — library list"
  | 0x6ffffffd => "SHT_GNU_verdef — version definitions"
  | 0x6ffffffe => "SHT_GNU_verneed — version requirements"
  | 0x6fffffff => "SHT_GNU_versym — symbol versions"
  | n => if machine == 40 && n == 0x70000001 then "SHT_ARM_EXIDX — ARM unwind index"
         else if machine == 40 && n == 0x70000003 then "SHT_ARM_ATTRIBUTES — ARM attributes"
         else if machine == 243 && n == 0x70000003 then "SHT_RISCV_ATTRIBUTES — RISC-V attributes"
         else if machine == 62 && n == 0x70000001 then "SHT_X86_64_UNWIND — unwind data"
         else extensionType n "section"

private def flagsHtml (n : Nat) (bits : List (Nat × String)) : String := Id.run do
  let mut rest := n
  let mut names : Array String := #[]
  for (mask, label) in bits do
    if rest &&& mask != 0 then
      rest := rest - mask
      names := names.push label
  if rest != 0 then names := names.push ("other bits " ++ hex0x rest)
  return labelled n (if names.isEmpty then "None" else String.intercalate ", " names.toList)

private def phFlags (n : Nat) : String :=
  flagsHtml n [(4, "PF_R read"), (2, "PF_W write"), (1, "PF_X execute")]

private def shFlags (machine n : Nat) : String :=
  let bits := [(1, "SHF_WRITE writable"), (2, "SHF_ALLOC allocated"), (4, "SHF_EXECINSTR executable"),
    (0x10, "SHF_MERGE mergeable"), (0x20, "SHF_STRINGS strings"), (0x40, "SHF_INFO_LINK info is a section index"),
    (0x80, "SHF_LINK_ORDER link order"), (0x100, "SHF_OS_NONCONFORMING OS handling"),
    (0x200, "SHF_GROUP section group"), (0x400, "SHF_TLS thread-local"),
    (0x800, "SHF_COMPRESSED compressed"), (0x200000, "SHF_GNU_RETAIN retain"),
    (0x80000000, "SHF_EXCLUDE exclude")]
  flagsHtml n (if machine == 62 then (0x10000000, "SHF_X86_64_LARGE large") :: bits else bits)


-- An interval index sorted by start, augmented by the extrema of each
-- subtree. Queries ask for *containment*, not mere overlap. In particular,
-- a section ending at a segment's exclusive upper bound fits exactly.
private structure Span where
  lo : Nat
  hi : Nat
  slot : Nat
  deriving Inhabited

private inductive Cover where
  | nil
  | node (minLo maxHi : Nat) (x : Span) (left right : Cover)

private def Cover.firstOr : Cover → Nat → Nat
  | .nil, d => d
  | .node first _ _ _ _, _ => first

private def Cover.lastEnd : Cover → Nat
  | .nil => 0
  | .node _ last _ _ _ => last

private def buildAt (xs : Array Span) : Nat → Nat → Nat → Cover
  | 0, _, _ => .nil
  | depth + 1, lo, hi =>
    if hi <= lo then .nil else
      let mid := (lo + hi) / 2
      let x := xs[mid]?.getD default
      let l := buildAt xs depth lo mid
      let r := buildAt xs depth (mid + 1) hi
      .node (l.firstOr x.lo) (max x.hi (max l.lastEnd r.lastEnd)) x l r

private def buildCover (xs : List Span) : Cover :=
  let sorted := (xs.mergeSort (fun a b => a.lo < b.lo || (a.lo == b.lo && a.slot <= b.slot))).toArray
  buildAt sorted (sorted.size.log2 + 1) 0 sorted.size

private structure Hits where
  seen : Nat := 0
  limited : Bool := false
  revSlots : List Nat := []
  deriving Inhabited

-- The output itself could be quadratic if every segment encloses every
-- section. Bound both the work on overlapping candidates and the HTML;
-- surface any truncation in the report instead of silently dropping links.
private def mapCap : Nat := 64

private def covering (lo hi : Nat) (accept : Nat → Bool) : Cover → Hits → Hits
  | .nil, r => r
  | .node minLo maxHi x left right, r => Id.run do
    if r.limited || lo < minLo || maxHi < hi then return r
    let mut a := covering lo hi accept left r
    if a.limited then return a
    if x.lo <= lo && hi <= x.hi then
      if a.seen >= mapCap then return { a with limited := true }
      a := { a with seen := a.seen + 1, revSlots := if accept x.slot then x.slot :: a.revSlots else a.revSlots }
    return covering lo hi accept right a

private def findSegments (f : ElfFile) (fileTree memTree : Cover) (s : Section) : Hits :=
  let allocated := s.flags &&& 2 != 0
  let tls := s.flags &&& 0x400 != 0
  let memHi := s.addr + s.size
  let keep := fun slot => match f.segments[slot]? with
    | none => false
    | some p => (p.pType != 7 || tls) &&
        (!allocated || (p.vaddr <= s.addr && memHi <= p.vaddr + p.memsz))
  if s.shType == 0 || s.size == 0 then {}
  else if s.shType == 8 then
    if allocated then covering s.addr memHi keep memTree {} else {}
  else if s.offset + s.size <= f.data.size then
    covering s.offset (s.offset + s.size) keep fileTree {}
  else {}

private structure SectionList where
  total : Nat := 0
  revSlots : List Nat := []
  deriving Inhabited

private def SectionList.add (ss : SectionList) (slot : Nat) : SectionList :=
  { total := ss.total + 1, revSlots := if ss.total < mapCap then slot :: ss.revSlots else ss.revSlots }

private def indexMembership (f : ElfFile) : Array Hits × Array SectionList := Id.run do
  let mut fileRanges : List Span := []
  let mut memRanges : List Span := []
  for slot in [:f.segments.size] do
    if let some p := f.segments[slot]? then
      if p.pType != 0 then
        let hi := min f.data.size (p.offset + p.filesz)
        if p.offset < hi then fileRanges := ⟨p.offset, hi, slot⟩ :: fileRanges
        if p.memsz > 0 then memRanges := ⟨p.vaddr, p.vaddr + p.memsz, slot⟩ :: memRanges
  let fileTree := buildCover fileRanges
  let memTree := buildCover memRanges
  let mut bySec : Array Hits := #[]
  let mut bySeg : Array SectionList := Array.replicate f.segments.size {}
  for slot in [:f.sections.size] do
    let ss := match f.sections[slot]? with
      | some s => findSegments f fileTree memTree s
      | none => {}
    bySec := bySec.push ss
    for pslot in ss.revSlots do
      bySeg := bySeg.modify pslot (fun a => a.add slot)
  return (bySec, bySeg)


private def bytesHere (f : ElfFile) (start len : Nat) : Nat :=
  min len (f.data.size - start)

private def fileImage (f : ElfFile) (start len : Nat) : String :=
  let avail := bytesHere f start len
  if len == 0 then "Empty file range"
  else if avail == 0 then "Outside file"
  else
    byteLink f.data.size start avail ("File image at " ++ hex0x start ++ " · " ++ bytesLabel avail) ++
    (if avail < len then " (clipped to file)" else "")

private def hexBytes (b : ByteArray) (start len : Nat) (sep : String) : String := Id.run do
  let mut out := ""
  for i in [:min len (b.size - start)] do
    if i > 0 then out := out ++ sep
    out := out ++ hexPad 2 (byteAt b (start + i))
  return out

private structure TextPrefix where
  html : String
  width : Nat
  nul : Bool
  more : Bool

-- Consume at most one short prefix within the caller's bounded range. Invalid
-- UTF-8 is shown as printable ASCII and byte escapes, not fed to the markup.
private def readText (f : ElfFile) (pos len : Nat) : TextPrefix := Id.run do
  let avail := bytesHere f pos len
  let mut bs := ByteArray.empty
  let mut nul := false
  for i in [:min 128 avail] do
    let c := byteAt f.data (pos + i)
    if c == 0 then
      nul := true
      break
    bs := bs.push c.toUInt8
  let more := !nul && bs.size < avail
  let html := match String.fromUTF8? bs with
    | some s => nameHtml s
    | none => Id.run do
      let mut s := ""
      for i in [:bs.size] do
        let c := byteAt bs i
        if 32 <= c && c < 127 then s := s.push (Char.ofNat c)
        else s := s ++ "\\x" ++ hexPad 2 c
      return escapeHtml s
  return { html := html ++ (if more then "…" else ""), width := bs.size + (if nul then 1 else 0), nul, more }

private def getSection (f : ElfFile) (idx : Nat) : Option Section := do
  let s ← f.sections[idx]?
  if s.index == idx then return s else none

private def nameIndex (f : ElfFile) : Nat :=
  if f.header.shstrndx == 0xffff then ((getSection f 0).map (·.link)).getD 0 else f.header.shstrndx

private def stringLoc (f : ElfFile) (tab : Option Section) (k : Nat) : Option (Nat × Nat) := do
  let t ← tab
  if t.shType == 3 && t.flags &&& 0x800 == 0 && k < t.size && t.offset + k < f.data.size then
    return (t.offset + k, bytesHere f (t.offset + k) (t.size - k))
  else none

private def interpreter (f : ElfFile) (start len : Nat) : String :=
  let p := readText f start len
  "Interpreter: <code>" ++ p.html ++ "</code>" ++
    (if p.more then " (prefix)" else if !p.nul then " (no NUL in range)" else "")

private def rounded (n align : Nat) : Nat := (n + align - 1) / align * align

private def gnuNoteName : Nat → String
  | 1 => "NT_GNU_ABI_TAG"
  | 2 => "NT_GNU_HWCAP"
  | 3 => "NT_GNU_BUILD_ID"
  | 4 => "NT_GNU_GOLD_VERSION"
  | 5 => "NT_GNU_PROPERTY_TYPE_0"
  | _ => "GNU note"

private def gnuNoteDetail (f : ElfFile) (typ pos len : Nat) : String :=
  if typ == 3 && len != 0 then
    "<br>Build ID: " ++ byteLink f.data.size pos len ("<code>" ++ hexBytes f.data pos (min 64 len) "" ++
      (if 64 < len then "…" else "") ++ "</code>")
  else if typ == 1 && 16 <= len then
    let word := fun rel => uintAt f.data (f.header.encoding == 1) (pos + rel) 4
    let sys := match word 0 with
      | 0 => "Linux"
      | 1 => "GNU Hurd"
      | 2 => "Solaris"
      | 3 => "FreeBSD"
      | k => "OS " ++ toString k
    "<br>ABI: " ++ sys ++ " " ++ toString (word 4) ++ "." ++ toString (word 8) ++ "." ++ toString (word 12)
  else ""

private def noteDetails (f : ElfFile) (start len align : Nat) : String := Id.run do
  let stop := start + bytesHere f start len
  let little := f.header.encoding == 1
  let a := if align == 8 then 8 else 4
  let mut pos := start
  let mut items : Array String := #[]
  for _ in [:4] do
    if pos >= stop then break
    if pos + 12 > stop then
      items := items.push "Trailing bytes (no complete note header)"
      pos := stop
      break
    let n := uintAt f.data little pos 4
    let d := uintAt f.data little (pos + 4) 4
    let typ := uintAt f.data little (pos + 8) 4
    let namePos := pos + 12
    let descPos := pos + rounded (12 + n) a
    if namePos + n > stop || descPos + d > stop then
      items := items.push "Note extends beyond the available payload"
      pos := stop
      break
    let owner := readText f namePos n
    let gnu := n == 4 && owner.nul && owner.html == "GNU"
    let label := labelled typ (if gnu then gnuNoteName typ else "note type")
    let item := "Note " ++ (if n == 0 then "(unnamed)" else "<code>" ++ owner.html ++ "</code>") ++
      ": " ++ byteLink f.data.size pos 12 label ++ " · name " ++ bytesLabel n ++ ", descriptor " ++ bytesLabel d
    items := items.push (item ++ (if gnu then gnuNoteDetail f typ descPos d else ""))
    pos := pos + rounded (descPos + d - pos) a
  if pos < stop then items := items.push "Additional note data not shown"
  return String.intercalate "<br>" items.toList

private def dynamicTag : Nat → String
  | 0 => "DT_NULL"
  | 1 => "DT_NEEDED"
  | 2 => "DT_PLTRELSZ"
  | 3 => "DT_PLTGOT"
  | 4 => "DT_HASH"
  | 5 => "DT_STRTAB"
  | 6 => "DT_SYMTAB"
  | 7 => "DT_RELA"
  | 8 => "DT_RELASZ"
  | 9 => "DT_RELAENT"
  | 10 => "DT_STRSZ"
  | 11 => "DT_SYMENT"
  | 12 => "DT_INIT"
  | 13 => "DT_FINI"
  | 14 => "DT_SONAME"
  | 15 => "DT_RPATH"
  | 16 => "DT_SYMBOLIC"
  | 17 => "DT_REL"
  | 18 => "DT_RELSZ"
  | 19 => "DT_RELENT"
  | 20 => "DT_PLTREL"
  | 21 => "DT_DEBUG"
  | 22 => "DT_TEXTREL"
  | 23 => "DT_JMPREL"
  | 24 => "DT_BIND_NOW"
  | 25 => "DT_INIT_ARRAY"
  | 26 => "DT_FINI_ARRAY"
  | 27 => "DT_INIT_ARRAYSZ"
  | 28 => "DT_FINI_ARRAYSZ"
  | 29 => "DT_RUNPATH"
  | 30 => "DT_FLAGS"
  | 0x6ffffef5 => "DT_GNU_HASH"
  | 0x6ffffffb => "DT_FLAGS_1"
  | _ => "Tag"

private def dynamicDetails (f : ElfFile) (start len stride : Nat) (strings : Option Section) : String := Id.run do
  let w := wordBytes f.header
  if stride < 2 * w then return "Dynamic entry size too small"
  let count := bytesHere f start len / stride
  if count == 0 then return "No complete dynamic entry"
  let mut items : Array String := #[]
  let mut done_ := false
  for i in [:min 6 count] do
    let pos := start + i * stride
    let t := uintAt f.data (f.header.encoding == 1) pos w
    let v := uintAt f.data (f.header.encoding == 1) (pos + w) w
    let mut val := hex0x v
    if t == 1 || t == 14 || t == 15 || t == 29 then
      if let some (p, n) := stringLoc f strings v then
        let txt := readText f p n
        val := val ++ " · " ++ byteLink f.data.size p txt.width ("<code>" ++ txt.html ++ "</code>")
    items := items.push (byteLink f.data.size pos (2*w) (dynamicTag t ++ " (" ++ hex0x t ++ ")") ++ " = " ++ val)
    if t == 0 then
      done_ := true
      break
  if !done_ && 6 < count then items := items.push "More dynamic entries…"
  return String.intercalate "<br>" items.toList

private def compressedDetails (f : ElfFile) (s : Section) : String :=
  let w := wordBytes f.header
  if bytesHere f s.offset s.size < 3*w then "Incomplete compression header" else
    let word := fun rel width => uintAt f.data (f.header.encoding == 1) (s.offset + rel) width
    let typ := word 0 4
    let label := match typ with
      | 1 => "ELFCOMPRESS_ZLIB"
      | 2 => "ELFCOMPRESS_ZSTD"
      | _ => "Compression type"
    labelled typ label ++ "; uncompressed size " ++ bytesLabel (word w w) ++
      ", alignment " ++ toString (word (2*w) w)

private def extraLine (s : String) : String := if s.isEmpty then "" else "<br>" ++ s

private def segmentPayload (f : ElfFile) (p : Segment) : String :=
  if p.pType == 0 then "Unused" else
    let detail := if p.pType == 3 then interpreter f p.offset p.filesz
      else if (p.pType == 4 || p.pType == 0x6474e553) && canDecode f.header then
        noteDetails f p.offset p.filesz p.align
      else if p.pType == 2 && canDecode f.header then dynamicDetails f p.offset p.filesz (2 * wordBytes f.header) none
      else if (p.pType == 1 || p.pType == 7) && p.filesz < p.memsz then
        "Zero-filled tail: " ++ bytesLabel (p.memsz - p.filesz)
      else if p.pType == 0x6474e551 then
        (if p.flags &&& 1 != 0 then "Executable stack requested" else "Non-executable stack requested")
      else ""
    fileImage f p.offset p.filesz ++ extraLine detail

private def sectionPayload (f : ElfFile) (s : Section) : String :=
  if s.shType == 0 then "Unused (no payload)"
  else if s.shType == 8 then "No file image (SHT_NOBITS)"
  else
    let detail := if s.flags &&& 0x800 != 0 then
        (if canDecode f.header then compressedDetails f s else "Compressed payload")
      else if s.shType == 7 && canDecode f.header then noteDetails f s.offset s.size s.addralign
      else if s.shType == 6 && canDecode f.header then dynamicDetails f s.offset s.size s.entsize (getSection f s.link)
      else if s.shType == 1 && s.name == ".interp" then interpreter f s.offset s.size
      else if s.entsize > 0 then
        toString (s.size / s.entsize) ++ " complete entries" ++
        (if s.size % s.entsize == 0 then "" else " + " ++ bytesLabel (s.size % s.entsize))
      else ""
    fileImage f s.offset s.size ++ extraLine detail


private def heading (name raw : String) : String :=
  if raw.isEmpty then name else name ++ " <small><code>" ++ raw ++ "</code></small>"

private def tableTop (cls cap : String) (fields : List (String × String)) : String :=
  let cells := fields.map (fun (name, raw) => "<th scope=\"col\">" ++ heading name raw ++ "</th>")
  "<div class=\"elf-table-scroll\"><table class=\"" ++ cls ++ "\"><caption>" ++ cap ++
    "</caption><thead><tr>" ++ String.join cells ++ "</tr></thead>"

private def tableEnd : String := "</tbody></table></div>"

private def headerField (limit pos len : Nat) (name raw value : String) : String :=
  let n := min len (limit - pos)
  let loc := if n == 0 then "—" else byteLink limit pos n (hex0x pos ++ " · " ++ bytesLabel n)
  "<tr><th scope=\"row\">" ++ heading name raw ++ "</th><td>" ++ value ++ "</td><td>" ++ loc ++ "</td></tr>"

private def shRef (f : ElfFile) (idx : Nat) : String :=
  let label := "Section #" ++ toString idx
  match getSection f idx with
  | none => label ++ " (not present)"
  | some s => entryLink "shdr" idx (label ++ (if s.name.isEmpty then "" else " · <code>" ++ nameHtml s.name ++ "</code>"))

private def sectionZeroRef (f : ElfFile) (field : String) : String :=
  if (getSection f 0).isSome then entryLink "shdr" 0 ("section 0, <code>" ++ field ++ "</code>")
  else "section 0 (not present)"

private def entryPoint (f : ElfFile) : String := Id.run do
  let h := f.header
  let addr := hex0x h.entry
  if h.entry == 0 then return addr ++ " (no entry point)"
  if h.fileType == 2 || h.fileType == 3 then
    for p in f.segments do
      if p.pType == 1 && p.vaddr <= h.entry then
        let delta := h.entry - p.vaddr
        let off := p.offset + delta
        if delta < p.memsz && delta < p.filesz && off < f.data.size then
          return addr ++ " · " ++ entryLink "phdr" p.index ("Segment #" ++ toString p.index) ++
            " · " ++ byteLink f.data.size off 1 ("file offset " ++ hex0x off)
  return addr

private def tableOffset (limit off stride count : Nat) (id_ title : String) : String :=
  byteLink limit off (stride * count) (hex0x off) ++ " · <a href=\"#" ++ id_ ++ "\">" ++ title ++ "</a>"

private def headerCount (f : ElfFile) (raw actual : Nat) (extended : Bool) (field : String) : String :=
  if extended then toString raw ++ " · extended via " ++ sectionZeroRef f field ++ " (" ++ toString actual ++ " decoded)"
  else toString raw ++ (if raw == actual then "" else " (" ++ toString actual ++ " decoded)")

private def nameIndexHtml (f : ElfFile) : String :=
  let raw := f.header.shstrndx
  if raw == 0 then "0 (SHN_UNDEF — no name table)"
  else if raw == 0xffff then
    "65535 (SHN_XINDEX) · via " ++ sectionZeroRef f "sh_link" ++
    (match getSection f 0 with
      | some s => " → " ++ (if s.link == 0 then "0 (no name table)" else shRef f s.link)
      | none => "")
  else toString raw ++ " · " ++ shRef f raw

private def renderHeader (f : ElfFile) : String := Id.run do
  let h := f.header
  let n := f.data.size
  let w := wordBytes h
  let wordLimit := if knownLayout h then n else 0
  let ri := headerField n
  let rw := headerField wordLimit
  let flagsPos := 24 + 3*w
  let magic := hexBytes f.data 0 4 " "
  let ident := String.join [
    ri 0 4 "ELF magic" "EI_MAG0…EI_MAG3" ("<code>" ++ magic ++ "</code>" ++ (if magic == "7f 45 4c 46" then " (ELF)" else "")),
    ri 4 1 "Object class" "EI_CLASS" (labelled h.cls (className h.cls)),
    ri 5 1 "Byte order" "EI_DATA" (labelled h.encoding (encodingName h.encoding)),
    ri 6 1 "Identification version" "EI_VERSION" (labelled h.identVersion (versionName h.identVersion)),
    ri 7 1 "Operating system / ABI" "EI_OSABI" (labelled h.osabi (abiName h.machine h.osabi)),
    ri 8 1 "ABI version" "EI_ABIVERSION" (toString h.abiVersion),
    ri 9 7 "Identification padding" "EI_PAD" ("<code>" ++ hexBytes f.data 9 7 " " ++ "</code>")]
  let fields := String.join [
    ri 16 2 "File type" "e_type" (labelled h.fileType (fileTypeName h.fileType)),
    ri 18 2 "Machine" "e_machine" (labelled h.machine (machineName h.machine)),
    ri 20 4 "ELF version" "e_version" (labelled h.version (versionName h.version)),
    rw 24 w "Entry point" "e_entry" (entryPoint f),
    rw (24+w) w "Program header table offset" "e_phoff"
      (tableOffset n h.phoff h.phentsize f.segments.size "program-headers" "Program headers"),
    rw (24+2*w) w "Section header table offset" "e_shoff"
      (tableOffset n h.shoff h.shentsize f.sections.size "section-headers" "Section headers"),
    rw flagsPos 4 "Processor-specific flags" "e_flags" (hex0x h.flags),
    rw (flagsPos+4) 2 "ELF header size" "e_ehsize" (bytesLabel h.ehsize),
    rw (flagsPos+6) 2 "Program header entry size" "e_phentsize" (bytesLabel h.phentsize),
    rw (flagsPos+8) 2 "Program header count" "e_phnum" (headerCount f h.phnum f.segments.size (h.phnum == 0xffff) "sh_info"),
    rw (flagsPos+10) 2 "Section header entry size" "e_shentsize" (bytesLabel h.shentsize),
    rw (flagsPos+12) 2 "Section header count" "e_shnum" (headerCount f h.shnum f.sections.size (h.shnum == 0 && h.shoff != 0) "sh_size"),
    rw (flagsPos+14) 2 "Section name string table index" "e_shstrndx" (nameIndexHtml f)]
  return "<section class=\"elf-tables-panel\" id=\"elf-header\"><h2>ELF header</h2>" ++
    "<nav aria-label=\"ELF tables\"><a href=\"#program-headers\">Program headers</a> · <a href=\"#section-headers\">Section headers</a></nav>" ++
    tableTop "elf-fields" (byteLink n 0 h.ehsize "ELF header" ++ " · " ++ bytesLabel n ++ " in file")
      [("Field",""), ("Value",""), ("Encoded bytes","")] ++
    "<tbody><tr><th scope=\"rowgroup\" colspan=\"3\">Identification <code>e_ident</code></th></tr>" ++ ident ++
    "</tbody><tbody><tr><th scope=\"rowgroup\" colspan=\"3\">Object and table layout</th></tr>" ++ fields ++ tableEnd ++ "</section>"


private def mappedSections (f : ElfFile) (ls : SectionList) : String :=
  let links := ls.revSlots.reverse.filterMap fun i => do
    let s ← f.sections[i]?
    return entryLink "shdr" s.index ("#" ++ toString s.index ++
      (if s.name.isEmpty then "" else " <code>" ++ nameHtml s.name ++ "</code>"))
  if links.isEmpty then "—" else String.intercalate ", " links ++
    (if mapCap < ls.total then " … (+" ++ toString (ls.total - mapCap) ++ " sections)" else "")

private def mappedSegments (f : ElfFile) (hits : Hits) : String :=
  let links := hits.revSlots.reverse.filterMap fun i => do
    let p ← f.segments[i]?
    return entryLink "phdr" p.index ("#" ++ toString p.index)
  (if links.isEmpty then "—" else String.intercalate ", " links) ++
    (if hits.limited then " (candidate limit reached)" else "")

private def startEntry (stem : String) (limit index pos len : Nat) : String :=
  "<tr id=\"" ++ stem ++ "-" ++ toString index ++ "\"" ++ rangeAttrs limit pos len ++ "><th scope=\"row\">" ++
    byteLink limit pos len ("#" ++ toString index ++ " @ " ++ hex0x pos) ++ "</th>"

private def cell (html : String) : String := "<td>" ++ html ++ "</td>"

private def alignment (n : Nat) : String :=
  if n <= 1 then toString n ++ " (no alignment requirement)" else bytesLabel n

private def segmentRow (f : ElfFile) (p : Segment) (ls : SectionList) : String :=
  let h := f.header
  let w := wordBytes h
  let pos := p.headerOffset
  let limit := if knownLayout h then min f.data.size (pos + h.phentsize) else 0
  let field := fun rel width val => cell (byteLink limit (pos + rel) width val)
  let offPos := if w == 4 then 4 else 8
  let flagPos := if w == 4 then 24 else 4
  let alignPos := if w == 4 then 28 else 48
  String.join [
    startEntry "phdr" f.data.size p.index pos h.phentsize,
    field 0 4 (labelled p.pType (phTypeName h.machine p.pType)),
    field flagPos 4 (phFlags p.flags),
    field offPos w (hex0x p.offset), field (offPos+w) w (hex0x p.vaddr),
    field (offPos+2*w) w (hex0x p.paddr), field (offPos+3*w) w (bytesLabel p.filesz),
    field (offPos+4*w) w (bytesLabel p.memsz), field alignPos w (alignment p.align),
    cell (mappedSections f ls), cell (segmentPayload f p), "</tr>"]

private def shNameHtml (f : ElfFile) (tab : Option Section) (s : Section) : String :=
  let name := if s.name.isEmpty then "(unnamed)" else "<code>" ++ nameHtml s.name ++ "</code>"
  match stringLoc f tab s.nameOffset with
  | none => name
  | some (pos, len) =>
    let txt := readText f pos len
    byteLink f.data.size pos txt.width name

private def shLinkHtml (f : ElfFile) (s : Section) : String :=
  if s.link == 0 then ""
  else if s.shType == 0 && (s.index != 0 || f.header.shstrndx != 0xffff) then ""
  else extraLine (shRef f s.link)

private def shInfoHtml (f : ElfFile) (s : Section) : String :=
  if s.shType == 0 && s.index == 0 && f.header.phnum == 0xffff then " (program header count)"
  else if s.shType == 4 || s.shType == 9 || s.flags &&& 0x40 != 0 then
    if s.info != 0 then extraLine (shRef f s.info) else ""
  else if s.shType == 2 || s.shType == 11 then " (first non-local symbol index)"
  else if s.shType == 17 then " (group signature symbol index)"
  else ""

private def sectionRow (f : ElfFile) (tab : Option Section) (s : Section) (hits : Hits) : String :=
  let h := f.header
  let pos := s.headerOffset
  let limit := if knownLayout h then min f.data.size (pos + h.shentsize) else 0
  let w := wordBytes h
  let enc := fun rel width val => byteLink limit (pos + rel) width val
  let field := fun rel width val => cell (enc rel width val)
  let sz := if s.shType == 0 && s.index == 0 && h.shnum == 0 && h.shoff != 0 then
      toString s.size ++ " (section header count)"
    else bytesLabel s.size
  String.join [
    startEntry "shdr" f.data.size s.index pos h.shentsize,
    cell (shNameHtml f tab s ++ "<br>name offset " ++ enc 0 4 (toString s.nameOffset)),
    field 4 4 (labelled s.shType (shTypeName h.machine s.shType)),
    field 8 w (shFlags h.machine s.flags), field (8+w) w (hex0x s.addr),
    field (8+2*w) w (hex0x s.offset), field (8+3*w) w sz,
    cell (enc (8+4*w) 4 (toString s.link) ++ shLinkHtml f s),
    cell (enc (12+4*w) 4 (toString s.info) ++ shInfoHtml f s),
    field (16+4*w) w (alignment s.addralign), field (16+5*w) w (bytesLabel s.entsize),
    cell (mappedSegments f hits), cell (sectionPayload f s), "</tr>"]

-- Concatenate small blocks with a balanced tree. No quadratic prefix
-- copying even in an evaluator without in-place string extension.
private def smallBlock (row : Nat → String) (lo count : Nat) : String := Id.run do
  let mut out := ""
  for i in [:count] do out := out ++ row (lo + i)
  return out

private def rowsAux (row : Nat → String) : Nat → Nat → Nat → String
  | 0, lo, count => smallBlock row lo count
  | d + 1, lo, count =>
    if count <= 8 then smallBlock row lo count else
      let k := count / 2
      rowsAux row d lo k ++ rowsAux row d (lo + k) (count - k)

private def tableRows (n : Nat) (row : Nat → String) : String :=
  rowsAux row (n.log2 + 1) 0 n

private def renderSegments (f : ElfFile) (members : Array SectionList) : String :=
  let body := if f.segments.isEmpty then "<p>No program headers.</p>" else
    "<p>Entry and field links select their encoded bytes. File image links select the payload.</p>" ++
    tableTop "elf-phdrs" ("Program headers · " ++ toString f.segments.size ++ " entries")
      [("Entry",""), ("Segment type","p_type"), ("Permissions","p_flags"), ("File offset","p_offset"),
       ("Virtual address","p_vaddr"), ("Physical address","p_paddr"), ("File size","p_filesz"),
       ("Memory size","p_memsz"), ("Alignment","p_align"), ("Mapped sections",""), ("Payload","")] ++
    "<tbody>" ++ tableRows f.segments.size (fun i => match f.segments[i]? with
      | some p => segmentRow f p (members[i]?.getD default)
      | none => "") ++ tableEnd
  "<section class=\"elf-tables-panel\" id=\"program-headers\"><h2>Program headers</h2>" ++ body ++ "</section>"

private def renderSections (f : ElfFile) (members : Array Hits) : String :=
  let tab := if nameIndex f == 0 then none else getSection f (nameIndex f)
  let body := if f.sections.isEmpty then "<p>No section headers.</p>" else
    "<p>Mapping uses full range containment: file bytes for file-backed sections, and virtual addresses for allocated sections. " ++
    "Allocated NOBITS sections use memory only. Null and zero-size sections have no mapping; PT_TLS requires SHF_TLS. " ++
    "At most " ++ toString mapCap ++ " enclosing candidates per section and " ++ toString mapCap ++
    " section links per segment are shown.</p>" ++
    tableTop "elf-shdrs" ("Section headers · " ++ toString f.sections.size ++ " entries")
      [("Entry",""), ("Name / string offset","sh_name"), ("Section type","sh_type"), ("Attributes","sh_flags"),
       ("Virtual address","sh_addr"), ("File offset","sh_offset"), ("Size","sh_size"), ("Link","sh_link"),
       ("Info","sh_info"), ("Alignment","sh_addralign"), ("Entry size","sh_entsize"), ("Mapped segments",""), ("Payload","")] ++
    "<tbody>" ++ tableRows f.sections.size (fun i => match f.sections[i]? with
      | some s => sectionRow f tab s (members[i]?.getD default)
      | none => "") ++ tableEnd
  "<section class=\"elf-tables-panel\" id=\"section-headers\"><h2>Section headers</h2>" ++ body ++ "</section>"

/-- Semantic HTML fragments for the identification, ELF header, program
    headers and section headers of an already-decoded file. Links to the
    external byte view use decimal offsets; virtual addresses are not file
    offsets. This renderer performs no I/O and does not emit a hex dump. -/
def render (f : ElfFile) : String :=
  let (bySection, bySegment) := indexMembership f
  renderHeader f ++ renderSegments f bySegment ++ renderSections f bySection

end Elfcat.Tables
