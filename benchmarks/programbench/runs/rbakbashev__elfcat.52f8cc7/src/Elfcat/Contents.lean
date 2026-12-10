import Elfcat.Types
namespace Elfcat.Contents

open Elfcat.Types

-- All data links denote nonempty, file-backed, half-open ranges. Offsets in
-- href/data-* are decimal even though their visible labels are hexadecimal.
private def available (b : ByteArray) (off size : Nat) : Nat :=
  min size (b.size - off)

private def byteRef (off len : Nat) : String :=
  if len == 0 then hex0x off
  else
    let p := toString off
    "<a href=\"#byte-" ++ p ++ "\" data-start=\"" ++ p ++ "\" data-size=\"" ++
      toString len ++ "\">" ++ hex0x off ++ "</a>"

private def shRef (i : Nat) : String :=
  "<a href=\"#shdr-" ++ toString i ++ "\">section " ++ toString i ++ "</a>"

private def phRef (i : Nat) : String :=
  "<a href=\"#phdr-" ++ toString i ++ "\">segment " ++ toString i ++ "</a>"

private def pushHexByte (s : String) (v : Nat) : String :=
  (s.push (hexDigit (v / 16))).push (hexDigit v)

/-- ELF names and paths are bytes, not necessarily UTF-8. Keep printable ASCII,
    make backslash and all other bytes unambiguous, then escape for HTML text. -/
private def textPreview (b : ByteArray) (off len cap : Nat) : String := Id.run do
  let mut s := ""
  for i in [:min cap len] do
    let v := byteAt b (off + i)
    if v == 92 then s := s ++ "\\\\"
    else if 32 ≤ v ∧ v < 127 then s := s.push (Char.ofNat v)
    else s := pushHexByte (s ++ "\\x") v
  return escapeHtml s ++ (if cap < len then "…" else "")

private def hexPreview (b : ByteArray) (off len cap : Nat) : String := Id.run do
  let mut s := ""
  for i in [:min cap len] do
    s := pushHexByte s (byteAt b (off + i))
  return s ++ (if cap < len then "…" else "")

-- Search only a caller-supplied, checked preview window. In particular a
-- missing terminator cannot turn bytes in the following section into a name.
private def findNul (b : ByteArray) (off count : Nat) : Option Nat := Id.run do
  for i in [:count] do
    if byteAt b (off + i) == 0 then return some i
  return none

private def clipped (actual declared : Nat) : String :=
  if actual < declared then
    " <em>(truncated: " ++ toString actual ++ " of " ++ toString declared ++ " file bytes available)</em>"
  else ""

private def noNul (searched actual declared : Nat) : String :=
  if searched < actual then " <em>(no NUL within preview)</em>"
  else if actual < declared then " <em>(no NUL in available bytes)</em>"
  else " <em>(unterminated)</em>"

private def stringTable (b : ByteArray) (s : Section) : String := Id.run do
  let n := available b s.offset s.size
  let name := s.name.toUTF8
  let label := shRef s.index ++ (if name.size == 0 then "" else
    " <code>" ++ textPreview name 0 name.size 64 ++ "</code>") ++ clipped n s.size
  if s.flags.testBit 11 then return label ++ " — compressed; strings not decoded"
  if n == 0 then return label ++ " — no file bytes"
  let scan := min n 4096
  let mut used := 0
  let mut rows := ""
  for _ in [:16] do
    if used ≥ scan then break
    let off := s.offset + used
    let left := scan - used
    let nul := findNul b off left
    let chars := nul.getD left
    let width := if nul.isSome then chars + 1 else left
    let status := if nul.isSome then "" else noNul scan n s.size
    rows := rows ++ "<li>+" ++ toString used ++ " at " ++ byteRef off width ++
      ": <code>&quot;" ++ textPreview b off chars 72 ++ "&quot;</code>" ++ status ++ "</li>"
    used := used + width
  if used < n then
    rows := rows ++ "<li>Preview limited; " ++ toString (n - used) ++
      " more bytes from " ++ byteRef (s.offset + used) 1 ++ ".</li>"
  return label ++ "<ul>" ++ rows ++ "</ul>"

private def stringTables (f : ElfFile) : String := Id.run do
  let mut out := ""
  let mut count := 0
  for s in f.sections do
    if s.shType == 3 then
      if count == 6 then
        out := out ++ "<li>Additional string tables not shown.</li>"
        break
      out := out ++ "<li>" ++ stringTable f.data s ++ "</li>"
      count := count + 1
  if count == 0 then return ""
  return "<h3>String tables (SHT_STRTAB)</h3><ul>" ++ out ++ "</ul>"

private def interpreter (b : ByteArray) (p : Segment) : String :=
  let n := available b p.offset p.filesz
  let label := phRef p.index ++ clipped n p.filesz
  if n == 0 then label ++ " — no file bytes"
  else
    let scan := min n 4096
    let nul := findNul b p.offset scan
    let chars := nul.getD scan
    let width := if nul.isSome then chars + 1 else scan
    label ++ " at " ++ byteRef p.offset width ++ ": <code>" ++
      (if chars == 0 then "&quot;&quot;" else textPreview b p.offset chars 192) ++ "</code>" ++
      (if nul.isSome then "" else noNul scan n p.filesz)

private def interpreters (f : ElfFile) : String := Id.run do
  let mut out := ""
  let mut count := 0
  for p in f.segments do
    if p.pType == 3 then
      if count == 4 then
        out := out ++ "<li>Additional interpreter segments not shown.</li>"
        break
      out := out ++ "<li>" ++ interpreter f.data p ++ "</li>"
      count := count + 1
  if count == 0 then return ""
  return "<h3>Interpreter (PT_INTERP)</h3><ul>" ++ out ++ "</ul>"

private inductive Origin where
  | sh (index : Nat)
  | ph (index : Nat)

private def Origin.link : Origin → String
  | .sh i => shRef i
  | .ph i => phRef i

private def Origin.isSection : Origin → Bool
  | .sh _ => true
  | .ph _ => false

private structure NoteRegion where
  origin : Origin
  off : Nat
  size : Nat
  align : Nat
  compressed : Bool := false

-- Prefer sections, which describe the layout locally. Still walk segments:
-- one PT_NOTE can include multiple sections as well as segment-only records.
private def noteRegions (f : ElfFile) : Array NoteRegion × Bool := Id.run do
  let mut rs : Array NoteRegion := #[]
  let mut more := false
  for s in f.sections do
    if s.shType == 7 then
      if rs.size == 16 then
        more := true
        break
      rs := rs.push { origin := .sh s.index, off := s.offset, size := s.size,
                      align := s.addralign, compressed := s.flags.testBit 11 }
  let sectionCount := rs.size
  for p in f.segments do
    if p.pType == 4 then
      if rs.size - sectionCount == 16 then
        more := true
        break
      rs := rs.push { origin := .ph p.index, off := p.offset, size := p.filesz, align := p.align }
  return (rs, more)

private def noteAlignment : Nat → Option Nat
  | 0 | 1 | 2 | 4 => some 4
  | 8 => some 8
  | _ => none

private def roundUp (n align : Nat) : Nat := (n + align - 1) / align * align

private structure Note where
  origin : Origin
  off : Nat
  namesz : Nat
  kind : Nat
  descOff : Nat
  descsz : Nat
  stop : Nat
  shortPad : Bool

-- pos and limit delimit a file-backed gap. Both sizes and n_type are 32-bit
-- even in ELF64. Align offsets from the start of the record, *including*
-- the 12-byte header; rounding namesz alone is wrong for 8-byte alignment.
private def readNote (b : ByteArray) (little : Bool) (origin : Origin)
    (pos limit align : Nat) : Except String Note := do
  if limit - pos < 12 then throw "not enough bytes for a note header"
  let namesz := uintAt b little pos 4
  let descsz := uintAt b little (pos + 4) 4
  let kind := uintAt b little (pos + 8) 4
  if limit < pos + 12 + namesz then throw "note name exceeds the available range"
  let d := roundUp (12 + namesz) align
  let descOff := pos + d
  if limit < descOff then throw "incomplete padding before the descriptor"
  if limit - descOff < descsz then throw "note descriptor exceeds the available range"
  let next := pos + roundUp (d + descsz) align
  return { origin, off := pos, namesz, kind, descOff, descsz,
           stop := min next limit, shortPad := limit < next }

private def noteLimit : Nat := 32

private structure NoteLog where
  records : Array Note := #[]
  issues : Array String := #[]
  limited : Bool := false

private def issue (st : NoteLog) (msg : String) : NoteLog :=
  if st.issues.size < 8 then { st with issues := st.issues.push msg }
  else if st.issues.size == 8 then { st with issues := st.issues.push "Further note diagnostics omitted." }
  else st

private def scanRegion (b : ByteArray) (encoding : Nat) (r : NoteRegion) (init : NoteLog) : NoteLog := Id.run do
  let n := available b r.off r.size
  let who := r.origin.link ++ " at " ++ byteRef r.off (min 12 n) ++ clipped n r.size
  if n == 0 then return issue init (who ++ " — no note bytes")
  if r.compressed then return issue init (who ++ " — compressed; notes not decoded")
  if encoding != 1 && encoding != 2 then return issue init (who ++ " — unknown note byte order")
  let some a := noteAlignment r.align
    | return issue init (who ++ " — unsupported note alignment " ++ toString r.align)
  let mut st := if n < r.size then issue init who else init
  let mut pos := r.off
  let hi := r.off + n
  -- Keep disjoint physical intervals, not a set of owner/type/data triples:
  -- identical notes at different offsets are distinct. A new decode may run
  -- only up to the next already-decoded interval. A bad gap does not prevent
  -- processing the suffix after an independently known record.
  for _ in [:(2 * noteLimit + 2)] do
    if pos ≥ hi then break
    if let some old := st.records.find? (fun k => k.off ≤ pos && pos < k.stop) then
      let next := old.off + roundUp (old.descOff - old.off + old.descsz) a
      pos := min hi (max old.stop next)
    else
      if st.records.size ≥ noteLimit then break
      let bound := st.records.foldl (fun z k => if pos < k.off then min z k.off else z) hi
      match readNote b (encoding == 1) r.origin pos bound a with
      | .ok note =>
        st := { st with records := st.records.push note }
        pos := note.stop
      | .error why =>
        st := issue st (r.origin.link ++ " at " ++ byteRef pos (min 12 (bound - pos)) ++ ": " ++ why)
        pos := bound
  if pos < hi then st := { st with limited := true }
  return st

private def noteRefs (n : Note) (rs : Array NoteRegion) : String :=
  -- Expose the other header when the same payload bytes are contained in
  -- both presentations; do not repeat the decoded payload for the alias.
  let other := rs.find? (fun r => !r.compressed && r.origin.isSection != n.origin.isSection &&
    r.off ≤ n.off && n.descOff + n.descsz ≤ r.off + r.size)
  match other with
  | none => n.origin.link
  | some r => n.origin.link ++ "; also in " ++ r.origin.link

private def osLabel : Nat → String
  | 0 => "Linux"
  | 1 => "GNU/Hurd"
  | 2 => "Solaris"
  | 3 => "FreeBSD"
  | 4 => "NetBSD"
  | 5 => "Syllable"
  | 6 => "NaCl"
  | n => "OS " ++ toString n

private def gnuOwner (b : ByteArray) (n : Note) : Bool :=
  n.namesz == 4 && byteAt b (n.off + 12) == 0x47 && byteAt b (n.off + 13) == 0x4e &&
    byteAt b (n.off + 14) == 0x55 && byteAt b (n.off + 15) == 0

private def descriptor (b : ByteArray) (little : Bool) (n : Note) : String :=
  let raw := fun (cap : Nat) =>
    if n.descsz == 0 then "<em>empty</em>"
    else "<code>" ++ hexPreview b n.descOff n.descsz cap ++ "</code>"
  if gnuOwner b n then
    match n.kind with
    | 1 =>
      if n.descsz != 16 then "GNU ABI-tag (expected 16 descriptor bytes): " ++ raw 16
      else
        let word := fun i => uintAt b little (n.descOff + 4 * i) 4
        "GNU ABI-tag: <code>" ++ osLabel (word 0) ++ " " ++ toString (word 1) ++ "." ++
          toString (word 2) ++ "." ++ toString (word 3) ++ "</code>"
    | 3 => "GNU build-id: " ++ raw 64
    | 4 =>
      let len := (findNul b n.descOff (min n.descsz 73)).getD n.descsz
      "GNU gold version: <code>" ++ textPreview b n.descOff len 72 ++ "</code>"
    | 5 => "GNU properties: " ++ raw 16
    | _ => raw 16
  else raw 16

private def noteRow (b : ByteArray) (little : Bool) (rs : Array NoteRegion) (n : Note) : String :=
  let nameStart := n.off + 12
  let nameLen := if n.namesz > 0 && byteAt b (nameStart + n.namesz - 1) == 0 then n.namesz - 1 else n.namesz
  let owner := if nameLen == 0 then "(none)" else textPreview b nameStart nameLen 48
  let descAt := if n.descsz == 0 then "" else " at " ++ byteRef n.descOff n.descsz
  "<li>" ++ byteRef n.off (n.stop - n.off) ++ " (" ++ noteRefs n rs ++ "): owner <code>" ++ owner ++
    "</code>, type " ++ hex0x n.kind ++ ", " ++ toString n.descsz ++ "-byte descriptor" ++ descAt ++
    " — " ++ descriptor b little n ++
    (if n.shortPad then " <em>(incomplete trailing padding)</em>" else "") ++ "</li>"

private def notes (f : ElfFile) : String := Id.run do
  let (rs, more) := noteRegions f
  if rs.isEmpty then return ""
  let st := rs.foldl (fun acc r => scanRegion f.data f.header.encoding r acc) {}
  let mut out := "<h3>ELF notes (SHT_NOTE / PT_NOTE)</h3><ul>"
  for n in st.records.toList.mergeSort (fun x y => x.off ≤ y.off) do
    out := out ++ noteRow f.data (f.header.encoding == 1) rs n
  for msg in st.issues do out := out ++ "<li>" ++ msg ++ "</li>"
  if st.limited then out := out ++ "<li>Note record preview limit reached.</li>"
  if more then out := out ++ "<li>Additional note containers not shown.</li>"
  return out ++ "</ul>"

/-- Pure HTML fragment; files without recognized payload containers contribute
    no headings. At most four interpreter paths, six tables of sixteen entries
    each and thirty-two physical note records are shown. Text and hex previews
    have independent byte caps. The byte dump and header metadata live elsewhere. -/
def render (f : ElfFile) : String :=
  let body := interpreters f ++ stringTables f ++ notes f
  if body.isEmpty then "" else "<section class=\"elf-contents\"><h2>Payload details</h2>" ++ body ++ "</section>"

end Elfcat.Contents
