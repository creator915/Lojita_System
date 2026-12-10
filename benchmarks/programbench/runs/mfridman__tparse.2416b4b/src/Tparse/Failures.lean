import Tparse.Types
import Tparse.Cells
import Tparse.Model
import Tparse.Follow
namespace Tparse.Failures
open Tparse.Types Tparse.Follow

private def between (n a b : Nat) : Bool := a ≤ n && n ≤ b

private structure Glyph where
  str : String
  cells : Nat
  pict : Bool := false

private inductive Escape where
  | normal | esc | csi | osc | oscEsc

private structure Scan where
  rev : List Glyph := []
  mode : Escape := .normal
  buf : String := ""
  joinNext : Bool := false
  regional : Bool := false

private def addGlyph (st : Scan) (s : String) (w : Nat) (pic := false) : Scan :=
  { rev := ⟨s, w, pic⟩ :: st.rev }

private def mergeGlyph (st : Scan) (s : String) (w : Nat → Nat) : Scan :=
  match st.rev with
  | [] => addGlyph st s (w 0)
  | g :: gs => { rev := { g with str := g.str ++ s, cells := w g.cells } :: gs }

private def scanRune (st : Scan) (c : Char) : Scan := Id.run do
  let n := c.toNat
  let s := String.singleton c
  match st.mode with
  | .esc =>
    if c == '[' then return { st with mode := .csi, buf := st.buf ++ s }
    if c == ']' then return { st with mode := .osc, buf := st.buf ++ s }
    return addGlyph st (st.buf ++ s) 0
  | .csi =>
    if between n 64 126 then return addGlyph st (st.buf ++ s) 0
    return { st with buf := st.buf ++ s }
  | .osc =>
    if n == 7 then return addGlyph st (st.buf ++ s) 0
    if n == 27 then return { st with mode := .oscEsc, buf := st.buf ++ s }
    return { st with buf := st.buf ++ s }
  | .oscEsc =>
    if c == '\\' then return addGlyph st (st.buf ++ s) 0
    return { st with mode := .osc, buf := st.buf ++ s }
  | .normal =>
    if n == 27 then return { st with mode := .esc, buf := s }
    if n < 160 then return addGlyph st s (if between n 32 126 then 1 else 0)
    let prevPic := st.rev.head?.any (·.pict)
    if n == 0x200d then return { mergeGlyph st s id with joinNext := prevPic }
    if n == 0xfe0e && prevPic then return mergeGlyph st s (fun _ => 1)
    if n == 0xfe0f && prevPic then return mergeGlyph st s (fun _ => 2)
    if st.regional && between n 0x1f1e6 0x1f1ff then return mergeGlyph st s (fun _ => 2)
    if between n 0x1f3fb 0x1f3ff && prevPic then return mergeGlyph st s id
    if Tparse.Cells.zeroWidth n || between n 0x1160 0x11ff then return mergeGlyph st s id
    let pic := Tparse.Cells.pictograph n
    if st.joinNext && pic then return mergeGlyph st s id
    let wide := Tparse.Cells.wideCJK n || Tparse.Cells.emoji n
    return { addGlyph st s (if wide then 2 else 1) pic with regional := between n 0x1f1e6 0x1f1ff }

private def glyphs (s : String) : List Glyph :=
  let st := s.toList.foldl scanRune {}
  if st.buf.isEmpty then st.rev.reverse else (⟨st.buf, 0, false⟩ :: st.rev).reverse

private def textWidth (s : String) : Nat :=
  (glyphs s).foldl (fun n g => n + g.cells) 0

private def padCells (s : String) (w : Nat) : String :=
  s ++ repeatStr " " (w - textWidth s)

private def normalizeCell (s : String) : String := (s.replace "\r\n" "\n").replace "\t" "    "

-- In normal formats the status and the package name are two side-by-side
-- cells inside a heavy border. Markdown uses a heading instead of the box.
private def bannerLines (o : Options) (status label : String) : List String := Id.run do
  let label := trimSpace label
  if o.format == "markdown" then
    return ("## " ++ (if o.nocolor then "" else "🔴 ") ++ status ++ " • " ++ label).splitOn "\n"
  let border := fun (s : String) => if o.nocolor then s else tint "38;5;103" s
  let left := if o.nocolor then status else tint "91" (tint "91" status)
  let nameLines := (normalizeCell ("package: " ++ label)).splitOn "\n"
  let nw := nameLines.foldl (fun n s => max n (textWidth s)) 0
  let rule := repeatStr "━" (8 + textWidth status + nw)
  let side := border "┃"
  let rows := nameLines.zipIdx.map fun (nm, i) =>
    let stat := if i == 0 then left else repeatStr " " (textWidth status)
    side ++ "   " ++ stat ++ "  " ++ padCells nm nw ++ "   " ++ side
  return [border ("┏" ++ rule ++ "┓")] ++ rows ++ [border ("┗" ++ rule ++ "┛")]

private def failSep (o : Options) : String :=
  repeatStr "─" 96 ++ "\n" ++
    (if o.nocolor || o.format == "markdown" then "" else tint "2" "") ++ repeatStr " " 96 ++ "\n"

private def testLabel (t : TestResult) : String :=
  if !t.name.isEmpty then t.name else (t.events.head?.map (·.test)).getD ""

private def styleTitle (o : Options) (title : String) : String :=
  if o.format == "markdown" then title
  else
    let lines := (normalizeCell title).splitOn "\n"
    let w := lines.foldl (fun n line => max n (textWidth line)) 0
    "\n".intercalate (lines.map fun line =>
      (if o.nocolor then line else tint "31" line) ++ repeatStr " " (w - textWidth line))

private def renderTest (o : Options) (t : TestResult) : String := Id.run do
  let mut titles : List String := []
  let mut body : List String := []
  let marker := "--- FAIL: "
  for e in t.events.mergeSort Tparse.Model.timeLE do
    if e.action == "output" && !e.output.isEmpty && !runMarker e.output && keepEvent o e then
      match e.output.splitOn marker with
      | pref :: tail :: rest =>
        let indent := (pref.toList.count ' ') / 2
        let title := repeatStr " " indent ++ marker ++ marker.intercalate (tail :: rest)
        let title := if title.endsWith "\n" then (title.dropEnd 1).toString else title
        titles := styleTitle o title :: titles
      | _ => body := e.output :: body
  return String.join titles.reverse ++ (if body.isEmpty then "" else "\n\n" ++ String.join body.reverse) ++ "\n"

private def failedPanel (o : Options) (p : Package) : String := Id.run do
  let failed := p.tests.filter fun t => t.action != "skip" && t.action != "pass"
  if failed.isEmpty then return ""
  let ordered := failed.mergeSort (fun a b => testLabel a ≤ testLabel b)
  let mut rows : List String := []
  let mut prev : Option String := none
  for t in ordered do
    let root := ((testLabel t).splitOn "/").headD ""
    if prev.any (· != root) then rows := failSep o :: rows
    rows := renderTest o t :: rows
    prev := some root
  let heading := "\n".intercalate (bannerLines o p.action.toUpper p.name)
  let contents := String.join rows.reverse
  if o.format == "markdown" then return heading ++ "\n\n```\n" ++ contents ++ "```\n\n"
  return heading ++ "\n\n" ++ contents

-- Panic output is one concatenated stream. Tabs are four literal cells.
-- At 96 columns prefer breaks on spaces or just after "-", hard-wrapping
-- words that cannot fit on an empty line.
private structure LineBuilder where
  doneRev : List String := []
  line : String := ""
  cells : Nat := 0
  spaces : Nat := 0
  wordRev : List Glyph := []
  wordCells : Nat := 0

private def newLine (b : LineBuilder) : LineBuilder :=
  { b with doneRev := b.line :: b.doneRev, line := "", cells := 0, spaces := 0 }

private def appendWord (b : LineBuilder) : LineBuilder := Id.run do
  if b.wordRev.isEmpty then return b
  let mut now := b
  if b.cells + b.spaces + b.wordCells > 96 && (b.cells != 0 || b.spaces != 0) then
    now := newLine now
  else
    now := { now with line := now.line ++ repeatStr " " now.spaces, cells := now.cells + now.spaces, spaces := 0 }
  for g in b.wordRev.reverse do
    if now.cells + g.cells > 96 then now := newLine now
    now := { now with line := now.line ++ g.str, cells := now.cells + g.cells }
  return { now with wordRev := [], wordCells := 0 }

private def wrapLine (s : String) : List String := Id.run do
  let gs := glyphs s
  if gs.foldl (fun n g => n + g.cells) 0 ≤ 96 then return [s]
  let mut b : LineBuilder := {}
  for g in gs do
    if g.str == " " then
      b := appendWord b
      b := { b with spaces := b.spaces + 1 }
    else
      -- A standalone hyphen is an immediate break opportunity: even an
      -- over-width pending space run has already been emitted at that point.
      if g.str == "-" && b.wordRev.isEmpty && b.spaces != 0 then
        b := { b with line := b.line ++ repeatStr " " b.spaces, cells := b.cells + b.spaces, spaces := 0 }
      b := { b with wordRev := g :: b.wordRev, wordCells := b.wordCells + g.cells }
      if g.str == "-" then b := appendWord b
  b := appendWord b
  let trailing := if b.spaces + b.cells ≤ 96 then repeatStr " " b.spaces else ""
  return ((b.line ++ trailing) :: b.doneRev).reverse

-- Restore an active terminal rendition on continuation lines, leaving
-- the padding (and the summary which follows the diagnostic) unstyled.
private abbrev Rendition := List (Nat × String)

private def without (r : Rendition) (tag : Nat) : Rendition := r.filter (fun a => a.1 != tag)

private def setAttr (r : Rendition) (tag : Nat) (value : String) : Rendition :=
  (tag, value) :: without r tag

private def applyCode (r : Rendition) (k : Nat) (code : String) : Rendition :=
  if k == 0 then []
  else if k == 22 then without (without r 1) 2
  else if between k 23 25 || between k 27 29 then without r (k-20)
  else if k == 39 then without r 38
  else if k == 49 then without r 48
  else if k == 59 then without r 58
  else if between k 30 37 || between k 90 97 then setAttr r 38 code
  else if between k 40 47 || between k 100 107 then setAttr r 48 code
  else setAttr r k code

private def setSGR (r : Rendition) : List String → Rendition
  | [] => r
  | kind :: "5" :: n :: rest =>
    let k := kind.toNat?.getD 0
    if k == 38 || k == 48 || k == 58 then setSGR (setAttr r k (kind ++ ";5;" ++ n)) rest
    else setSGR (applyCode r k kind) ("5" :: n :: rest)
  | kind :: "2" :: red :: green :: blue :: rest =>
    let k := kind.toNat?.getD 0
    if k == 38 || k == 48 || k == 58 then
      setSGR (setAttr r k (";".intercalate [kind, "2", red, green, blue])) rest
    else setSGR (applyCode r k kind) ("2" :: red :: green :: blue :: rest)
  | code :: rest => setSGR (applyCode r (code.toNat?.getD 0) code) rest

private def balanceSGR (lines : List String) : List String := Id.run do
  let mut active : Rendition := []
  let mut acc : List String := []
  for line in lines do
    let codes := (active.mergeSort (fun a b => a.1 ≤ b.1)).map Prod.snd
    let opening := if codes.isEmpty then "" else "\x1b[" ++ ";".intercalate codes ++ "m"
    for g in glyphs line do
      if g.str.startsWith "\x1b[" && g.str.endsWith "m" then
        let params := ((g.str.drop 2).dropEnd 1).toString.splitOn ";"
        active := setSGR active params
    acc := (opening ++ line ++ (if active.isEmpty then "" else "\x1b[m")) :: acc
  return acc.reverse

private def panicSuffix (o : Options) (p : Package) : List Event :=
  let suffix := p.events.dropWhile (fun e => !isPanicEvent e)
  suffix.filter fun e =>
    e.importPath.isEmpty && e.action != "start" && keepEvent o e &&
      !(e.action == "output" && runMarker e.output)

private def panicPanel (o : Options) (first : Event) (rest : List Event) : String :=
  let event := rest.foldl (fun last e => if isPanicEvent e then e else last) first
  let label := event.pkg ++ (if event.test.isEmpty then "" else " • " ++ event.test)
  let header := bannerLines o "PANIC" label
  let raw := normalizeCell (String.join ((first :: rest).map (·.output)))
  let rows := (raw.splitOn "\n").flatMap wrapLine
  let rows := if raw.contains '\x1b' then balanceSGR rows else rows
  let all := (header ++ rows).map fun line => (line, textWidth line)
  let width := all.foldl (fun w row => max w row.2) 96
  String.join (all.map fun (line, w) => line ++ repeatStr " " (width - w) ++ "\n")

private def coverKey (s : String) : Nat × String :=
  let digits := ((s.splitOn "%").headD "").splitOn "."
  let integer := (digits.headD "").toNat?.getD 0
  let fraction := String.ofList (((digits[1]?.getD "").toList.reverse.dropWhile (· == '0')).reverse)
  (integer, fraction)

private def pkgOrder (o : Options) (p q : Package) : Bool :=
  if o.sort == "elapsed" then q.elapsed ≤ p.elapsed
  else if o.sort == "cover" then
    let (pi, pf) := coverKey p.coverage
    let (qi, qf) := coverKey q.coverage
    if pi == qi then qf ≤ pf else qi ≤ pi
  else p.name ≤ q.name

/-- The diagnostic section between the optional test tables and package summary.
A panic replaces the failed-test details of its whole package. -/
def panels (o : Options) (pkgs : List Package) : String :=
  String.join <| (pkgs.mergeSort (pkgOrder o)).map fun p =>
    match panicSuffix o p with
    | [] => failedPanel o p
    | e :: tail => panicPanel o e tail


end Tparse.Failures
