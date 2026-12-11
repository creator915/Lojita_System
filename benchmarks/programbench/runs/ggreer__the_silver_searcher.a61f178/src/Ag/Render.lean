import LojitaCtx.Posix.Types
import Ag.Types
namespace Ag.Render
open Ag.Types LojitaCtx.Posix

-- [first, eol) holds the text; [first, limit) includes a terminating LF, if present.
private structure Row where
  first : Nat
  eol : Nat
  limit : Nat
  marks : List Span := []
  deriving Inhabited

private def splitRows (data : ByteArray) : Array Row := Id.run do
  let mut rows := #[]
  let mut first := 0
  for i in [:data.size] do
    if data[i]! == 10 then
      rows := rows.push { first, eol := i, limit := i + 1 }
      first := i + 1
  if first < data.size then
    rows := rows.push { first, eol := data.size, limit := data.size }
  return rows

private def orderedFrom (prev : Nat) : List Span → Bool
  | [] => true
  | s :: rest => if prev ≤ s.start then orderedFrom s.start rest else false

-- Source spans are half open. For file *display*, a match consuming an LF
-- carries the printer to the next BOL, even if that position is EOF. This
-- visual continuation isn't a second hit or an extra physical input row.
private def tagRows (base : Array Row) (size : Nat) (spans : List Span)
    (carryAtBOL : Bool) : Array Row := Id.run do
  let mut rows := base
  let ordered := if orderedFrom 0 spans then spans
    else spans.mergeSort (fun a b => a.start ≤ b.start)
  let mut cursor := 0
  for hit in ordered do
    let a := hit.start
    if a > size || hit.stop < a then continue
    let b := min size hit.stop
    let s : Span := ⟨a, b⟩
    if (a == size || (carryAtBOL && b == size)) && (rows.back?.map (·.eol)) != some size then
      rows := rows.push { first := size, eol := size, limit := size }
    for i in [cursor:rows.size] do
      let row := rows[i]!
      if a < row.limit || (a == size && row.eol == size) then break
      cursor := i + 1
    for i in [cursor:rows.size] do
      let row := rows[i]!
      rows := rows.set! i { row with marks := s :: row.marks }
      if b < row.limit || (!carryAtBOL && b == row.limit) then break
  return rows.map (fun r => { r with marks := r.marks.reverse })

-- In a named buffer the inverse matcher yields maximal runs, not one hit
-- per line. Stdin searches separate row buffers. The exclusive end of an
-- inverse span omits the final byte of its last row (also when LF is absent).
private def inverseSpans (rows : Array Row) (stream : Bool) : List Span := Id.run do
  let mut rev : List Span := []
  let mut extend := false
  for r in rows do
    if r.marks.isEmpty then
      let stop := max r.first (r.limit - 1)
      match rev with
      | s :: ss =>
        if extend then rev := { s with stop } :: ss
        else rev := ⟨r.first, stop⟩ :: rev
      | [] => rev := [⟨r.first, stop⟩]
      extend := !stream
    else
      extend := false
  return rev.reverse

private def selectRows (invert stream : Bool) (data : ByteArray) (spans : List Span) :
    Array Row × Nat :=
  let base := splitRows data
  let rows := tagRows base data.size spans (!invert && !stream)
  if !invert then (rows, spans.length)
  else
    let inv := inverseSpans rows stream
    (tagRows base data.size inv (!stream), inv.length)

-- Half-open, maximal ranges of adjacent match and context rows.
private def windows (rows : Array Row) (before after : Nat) : List (Nat × Nat) := Id.run do
  let mut rev : List (Nat × Nat) := []
  for i in [:rows.size] do
    if !rows[i]!.marks.isEmpty then
      let a := i - before
      let b := min rows.size (i + after + 1)
      match rev with
      | (l, r) :: tail =>
        if r ≥ a then rev := (l, max r b) :: tail
        else rev := (a, b) :: rev
      | [] => rev := [(a, b)]
  return rev.reverse


-- Display policy is derived once per file. Stream-style formatting of a named
-- file does not turn its counts, line traversal, or success into stdin events.
private structure Layout where
  heading : Bool
  pathEach : Bool
  listPath : Bool
  breaks : Bool
  numbers : Bool
  rawPath : ByteArray
  label : ByteArray
  numberOn : ByteArray
  matchOn : ByteArray
  reset : ByteArray
  term : UInt8

private def sgr (s : String) : ByteArray :=
  ((ByteArray.mk #[27, 91]) ++ s.toUTF8).push 109

private def layout (o : Options) (ctx : Display) : Layout :=
  let editor := o.ackmate || o.vimgrep
  let stream := !editor && (ctx.fromStdin || (ctx.pipeIn && !o.parallel))
  let paths := !stream && !ctx.fromStdin && o.filename != some false &&
    (!ctx.singleFile || o.heading.isSome)
  let heading := paths && !o.vimgrep && o.heading.getD (ctx.ttyOut || o.ackmate)
  let colored := !editor && o.color.getD ctx.ttyOut
  let reset := if colored then ByteArray.mk #[27, 91, 48, 109, 27, 91, 75] else ByteArray.empty
  let name := if ctx.path.startsWith "./" then (ctx.path.drop 2).toString else ctx.path
  let raw := name.toUTF8
  { heading
    pathEach := paths && !editor && !heading
    listPath := !stream && !ctx.fromStdin && o.filename != some false
    breaks := !stream && !ctx.fromStdin && !o.vimgrep && o.breaks.getD (ctx.ttyOut || o.ackmate)
    numbers := o.numbers.getD (!stream) && !(o.onlyMatch && ctx.singleFile && !ctx.fromStdin && !paths)
    rawPath := raw
    label := if colored then sgr o.colorPath ++ raw ++ reset else raw
    numberOn := if colored then sgr o.colorNum else ByteArray.empty
    matchOn := if colored then sgr o.colorMatch else ByteArray.empty
    reset
    term := if o.nul then 0 else 10 }

-- Bare filename record, also usable by the directory name-listing path.
def pathRecord (o : Options) (ctx : Display) : Bytes :=
  let f := layout o ctx
  (f.label.push f.term).data.toList

private def copyRange (dst src : ByteArray) (a b : Nat) : ByteArray :=
  let stop := min src.size b
  if a < stop then src.copySlice a dst dst.size (stop - a) false else dst

private def put (dst part : ByteArray) : ByteArray :=
  copyRange dst part 0 part.size

private def number (out : ByteArray) (n : Nat) : ByteArray :=
  put out (toString n).toUTF8

private def prefixLine (f : Layout) (out : ByteArray) (n : Nat)
    (sep : UInt8) (column : Option Nat) : ByteArray :=
  let out := if f.pathEach then (put out f.label).push 58 else out
  let out := if f.numbers then
    (put (number (put out f.numberOn) n) f.reset).push sep else out
  match column with
  | some c => (number out c).push 58
  | none => out

private def visibleEnd (o : Options) (a b : Nat) : Nat :=
  if o.width == 0 then b else min b (a + o.width)

private def finishText (out : ByteArray) (cut : Bool) (lf : Bool := true) : ByteArray :=
  let out := if cut then put out " [...]".toUTF8 else out
  if lf then out.push 10 else out

private def plainRow (o : Options) (data : ByteArray) (r : Row)
    (out : ByteArray) (lf : Bool := true) : ByteArray :=
  let b := visibleEnd o r.first r.eol
  finishText (copyRange out data r.first b) (b < r.eol) lf

private def paintedRow (o : Options) (f : Layout) (data : ByteArray)
    (r : Row) (out : ByteArray) (lf : Bool) : ByteArray := Id.run do
  if f.matchOn.isEmpty then return plainRow o data r out lf
  let last := visibleEnd o r.first r.eol
  let mut pos := r.first
  let mut out := out
  for s in r.marks do
    let a := max pos s.start
    let b := min last s.stop
    if a < b || (a == b && a == s.start && a == s.stop) then
      out := put (copyRange out data pos a) f.matchOn
      out := put (copyRange out data a b) f.reset
      pos := b
  return finishText (copyRange out data pos last) (last < r.eol) lf

private def contextRow (o : Options) (f : Layout) (data : ByteArray)
    (r : Row) (n : Nat) (out : ByteArray) : ByteArray :=
  let out := if o.ackmate || (o.vimgrep && f.numbers) then (number out n).push 58
    else prefixLine f out n 45 none
  plainRow o data r out

private def editorRow (o : Options) (data : ByteArray) (r : Row) (out : ByteArray) : ByteArray :=
  if r.eol == data.size && r.limit == data.size && r.first < r.eol && visibleEnd o r.first r.eol == r.eol then
    ((copyRange out data r.first r.eol).push 0).push 10
  else plainRow o data r out

private def ackRow (o : Options) (numbers : Bool) (data : ByteArray) (r : Row) (n : Nat)
    (out : ByteArray) : ByteArray := Id.run do
  let mut out := if numbers then (number out n).push 59 else out
  let mut first := true
  for s in r.marks do
    if !first then out := out.push 44
    first := false
    let a := max s.start r.first
    out := (number out (a - r.first)).push 32
    out := number out (min r.eol s.stop - a)
  return editorRow o data r (out.push 58)

private def vimRow (o : Options) (f : Layout) (data : ByteArray)
    (r : Row) (n : Nat) (out : ByteArray) : ByteArray := Id.run do
  let mut out := out
  for s in r.marks do
    if r.first ≤ s.start then
      out := (put out f.rawPath).push 58
      if f.numbers then out := (number out n).push 58
      out := (number out (s.start - r.first + 1)).push 58
      out := editorRow o data r out
  return out

private def onlyRow (o : Options) (f : Layout) (data : ByteArray)
    (r : Row) (n : Nat) (out : ByteArray) : ByteArray := Id.run do
  let mut out := out
  for s in r.marks do
    if r.first ≤ s.start then
      let c := if o.column then some (s.start - r.first + 1) else none
      out := put (prefixLine f out n 58 c) f.matchOn
      let b := visibleEnd o s.start s.stop
      out := put (copyRange out data s.start b) f.reset
      out := finishText out (b < s.stop)
  return out

private def matchingRow (o : Options) (f : Layout) (data : ByteArray)
    (r : Row) (head : Span) (n : Nat) (out : ByteArray) (lf : Bool) : ByteArray :=
  if o.ackmate then ackRow o f.numbers data r n out
  else if o.vimgrep then vimRow o f data r n out
  else if o.onlyMatch then onlyRow o f data r n out
  else
    let c := if o.column then some (head.start - r.first + 1) else none
    paintedRow o f data r (prefixLine f out n 58 c) lf

private def fileHeader (o : Options) (f : Layout) (out : ByteArray) : ByteArray :=
  (put (if o.ackmate then out.push 58 else out) f.label).push f.term

-- A normal matching line keeps its LF on stdin. A named buffer supplies a
-- missing LF at EOF. Context and -o already terminate their records before
-- that file-buffer LF is supplied.
private def emitRow (o : Options) (ctx : Display) (f : Layout) (data : ByteArray)
    (r : Row) (i : Nat) (out : ByteArray) : ByteArray :=
  let n := ctx.lineBase + i + 1
  let terminated := r.eol < r.limit
  let fileTail := !ctx.fromStdin && !terminated && r.first < r.eol
  match r.marks with
  | [] =>
    let out := contextRow o f data r n out
    if fileTail then out.push 10 else out
  | s :: _ =>
    let out := matchingRow o f data r s n out (terminated || fileTail)
    if fileTail && o.onlyMatch && !o.ackmate && !o.vimgrep then out.push 10 else out

-- Passthrough happens on *reading* a missed stdin row. It does not consume
-- the context record: after-context follows the raw bytes immediately;
-- before-context is flushed when its triggering match arrives.
private def passOutput (o : Options) (ctx : Display) (f : Layout) (data : ByteArray)
    (rows : Array Row) (out : ByteArray) : ByteArray := Id.run do
  let mut out := out
  let mut next := 0
  let mut afterLeft := 0
  for i in [:rows.size] do
    let r := rows[i]!
    if r.marks.isEmpty then
      out := copyRange out data r.first r.limit
      if afterLeft != 0 then
        out := emitRow o ctx f data r i out
        afterLeft := afterLeft - 1
        next := i + 1
    else
      for j in [max next (i - o.before):i] do
        out := emitRow o ctx f data rows[j]! j out
      out := emitRow o ctx f data r i out
      next := i + 1
      afterLeft := o.after
  return out

private def textOutput (o : Options) (ctx : Display) (f : Layout)
    (data : ByteArray) (rows : Array Row) (found : Bool) : ByteArray := Id.run do
  let pass := ctx.fromStdin && o.passthrough
  let header := (found || o.allFiles) && f.heading
  if !found && !pass && !header then return ByteArray.empty
  let mut out := ByteArray.empty
  if ctx.hadOutput && f.breaks then out := out.push 10
  if header then out := fileHeader o f out
  if pass then
    if !found then return put out data
    return passOutput o ctx f data rows out
  let mut seen := false
  let separators := !ctx.fromStdin && (o.before != 0 || o.after != 0)
  let rows := if !ctx.fromStdin && o.after > 0 && data.data.back? == some 10 &&
      (rows.back?.map (·.first)) != some data.size then
      rows.push {first := data.size, eol := data.size, limit := data.size} else rows
  for (l, b) in windows rows o.before o.after do
    if seen && separators then out := put out "--\n".toUTF8
    seen := true
    for i in [l:b] do
      out := emitRow o ctx f data rows[i]! i out
  return out

private def countRecord (f : Layout) (out : ByteArray) (path : Bool) (n : Nat) : ByteArray :=
  let out := if path then (put out f.label).push 58 else out
  (put (number (put out f.numberOn) n) f.reset).push f.term

private def streamRecords (o : Options) (f : Layout) (data : ByteArray)
    (rows : Array Row) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for r in rows do
    let n := r.marks.countP (fun s => r.first ≤ s.start)
    if n == 0 && o.passthrough then out := copyRange out data r.first r.limit
    else if o.count && !o.listWithout && (n != 0 || o.allFiles) then
      out := countRecord f out false n
  return out

private def output (o : Options) (ctx : Display) (data : ByteArray)
    (rows : Array Row) (hits : Nat) : ByteArray :=
  let f := layout o ctx
  let found := hits != 0
  if o.statsOnly then ByteArray.empty
  else if ctx.fromStdin && (o.count || o.listMatch || o.listWithout) then
    streamRecords o f data rows
  else if o.listWithout then
    if found then ByteArray.empty
    else if f.listPath then f.label.push f.term else ByteArray.empty
  else if o.listMatch || o.count then
    if !found && !o.allFiles then ByteArray.empty
    else if o.count then countRecord f ByteArray.empty (f.heading || f.pathEach) hits
    else if f.listPath then f.label.push f.term else ByteArray.empty
  else if found && ctx.binary then "Binary file ".toUTF8 ++ f.rawPath ++ " matches.\n".toUTF8
  else textOutput o ctx f data rows found

def render (o : Ag.Types.Options) (ctx : Ag.Types.Display) (data : ByteArray)
    (spans : List Ag.Types.Span) : Ag.Types.Rendered :=
  -- Name-filter traversal uses pathRecord. Once content was searched (e.g.
  -- an explicit file with -g), render the supplied content spans normally.
  let summary := o.count || o.listMatch || o.listWithout
  let needRows := o.invert || (!o.statsOnly &&
    (if summary then ctx.fromStdin && (o.passthrough || (o.count && !o.listWithout && (!spans.isEmpty || o.allFiles)))
     else !ctx.binary && !spans.isEmpty))
  let (rows, hits) := if needRows then selectRows o.invert ctx.fromStdin data spans else (#[], spans.length)
  -- A stdin miss is not a file-without-matches event.
  let success := if o.listWithout then !ctx.fromStdin && hits == 0 else hits != 0 || o.allFiles
  { out := (output o ctx data rows hits).data.toList, hits, success }

theorem statsOnly_noOutput (o : Options) (ctx : Display) (data : ByteArray) (spans : List Span) :
    (render {o with statsOnly := true} ctx data spans).out = [] := by
  simp [render, output]

theorem originalHits (o : Options) (ctx : Display) (data : ByteArray) (spans : List Span) :
    (render {o with invert := false} ctx data spans).hits = spans.length := by
  unfold render
  dsimp only
  split <;> split <;> rfl

end Ag.Render

