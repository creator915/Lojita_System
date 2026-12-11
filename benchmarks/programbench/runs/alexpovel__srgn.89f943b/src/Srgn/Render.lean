import Srgn.Types
namespace Srgn.Render

open Srgn.Types

/-- A line retains its LF, if present. Spans are half-open UTF-8 byte
    intervals relative to the start of this line. -/
private structure Row where
  text : String
  spans : List Span

private structure Builder where
  rowsRev : List Row := []
  partsRev : List String := []
  spansRev : List Span := []
  column : Nat := 0

/-- One nonempty fragment of *one piece* on a single line. Do not merge
    adjacent spans: even two adjacent regex hits have distinct ranges. -/
private def addPart (b : Builder) (hit : Bool) (part : String) : Builder :=
  if part.isEmpty then b
  else
    let stop := b.column + part.utf8ByteSize
    { b with
      partsRev := part :: b.partsRev
      spansRev := if hit then ⟨b.column, stop⟩ :: b.spansRev else b.spansRev
      column := stop }

private def endRow (b : Builder) : Builder :=
  { rowsRev := ⟨String.join b.partsRev.reverse, b.spansRev.reverse⟩ :: b.rowsRev }

/-- Put back each separator consumed by splitOn. It belongs to the piece
    containing it, and therefore also to that piece's range when in scope. -/
private def addParts (hit : Bool) : List String → Builder → Builder
  | [], b => b
  | [tail], b => addPart b hit tail
  | part :: next :: rest, b =>
      addParts hit (next :: rest) (endRow (addPart b hit (part ++ "\n")))

private def rows (after : Bool) (pieces : List (Bool × String × String)) : List Row :=
  let b := pieces.foldl (init := ({} : Builder)) fun b (hit, old, new) =>
    addParts hit ((if after then new else old).splitOn "\n") b
  -- A final LF already completed its row. It does not begin a phantom row.
  (if b.partsRev.isEmpty then b else endRow b).rowsRev.reverse

private def colorize (code s : String) : String := "\x1b[" ++ code ++ "m" ++ s ++ "\x1b[0m"

private def styled (code s : String) : String :=
  let lineParts : List String → List String := fun parts => parts.mapIdx fun i t =>
    if i+1 < parts.length then colorize code t ++ "\n"
    else if t.isEmpty then "" else colorize code t
  String.join (lineParts (s.splitOn "\n"))

private def formatRow (filename : String) (tty ansi numbered onlyMatching : Bool)
    (line : Nat) (r : Row) : String :=
  if onlyMatching && r.spans.isEmpty then ""
  else
    let num := if numbered then (if tty && ansi then colorize "32" (toString line) else toString line) ++ ":" else ""
    if tty then num ++ r.text
    else
      let ranges := ";".intercalate (r.spans.map fun s => toString s.start ++ "-" ++ toString s.stop)
      filename ++ ":" ++ num ++ ranges ++ ":" ++ r.text

private def frameFile (filename body : String) (tty ansi : Bool) : String :=
  if filename == "(stdin)" || body.isEmpty then body
  else if tty then (if ansi then colorize "35" filename else filename) ++ "\n" ++ body ++ "\n"
  else body

/-- Render the post-action view, or paired original/post-action rows for a
    dry run. The caller supplies effective tty detection and removes squeezed
    pieces before this point. Tty layout does not imply ANSI colors.

    File search output is framed for stdout. Outside search mode the result
    is the transformed content; file writes and printing names of changed
    files belong to the caller. -/
def render (cfg : Config) (filename : String) (tty : Bool)
    (pieces : List (Bool × String × String)) : String :=
  let dry := cfg.has "dry-run"
  let search := dry || (!cfg.langs.isEmpty && !cfg.active)
  let numbered := search || cfg.has "line-numbers"
  let onlyMatching := search || cfg.has "only-matching"
  if !numbered && !onlyMatching then String.join (pieces.map (·.2.2))
  else
    let ansi := cfg.has "ansi-output"
    let emit := formatRow filename tty ansi numbered onlyMatching
    let pieces := if ansi && search then pieces.map fun (hit,x,y) =>
        if hit then (true, if dry then styled "1;31" x else x, if tty then styled (if dry then "1;32" else "1;31") y else y)
        else (false,x,y)
      else pieces
    let newRows := rows true pieces
    let body := if dry then
        -- Zip before filtering, even if a replacement changed the line count.
        String.join (((rows false pieces).zip newRows).mapIdx fun i (old, new) =>
          emit (i + 1) old ++ emit (i + 1) new)
      else String.join (newRows.mapIdx fun i r => emit (i + 1) r)
    if search then frameFile filename body tty ansi else body

end Srgn.Render
