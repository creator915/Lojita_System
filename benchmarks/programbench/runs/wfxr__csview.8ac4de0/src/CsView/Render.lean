import CsView.Types
import CsView.Width
namespace CsView.Render

open CsView.Types

-- Ends and interior separator of a physical table line. Empty strings are
-- distinct from an absent rule: even a zero-column row ends with a newline.
private structure Marks where
  left : String
  joint : String
  right : String

private def uniform (s : String) : Marks := ⟨s, s, s⟩

private structure Theme where
  row : Marks
  fill : Char := '─'
  top : Option Marks := none
  middle : Option Marks := none
  bottom : Option Marks := none
  divideBody : Bool := false

private def box (tl tr bl br : String) (grid : Bool := false) : Theme :=
  { row := uniform "│", top := some ⟨tl, "┬", tr⟩,
    middle := some ⟨"├", "┼", "┤"⟩, bottom := some ⟨bl, "┴", br⟩, divideBody := grid }

private def theme : Style → Theme
  | .none       => { row := uniform "" }
  | .ascii      =>
    let rule := some (uniform "+")
    { row := uniform "|", fill := '-', top := rule, middle := rule, bottom := rule }
  | .ascii2     => { row := ⟨" ", "|", " "⟩, fill := '-', middle := some ⟨" ", "+", " "⟩ }
  | .sharp      => box "┌" "┐" "└" "┘"
  | .rounded    => box "╭" "╮" "╰" "╯"
  | .reinforced => box "┏" "┓" "┗" "┛"
  | .markdown   => { row := uniform "|", fill := '-', middle := some (uniform "|") }
  | .grid       => box "┌" "┐" "└" "┘" true

private def firstBody (cfg : Config) : Nat := if cfg.noHeaders then 0 else 1

-- The first record fixes the CSV arity. Only body records count toward the
-- sample size and the width of the optional sequence-number column.
private def columnSizes (cfg : Config) (sample : Array Row) : Array Nat := Id.run do
  let sampledBody := sample.size - firstBody cfg
  -- Reserve space for the next sequence label (nine sampled rows already
  -- reserve two digits), even when EOF falls exactly at the boundary.
  let mut sizes := if cfg.number then #[(toString (sampledBody + 1)).length] else #[]
  for col in [:(sample.getD 0 #[]).size] do
    let mut w := 0
    for record in sample do
      w := max w (CsView.Width.width (record.getD col ""))
    sizes := sizes.push w
  return sizes

private def copies (ch : Char) (n : Nat) : String := String.ofList (List.replicate n ch)

private def cell (s : String) (size padding : Nat) (align : Align) : String := Id.run do
  let used := CsView.Width.textWidth s
  let (shown, gap) := if used ≤ size then (s, size - used) else
    let clipped := CsView.Width.truncate s size
    (clipped, size - CsView.Width.textWidth clipped)
  let before := match align with
    | .left => 0
    | .center => gap / 2
    | .right => gap
  return copies ' ' (padding + before) ++ shown ++ copies ' ' (padding + (gap - before))

private def line (indent : String) (m : Marks) (sizes : Array Nat)
    (piece : Nat → Nat → String) : String := Id.run do
  let mut out := indent ++ m.left
  for j in [:sizes.size] do
    if j != 0 then out := out ++ m.joint
    out := out ++ piece j (sizes.getD j 0)
  return out ++ m.right ++ "\n"

private def ruleLine (indent : String) (marks : Option Marks) (fill : Char)
    (sizes : Array Nat) (padding : Nat) : String :=
  match marks with
  | none => ""
  | some m => line indent m sizes fun _ w => copies fill (w + 2 * padding)

private def rowLine (cfg : Config) (indent : String) (marks : Marks) (sizes : Array Nat)
    (align : Align) (label : String) (row : Row) : String :=
  line indent marks sizes fun j w =>
    let s := if cfg.number then (if j == 0 then label else row.getD (j-1) "")
             else row.getD j ""
    cell s w cfg.padding align

-- Once opened, a table retains only its geometry, never any CSV records.
private structure Layout where
  sizes : Array Nat
  decor : Theme
  indent : String
  middle : String

private def makeLayout (cfg : Config) (sample : Array Row) : Layout :=
  let sizes := columnSizes cfg sample
  let decor := theme cfg.style
  let indent := copies ' ' cfg.indent
  let middle := if cfg.noHeaders && !decor.divideBody then ""
                else ruleLine indent decor.middle decor.fill sizes cfg.padding
  ⟨sizes, decor, indent, middle⟩

private inductive Phase where
  | sampling (pending : Array Row)
  | writing (layout : Layout) (printedBody : Nat)
  | finished
  deriving Inhabited

/-- State of one render stream. Use the same configuration for all its feeds. -/
structure Stream where
  private mk ::
  private phase : Phase := .sampling #[]
  deriving Inhabited

def start : Stream := ⟨.sampling #[]⟩

-- A divider belongs to the *next* body slot. This also accounts for the
-- divider before a bad record in grid mode, without speculating at chunk ends.
private def beforeBody (cfg : Config) (tab : Layout) (printed : Nat) (out : String) : String :=
  let divide := if printed == 0 then !cfg.noHeaders else tab.decor.divideBody
  if divide then out ++ tab.middle else out

private def emitRows (cfg : Config) (tab : Layout) (printed : Nat) (prior : String)
    (rows : Array Row) (first : Nat) : Nat × String := Id.run do
  let draw := rowLine cfg tab.indent tab.decor.row tab.sizes cfg.bodyAlign
  let mut count := printed
  let mut out := prior
  for i in [first:rows.size] do
    out := beforeBody cfg tab count out
    count := count + 1
    let label := if cfg.number then toString count else ""
    out := out ++ draw label (rows.getD i #[])
  return (count, out)

private def emitBatch (cfg : Config) (tab : Layout) (printed : Nat) (prior : String)
    (batch : Parsed) (first : Nat) (eof : Bool) : Stream × String :=
  let (n, out) := emitRows cfg tab printed prior batch.rows first
  if batch.error.isSome then (⟨.finished⟩, beforeBody cfg tab n out)
  else if eof then
    (⟨.finished⟩, out ++ ruleLine tab.indent tab.decor.bottom tab.decor.fill tab.sizes cfg.padding)
  else (⟨.writing tab n⟩, out)

private def appendPrefix (saved fresh : Array Row) (n : Nat) : Array Row :=
  if n == 0 then saved else
    let part := if n == fresh.size then fresh else fresh.extract 0 n
    if saved.isEmpty then part else saved ++ part

/-- Consume only new records and return only newly available stdout. A positive
    sniff limit opens the table at its Nth successful body row; zero waits for
    EOF. Errors are terminal even without EOF. A finished stream is silent. -/
def feed (cfg : Config) (st : Stream) (batch : Parsed) (eof : Bool) : Stream × String :=
  match st.phase with
  | .finished => (st, "")
  | .writing tab printed => emitBatch cfg tab printed "" batch 0 eof
  | .sampling saved =>
    let limit := firstBody cfg + cfg.sniff
    let full := cfg.sniff != 0 && saved.size + batch.rows.size ≥ limit
    if !full && batch.error.isSome then (⟨.finished⟩, "")
    else
      let take := if full then limit - saved.size else batch.rows.size
      let sample := appendPrefix saved batch.rows take
      if !full && !eof then (⟨.sampling sample⟩, "")
      else
        let tab := makeLayout cfg sample
        let top := ruleLine tab.indent tab.decor.top tab.decor.fill tab.sizes cfg.padding
        let head := if cfg.noHeaders then top else
          top ++ rowLine cfg tab.indent tab.decor.row tab.sizes cfg.headerAlign "#" (sample.getD 0 #[])
        let (n, out) := emitRows cfg tab 0 head sample (firstBody cfg)
        emitBatch cfg tab n out batch take eof

/-- Render the whole parsed input to stdout, as a single final feed. -/
def render (cfg : Config) (p : Parsed) : String := (feed cfg start p true).2

end CsView.Render
