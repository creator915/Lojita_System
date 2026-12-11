import Dutree.Types
import Dutree.Colors
import Dutree.TextWidth
import LojitaCtx.Posix.Types
namespace Dutree.Render
open Dutree.Types

private def copies (n : Nat) (c : Char) : String :=
  String.ofList (List.replicate n c)

private def spaces (n : Nat) : String := copies n ' '

private def padLeft (width : Nat) (s : String) : String :=
  spaces (width - s.length) ++ s

-- Round to hundredths in the selected IEC unit. On an exact tie keep the
-- even hundredth, including when the round carries into the integer part.
private def scaled (n divisor : Nat) (unit : String) : String := Id.run do
  let q := n * 100 / divisor
  let r := n * 100 % divisor
  let h := if 2*r > divisor || (2*r == divisor && q % 2 == 1) then q+1 else q
  let frac := h % 100
  return toString (h / 100) ++ "." ++ (if frac < 10 then "0" else "") ++
    toString frac ++ " " ++ unit

private def formatSize (bytes : Bool) (n : Nat) : String :=
  if bytes || n < 1024 then toString n ++ " B"
  else if n < 1024^2 then scaled n 1024 "KiB"
  else if n < 1024^3 then scaled n (1024^2) "MiB"
  else if n < 1024^4 then scaled n (1024^3) "GiB"
  else if n < 1024^5 then scaled n (1024^4) "TiB"
  else if n < 1024^6 then scaled n (1024^5) "PiB"
  else scaled n (1024^6) "EiB"

private structure Layout where
  nameLimit : Nat
  bars : Nat
  gap : String
  bytes : Bool
  ascii : Bool
  rules : Colors.Rules

private def layout (opts : Options) (cols : Nat) (lsColors : String) : Layout :=
  -- The name column is at least 25 cells. Wide terminals give it a
  -- quarter of the space left after reserving the numeric information.
  let nameLimit := max 25 ((cols - 15) / 4)
  { nameLimit, bars := cols - nameLimit - 23, gap := if cols < 48 then "" else " ", bytes := opts.bytes, ascii := opts.ascii,
    rules := if opts.ascii then [] else Colors.readRules lsColors }

private def nameField (l : Layout) (indent : String) (depth : Nat) (last : Bool)
    (e : Entry) : String :=
  let stem := if last then "└─ " else "├─ "
  let (visible, unused) := TextWidth.clip e.name.toList (l.nameLimit - 3*(depth+1)) ""
  indent ++ stem ++ Colors.paint (Colors.style l.rules e) visible ++ spaces (unused+1)

-- The leading (unlit) columns at the top are spaces. As subtrees split
-- their parent's lit segment, the remainder gets a shade for that level.
private def shade (ascii : Bool) (depth : Nat) : Char :=
  match depth with
  | 0 => ' '
  | 1 => if ascii then '#' else '░'
  | 2 => if ascii then '#' else '▒'
  | 3 => if ascii then '#' else '▓'
  | _ => if ascii then '#' else '█'

private def filled (width size refSize : Nat) : Nat :=
  min width ((width + 1) * size / refSize - 1)

private def largest (children : List Tree) : Nat :=
  children.foldl (fun m t => max m t.info.size) 0

private structure Context where
  indent : String
  depth : Nat          -- number of non-root ancestors
  inherited : String   -- columns already fixed by earlier ancestors
  available : Nat      -- lit segment available for the current split
  refSize : Nat        -- largest sibling at the top, parent size below it
  parentSize : Nat     -- denominator of the displayed percentage

mutual
private def draw (l : Layout) (c : Context) (last : Bool) (t : Tree) (out : String) : String :=
  match t with
  | .node e children =>
    let inner := filled c.available e.size c.refSize
    let bg := c.inherited ++ copies (c.available - inner) (shade l.ascii c.depth)
    let bar := bg ++ copies inner (if l.ascii then '#' else '█')
    let row := nameField l c.indent c.depth last e ++ "│" ++ l.gap ++ bar ++ "│ " ++
      padLeft 3 (toString (100 * e.size / c.parentSize)) ++ "% " ++
      padLeft 13 (formatSize l.bytes e.size) ++ "\n"
    let down := c.indent ++ (if last then "   " else "│  ")
    rows l ⟨down, c.depth+1, bg, inner, e.size, e.size⟩ children (out ++ row)

private def rows (l : Layout) (c : Context) (ts : List Tree) (out : String) : String :=
  match ts with
  | [] => out
  | t :: rest =>
    if 3 * (c.depth+1) > l.nameLimit then out
    else rows l c rest (draw l c rest.isEmpty t out)
end

def header (opts : Options) (root : Tree) : String :=
  "[ " ++ root.info.name ++ " " ++ formatSize opts.bytes root.info.size ++ " ]\n"

def render (opts : Options) (cols : Nat) (lsColors : String) (root : Tree) : String :=
  let l := layout opts cols lsColors
  let e := root.info
  rows l ⟨"", 0, "", l.bars, largest root.children, e.size⟩ root.children (header opts root)

def report (opts : Options) (cols : Nat) (lsColors : String) (pid : Nat) (root : Tree) : Output :=
  if cols < 47 && !root.children.isEmpty then
    -- Detect an unrepresentable layout before constructing any bar.
    { out := header opts root, code := 101
      trailingOut := if root.children.length == 1 then "└─ " else "├─ "
      err := "\nthread 'main' (" ++ toString pid ++ ") panicked at library/alloc/src/raw_vec/mod.rs:28:5:\n" ++
             "capacity overflow\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n" }
  else { out := render opts cols lsColors root }

end Dutree.Render
