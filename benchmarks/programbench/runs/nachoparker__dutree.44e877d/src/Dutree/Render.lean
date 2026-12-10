import Dutree.Types
import Dutree.Colors
import Dutree.Order
import Dutree.Columns
namespace Dutree.Render

open Dutree.Types Dutree.Columns

private def scaled (n unit : Nat) (sym : String) : String :=
  let h := n * 100
  let q := h / unit
  let r := (h % unit) * 2
  -- Round the last decimal digit to nearest, ties to even.
  let c := if r > unit || (r == unit && q % 2 == 1) then q+1 else q
  let frac := c % 100
  toString (c / 100) ++ "." ++ (if frac < 10 then "0" else "") ++
    toString frac ++ " " ++ sym

private def sizeText (bytes : Bool) (n : Nat) : String :=
  if bytes || n < 1024 then toString n ++ " B"
  else if n < 1024^2 then scaled n 1024 "KiB"
  else if n < 1024^3 then scaled n (1024^2) "MiB"
  else if n < 1024^4 then scaled n (1024^3) "GiB"
  else if n < 1024^5 then scaled n (1024^4) "TiB"
  else if n < 1024^6 then scaled n (1024^5) "PiB"
  else scaled n (1024^6) "EiB"

private def padLeft (n : Nat) (s : String) : String :=
  repeatCell (n - s.length) ' ' ++ s

private def heading (bytes : Bool) (name : String) (size : Nat) : String :=
  "[ " ++ name ++ " " ++ sizeText bytes size ++ " ]\n"

private def descending (xs : List Tree) : List Tree :=
  Dutree.Order.sorted xs

-- Sort only surviving siblings. Reverse the fold's cons list before the
-- sort so both the small-range and partition paths start in input order.
private def arrange (aggr : Option Nat) (xs : List Tree) : List Tree :=
  match aggr with
  | none => descending xs
  | some threshold =>
    let (keep, small) := xs.foldl (fun (st : List Tree × Nat) x =>
      if x.size < threshold then (st.1, st.2 + x.size)
      else (x :: st.1, st.2)) ([], 0)
    let ys := descending keep.reverse
    if small == 0 then ys else ys ++ [.node "<aggregated>" small []]

private def shade (ascii : Bool) : Nat → Char
  | 0 => ' '
  | 1 => if ascii then '#' else '░'
  | 2 => if ascii then '#' else '▒'
  | 3 => if ascii then '#' else '▓'
  | _ => if ascii then '#' else '█'

-- inherited is the immutable portion on the left of a descendant's bar.
-- slots is the capacity against which its new span is measured; live counts
-- the still-paintable cells (the leading separator gap is never painted).
private structure Scale where
  baseSize : Nat
  slots : Nat
  live : Nat
  inherited : String
  level : Nat

private def descendScale (ascii : Bool) (s : Scale) (n : Nat) : Scale :=
  let slots := min s.slots (n * s.slots / s.baseSize)
  let live := slots - 1
  { baseSize := n, slots, live, level := s.level + 1,
    inherited := s.inherited ++ repeatCell (s.live - live) (shade ascii s.level) }

private def barText (ascii : Bool) (s : Scale) : String :=
  s.inherited ++ repeatCell s.live (if ascii then '#' else '█')

private def visit (row : Tree → Bool → String → String) : List Tree → String → String
  | [], out => out
  | t :: ts, out => visit row ts (row t ts.isEmpty out)

-- Fuel is bounded by the name-column geometry, not by the size of the tree.
-- The output accumulator is threaded left to right; each sibling group is
-- prepared once and children below the depth/width cut are never traversed.
private def rows (opts : Options) (palette : Dutree.Colors.Palette) :
    Nat → String → Nat → Scale → Nat → List Tree → String → String
  | 0, _, _, _, _, _, out => out
  | more + 1, lead, room, scale, parentSize, group, out =>
    visit (fun t last acc =>
      let sub := descendScale opts.ascii scale t.size
      let line := lead ++ (if last then "└─ " else "├─ ") ++ label t.name room (Dutree.Colors.paint palette t.name t.mark) ++
        " │" ++ barText opts.ascii sub ++ "│ " ++
        padLeft 3 (toString (100 * t.size / parentSize)) ++ "% " ++
        padLeft 13 (sizeText opts.bytes t.size) ++ "\n"
      let acc := acc ++ line
      if more == 0 || t.children.isEmpty then acc else
        rows opts palette more (lead ++ (if last then "   " else "│  ")) (room - 3)
          sub t.size (arrange opts.aggr t.children) acc
    ) group out

/-- Render scanned sizes without consulting the filesystem. A singleton has
its own heading; otherwise the heading denotes a synthetic collection. Depth
counts from each argument's root, not from that synthetic heading. -/
def render (opts : Options) (roots : List Tree) (width : Nat := 80) (colors : Dutree.Colors.Palette := []) : String :=
  let palette := if opts.ascii then [] else colors
  let labelEnd := width / 3
  let capacity := (labelEnd - 2) / 3
  let fromTop := fun (depth : Nat) (name : String) (n : Nat) (aggr : Option Nat) (xs : List Tree) =>
    let headLine := heading opts.bytes name n
    if depth == 0 then headLine else
      let group := arrange aggr xs
      let largest := group.foldl (fun v t => max v t.size) 0
      let slots := width - labelEnd - 21
      rows opts palette depth "" (labelEnd - 4)
        ⟨largest, slots, slots, "", 0⟩ n group headLine
  match roots with
  | [r] =>
    fromTop (min capacity (opts.depth.getD capacity)) (Dutree.Colors.paint palette r.name r.mark r.name) r.size opts.aggr r.children
  | _ =>
    let n := roots.foldl (fun v t => v + t.size) 0
    fromTop (min capacity (opts.depth.getD capacity + 1)) "<collection>" n none roots

end Dutree.Render
