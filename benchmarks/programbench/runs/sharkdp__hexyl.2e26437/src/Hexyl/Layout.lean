import Hexyl.Types
import Hexyl.Pigments
namespace Hexyl.Layout
open Hexyl.Types

private def fill (n : Nat) (c : Char) : String := String.ofList (List.replicate n c)

private def byteWidth (f : Format) : Nat :=
  match f.base with
  | 2 => 8
  | 8 | 10 => 3
  | _ => 2

private def group (f : Format) : Nat :=
  match f.groupSize with
  | 2 => 2
  | 4 => 4
  | 8 => 8
  | _ => 1

/-- Width between the two borders, including both margins. -/
private def panelWidth (f : Format) : Nat :=
  8 * byteWidth f + 8 / group f + 1

private def frame (f : Format) (top : Bool) : String :=
  if f.border == "none" then "" else
    let ascii := f.border == "ascii"
    let l := if ascii then "+" else if top then "┌" else "└"
    let mid := if ascii then "+" else if top then "┬" else "┴"
    let r := if ascii then "+" else if top then "┐" else "┘"
    let rule := if ascii then '-' else '─'
    let widths := (if f.position then [8] else []) ++ List.replicate f.panels (panelWidth f) ++
      (if f.chars then List.replicate f.panels 8 else [])
    l ++ String.intercalate mid (widths.map fun n => fill n rule) ++ r ++ "\n"

def header (f : Format) : String := frame f true

def footer (f : Format) : String := frame f false

/-- The empty-input notice is a fixed two-panel Unicode row (not a zero-byte data row). -/
def emptyRow (f : Format) : String :=
  let w := panelWidth { f with base := 16 }
  let msg := " No content"
  "│" ++ (if f.position then "        │" else "") ++ msg ++ fill (w - msg.length) ' ' ++
    "│" ++ fill w ' ' ++ "│" ++ (if f.chars then "        │        │" else "") ++ "\n"

/-- On empty input, even the frame widths are computed as for hexadecimal. -/
def emptyView (f : Format) : String :=
  let hex := { f with base := 16 }
  header hex ++ emptyRow hex ++ footer hex

private def offsetText (n : Nat) : String :=
  let s := (String.ofList (Nat.toDigits 16 n)).toLower
  let k := s.length
  fill (max 8 (k + k % 2) - k) '0' ++ s

private def byteText (base width : Nat) (b : UInt8) : String :=
  let s := (String.ofList (Nat.toDigits base b.toNat)).toLower
  fill (width - s.length) '0' ++ s

private def reverseGroups (g : Nat) : Nat → Bytes → Bytes
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, bs => (bs.take g).reverse ++ reverseGroups g n (bs.drop g)

/-- Paint a single panel. A color run includes inter-group spaces and trailing
padding. It stops at the border; each panel gets its own reset even when blank. -/
private def field (f : Format) (numeric : Bool) (bytes : Bytes) : String := Id.run do
  let g := group f
  let d := byteWidth f
  let bs := if numeric && f.little && g != 1 then reverseGroups g (8 / g) bytes else bytes
  let mut s := ""
  let mut prev := ""
  let mut k := 0
  for b in bs do
    if numeric && k != 0 && k % g == 0 then s := s ++ " "
    if f.colored then
      let next := Hexyl.Pigments.ink f b
      if next != prev then s := s ++ next
      prev := next
    s := s ++ (if numeric then byteText f.base d b else Hexyl.Pigments.glyph f b)
    k := k + 1
  let padding := if numeric then panelWidth f - 2 - (k * d + (k - 1) / g) else 8 - k
  return s ++ fill padding ' ' ++ (if f.colored then "\x1b[39m" else "")

private def dataRow (f : Format) (addr : Option Nat) (bs : Bytes) : String := Id.run do
  let wall := if f.border == "none" then " " else if f.border == "ascii" then "|" else "│"
  let split := if f.border == "unicode" then "┊" else wall
  let color := if f.colored then f.offsetColor else ""
  let reset := if f.colored then "\x1b[39m" else ""
  let pos := if !f.position then "" else
    match addr with
    | none => "*" ++ reset ++ "       " ++ wall
    | some n => offsetText n ++ reset ++ wall
  let mut numbers := wall ++ color ++ pos
  let mut chars := ""
  let mut rest := bs
  for i in [:f.panels] do
    let sep := if i + 1 == f.panels then wall else split
    let lead := if i == 0 && !f.position && bs.isEmpty then color ++ "*" ++ reset else " "
    let part := rest.take 8
    numbers := numbers ++ lead ++ field f true part ++ " " ++ sep
    if f.chars then chars := chars ++ field f false part ++ sep
    rest := rest.drop 8
  return numbers ++ chars ++ "\n"

/-- An empty byte list here denotes the final offset following a squeezed run. -/
def row (f : Format) (offset : Nat) (bytes : Bytes) : String :=
  dataRow f (some offset) bytes

def starRow (f : Format) : String := dataRow f none []

end Hexyl.Layout
