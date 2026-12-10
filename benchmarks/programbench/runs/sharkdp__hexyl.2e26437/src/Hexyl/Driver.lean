import LojitaCtx.Posix.Syscall
import Hexyl.Types
import Hexyl.Count
import Hexyl.Pigments
import Hexyl.Layout
import Hexyl.Settings
import Hexyl.Stream
import Hexyl.Runtime
namespace Hexyl.Driver

open Hexyl.Types
open Hexyl.Settings (Display)
open Hexyl.Stream (Printer Rows)
open Hexyl.Runtime (SeekPlan Interface)
open LojitaCtx.Posix (Whence)

/-- Byte-count errors from this phase precede both seeking and formatting. -/
def planSeek (o : Options) : Except String (Option SeekPlan) := do
  let block ← Hexyl.Count.blockSize o.blockSize
  if o.blockSize.startsWith "0x" then return none
  match o.skip with
  | none => return some {block}
  | some raw =>
    let n ← Hexyl.Count.skip block raw
    let w := if raw.startsWith "-" then Whence.end else if raw.startsWith "+" then Whence.cur else Whence.set
    return some {block, delta := n, whence := some w}

def rows (o : Options) (f : Format) : Rows := {
  width := 8 * f.panels
  heading := Hexyl.Layout.header f
  dataLine := Hexyl.Layout.row f
  empty := Hexyl.Layout.emptyView f
  star := Hexyl.Layout.starRow f
  finalPosition := fun pos => Hexyl.Layout.row f pos []
  ending := Hexyl.Layout.footer f
  squeeze := !o.noSqueezing
}

/-- Complete argument normalization only after input selection and positioning. -/
def makePrinter (o : Options) (d : Display) (block start : Nat) : Except String (Printer × Option Nat) := do
  let len ← match o.length with
    | none => pure none
    | some raw => some <$> Hexyl.Count.length block raw
  let offset ← Hexyl.Count.displayOffset block o.displayOffset
  let radix ← Hexyl.Count.base o.base
  let panels ← match o.panels with
    | none | some "auto" => pure none
    | some raw => some <$> Hexyl.Count.panels raw
  if o.includeMode then return (.cArray (o.file.map Hexyl.Stream.identifier) 0, len)
  let f := Hexyl.Settings.format o d radix panels
  return (.dump {rows := rows o f, pos := start + offset}, len)

def interface (parse : List String → Command) : Interface := {
  parse, planSeek, printer := makePrinter
  legend := fun _ d => Hexyl.Pigments.colorTable (Hexyl.Settings.palette d)
}

end Hexyl.Driver
