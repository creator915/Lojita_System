import Bob.Types
import Bob.Input
import Bob.Patterns
import Bob.Ascii
import Bob.Unicode
import Bob.Geometry
import Bob.Number
import Bob.Svg
import Std.Data.HashSet.Basic
namespace Bob.Diagram
open Bob.Types

def glyph (g : Grid) (cell : Nat × Nat) : List Frag :=
  let (x,y) := cell
  let c := charAt g x y
  let recog := if c.toNat < 128 then Bob.Ascii.glyph g x y else Bob.Unicode.rawGlyph g x y
  recog.getD [.text ⟨Int.ofNat (x*8+2), Int.ofNat (y*16+12)⟩ (String.singleton c)]

abbrev Cells := List (Nat × Nat)

private def tagged (g : Grid) (cells : Cells) :=
  cells.flatMap fun c => (glyph g c).map fun f => (c,f)

private def stage (g : Grid) (cells : Cells) : Bob.Geometry.Drawing × Cells :=
  if let some (f,used) := Bob.Patterns.recognizeAt g cells then
    let mask := used.foldl (fun (s : Std.HashSet (Nat × Nat)) c => s.insert c) {}
    ({approved := [f]},cells.filter fun c => !mask.contains c)
  else
    let (drawing,live) := Bob.Geometry.analyze (tagged g cells) true
    (drawing, if drawing.approved.isEmpty then [] else cells.filter live.contains)

private def remainingGrid (g : Grid) (cells kept : Cells) : Grid :=
  let set := kept.foldl (fun (s : Std.HashSet (Nat × Nat)) c => s.insert c) {}
  cells.foldl (fun (m : Grid) (x,y) =>
    if set.contains (x,y) then m else m.modify y (fun row => row.set! x ' ')) g

def diagramPart (g : Grid) : Nat → Cells → Bob.Geometry.Drawing
  | 0,cells => (Bob.Geometry.analyze (tagged g cells) false).1
  | n+1,cells =>
    let (drawing,rest) := stage g cells
    if drawing.approved.isEmpty || rest.isEmpty then drawing else
      let smaller := remainingGrid g cells rest
      (Bob.Input.cellClusters rest drawing.links).foldl (fun acc part => acc.thenDo (diagramPart smaller n part))
        {approved := drawing.approved}

def draw (opts : Options) (source : String) : String :=
  let p := Bob.Input.prepare source
  let drawings := p.components.map (diagramPart p.grid 2)
  Bob.Svg.render opts p.width p.height p.legend (Bob.Geometry.renderOrder (Bob.Number.parse opts.scale) drawings p.quotes)

end Bob.Diagram
