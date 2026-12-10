import Minimap.Types
import Minimap.Rows
namespace Minimap.Raster

open Minimap.Types

/-- Floor a scaled coordinate. Scales reaching this function are nonnegative. -/
private def scaled (k : Nat) (s : Float) : Nat :=
  Minimap.Rows.bucket s k

/-- Half-open horizontal interval in dots. -/
private structure Run where
  start : Nat
  stop : Nat

private def toRun (h : Float) : Span → Run
  | none => ⟨0, 0⟩
  | some (l, r) => ⟨scaled l h, scaled (r+1) h⟩

private def Run.mask (r : Run) (x left right : Nat) : Nat :=
  (if r.start ≤ x ∧ x < r.stop then left else 0) +
  (if r.start ≤ x+1 ∧ x+1 < r.stop then right else 0)

/-- An output cursor points to a cell, not a UTF-8 byte. This lets even a
    single very wide source line span several bounded POSIX writes. -/
structure Cursor where
  block : Nat := 0
  col : Nat := 0
  deriving Inhabited

inductive Fault where
  | capacity
  | fieldWidth
  | allocation (bytes : Nat)

inductive Progress where
  | done
  | more (cursor : Cursor)
  | fail (reason : Fault)

/-- Paint a bounded batch, which may end inside a braille line.
    Runs are half-open in dot coordinates; ASCII padding is in cells. -/
def paintChunk (cfg : Config) (rows : Array Span) (p : Cursor) : String × Progress := Id.run do
  let blocks := (rows.size + 3) / 4
  let h := cfg.hScale
  let mut acc := ""
  let mut col := p.col
  for block in [p.block:blocks] do
    let y := block * 4
    let a := toRun h (rows.getD y none)
    let b := toRun h (rows.getD (y+1) none)
    let c := toRun h (rows.getD (y+2) none)
    let d := toRun h (rows.getD (y+3) none)
    let width := max (scaled 1 h) (max (max a.stop b.stop) (max c.stop d.stop))
    let cells := (width + 1) / 2
    if cells > 0x7fffffffffffffff then return (acc, .fail .capacity)
    if cells >= 0x800000000000 then return (acc, .fail (.allocation cells))
    if cfg.padding > 65535 then return (acc, .fail .fieldWidth)
    let total := max cfg.padding cells
    let stop := min total (col + max 1 ((32768 - acc.utf8ByteSize) / 3))
    for j in [col:min cells stop] do
      let x := j * 2
      let bits := a.mask x 1 8 + b.mask x 2 16 + c.mask x 4 32 + d.mask x 64 128
      acc := acc.push (Char.ofNat (0x2800 + bits))
    for _ in [max cells col:stop] do
      acc := acc.push ' '
    if stop < total then return (acc, .more ⟨block,stop⟩)
    acc := acc.push '\n'
    col := 0
    if acc.utf8ByteSize >= 32765 && block+1 < blocks then
      return (acc, .more ⟨block+1,0⟩)
  return (acc, .done)

end Minimap.Raster
