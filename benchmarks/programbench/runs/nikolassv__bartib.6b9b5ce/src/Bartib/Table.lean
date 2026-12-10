import Bartib.Display
namespace Bartib.Table

def paint (style s : String) : String :=
  if style.isEmpty then s else "\x1b[" ++ style ++ "m" ++ s ++ "\x1b[0m"

def fill (c : Char) (n : Nat) : String := String.ofList (List.replicate n c)

def pad (c : Char) (w : Nat) (s : String) : String := s ++ fill c (w - s.length)

/-- Physical cells use non-breaking spaces for padding and one ordinary space
    as the column separator. An exhausted column is printed without styling. -/
def line (widths : List Nat) (style : String) (cells : List String) : String :=
  let cols := List.zipWith (fun w s => (w, Bartib.Display.wrap w s)) widths cells
  let height := cols.foldl (fun m col => max m col.2.length) 1
  String.join ((List.range height).map fun i =>
    String.join (cols.map fun (w, parts) =>
      let cell := match parts[i]? with
        | none => fill '\u00a0' w
        | some s => paint style (pad '\u00a0' w s)
      cell ++ " ") ++ "\n")

def reportLabel (totalWidth : Nat) (heading : Bool) (label : String) : String :=
  let indent := if heading then 0 else 4
  let w := totalWidth - indent
  let label := (label.drop indent).toString
  let pieces := Bartib.Display.wrap w label
  let margin := fill ' ' indent
  String.intercalate "\n" (pieces.dropLast.map (margin ++ ·) ++ [margin ++ pad '.' w (pieces.getLast?.getD "")])

end Bartib.Table
