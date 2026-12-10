import Minimap.Types
namespace Minimap.Display

private inductive Mode where
  | plain | escape | intermediate | control | osc | stringControl

/-- Render user-supplied diagnostic fragments as unstyled text. This does not
    change the actual argument used for option matching or opening a file. -/
private def next (st : Mode × String) (c : Char) : Mode × String :=
  let (mode, acc) := st
  let n := c.toNat
  if n == 27 then (.escape, acc)
  else if n == 24 || n == 26 then (.plain, acc)
  else match mode with
    | .osc => (if n == 7 then .plain else .osc, acc)
    | .stringControl => (.stringControl, acc)
    | m =>
      if n == 9 || n == 10 || n == 12 || n == 13 then (.plain, acc.push c)
      else if n < 32 || n == 127 then (m, acc)
      else match m with
        | .plain => (.plain, acc.push c)
        | .escape =>
          if n == 91 then (.control, acc)
          else if n == 93 then (.osc, acc)
          else if n == 80 || n == 88 || n == 94 || n == 95 then (.stringControl, acc)
          else if n < 48 then (.intermediate, acc)
          else if n <= 126 then (.plain, acc)
          else (.escape, acc)
        | .intermediate => (if 48 <= n && n <= 126 then .plain else .intermediate, acc)
        | .control => (if 64 <= n && n <= 126 then .plain else .control, acc)
        | m' => (m', acc)

def visible (s : String) : String := (s.foldl next (.plain, "")).2

end Minimap.Display
