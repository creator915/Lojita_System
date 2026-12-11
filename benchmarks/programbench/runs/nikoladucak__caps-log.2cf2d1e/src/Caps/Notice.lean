import Caps.Types
namespace Caps.Notice

def rep (ch : Char) (n : Nat) := String.ofList (List.replicate n ch)
def fill (s : String) (w : Nat) := (s.take w).toString ++ rep ' ' (w-s.length)

def row (s : String) (w : Nat) : String :=
  if w < 2 then ("│".take w).toString else "│" ++ fill s (w-2) ++ "│"

def centerText (s : String) (width : Nat) :=
  fill (rep ' ' ((width - s.length)/2) ++ s) width

def bar (l r : String) (w : Nat) := (l ++ rep '─' (w-2) ++ r).take w |>.toString

def draw (cols rows : Nat) (msg : String) (confirm : Bool) : String :=
  let text := (msg.replace "\n" "").replace "\t" ""
  let blank := row "" cols
  let title := ("╭Loading..." ++ rep '─' (cols-12) ++ "╮").take cols |>.toString
  let middle := rows / 2
  let body := (List.range rows).map fun i =>
    if i == 0 then title
    else if i == rows-1 then bar "╰" "╯" cols
    else if i == 1 then row text cols
    else if confirm then
      if i == middle-4 then bar "╭" "╮" cols
      else if i == middle-3 then row text cols
      else if i == middle-2 then bar "├" "┤" cols
      else if i == middle-1 then row (centerText "┌──┐" (cols-2)) cols
      else if i == middle then row (centerText "│Ok│" (cols-2)) cols
      else if i == middle+1 then row (centerText "└──┘" (cols-2)) cols
      else if i == middle+2 then bar "╰" "╯" cols else blank
    else if i == middle then row (centerText text (cols-2)) cols else blank
  "\x1b[H\r\x1b[2K" ++ "\r\n".intercalate body ++ "\x1b[?25l\x00"

end Caps.Notice
