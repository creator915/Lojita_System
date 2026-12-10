import Spin.Types
namespace Spin.Ansi
open Spin.Types

def endOfSpan (s : Chars) (i : Nat) : Nat → Nat → Nat
  | 0, _ => s.size
  | n+1, j =>
    if atC s j == '\x1b' && atC s (j+1) == '[' && atC s (j+2) == '0' && atC s (j+3) == 'm' then j+4
    else endOfSpan s i n (j+1)

def runs (line : String) : Run :=
  if !line.contains '\x1b' then [.plain line]
  else scan (fun s i =>
    if atC s i == '\x1b' && atC s (i+1) == '[' then
      let j := endOfSpan s i (s.size-i) i
      some (j,[.atom "" (sub s i j)])
    else none) line

end Spin.Ansi
