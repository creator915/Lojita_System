import Rip.Types
namespace Rip.Rules
open Rip.Types

private def fill (n : Nat) (c : Char) : String := String.ofList (List.replicate n c)
private abbrev Span := Nat × Nat

-- regex-syntax diagnostics underline both occurrences of a repeated flag or name.
private def related (pattern : String) (e : SyntaxErr) : Option Span := Id.run do
  if e.msg != "duplicate flag" && e.msg != "duplicate capture group name" &&
     e.msg != "flag negation operator repeated" then return none
  let a := pattern.toList.toArray
  let name := a.extract e.lo e.hi
  let mut old : Option Span := none
  for i in [:e.lo] do
    if e.msg == "duplicate capture group name" then
      if i > 0 && a[i-1]? == some '<' && a.extract i (i+name.size) == name &&
          a[i+name.size]? == some '>' then old := some (i, i+name.size)
    else
      if a[i]? == some '?' then old := none
      if a[i]? == a[e.lo]? then old := some (i, i+1)
  return old

private def marks (indent start stop : Nat) (spans : List Span) : String := Id.run do
  let mut col := start
  let mut row := fill indent ' '
  let mut nonempty := false
  for (a,b) in spans do
    if a >= start && a <= stop then
      row := row ++ fill (a-col) ' ' ++ fill (max 1 (b-a)) '^'
      col := max (a+1) b
      nonempty := true
  return if nonempty then row else ""

private def numbered (lines : List String) (lineWidth : Nat) (spans : List Span)
    (n offset : Nat) : List String :=
  match lines with
  | [] => []
  | l :: ls =>
    let num := toString n
    let row := fill (lineWidth-num.length) ' ' ++ num ++ ": " ++ l
    let stop := offset + l.length
    let indicator := marks (lineWidth+2) offset stop spans
    let rest := numbered ls lineWidth spans (n+1) (stop+1)
    if !indicator.isEmpty then row :: indicator :: rest else row :: rest

def syntaxError (pattern : String) (e : SyntaxErr) : String :=
  let msg := "Error: regex parse error:\n"
  let foot := "\nerror: " ++ e.msg ++ "\n"
  let ls := pattern.splitOn "\n"
  let spans := (related pattern e).toList ++ [(e.lo,e.hi)]
  if ls.length <= 1 then
    msg ++ "    " ++ pattern ++ "\n" ++ marks 4 0 pattern.length spans ++ foot
  else
    let bar := fill 79 '~'
    msg ++ bar ++ "\n" ++ String.intercalate "\n" (numbered ls (toString ls.length).length spans 1 0) ++ "\n" ++ bar ++ foot

end Rip.Rules
