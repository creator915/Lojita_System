import Dupl.Types
import Dupl.Lex
import Dupl.Parse
namespace Dupl.ScanErrors
open Dupl.Types Dupl.Lex

private abbrev Report := Nat × String

private def grab (es : List Problem) (k : Nat) (acc : List Report) : List Report :=
  (es.filterMap (fun e => if e.token == k then some (e.pos,e.message) else none)).reverse ++ acc

private def physical (src : Source) (p : Nat) : Nat × Nat :=
  if p != 0 && p == src.data.size && src.data[p-1]! == 10 then
    (lineOf src (p-1),colOf src (p-1)+1)
  else (lineOf src p, colOf src p)

private def addAt (src : Source) (acc : List Report) (p : Nat) (s : String) : List Report :=
  if let some prev := acc.head? then
    if (physical src prev.1).1 == (physical src p).1 then acc else (p,s)::acc
  else [(p,s)]

private def found (ts : Toks) (j : Nat) : String :=
  if let some t := ts[j]? then
    if t.tag == "semi" then "newline" else if t.tag == "literal" || t.tag == "ident" then t.val
    else "'" ++ t.val ++ "'"
  else "'EOF'"

private def summary (src : Source) (es : List Report) (extra := 0) : String :=
  match es.reverse.mergeSort (fun a b => a.1 <= b.1) with
  | [] => ""
  | (p,msg)::rest =>
    let (l,c) := physical src p
    let count := rest.length + extra
    src.path ++ ":" ++ toString l ++ ":" ++ toString c ++ ": " ++ msg ++
      (if count == 0 then "" else " (and " ++ toString count ++ " more errors)")

-- A package clause is checked before the declaration list. Stop collecting
-- scanner diagnostics when that initial parse terminates.
private def initial (src : Source) (ts : Toks) (es : List Problem) : List Report := Id.run do
  let atTok := fun j => (ts[j]?.map Token.lo).getD src.data.size
  let mut acc := grab es 0 []
  if !acc.isEmpty then return acc
  if val ts 0 != "package" then
    acc := addAt src acc (atTok 0) ("expected 'package', found " ++ found ts 0)
  acc := grab es 1 acc
  if (tok ts 1).tag != "ident" then
    acc := addAt src acc (atTok 1) ("expected 'IDENT', found " ++ found ts 1)
  acc := grab es 2 acc
  if val ts 2 == ";" then return grab es 3 acc
  if val ts 2 == ")" || val ts 2 == "}" then return acc
  acc := addAt src acc (atTok 2) ("expected ';', found " ++ found ts 2)
  let nextStmt := ["break","const","continue","defer","fallthrough","for","go","goto","if","return","select","switch","type","var"]
  for i in [3:ts.size+1] do
    if nextStmt.contains (val ts (i-1)) then break
    acc := grab es i acc
  return acc

def message (ops : ExprOps) (src : Source) (original : String) : String := Id.run do
  let (ts,es) := Dupl.Lex.recover src
  if es.isEmpty then return original
  let early := initial src ts es
  if !early.isEmpty then return summary src early
  let mut acc := es.reverse.map (fun e => (e.pos,e.message))
  let mut extra := 0
  if let some (p, desc, more) := Dupl.Parse.parseIssue ops src ts then
    -- The parser suppresses its own redundant error on a line where the
    -- scanner has already reported the bad token that prompted recovery.
    let prior := es.any fun e =>
      (physical src e.pos).1 == (physical src p).1 &&
      ((ts[e.token]?.map Token.lo).getD e.pos) <= p
    if !prior then
      acc := (p,desc) :: acc
      extra := more
  return summary src acc extra

end Dupl.ScanErrors
