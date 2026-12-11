import Hush.Types
namespace Hush.FormatCommand

open Hush.Types

def varName (s : String) : String :=
  if s.startsWith "${" && s.endsWith "}" then ((s.drop 2).dropEnd 1).toString
  else if s.startsWith "$" then (s.drop 1).toString else s

private def rawWord (s : String) : String :=
  if s.length ≥ 2 && ((s.startsWith "\"" && s.endsWith "\"") ||
      (s.startsWith "'" && s.endsWith "'")) then ((s.drop 1).dropEnd 1).toString
  else s

private def part (p : Node) : String :=
  match p.tag with
  | "var" => "${" ++ varName p.val ++ "}"
  | "star" => "*"
  | "one" => "%"
  | "home" => if p.val.isEmpty then "~" else p.val
  | "eq" => "="
  | _ => (slashQuote p.val).replace "'" "\\'"

private def inside (w : Node) : String :=
  if w.kids.isEmpty then slashQuote (rawWord w.val)
  else String.join (w.kids.map part)

private def word (w : Node) : String := "\"" ++ inside w ++ "\""

private def envName (s : String) : Bool :=
  match s.toList with
  | c :: cs => (c.isAlpha || c == '_') && cs.all (fun k => k.isAlphanum || k == '_')
  | [] => false

private def environment? (w : Node) : Option String := do
  let s := inside w
  let name :: _ :: _ := s.splitOn "=" | none
  let pre := name ++ "="
  if !name.isEmpty && (w.val.isEmpty || w.val.startsWith pre) then
    return pre ++ "\"" ++ (s.drop pre.length).toString ++ "\""
  else none

private def isRedir (n : Node) : Bool :=
  n.tag == "sym" && [">", "<", ">>", "<<", ">>>", ">&", "<&", "<>", ">|", "&>", "&>>"].contains n.val

private def adjacent (a b : Node) : Bool :=
  a.pos.line == b.pos.line && a.pos.col + a.val.length == b.pos.col

private def numberWord (n : Node) : Bool :=
  n.tag == "word" && !n.val.isEmpty && n.val.toList.all Char.isDigit

private def numeral (n : Node) := (n.tag == "fd" || numberWord n) && ((n.val.toNat?).getD 256 < 256)
private def dest (op x : Node) : String :=
  if op.val == ">" && numeral x then toString (x.val.toNat?.getD 0)
  else if x.tag == "fd" then dq x.val else word x

def builtName (n : Node) : Bool :=
  n.tag == "word" && n.kids.all (fun x => x.tag == "lit") && ["cd","exec","alias"].contains (inside n)

def envWord (n : Node) := (environment? n).isSome
def isRedirect := isRedir

private def stage (pgm : Bool) (start : Bool) (cdCheck : Bool) : List Node → List String
  | [] => if cdCheck then ["?"] else []
  | a :: tail =>
    if isRedir a then
      match tail with
      | [] => if cdCheck then [a.val, "?"] else [a.val]
      | x :: xs => ((if a.val.startsWith ">" then "1" else "") ++ a.val ++ dest a x) :: stage pgm start cdCheck xs
    else if a.tag == "fd" || numberWord a then
      let ordinary (_ : Unit) := (if a.tag == "word" then word a else a.val) :: stage pgm false cdCheck tail
      match tail with
      | op :: x :: xs =>
        if op.tag == "sym" && op.val.startsWith ">" && numeral a && !start then
          (toString (a.val.toNat?.getD 0) ++ op.val ++ dest op x) :: stage pgm start cdCheck xs
        else ordinary ()
      | _ => ordinary ()
    else if a.tag == "word" then
      match (if start then environment? a else none) with
      | some kv => kv :: stage pgm true cdCheck tail
      | none =>
        let builtin := pgm && start && builtName a
        (if builtin then inside a else word a) :: stage pgm false (cdCheck || builtin) tail
    else if cdCheck && a.val == "?" then stage pgm start false tail
    else a.val :: stage pgm start cdCheck tail

private def finish (pgm : Bool) (rev : List Node) (acc : List String) : List String :=
  if rev.isEmpty then acc else String.intercalate " " (stage pgm true false rev.reverse) :: acc

private def pipes (pgm : Bool) : List Node → List Node → List String → String
  | [], rev, acc => String.intercalate " " (finish pgm rev acc).reverse
  | n :: ns, rev, acc =>
    if n.tag == "sym" && ["|", "|&", "&&", "||"].contains n.val then
      pipes pgm ns [] (n.val :: finish pgm rev acc)
    else pipes pgm ns (n :: rev) acc

private def splitLines (pgm : Bool) : List Node → List Node → List String → List String
  | [], rev, acc => (if rev.isEmpty then acc else pipes pgm rev.reverse [] [] :: acc).reverse
  | n :: ns, rev, acc =>
    if n.tag == "sym" && [";", "\n"].contains n.val then
      splitLines pgm ns [] (if rev.isEmpty then acc else pipes pgm rev.reverse [] [] :: acc)
    else splitLines pgm ns (n :: rev) acc

def lines (pgm : Bool) (words : List Node) : List String := splitLines pgm words [] []

end Hush.FormatCommand

