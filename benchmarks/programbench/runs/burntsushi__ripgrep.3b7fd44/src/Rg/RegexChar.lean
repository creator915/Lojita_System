import Rg.Unicode
namespace Rg.RegexChar

def between (n lo hi : Nat) : Bool := lo ≤ n && n ≤ hi
private def uprop (s : String) : Nat → Bool := (Rg.Unicode.property? s).getD (fun _ => false)
private def letters := uprop "alphabetic"
private def spaces := uprop "whitespace"
private def decimals := uprop "nd"
private def words := uprop "word"
def alpha (n : Nat) := if n < 128 then between n 65 90 || between n 97 122 else letters n
def ws (n : Nat) := if n < 128 then n == 32 || between n 9 13 else spaces n
def decimal (n : Nat) := if n < 128 then between n 48 57 else decimals n
def mark := uprop "m"
def connector := uprop "pc"
def word (uc : Bool) (n : Nat) := if n < 128 then alpha n || decimal n || n == 95 else uc && words n

def lowerN (n : Nat) := if n < 128 then (if between n 65 90 then n+32 else n) else Rg.Unicode.lower n
def upperN (n : Nat) := if n < 128 then (if between n 97 122 then n-32 else n) else Rg.Unicode.upper n
def foldN (uc : Bool) (n : Nat) := if n < 128 then lowerN n else if uc then Rg.Unicode.fold n else n
def folded (pred : Nat → Bool) (n : Nat) : Bool :=
  pred n || (let k := foldN true n; pred k || pred (upperN k) || (Rg.Unicode.equivalents k).any pred)
def rangeTest (uc ci : Bool) (lo hi n : Nat) : Bool :=
  between n lo hi || (ci && if uc then folded (fun k => between k lo hi) n
    else n < 128 && (between (lowerN n) lo hi || between (upperN n) lo hi))

def asciiClass (name : String) (ci : Bool) : Option (Nat → Bool) :=
  match name with
  | "ascii" => some (· < 128)
  | "alpha" => some fun n => between n 65 90 || between n 97 122
  | "alnum" => some fun n => between n 65 90 || between n 97 122 || between n 48 57
  | "lower" => some (rangeTest false ci 97 122)
  | "upper" => some (rangeTest false ci 65 90)
  | "digit" => some fun n => between n 48 57
  | "word" => some (word false)
  | "xdigit" => some fun n => between n 48 57 || between n 65 70 || between n 97 102
  | "punct" => some fun n => between n 33 126 && (!word false n || n == 95)
  | "graph" => some fun n => between n 33 126
  | "print" => some fun n => between n 32 126
  | "space" => some fun n => n == 32 || between n 9 13
  | "blank" => some fun n => n == 32 || n == 9
  | "cntrl" => some fun n => n < 32 || n == 127
  | _ => none

def propName (s : String) : String := String.ofList <|
  s.toList.filterMap fun c => if c == '_' || c == '-' || c.isWhitespace then none else some c.toLower


def property (s : String) (ci : Bool) : Option (Nat → Bool) :=
  let key := (propName s).replace ":" "="
  let pr := match key.splitOn "=" with
    | [p,v] =>
      if ["sc","script"].contains p then Rg.Unicode.property? ("sc=" ++ v)
      else if ["scx","scriptextensions"].contains p then Rg.Unicode.property? ("scx=" ++ v)
      else if ["gc","generalcategory"].contains p then Rg.Unicode.property? v else none
    | _ => (Rg.Unicode.property? key).orElse (fun _ => Rg.Unicode.property? ("sc=" ++ key))
  if ci then pr.map folded else pr

end Rg.RegexChar
