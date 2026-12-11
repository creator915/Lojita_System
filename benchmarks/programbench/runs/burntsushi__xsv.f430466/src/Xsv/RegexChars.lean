import Xsv.Unicode
import Xsv.RegexCase
import Xsv.Text
namespace Xsv.RegexChars

abbrev Pred := Char → Bool
def between (c : Char) (a z : Nat) : Bool := a ≤ c.toNat && c.toNat ≤ z

def digit (unicode : Bool) (c : Char) : Bool :=
  if c.toNat < 128 then c.isDigit else unicode && Xsv.Unicode.member Xsv.Unicode.digitSet c

def white (unicode : Bool) (c : Char) : Bool :=
  if unicode then Xsv.Text.white c else between c 9 13 || c == ' '

def word (unicode : Bool) (c : Char) : Bool :=
  if c.toNat < 128 then c.isAlphanum || c == '_'
  else unicode && Xsv.Unicode.member Xsv.Unicode.wordSet c

def hexDigit (c : Char) : Bool := c.isDigit || between c 65 70 || between c 97 102

private def asciiPunct (c : Char) := between c 33 126 && !c.isAlphanum

def posix? : String → Option Pred
  | "digit" => some Char.isDigit
  | "alpha" => some Char.isAlpha
  | "alnum" => some Char.isAlphanum
  | "lower" => some (fun c => between c 97 122)
  | "upper" => some (fun c => between c 65 90)
  | "word" => some (word false)
  | "xdigit" => some hexDigit
  | "blank" => some (fun c => c == ' ' || c == '\t')
  | "space" => some (white false)
  | "cntrl" => some (fun c => c.toNat < 32 || c.toNat == 127)
  | "ascii" => some (fun c => c.toNat < 128)
  | "graph" => some (fun c => between c 33 126)
  | "print" => some (fun c => between c 32 126)
  | "punct" => some asciiPunct
  | _ => none

private def normalize (s : String) :=
  String.ofList <| (s.toList.filter fun c => c != '_' && c != '-' && !white true c).map Char.toLower

private def gc (v : String) : Option Pred := do
  if v == "cs" || v == "surrogate" then none
  else if v == "lc" || v == "casedletter" then
    let l ← Xsv.Unicode.lookup "gc" "ll"
    let u ← Xsv.Unicode.lookup "gc" "lu"
    let t ← Xsv.Unicode.lookup "gc" "lt"
    return (fun c => l c || u c || t c)
  else Xsv.Unicode.lookup "gc" v

private def bin (v : String) : Option Pred := do
  if v == "otheralphabetic" || v == "oalpha" then
    let a ← Xsv.Unicode.lookup "bin" "alphabetic"
    let l ← gc "l"
    let n ← gc "nl"
    return fun c => a c && !l c && !n c
  else if v == "otheruppercase" || v == "oupper" then
    let a ← Xsv.Unicode.lookup "bin" "upper"
    let u ← gc "lu"
    return fun c => a c && !u c
  else if v == "otherlowercase" || v == "olower" then
    let a ← Xsv.Unicode.lookup "bin" "lower"
    let l ← gc "ll"
    return fun c => a c && !l c
  else Xsv.Unicode.lookup "bin" v

private def sc (kind v : String) : Option Pred :=
  if v == "unknown" || v == "zzzz" then none else Xsv.Unicode.lookup kind v

def property? (name : String) : Option Pred :=
  match (normalize name).splitOn "=" with
  | ["gc",v] | ["generalcategory",v] => gc v
  | ["sc",v] | ["script",v] => sc "sc" v
  | ["scx",v] | ["scriptextensions",v] => sc "scx" v
  | [v] =>
    let k := if v.startsWith "is" then (v.drop 2).toString else v
    if ["sc","cf","lc"].contains k then none
    else (bin k).orElse fun _ => (gc k).orElse fun _ => sc "sc" k
  | _ => none
end Xsv.RegexChars
