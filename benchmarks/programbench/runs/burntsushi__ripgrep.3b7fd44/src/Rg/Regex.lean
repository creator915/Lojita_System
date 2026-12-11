import Rg.Types
import Rg.RegexAst
import Rg.RegexChar
import Rg.RegexParser
import Rg.RegexCode
import Rg.RegexVM
import Rg.RegexLiteral
namespace Rg.Regex
open Rg.Types Rg.RegexAst Rg.RegexChar

private def fixed (ps : List String) (f : Flags) : Parsed := Id.run do
  let mut arms := #[]
  let mut upper := false
  let mut lit := false
  let mut lf := false
  let mut nul := false
  for p in ps do
    let mut seq := #[]
    for c in p.toList do
      let n := c.toNat
      lit := true
      upper := upper || lowerN n != n || n == 0x130
      lf := lf || n == 10
      nul := nul || n == 0
      seq := seq.push (literal f n)
    arms := arms.push (combine .cat seq)
  return {rx := combine .alt arms, upper, sawLiteral := lit, hasLF := lf, hasNul := nul,
          raw := !f.unicode}

private def sizeLimit (s : String) : Nat :=
  let ds := s.toList.takeWhile Char.isDigit
  let suffix := String.ofList (s.toList.drop ds.length)
  let scale := match suffix.toLower with
    | "k" | "kb" | "kib" => 1024
    | "m" | "mb" | "mib" => 1024*1024
    | "g" | "gb" | "gib" => 1024*1024*1024
    | _ => 1
  ((String.ofList ds).toNat?.getD (10*1024*1024))*scale

private def wrap (g h : Guard) (r : Rx) : Rx := .cat (.anchor g) (.cat r (.anchor h))

private def singleChars : Rx → Option (List Nat)
  | .lit _ _ n => some [n]
  | .alt a b => do return (← singleChars a) ++ (← singleChars b)
  | _ => none

private def forbidden (n : Nat) : Rx → Bool
  | .lit _ _ k => n == k
  | .alt a b =>
    match singleChars (.alt a b) with
    | some ks => ks.all (· == n)
    | none => forbidden n a || forbidden n b
  | .cat a b => forbidden n a || forbidden n b
  | .rep r _ hi _ => hi != some 0 && forbidden n r
  | .cap _ r => forbidden n r
  | .cls _ pred => pred n
  | _ => false

def compile (o : Opts) (patterns : List String) : Except String Finder := do
  if patterns.isEmpty then return fun _ => []
  let cs := o.last ["case-sensitive","ignore-case","smart-case","no-ignore-case","no-smart-case"]
  let smart := cs == "smart-case"
  let nulData := o.on "null-data"
  let multi := o.on "multiline"
  let f : Flags := {unicode := o.on "unicode" true, icase := cs == "ignore-case",
                    crlf := o.on "crlf", dotAll := multi && o.on "multiline-dotall",
                    delim := if nulData then 0 else 10}
  let build : Flags → Except String Parsed :=
    if o.on "fixed-strings" then fun flags => .ok (fixed patterns flags)
    else
      let src := String.intercalate "|" (patterns.map fun p => "(?:" ++ p ++ ")")
      fun flags => Rg.RegexParser.parse src flags
  let mut p ← build f
  if smart && !p.upper && p.sawLiteral then p ← build { f with icase := true }
  if !multi && p.hasLF && !nulData && forbidden 10 p.rx then throw newlineError
  if nulData && !multi && p.hasNul && forbidden 0 p.rx then throw (newlineError.replace "\\n" "\\0")
  if !nulData && p.hasNul && forbidden 0 p.rx && o.last ["text","binary","no-text","no-binary"] != "text" then throw nulError
  let mode := o.last ["word-regexp","line-regexp","no-word-regexp","no-line-regexp"]
  let r := match mode with
    | "word-regexp" => wrap (.wordAt f.unicode .leftHalf) (.wordAt f.unicode .rightHalf) p.rx
    | "line-regexp" => wrap (.bol f.crlf f.delim) (.eol f.crlf f.delim) p.rx
    | _ => p.rx
  if let some find := Rg.RegexLiteral.specialize r then return find
  let pg ← Rg.RegexCode.assemble r (sizeLimit (o.get "regex-size-limit" "100M"))
  return Rg.RegexVM.finder pg p.raw p.groups

end Rg.Regex
