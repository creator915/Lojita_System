import Melody.Types
namespace Melody.Syntax

open Melody.Types

def isSpaceWide (c : Char) : Bool :=
  (c.toNat >= 9 && c.toNat <= 13) || c == ' ' || c.toNat == 0x85 ||
    c.toNat == 0xa0 || c.toNat == 0x1680 || (c.toNat >= 0x2000 && c.toNat <= 0x200a) ||
    c.toNat == 0x2028 || c.toNat == 0x2029 || c.toNat == 0x202f ||
    c.toNat == 0x205f || c.toNat == 0x3000

def commentLine (line : String) : String :=
  let cs := line.toList.dropWhile isSpaceWide
  match cs with
  | '/' :: '/' :: rest => "/*" ++ String.ofList rest ++ "*/"
  | _ => line

def fromLines : List String → List String
  | [] => []
  | [line] => if line.isEmpty then [] else [commentLine line]
  | line :: ls => commentLine ((line.dropSuffix "\r").toString) :: fromLines ls

def source (input : String) : Source :=
  (String.intercalate "\n" (fromLines (input.splitOn "\n"))).toList.toArray

def renderList (rules : List String) : String :=
  match rules.reverse with
  | [] => ""
  | [a] => a
  | [b,a] => a ++ " or " ++ b
  | last :: revInit => String.intercalate ", " revInit.reverse ++ ", or " ++ last

def blanks (n : Nat) : String := String.ofList (List.replicate n ' ')

def diagnostic (s : Source) (pos : Nat) (rules : List String) : String := Id.run do
  let mut line := 1
  let mut beginAt := 0
  for n in [0:min pos s.size] do
    if peek s n == '\n' then
      line := line + 1
      beginAt := n + 1
  let col := pos - beginAt + 1
  let finish := span s (· != '\n') pos
  let raw := slice s beginAt finish
  let raw := if peek s pos == '\r' then raw.replace "\r" "␍" else raw.replace "\r" ""
  let raw := if s[pos]? == some '\n' then raw ++ "␊" else raw
  let indent := String.ofList ((s.extract beginAt pos).toList.map (fun c => if c == '\t' then c else ' '))
  let num := toString line
  let pad := blanks num.length
  let margin := pad ++ " |"
  return pad ++ "--> " ++ num ++ ":" ++ toString col ++ "\n" ++ margin ++ "\n" ++
    num ++ " | " ++ raw ++ "\n" ++ margin ++ " " ++ indent ++ "^---\n" ++ margin ++
    "\n" ++ pad ++ " = expected " ++ renderList rules

inductive Group where
  | sequence
  | either
  | capture (name : String)
  | assertion (ahead positive : Bool)
  | variable (name : String)
  deriving Inhabited, Repr

inductive Head where
  | openBlock (g : Group) (next : Nat)
  | invoke (name : String) (next : Nat)
  | no (varIncomplete : Bool := false)
  | fault (pos : Nat) (rules : List String)
  deriving Inhabited, Repr

def nameChar (c : Char) : Bool := c.isAlpha || c == '_'

def afterName (s : Source) (i : Nat) : Nat := Id.run do
  let a := skip s (i+1)
  let mut last := a
  let mut j := a
  for _ in [i:s.size] do
    if !(nameChar (peek s j)) then break
    last := j+1
    j := skip s last
  return last

def blockAt (s : Source) (i : Nat) (g : Group) : Head :=
  if peek s i == '{' then .openBlock g (i+1) else .fault i ["block"]

def head (s : Source) (i : Nat) : Head := Id.run do
  if starts s i "match" then return blockAt s (skip s (i+5)) .sequence
  if starts s i "either" then return blockAt s (skip s (i+6)) .either
  if starts s i "capture" then
    let k := skip s (i+7)
    if peek s k == '{' then return .openBlock (.capture "") (k+1)
    if !(nameChar (peek s k)) then return .fault k ["block", "identifier"]
    let e := afterName s k
    return blockAt s (skip s e) (.capture ((slice s k e).trimAscii.toString))
  let neg := starts s i "not"
  let k := if neg then skip s (i+3) else i
  if starts s k "ahead" then return blockAt s (skip s (k+5)) (.assertion true (!neg))
  if starts s k "behind" then return blockAt s (skip s (k+6)) (.assertion false (!neg))
  if neg then return .fault k ["assertion_type"]
  let decl := starts s i "let"
  let j := if decl then skip s (i+3) else i
  if peek s j == '.' then
    let k := skip s (j+1)
    if !(nameChar (peek s k)) then return .fault k ["identifier"]
    let e := afterName s k
    let f := skip s e
    let name := slice s k e
    if decl then
      if peek s f == '=' then return blockAt s (skip s (f+1)) (.variable name.trimAscii.toString)
    else
      if peek s f == ';' then return .invoke name (f+1)
      return .no true
  return .no false

end Melody.Syntax
