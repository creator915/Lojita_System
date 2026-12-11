import Rg.RegexAst
import Rg.RegexChar
namespace Rg.RegexLex
open Rg.RegexAst Rg.RegexChar

structure Scan where
  input : Array Char
  pos : Nat := 0
  flags : Flags
  groups : List (Nat × String) := []
  namedPos : List (String × Nat) := []
  nextCap : Nat := 1
  upper : Bool := false
  sawLiteral : Bool := false
  hasLF : Bool := false
  hasNul : Bool := false
  raw : Bool := false

abbrev P := StateT Scan (Except String)

def atPos : P Nat := return (← get).pos
def eof : P Bool := do let s ← get; return s.pos ≥ s.input.size
def peek (ahead : Nat := 0) : P Char := do
  let s ← get
  return s.input[s.pos + ahead]?.getD (Char.ofNat 0)
def adv (n : Nat := 1) : P Unit := modify fun s => { s with pos := s.pos + n }
def pop : P Char := do let c ← peek; adv; return c

def failAt (pos len : Nat) (msg : String) : P α := do
  let s ← get
  let src := String.ofList s.input.toList
  let pad := String.ofList (List.replicate pos ' ')
  let line := String.ofList (List.replicate (max 1 len) '^')
  throw ("rg: regex parse error:\n    " ++ src ++ "\n    " ++ pad ++ line ++ "\nerror: " ++ msg ++ "\n")

def failPair (first last len : Nat) (msg : String) : P α := do
  let src := String.ofList (← get).input.toList
  let marks := String.ofList (List.replicate first ' ' ++ List.replicate len '^' ++
    List.replicate (last-first-len) ' ' ++ List.replicate len '^')
  throw ("rg: regex parse error:\n    " ++ src ++ "\n    " ++ marks ++ "\nerror: " ++ msg ++ "\n")

def seek (a : Array Char) (test : Char → Bool) : Nat → Nat → Nat
  | 0, i => i
  | k+1, i =>
    match a[i]? with
    | some c => if test c then seek a test k (i+1) else i
    | none => i

def takeIf (test : Char → Bool) : P String := do
  let s ← get
  let j := seek s.input test (s.input.size-s.pos) s.pos
  set { s with pos := j }
  return String.ofList ((s.input.extract s.pos j).toList)

private def skipAux (a : Array Char) : Nat → Nat → Bool → Nat
  | 0, i, _ => i
  | k+1, i, comment =>
    match a[i]? with
    | some c =>
      if comment then skipAux a k (i+1) (c != '\n')
      else if ws c.toNat || c == '#' then skipAux a k (i+1) (c == '#')
      else i
    | none => i

def skip : P Unit := do
  let s ← get
  if s.flags.verbose then
    set { s with pos := skipAux s.input (s.input.size - s.pos) s.pos false }

def note (n : Nat) (special : Bool := true) : P Unit := modify fun s =>
  { s with upper := s.upper || lowerN n != n || n == 0x130, sawLiteral := true,
           hasLF := s.hasLF || (special && n == 10), hasNul := s.hasNul || (special && n == 0) }

inductive Atom where
  | lit (n : Nat) (byteEsc : Bool)
  | cls (test : Nat → Bool)
  | check (g : Guard)

def Atom.toRx (f : Flags) : Atom → Rx
  | .lit n byteEsc => literal f n byteEsc
  | .cls test => .cls f.unicode test
  | .check g => .anchor g

def hexVal (c : Char) : Nat :=
  let n := c.toNat
  if between n 48 57 then n-48
  else if between n 65 70 then n-55
  else if between n 97 102 then n-87
  else 16

def hexEsc (pos : Nat) (c : Char) : P Atom := do
  let braced := (← peek) == '{'
  let count := if c == 'x' then 2 else if c == 'u' then 4 else 8
  let mut n := 0
  if braced then
    adv
    let k ← atPos
    let digits ← takeIf fun d => hexVal d < 16
    if (← peek) != '}' then return ← failAt (← atPos) 1 "invalid hexadecimal digit"
    if digits.isEmpty then return ← failAt (k-1) 2 "hexadecimal literal empty"
    adv
    n := digits.toList.foldl (fun v d => min 0x110000 (16*v + hexVal d)) 0
  else
    for _ in [:count] do
      let j ← atPos
      if ← eof then return ← failAt pos (j-pos) "incomplete escape sequence, reached end of pattern prematurely"
      let h := hexVal (← pop)
      if h ≥ 16 then return ← failAt j 1 "invalid hexadecimal digit"
      n := 16*n+h
  if n > 0x10ffff || between n 0xd800 0xdfff then
    let j := if braced then pos+3 else pos+2
    return ← failAt j ((← atPos)-j-(if braced then 1 else 0)) "hexadecimal literal is not a Unicode scalar value"
  return .lit n (!braced && c == 'x')

def propEsc (pos : Nat) (neg : Bool) : P Atom := do
  let mut name := ""
  let mut inv := neg
  if (← peek) == '{' then
    adv
    if (← peek) == '^' then inv := !inv; adv
    name ← takeIf (· != '}')
    if ← eof then return ← failAt pos ((← atPos)-pos) "incomplete escape sequence, reached end of pattern prematurely"
    adv
  else
    if ← eof then return ← failAt pos 2 "incomplete escape sequence, reached end of pattern prematurely"
    name := String.singleton (← pop)
  let f := (← get).flags
  if !f.unicode then return ← failAt pos ((← atPos)-pos) "Unicode not allowed here"
  let some test := property name f.icase
    | return ← failAt pos ((← atPos)-pos) "Unicode property not found"
  return .cls fun n => test n != inv

private def wbSuffix (uc : Bool) : P Atom := do
  if (← peek) != '{' || !(← peek 1).isAlpha then return .check (.wordAt uc .boundary)
  let pos ← atPos
  adv
  let w ← takeIf fun c => c.isAlpha || c == '-'
  if (← peek) != '}' then return ← failAt pos ((← atPos)-pos) "unclosed special word boundary"
  adv
  let t ← match w with
    | "start" => pure WordTest.start
    | "end" => pure WordTest.stop
    | "start-half" => pure WordTest.leftHalf
    | "end-half" => pure WordTest.rightHalf
    | _ => failAt (pos+1) w.length "unrecognized special word boundary assertion"
  return .check (.wordAt uc t)

def escapeAtom : P Atom := do
  let pos ← atPos
  adv
  if ← eof then return ← failAt pos 1 "incomplete escape sequence, reached end of pattern prematurely"
  let c ← pop
  let f := (← get).flags
  match c with
  | 'x' | 'u' | 'U' => hexEsc pos c
  | 'p' | 'P' => propEsc pos (c == 'P')
  | 'd' | 'D' => return .cls fun n => ((f.unicode || n < 128) && decimal n) != (c == 'D')
  | 's' | 'S' => return .cls fun n => ((f.unicode || n < 128) && ws n) != (c == 'S')
  | 'w' | 'W' => return .cls fun n => word f.unicode n != (c == 'W')
  | 'A' => return .check .first
  | 'z' => return .check .last
  | 'b' => wbSuffix f.unicode
  | 'B' => return .check (.wordAt f.unicode .nonboundary)
  | '<' => return .check (.wordAt f.unicode .start)
  | '>' => return .check (.wordAt f.unicode .stop)
  | 'a' => return .lit 7 false
  | 'f' => return .lit 12 false
  | 't' => return .lit 9 false
  | 'n' => return .lit 10 false
  | 'r' => return .lit 13 false
  | 'v' => return .lit 11 false
  | _ =>
    if c.isDigit then return ← failAt pos 2 "backreferences are not supported"
    if c.isAlpha then return ← failAt pos 2 "unrecognized escape sequence"
    return .lit c.toNat false

end Rg.RegexLex
