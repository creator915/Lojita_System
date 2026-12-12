import Std.Data.HashMap
namespace Wrap.Syntax

-- Byte offsets matter: Go reports byte columns even for non-ASCII identifiers.
structure Tok where
  s : String := ""
  line : Nat := 0
  col : Nat := 0
  mate : Nat := 0
  deriving Inhabited, Repr

abbrev Code := Array Tok
abbrev Span := Nat × Nat

def atTok (ts : Code) (i : Nat) : Tok := ts[i]?.getD {}
def get (ts : Code) (i : Nat) : String := (atTok ts i).s

def startsName (b : UInt8) : Bool :=
  b == 95 || (b >= 65 && b <= 90) || (b >= 97 && b <= 122) || b >= 128

def isIdent (s : String) : Bool :=
  match s.toList.head? with
  | none => false
  | some c => c == '_' || c.isAlpha || c.toNat >= 128

def opens (s : String) := s == "(" || s == "[" || s == "{"
def closes (s : String) := s == ")" || s == "]" || s == "}"

def pairUp (ts : Code) : Code := Id.run do
  let mut result := ts
  let mut stack := []
  for i in [:ts.size] do
    let t := atTok result i
    if opens t.s then stack := i :: stack
    else if closes t.s then
      if let a :: as := stack then
        let l := atTok result a
        result := result.set! a {l with mate := i}
        result := result.set! i {t with mate := a}
        stack := as
  return result

def canEnd (s : String) : Bool :=
  if isIdent s then
    !["package","import","var","const","type","func","struct","interface","case","default","go","defer","if","else","switch","select","for","range","map","chan","goto"].contains s
  else closes s || s == "++" || s == "--" || (s.toList.head?.any fun c =>
    c.isDigit || c == '"' || c == '\'' || c == '`')

def charAt (bs : ByteArray) (i : Nat) : UInt8 := bs[i]?.getD 0

def scanEnd (bs : ByteArray) (i : Nat) : Nat := Id.run do
  let b := charAt bs i
  let c := charAt bs (i+1)
  if startsName b || (b >= 48 && b <= 57) then
    for j in [i+1:bs.size] do
      let d := charAt bs j
      if !startsName d && !(d >= 48 && d <= 57) then return j
    return bs.size
  if b == 34 || b == 96 || b == 39 then
    let mut escaped := false
    for j in [i+1:bs.size] do
      let d := charAt bs j
      if escaped then escaped := false
      else if d == b then return j+1
      else if d == 92 && b != 96 then escaped := true
    return bs.size
  if b == 47 && c == 47 then
    for j in [i+2:bs.size] do
      if charAt bs j == 10 then return j
    return bs.size
  if b == 47 && c == 42 then
    for j in [i+3:bs.size] do
      if charAt bs j == 47 && charAt bs (j-1) == 42 then return j+1
    return bs.size
  if b == 46 && c == 46 && charAt bs (i+2) == 46 then return i+3
  if (c == 61 && [58,61,33,60,62,43,45,42,47,37,38,124,94].contains b)
    || (b == c && [38,124,43,45].contains b) || (b == 60 && c == 45) then return i+2
  return i+1

def lex (src : String) : Code := Id.run do
  let bs := src.toUTF8
  let mut line := 1
  let mut begin := 0
  let mut out : Code := #[]
  let mut semi := false
  let mut skip := if src.startsWith "\uFEFF" then 3 else 0
  for i in [:bs.size] do
    let b := charAt bs i
    if b == 10 then
      if semi && i >= skip then
        out := out.push {s := ";", line, col := i+1-begin}
        semi := false
      line := line+1
      begin := i+1
    if i < skip || b <= 32 then continue
    let endPos := scanEnd bs i
    let c := charAt bs (i+1)
    if b == 47 && (c == 47 || c == 42) then
      if c == 42 && semi then
        for j in [i:endPos] do
          if charAt bs j == 10 then
            out := out.push { s := ";", line, col := j+1-begin }
            semi := false
            break
    else
      let s := (String.fromUTF8? (bs.extract i endPos)).getD ""
      out := out.push {s, line, col := i+1-begin}
      semi := canEnd s
    skip := endPos
  if semi then out := out.push {s := ";", line, col := bs.size+1-begin}
  return pairUp out

-- Spans are half open. Jumping over paired delimiters keeps the outer
-- declaration and statement scanners independent of nested expressions.
def after (ts : Code) (i : Nat) : Nat :=
  let t := atTok ts i
  if opens t.s then max i t.mate + 1 else i+1

def findTop (ts : Code) (l r : Nat) (stops : List String) : Nat := Id.run do
  let mut j := l
  for _ in [l:r] do
    if j >= r then break
    if stops.contains (get ts j) then return j
    j := after ts j
  return r

def parts (ts : Code) (l r : Nat) (sep : String := ",") : List Span := Id.run do
  let mut acc := []
  let mut j := l
  for _ in [l:r] do
    if j >= r then break
    let e := findTop ts j r [sep]
    if j < e then acc := (j,e) :: acc
    j := e+1
  return acc.reverse

def unquote (s : String) := ((s.drop 1).dropEnd 1).toString

abbrev Map (α : Type) := Std.HashMap String α

structure Source where
  pkg : String
  path : String
  text : String
  ts : Code
  imports : Map String := {}
  deriving Inhabited

def load (pkg path src : String) (names : Map String) : Source := Id.run do
  let ts := lex src
  let mut m : Map String := {}
  let mut i := 3
  for _ in [:ts.size] do
    if get ts i == ";" then
      i := i+1
      continue
    if get ts i != "import" then break
    let isGroup := get ts (i+1) == "("
    let e := if isGroup then (atTok ts (i+1)).mate else findTop ts (i+1) ts.size [";"]
    for (a,b) in parts ts (if isGroup then i+2 else i+1) e ";" do
      let p := unquote (get ts (b-1))
      let nm := names[p]?.getD ""
      let key := if b-a > 1 then get ts a else if nm == "" then (p.splitOn "/").getLast?.getD p else nm
      m := m.insert key p
    i := e+1
  return {pkg,path,text := src,ts,imports := m}

end Wrap.Syntax
