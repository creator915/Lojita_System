import Solar.Types
namespace Solar.Lex
open Solar.Types

def initial (c : Char) := c.isAlpha || c == '_' || c == '$'
def ident (s : String) : Bool := initial (s.toList.headD ' ')
def num (s : String) : Bool := (s.toList.headD ' ').isDigit
def strLit (s : String) : Bool := s.startsWith "\"" || s.startsWith "'"

def byteSize (s pre : String) : Option Nat := do
  if !s.startsWith pre then none else
  let n := (s.drop pre.length).toString
  let v ← n.toNat?
  if toString v == n then some v else none

def fixedPoint (s : String) : Bool := Id.run do
  if !(s.startsWith "fixed" || s.startsWith "ufixed") then return false
  let [a,b] := ((s.drop (if s.startsWith "u" then 6 else 5)).toString).splitOn "x" | return false
  let some n := a.toNat? | return false
  return n > 0 && n ≤ 256 && n%8 == 0 && (b.toNat?.getD 81) ≤ 80

def elementary (s : String) : Bool := fixedPoint s ||
  ["bool","address","address payable","uint","int","bytes","string","fixed","ufixed"].contains s ||
  ["uint","int","bytes"].any fun pre =>
    match byteSize s pre with
    | some n => n > 0 && (if pre == "bytes" then n ≤ 32 else n ≤ 256 && n % 8 == 0)
    | _ => false

def keyword (s : String) : Bool := elementary s ||
  ["abstract","after","anonymous","as","assembly","break","calldata","case","catch",
   "constant","constructor","continue","contract","default","delete","do","else","emit",
   "enum","event","external","fallback","false","for","from","function","if","immutable","import",
   "indexed","interface","internal","is","library","mapping","memory","modifier","new","override",
   "payable","pragma","private","public","pure","receive","return","returns","storage","struct",
   "switch","true","try","type","unchecked","using","view","virtual","while","wei","gwei","ether",
   "seconds","minutes","hours","days","weeks","years","throw"].contains s

def reserved (s : String) : Bool :=
  ["alias","apply","auto","byte","copyof","define","final","implements","in","inline","let",
   "macro","match","mutable","null","of","partial","promise","reference","relocatable",
   "sealed","sizeof","static","supports","typedef","typeof","var"].contains s

def yulBuiltin (s : String) : Bool :=
  ["add","sub","mul","div","sdiv","mod","smod","exp","not","lt","gt","eq","iszero","and","or",
   "xor","shl","shr","stop","invalid","mload","mstore","sload","sstore","pop","caller","call",
   "gas","origin","blockhash","timestamp","balance","callvalue","number","revert","selfdestruct"].contains s

def found (s : String) : String :=
  if s.isEmpty then "`<eof>`"
  else if num s then "`<integer>`"
  else if strLit s then "`<string>`"
  else (if keyword s then "keyword " else if reserved s then "reserved keyword " else if yulBuiltin s then "Yul EVM builtin keyword " else "") ++ "`" ++ s ++ "`"

def escChar (c : Char) : String := Id.run do
  if c.toNat ≥ 32 && c.toNat < 127 then return String.singleton c
  let mut n := c.toNat
  let mut ds := [hexDigit (n%16)]
  for _ in [:5] do
    n := n/16
    if n == 0 then break
    ds := hexDigit (n%16) :: ds
  return "\\u{" ++ String.ofList ds ++ "}"

def atChar (a : Array Char) (i : Nat) := a[i]?.getD '\x00'

def quotedEnd (a : Array Char) (i : Nat) : Nat × Bool := Id.run do
  let mut esc := false
  for j in [i+1:a.size] do
    let c := atChar a j
    if !esc then
      if c == atChar a i then return (j+1,true)
      if c == '\n' then return (j,false)
    esc := !esc && c == '\\'
  return (a.size,false)

def tokenEnd (a : Array Char) (i : Nat) : Nat × Bool × String := Id.run do
  let c := atChar a i
  let d := atChar a (i+1)
  if c.isWhitespace || c.toNat == 0xfeff then return (i+1,true,"")
  if c == '/' && d == '/' then
    for j in [i+2:a.size] do
      if atChar a j == '\n' then return (j,true,"")
    return (a.size,true,"")
  if c == '/' && d == '*' then
    for j in [i+2:a.size] do
      if atChar a j == '*' && atChar a (j+1) == '/' then return (j+2,true,"")
    return (a.size,true,"unterminated block comment")
  if c == '"' || c == '\'' then
    let (j,ok) := quotedEnd a i
    return (j,false,if ok then "" else "unterminated string")
  if initial c then
    for j in [i+1:a.size] do
      let x := atChar a j
      if !initial x && !x.isDigit then return (j,false,"")
    return (a.size,false,"")
  if c.isDigit then
    let hx := c == '0' && ['x','b','o'].contains d
    let st := if hx then i+2 else i+1
    let mut stop := st
    for j in [st:a.size] do
      let x := atChar a j
      if !(x.isDigit || x == '_' || (hx && "abcdefABCDEF".contains x) || (!hx && (x == 'e' || x == 'E'))) then break
      stop := j+1
    return (stop,false,if hx && st == stop then "no valid digits found for number" else "")
  if !"(){}[],;.:?+-*/%&|~^!=<>".contains c then
    let mut stop := i+1
    for j in [i+1:a.size] do
      if atChar a j != c then break
      stop := j+1
    return (stop,true,"unknown start of token: " ++ escChar c)
  let s := String.ofList [c,d]
  if ["=>","->","==","!=",">=","<=","&&","||","++","--","**","<<",">>","+=","-=","*=","/=","%=","&=","|=","^=",":="].contains s then
    return (i+2,false,"")
  return (i+1,false,"")

def literalChecks (src : Source) (t last : Tok) : List Diag := Id.run do
  let s := t.val
  let span := some (t.span src)
  if num s then
    if s.startsWith "0b" || s.startsWith "0o" then
      let base := if s.startsWith "0b" then "binary" else "octal"
      return [{span:=some ⟨src,t.start+2,t.stop⟩,msg:="integers in base " ++ base ++ " are not supported"}]
    if s.startsWith "0" && (s.toList[1]?.getD ' ').isDigit && last.val != "." then
      return [{span,msg:="leading zeros are not allowed in integers"}]
    if !s.startsWith "0x" && (s.endsWith "e" || s.endsWith "E") then
      return [{span,msg:="expected at least one digit in exponent"}]
    if s.contains "__" || s.endsWith "_" then
      let msg := if s.endsWith "_" then "remove trailing underscores" else "only 1 consecutive underscore `_` is allowed between digits"
      return [{span,msg:="invalid use of underscores in number literal",notes:=[{level:="help",msg}]}]
  if !strLit s then return []
  let mut ds := []
  let mut esc := false
  let mut offset := t.start+1
  let mut digits := 0
  for c in (s.toList.drop 1).dropLast do
    let hi := offset+c.utf8Size
    let sp := some (Span.mk src offset hi)
    if last.val == "hex" then
      if c.isDigit || "abcdefABCDEF".contains c then digits := digits+1
      else if c != '_' then ds := {span:=sp,msg:="invalid hex digit"}::ds
    else if esc && !"nrt\\\"'xu\n\r".contains c then ds := {span:=sp,msg:="unknown character escape"}::ds
    esc := !esc && c == '\\'
    offset := hi
  if ds.isEmpty && digits%2 == 1 then ds := [{span:=some ⟨src,t.start+1,t.stop-1⟩,msg:="odd number of hex nibbles"}]
  return ds.reverse

def lex (src : Source) : List Tok × List Diag := Id.run do
  let a := src.data.toList.toArray
  let mut i := 0
  let mut pos := 0
  let mut toks : List Tok := []
  let mut ds : List Diag := []
  for _ in [:a.size] do
    if i ≥ a.size then break
    let (j,skip,msg) := tokenEnd a i
    let s := String.ofList (a.extract i j).toList
    let stop := pos + s.utf8ByteSize
    let t := Tok.mk s pos stop
    if msg != "" then ds := {msg,span:=some (t.span src)} :: ds
    if !skip then
      if num s || strLit s then ds := (literalChecks src t (toks.headD default)).reverse ++ ds
      if strLit s && (toks.headD {}).val != "unicode" then
        let mut p := pos
        for c in s.toList do
          let q := p + (String.singleton c).utf8ByteSize
          if c.toNat ≥ 128 then
            ds := {msg:="unicode characters are not allowed in string literals; use a `unicode\"...\"` literal instead",span:=some ⟨src,p,q⟩} :: ds
          p := q
      toks := t :: toks
    pos := stop
    i := j
  return (toks.reverse,ds.reverse)

end Solar.Lex
