import Q.Core
namespace Q.Lex
open Q.Core

structure Tok where
  k : String := ""
  s : String := ""
  l : Loc := {}
  deriving Inhabited, Repr

def Tok.op (t : Tok) : String := if t.k == "id" || t.k == "op" then t.s else "#" ++ t.k
def ident (c : Char) := c.isAlpha || c == '_' || c == '$' || c.toNat > 127
def digit (c : Char) := c.isDigit || ('a' ≤ c.toLower && c.toLower ≤ 'f')

def adv (l : Loc) (c : Char) : Loc :=
  if c == '\n' then ⟨l.line+1,1,l.pos+1⟩ else ⟨l.line,l.col+1,l.pos+1⟩

def hexN (cs : List Char) : Nat := cs.foldl (fun n c =>
  n * 16 + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0

def escapeChar (c : Char) (cs : List Char) : String × Nat :=
  if c == 'u' && cs.head? == some '{' then
    let ds := cs.tail.takeWhile digit
    (String.singleton (Char.ofNat (hexN ds)), ds.length+2)
  else if c == 'x' || c == 'u' then
    let n := if c == 'x' then 2 else 4
    (String.singleton (Char.ofNat (hexN (cs.take n))),n)
  else (match c with
    | 'n' => "\n" | 'r' => "\r" | 't' => "\t" | 'b' => "\x08" | 'f' => "\x0c"
    | 'v' => "\x0b" | '0' => "\x00" | '\n' => "" | _ => String.singleton c,0)

def scanStr (q : Char) (cs : List Char) : String × Nat × String := Id.run do
  let mut skip := 0
  let mut out := ""
  let mut n := 1
  let mut rest := cs
  let mut bracket := false
  for c in cs do
    rest := rest.tail
    n := n+1
    if skip > 0 then skip := skip-1; continue
    if c == q && !bracket then
      if q == '/' then
        let flags := rest.takeWhile Char.isAlpha
        return (out ++ "/" ++ String.ofList flags,n+flags.length,"re")
      return (out,n,if q == '\u0060' then "tail" else "str")
    if q == '/' then
      if c == '[' then bracket := true
      if c == ']' then bracket := false
    if q == '\u0060' && c == '$' && rest.head? == some '{' then return (out,n+1,"tpl")
    if c == '\\' then
      if let a :: rs := rest then
        if q == '/' then out := (out.push c).push a; skip := 1
        else
          let (x,k) := escapeChar a rs
          out := out ++ x
          skip := k+1
      continue
    out := out.push c
  return (out,n,"bad")

def numLen (cs : List Char) : Nat := Id.run do
  let base := ["0x","0X","0o","0O","0b","0B"].contains (String.ofList (cs.take 2))
  let mut n := 0
  let mut prev := ' '
  let mut dot := false
  for c in cs do
    if c == 'n' then return n+1
    if base && (n < 2 || digit c) then pure ()
    else if c == '.' && !dot then dot := true
    else if !c.isDigit && c != '_' && c.toLower != 'e' && !((c == '-' || c == '+') && prev.toLower == 'e') then break
    prev := c
    n := n + 1
  return n

def ops := [">>>=","===","!==","...","**=","<<=",">>=",">>>","&&=","||=","??=","=>","==","!=","<=",">=","+=","-=","*=","/=","%=","**","&&","||","??","?.","++","--","<<",">>","&=","|=","^="]

def blockLen : List Char → Nat → Nat
  | [], n => n
  | '*'::'/'::_, n => n+2
  | _::xs,n => blockLen xs (n+1)

def lex (src : String) : Array Tok := Id.run do
  let mut l : Loc := {}
  let mut ts : Array Tok := #[]
  let mut cs := src.toList
  let mut templates : List Nat := []
  let mut depth := 0
  let mut reg := true
  for _ in [:cs.length] do
    let c::rest := cs | break
    let d := rest.headD ' '
    let mut n := 1
    let mut k := ""
    let mut s := ""
    if c.isWhitespace || c.toNat == 65279 || c.toNat == 160 then pure ()
    else if (c == '/' && d == '/') || (c == '#' && d == '!') then
      n := (cs.takeWhile (· != '\n')).length
    else if c == '/' && d == '*' then
      n := blockLen rest.tail 2
      if (cs.take n).reverse.take 2 != ['/','*'] || n < 4 then k := "comment"
    else if ident c || c == '#' then
      n := 1 + (rest.takeWhile fun a => ident a || a.isDigit).length
      k := "id"
    else if c.isDigit || (c == '.' && d.isDigit) then n := numLen cs; k := "num"
    else if c == '"' || c == '\'' || c == '\u0060' || (reg && c == '/') ||
        (c == '}' && templates.head? == some depth) then
      if c == '}' then templates := templates.tail
      let (a,b,t) := scanStr (if c == '}' then '\u0060' else c) rest
      if t == "tpl" then templates := depth :: templates
      s := a
      n := b
      k := t
    else
      if c == '{' then depth := depth+1
      if c == '}' then depth := depth-1
      let p := String.ofList (cs.take 4)
      n := ((ops.find? (fun o => p.startsWith o)).getD "?").length
      k := "op"
    let xs := cs.take n
    if k != "" then
      if ["id","num","op"].contains k then s := String.ofList xs
      reg := (k == "op" && ![")","]","}","++","--"].contains s) || k == "tpl" ||
        (k == "id" && ["return","throw","case","typeof","in","of","yield","await","else"].contains s)
      ts := ts.push ⟨k,s,l⟩
    cs := cs.drop n
    l := xs.foldl adv l
  return ts.push ⟨"eof","",l⟩

end Q.Lex
