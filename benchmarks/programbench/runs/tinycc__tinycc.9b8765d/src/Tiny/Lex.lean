import Tiny.Types
namespace Tiny.Lex
open Tiny.Types

abbrev Tokens := List String

structure Line where
  num : Nat
  src : String
  problem : String := ""
  deriving Inhabited, Repr

-- Line splicing precedes lexical comment removal; retain physical numbers.
def lines (s : String) : List Line := Id.run do
  let src := (((s.replace "\r\n" "\n").replace "\\\n" "\u0001").dropPrefix "\uFEFF").toString
  let mut result : List Line := []
  let mut n := 1
  let mut start := 1
  let mut buf := ""
  let mut inBlock := false
  let mut q := ' '
  let mut esc := false
  let mut skip := false
  let mut chars := src.toList
  for c in src.toList do
    chars := chars.drop 1
    if c == '\u0001' then
      n := n + 1
      continue
    let next := chars.headD ' '
    if inBlock then
      if c == '\n' then
        n := n + 1
        if (trim buf).isEmpty then start := n
      else if c == '*' && next == '/' then
        inBlock := false
        skip := true
    else if c == '\n' then
      if !(trim buf).isEmpty then
        result := {num := start, src := buf, problem := if q == ' ' || q == '\n' then "" else "missing terminating " ++ String.singleton q ++ " character"} :: result
      n := n + 1
      start := n
      buf := ""
      q := ' '
      esc := false
      skip := false
    else if skip then skip := false
    else if q == '\n' then continue
    else if q != ' ' then
      buf := buf.push c
      if esc then esc := false
      else if c == '\\' then esc := true
      else if c == q then q := ' '
    else if c == '/' && next == '*' then
      inBlock := true
      skip := true
      buf := buf.push ' '
    else if c == '/' && next == '/' then q := '\n'
    else
      if c == '"' || c == '\'' then q := c
      buf := buf.push c
  if inBlock then result := ⟨n-1, buf, "unexpected end of file in comment"⟩ :: result
  else if !(trim buf).isEmpty then
    result := {num := start, src := buf, problem := if q == ' ' || q == '\n' then "" else "missing terminating " ++ String.singleton q ++ " character"} :: result
  return result.reverse

def isId (c : Char) : Bool := c.isAlpha || c == '_' || c == '$' || c.toNat >= 128
def isWord (c : Char) : Bool := isId c || c.isDigit
def first (s : String) := s.toList.headD '\x00'
def space (s : String) := (first s).isWhitespace
def nonspace (ts : Tokens) := ts.filter (!space ·)
def strip (ts : Tokens) := ((ts.dropWhile space).reverse.dropWhile space).reverse
def norm (ts : Tokens) := (strip ts).map fun t => if space t then " " else t
def quote (s : String) := "\"" ++ ((s.replace "\\" "\\\\").replace "\"" "\\\"") ++ "\""

def quoted (q : Char) : List Char → List Char → String × List Char
  | [], acc => (String.ofList acc.reverse,[])
  | '\\'::c::cs, acc => quoted q cs (c :: '\\' :: acc)
  | c::cs, acc => if c == q then (String.ofList (c::acc).reverse,cs) else quoted q cs (c::acc)

def doubles := ["##","&&","||","==","!=",">=","<=","++","--","<<",">>","->","+=","-=","*=","/=","%=","^=","|=","&="]
def triples := ["...",">>=","<<="]

def lex (s : String) : Tokens := Id.run do
  let mut toks := []
  let mut cs := s.toList
  for _ in [:cs.length] do
    let c :: rest := cs | break
    if c == 'L' && (rest.headD ' ' == '\'' || rest.headD ' ' == '"') then
      let (tok,r) := quoted (rest.headD ' ') (rest.drop 1) [rest.headD ' ',c]
      toks := tok :: toks
      cs := r
    else if c == '"' || c == '\'' then
      let (tok,r) := quoted c rest [c]
      toks := tok :: toks
      cs := r
    else if c.isWhitespace || isWord c || (c == '.' && (rest.headD ' ').isDigit) then
      let pred := if c.isWhitespace then Char.isWhitespace else if isId c then isWord else fun x => isWord x || x == '.'
      let xs := rest.takeWhile pred
      toks := String.ofList (c :: xs) :: toks
      cs := rest.drop xs.length
    else
      let a := String.ofList (cs.take 3)
      let b := String.ofList (cs.take 2)
      if triples.contains a then
        toks := a :: toks
        cs := cs.drop 3
      else if doubles.contains b then
        toks := b :: toks
        cs := cs.drop 2
      else
        toks := String.singleton c :: toks
        cs := rest
  return toks.reverse

def joinTokens (ts : Tokens) : String := Id.run do
  let mut prev := ""
  let mut acc := ""
  for t in ts do
    if t.isEmpty then continue
    let a := first prev
    let b := first t
    if (isWord a && isWord b) || doubles.contains (prev ++ t) then acc := acc.push ' '
    prev := t
    acc := acc ++ t
  return acc.trimAsciiEnd.toString

def natLit (s : String) : Nat := Id.run do
  let (b,x) := if s.startsWith "0x" || s.startsWith "0X" then (16, (s.drop 2).toString)
    else if s.startsWith "0b" || s.startsWith "0B" then (2,(s.drop 2).toString)
    else if s.startsWith "0" then (8,s) else (10,s)
  let mut a := 0
  for c in x.toList do
    let v := if c.isDigit then c.toNat - 48 else if c.isAlpha then c.toLower.toNat - 87 else 99
    if v >= b then break
    a := a*b+v
  return a

def valLit (s : String) : Int :=
  let s := if s.startsWith "L'" then (s.drop 1).toString else s
  if s.startsWith "'" then Int.ofNat <| match s.toList.drop 1 with
    | '\\'::'n'::_ => 10
    | '\\'::'0'::_ => 0
    | c::_ => c.toNat
    | [] => 0
  else Int.ofNat (natLit s)

def prec (op : String) : Nat :=
  match op with
  | "?" | ":" => 1
  | "||" => 2
  | "&&" => 3
  | "|" => 4
  | "^" => 5
  | "&" => 6
  | "==" | "!=" => 7
  | "<" | "<=" | ">" | ">=" => 8
  | "<<" | ">>" => 9
  | "+" | "-" => 10
  | "*" | "/" | "%" => 11
  | "!" | "~" | "neg" | "pos" => 12
  | _ => 0

def yes (b : Bool) : Int := if b then 1 else 0
def binop (op : String) (a b : Int) : Option Int :=
  match op with
  | "+" => some (a+b)
  | "-" => some (a-b)
  | "*" => some (a*b)
  | "/" => if b == 0 then none else some (a.tdiv b)
  | "%" => if b == 0 then none else some (a.tmod b)
  | "==" => some (yes (a == b))
  | "!=" => some (yes (a != b))
  | ">=" => some (yes (a >= b))
  | "<=" => some (yes (a <= b))
  | ">" => some (yes (a > b))
  | "<" => some (yes (a < b))
  | "||" => some (yes (a != 0 || b != 0))
  | "&&" => some (yes (a != 0 && b != 0))
  | "<<" => some (a * 2 ^ (b.toNat % 64))
  | ">>" => some (a / 2 ^ (b.toNat % 64))
  | "&" => some ((Int64.ofInt a &&& Int64.ofInt b).toInt)
  | "|" => some ((Int64.ofInt a ||| Int64.ofInt b).toInt)
  | "^" => some ((Int64.ofInt a ^^^ Int64.ofInt b).toInt)
  | _ => none

abbrev Vals := List (Option Int)
def reduceOp (op : String) (vs : Vals) : Vals :=
  match vs with
  | [] => [none]
  | x :: xs =>
    if prec op == 12 then
      x.map (fun v => match op with | "!" => yes (v == 0) | "~" => -v - 1 | "neg" => -v | _ => v) :: xs
    else match xs with
    | [] => [none]
    | a::rest =>
      if op == ":" then ((rest.headD none).bind fun c => if c == 0 then x else a) :: rest.drop 1
      else if (op == "&&" && a == some 0) || (op == "||" && a.isSome && a != some 0) then some (yes (op == "||")) :: rest
      else (a.bind fun l => x.bind fun r => binop op l r) :: rest

def expr (ts : Tokens) : Option Int := Id.run do
  let mut vs : Vals := []
  let mut ops : Tokens := []
  let mut unary := true
  for t in nonspace ts do
    if t == "(" then
      ops := t :: ops
      unary := true
    else if t == ")" then
      let top := ops.takeWhile (· != "(")
      if top.length == ops.length then return none
      vs := top.foldl (fun v op => reduceOp op v) vs
      ops := ops.drop (top.length + 1)
      unary := false
    else if unary && ["+","-","!","~"].contains t then
      ops := (if t == "+" then "pos" else if t == "-" then "neg" else t) :: ops
    else if prec t != 0 then
      let top := ops.takeWhile fun op => prec op > prec t || (prec op == prec t && (prec t != 1 || (t == ":" && op == ":")))
      vs := top.foldl (fun v op => reduceOp op v) vs
      ops := ops.drop top.length
      if t == ":" then ops := ops.drop 1
      ops := t :: ops
      unary := true
    else
      vs := some (valLit t) :: vs
      unary := false
  match ops.foldl (fun v op => reduceOp op v) vs with
  | [v] => return v
  | _ => return none
end Tiny.Lex
