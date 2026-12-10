import Repeat.Types
import Repeat.Raw
namespace Repeat.Arith

open Repeat.Types Repeat.Raw

def ws (c : Char) : Bool := isBlank c || c == '\n'

def lookup (env : Env) (key : String) : Option String :=
  (env.find? (fun kv => kv.1 == key)).map Prod.snd

def hexDigit (c : Char) : Option Nat :=
  if digit c then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

def digits (base : Nat) (cs : List Char) : Option Nat :=
  if cs.isEmpty then none else
    cs.foldlM (fun n c => do
      let d ← hexDigit c
      if d < base then some (n*base + d) else none) 0

def number (cs : List Char) : Option Int :=
  let v := match cs with
    | '0' :: 'x' :: ds | '0' :: 'X' :: ds => digits 16 ds
    | '0' :: _ => digits 8 cs
    | _ => digits 10 cs
  v.map Int.ofNat

def varValue (env : Env) (s : String) : Option Int :=
  let v := ((lookup env s).getD "").trimAscii.toString.toList
  match v with
  | [] => some 0
  | '-' :: ds => (number ds).map (fun i => -i)
  | '+' :: ds => number ds
  | ds => number ds

def twoChar (c d : Char) : Bool :=
  match c, d with
  | '<', '<' | '>', '>' | '<', '=' | '>', '=' | '=', '=' | '!', '=' | '&', '&' | '|', '|' => true
  | _, _ => false

def tokensAux : Nat → List Char → List String → List String
  | 0, _, rev => rev.reverse
  | _+1, [], rev => rev.reverse
  | n+1, c :: cs, rev =>
    if ws c then tokensAux n cs rev
    else if nameTail c then
      let s := String.ofList (c :: cs.takeWhile nameTail)
      tokensAux n (cs.dropWhile nameTail) (s :: rev)
    else
      match cs with
      | d :: ds => if twoChar c d then tokensAux n ds (String.ofList [c,d] :: rev)
        else tokensAux n cs (String.singleton c :: rev)
      | [] => (String.singleton c :: rev).reverse

inductive Expr where
  | num (i : Int)
  | var (s : String)
  | unary (op : String) (a : Expr)
  | bin (op : String) (a b : Expr)
  | choose (c a b : Expr)
  deriving Inhabited

def precedence : String → Option Nat
  | "||" => some 1 | "&&" => some 2 | "|" => some 3 | "^" => some 4 | "&" => some 5
  | "==" | "!=" => some 6
  | "<" | "<=" | ">" | ">=" => some 7
  | "<<" | ">>" => some 8
  | "+" | "-" => some 9
  | "*" | "/" | "%" => some 10
  | _ => none

abbrev ParsedExpr := Option (Expr × List String)

mutual
  def readExpr : Nat → Nat → List String → ParsedExpr
    | 0, _, _ => none
    | n+1, floorP, ts => do
      let (a, rs) ← readAtom n ts
      readTail n floorP a rs

  def readAtom : Nat → List String → ParsedExpr
    | n+1, "(" :: ts => do
      let (a, ")" :: rs) ← readExpr n 0 ts | none
      return (a, rs)
    | n+1, t :: ts => do
      if ["+", "-", "!", "~"].contains t then
        let (a, rs) ← readAtom n ts
        return (.unary t a, rs)
      else
        match t.toList with
        | c :: _ => if nameHead c then return (.var t, ts)
                    else return (.num (← number t.toList), ts)
        | [] => none
    | _, _ => none

  def readTail : Nat → Nat → Expr → List String → ParsedExpr
    | 0, _, _, _ => none
    | n+1, floorP, a, ts => do
      match ts with
      | [] => return (a, [])
      | t :: rest =>
        if t == "?" && floorP == 0 then
          let (y, ":" :: mid) ← readExpr n 0 rest | none
          let (z, rs) ← readExpr n 0 mid
          return (.choose a y z, rs)
        else
          match precedence t with
          | some p =>
            if floorP ≤ p then
              let (b, rs) ← readExpr n (p+1) rest
              readTail n floorP (.bin t a b) rs
            else return (a, ts)
          | none => return (a, ts)
end

def notBits (a : Int) : Int := -a-1

def andBits : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a &&& b)
  | .ofNat a, .negSucc b => .ofNat (a ^^^ (a &&& b))
  | .negSucc a, .ofNat b => .ofNat (b ^^^ (b &&& a))
  | .negSucc a, .negSucc b => .negSucc (a ||| b)

def orBits (a b : Int) : Int := notBits (andBits (notBits a) (notBits b))

def binary (op : String) (a b : Int) : Option Int :=
  match op with
  | "+" => some (a+b)
  | "-" => some (a-b)
  | "*" => some (a*b)
  | "/" => if b == 0 then none else some (a.tdiv b)
  | "%" => if b == 0 then none else some (a.tmod b)
  | "==" => some (if a == b then 1 else 0)
  | "!=" => some (if a != b then 1 else 0)
  | "<" => some (if a < b then 1 else 0)
  | "<=" => some (if a ≤ b then 1 else 0)
  | ">" => some (if a > b then 1 else 0)
  | ">=" => some (if a ≥ b then 1 else 0)
  | "&" => some (andBits a b)
  | "|" => some (orBits a b)
  | "^" => some (andBits (orBits a b) (notBits (andBits a b)))
  | "<<" | ">>" =>
    if b < 0 || b > 63 then none else
      let k : Int := 2^b.toNat
      some (if op == "<<" then a*k else a/k)
  | _ => none

def eval (env : Env) : Expr → Option Int
  | .num i => some i
  | .var s => varValue env s
  | .choose c a b => do
    if (← eval env c) != 0 then eval env a else eval env b
  | .unary op a => do
    let u ← eval env a
    match op with
    | "+" => some u
    | "-" => some (-u)
    | "!" => some (if u == 0 then 1 else 0)
    | "~" => some (notBits u)
    | _ => none
  | .bin op a b => do
    let u ← eval env a
    if op == "&&" then
      if u == 0 then return 0 else return (if (← eval env b) == 0 then 0 else 1)
    else if op == "||" then
      if u != 0 then return 1 else return (if (← eval env b) == 0 then 0 else 1)
    else binary op u (← eval env b)

def calculate (env : Env) (s : String) : Option Int := do
  let cs := s.toList
  let ts := tokensAux (cs.length+1) cs []
  if ts.isEmpty then return 0
  let (a, []) ← readExpr (4 * ts.length + 4) 0 ts | none
  eval env a

end Repeat.Arith
