import Std
import Got.Types
namespace Got.Lex
open Got.Types

structure Tok where
  s : String := ""
  i : Nat := 0
  line : Nat := 1
  col : Nat := 1
  deriving Inhabited, Repr

def Tok.pos (t : Tok) := toString t.line ++ ":" ++ toString t.col ++ ": "

def advance (t : Tok) (c : Char) : Tok :=
  if c == '\n' then ⟨"",t.i+1,t.line+1,1⟩
  else ⟨"",t.i+1,t.line,t.col+c.utf8Size⟩

def identStart (c : Char) := c == '_' || c.isAlpha || c.toNat ≥ 128
def word (c : Char) := c.isDigit || identStart c
def ident (s : String) := s.toList.head?.any identStart
def quoted (s : String) := s.startsWith "\"" || s.startsWith "\x60" || s.startsWith "'"
def semi (s : String) := s == ";" || s == "\n"
def opens (s : String) := s == "(" || s == "[" || s == "{"
def closes (s : String) := s == ")" || s == "]" || s == "}"
def keywords := ["break","default","func","interface","select","case","defer","go","map","struct","chan","else","goto","package","switch","const","fallthrough","if","range","type","continue","for","import","return","var"]

def canEnd (t : Tok) :=
  closes t.s || quoted t.s || ["++","--","break","continue","fallthrough","return"].contains t.s ||
    (t.s.toList.head?.any word && !keywords.contains t.s)

def Tok.describe (t : Tok) :=
  if t.s.isEmpty then "'EOF'" else if t.s == "\n" then "newline"
  else if ident t.s && !keywords.contains t.s || quoted t.s || t.s.toList.head?.any Char.isDigit then t.s
  else "'" ++ t.s ++ "'"

def missing (what : String) (t : Tok) :=
  t.pos ++ "expected " ++ what ++ ", found " ++ t.describe

def scanQuote (q : Char) : List Char → List Char → List Char × List Char
  | [], a => (a.reverse,[])
  | c::cs, a =>
    if c == q then ((c::a).reverse,cs)
    else if c == '\\' && q != '\x60' then
      match cs with
      | [] => ((c::a).reverse,[])
      | h::tl => scanQuote q tl (h::c::a)
    else scanQuote q cs (c::a)

def skipBlock : List Char → Tok → Tok × List Char
  | [], t => (t,[])
  | '*'::'/'::cs, t => (advance (advance t '*') '/', cs)
  | c::cs, t => skipBlock cs (advance t c)

def nextToken (c : Char) (cs : List Char) : List Char × List Char :=
  if word c then
    (c :: cs.takeWhile word, cs.dropWhile word)
  else if ['"', '\x60', '\''].contains c then scanQuote c cs [c]
  else match cs with
    | hs@(h::tl) =>
      if c == '.' && h == '.' && tl.head? == some '.' then (['.','.','.'],tl.drop 1)
      else if ["<-","++","--",":=","==","!=",">=","<=","||","&&","<<",">>","+=","-=","*=","/="].contains (String.ofList [c,h])
      then ([c,h],tl) else ([c],hs)
    | [] => ([c],[])

def newLine (t : Tok) (a : List Tok) :=
  if a.head?.any canEnd then { t with s := "\n" } :: a else a

def loop : Nat → List Char → Tok → List Tok → List Tok × Tok
  | 0, _, t, acc | _, [], t, acc => (acc.reverse, t)
  | k+1, '/'::'/'::cs, t, acc =>
    let before := cs.takeWhile (· != '\n')
    let t' := (['/', '/'] ++ before).foldl advance t
    loop k (cs.dropWhile (· != '\n')) t' acc
  | k+1, '/'::'*'::cs, t, acc =>
    let (t',rest) := skipBlock cs (advance (advance t '/') '*')
    loop k rest t' (if t.line == t'.line then acc else newLine t acc)
  | k+1, c::cs, t, acc =>
    if c.isWhitespace || c.toNat == 65279 then
      loop k cs (advance t c) (if c == '\n' then newLine t acc else acc)
    else
      let (xs,rest) := nextToken c cs
      loop k rest (xs.foldl advance t) ({ t with s := String.ofList xs }::acc)

def tokenize (s : String) := loop s.length s.toList {} []

abbrev Ts := List Tok
def first (ts : Ts) : String := (ts.headD {}).s
def bump (d : Nat) (s : String) := if opens s then d+1 else if closes s then d-1 else d

def splitAux (sep : String → Bool) : Ts → Nat → Ts → List Ts → List Ts
  | [], _, a, acc => (if a.isEmpty then acc else a.reverse::acc).reverse
  | t::ts, d, a, acc =>
    if d == 0 && sep t.s then
      splitAux sep ts d [] (if a.isEmpty then acc else a.reverse::acc)
    else splitAux sep ts (bump d t.s) (t::a) acc

def splitBy (sep : String → Bool) (ts : Ts) := splitAux sep ts 0 [] []
def commas (ts : Ts) := splitBy (· == ",") ts

def takeAux : Ts → Nat → Ts → Ts × Ts
  | [], _, acc => (acc.reverse, [])
  | t::ts, d, acc =>
    if d == 0 && closes t.s then (acc.reverse,ts)
    else takeAux ts (bump d t.s) (t::acc)

def group (s : String) (ts : Ts) : Ts × Ts :=
  if first ts == s then takeAux (ts.drop 1) 0 [] else ([],ts)

def between (s : String) (lo hi : Nat) :=
  ((s.drop lo).take (hi-lo)).toString

def spaceBefore (prev x : String) : Bool :=
  if prev == "" then false
  else if prev == "{" then x != "}"
  else if x == "}" then prev != "{"
  else if [")","]",",",".",";","\n"].contains x then false
  else if ["(","[",".","*","...","~"].contains prev then false
  else if x == "{" && (prev == "struct" || prev == "interface") then false
  else if prev == "]" then false
  else if x == "[" && (prev == "map" || ident prev && !["chan","return"].contains prev) then false
  else if x == "(" && ident prev then false
  else if prev == "<-" && x == "chan" || x == "<-" && prev == "chan" then false
  else true

def joinTokens (ts : Ts) : String := Id.run do
  let mut p := ""
  let mut s := ""
  for t in ts do
    let x := if t.s == "\n" then ";" else t.s
    let sliceType := x == "[" && ident p && p != "map" && ts.any (fun z => z.i == t.i+1 && z.s == "]")
    if spaceBefore p x || sliceType then s := s.push ' '
    s := s ++ x
    p := x
  return s

def align (xs : List (String × String)) : List String :=
  let width := xs.foldl (fun n p => max n p.1.length) 0
  xs.map fun (k,v) => k ++ String.ofList (List.replicate (width+1-k.length) ' ') ++ v

end Got.Lex
