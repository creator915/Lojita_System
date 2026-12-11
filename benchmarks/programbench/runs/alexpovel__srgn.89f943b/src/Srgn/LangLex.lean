import Srgn.Types
import Srgn.ActionData
namespace Srgn.LangLex

open Srgn.Types

abbrev Chars := Array Char

def ch (a : Chars) (i : Nat) : Char := a[i]?.getD '\x00'
def bt : Char := Char.ofNat 96

def atText (a : Chars) (i : Nat) (s : String) : Bool :=
  let rec go : List Char → Nat → Bool
    | [], _ => true
    | c :: cs, j => a[j]? == some c && go cs (j+1)
  go s.toList i

def scanTo (a : Chars) (lo hi : Nat) (p : Char → Bool) : Nat := Id.run do
  for j in [lo:hi] do
    if p (ch a j) then return j
  return hi

def lineEnd (a : Chars) (lo hi : Nat) := scanTo a lo hi fun c => c == '\n' || c == '\r'

def afterNL (a : Chars) (i hi : Nat) :=
  let k := if i < hi && ch a i == '\r' then i+1 else i
  if k < hi && ch a k == '\n' then k+1 else k

def ident0 (c : Char) := c == '_' || Srgn.ActionData.letter c
def ident1 (c : Char) := ident0 c || c.isDigit || Srgn.ActionData.mark c

structure Tok extends Span where
  k : String := "sym"
  val : String := ""
  flavor : String := ""
  body : Span := default
  parts : List Span := []
  holes : List Span := []
  braces : Nat := 1
  deriving Inhabited, Repr

def atom (a : Chars) (i j : Nat) (k : String) : Tok :=
  {start := i, stop := j, k := k, val := substr a i j}

def runChar (a : Chars) (i hi : Nat) (c : Char) := scanTo a i hi (· != c)

structure Quote where
  pos : Nat
  delim : Char
  len : Nat := 1
  hashes : Nat := 0
  braces : Nat := 1
  flavor : String := "quoted"
  interp : Bool := false
  backslash : Bool := true
  doubled : Bool := false
  deriving Inhabited

def pyPrefix (s : String) := ["r","b","f","u","rb","br","rf","fr","ur","ru","t","tr","rt"].contains s.toLower

def quoteAt (l : String) (a : Chars) (i hi : Nat) : Option Quote := Id.run do
  let c := ch a i
  let mut p := i
  if l == "python" && c.isAlpha then
    let n := scanTo a i (min hi (i+3)) (!·.isAlpha)
    if !pyPrefix (substr a i n) then return none
    p := n
  if l == "rust" then
    if c == 'b' || c == 'c' then p := i+1
    if ch a p == 'r' then
      let n := runChar a (p+1) hi '#'
      if ch a n == '"' then
        return some {pos := n, delim := '"', hashes := n-(p+1), flavor := "raw", backslash := false}
      return none
  if l == "c" then
    if atText a i "u8" then p := i+2
    else if ['L','U','u'].contains c then p := i+1
  let mut dollars := 0
  let mut verb := false
  if l == "csharp" then
    if ch a p == '@' then
      verb := true
      p := p+1
    let q := runChar a p hi '$'
    dollars := q-p
    p := q
    if !verb && ch a p == '@' then
      verb := true
      p := p+1
  let d := ch a p
  if d == bt && (l == "go" || l == "typescript") then
    return some {pos := p, delim := d, flavor := if l == "go" then "raw" else "template",
                 interp := l != "go", backslash := l != "go"}
  if d != '"' && d != '\'' then return none
  if d == '\'' && l == "rust" && ident0 (ch a (p+1)) && ch a (p+2) != '\'' then return none
  if d == '\'' && l == "hcl" then return none
  if d == '\'' && !["typescript","python"].contains l then
    return some {pos := p, delim := d, flavor := "char"}
  let n := if ["python","csharp"].contains l && ch a (p+1) == d && ch a (p+2) == d then
    if l == "python" then 3 else runChar a p hi d - p
    else 1
  let tag := substr a i p
  let interp := l == "hcl" || (l == "python" && (tag.toLower.contains 'f' || tag.toLower.contains 't')) || dollars > 0
  return some {pos := p, delim := d, len := n, braces := max 1 dollars, interp := interp,
               doubled := verb, backslash := !verb && !(l == "csharp" && n ≥ 3),
               flavor := if interp then "interp" else if verb then "verbatim"
                         else if n ≥ 3 then "triple" else "quoted"}

def skipSimpleQuote (a : Chars) (i hi : Nat) : Nat := Id.run do
  let d := ch a i
  let mut p := i+1
  for _ in [p:hi] do
    if p ≥ hi then break
    if ch a p == '\\' then p := p+2
    else if ch a p == d then return p+1
    else p := p+1
  return hi

def closeHole (a : Chars) (lo hi n : Nat) : Nat := Id.run do
  let mut depth := 0
  let mut p := lo
  for _ in [lo:hi] do
    if p ≥ hi then break
    let c := ch a p
    if c == '"' || c == '\'' || c == bt then p := skipSimpleQuote a p hi
    else if c == '{' then
      depth := depth+1
      p := p+1
    else if c == '}' then
      if depth == 0 && runChar a p (min hi (p+n)) '}' == p+n then return p
      depth := depth-1
      p := p+1
    else p := p+1
  return hi

def piece (l : List Span) (a b : Nat) := if a < b then ⟨a,b⟩ :: l else l

def quoted (l : String) (a : Chars) (i hi : Nat) (q : Quote) : Tok := Id.run do
  let lo := q.pos+q.len
  let mut p := lo
  let mut start := lo
  let mut ending := hi
  let mut last := hi
  let mut bits : List Span := []
  let mut holes : List Span := []
  for _ in [lo:hi] do
    if p ≥ hi then break
    let c := ch a p
    if c == q.delim && q.doubled && ch a (p+1) == c then p := p+2
    else if c == q.delim && runChar a p (min hi (p+q.len)) c == p+q.len &&
        runChar a (p+q.len) (min hi (p+q.len+q.hashes)) '#' == p+q.len+q.hashes then
      ending := p
      last := p+q.len+q.hashes
      break
    else if c == '\\' && q.backslash then p := p+2
    else if q.interp && ["hcl","typescript"].contains l && l == "hcl" &&
        (c == '$' || c == '%') && ch a (p+1) == c && ch a (p+2) == '{' then p := p+3
    else if q.interp && ["python","csharp"].contains l && c == '{' && q.braces == 1 && ch a (p+1) == '{' then p := p+2
    else
      let h := if !q.interp then 0
        else if ["typescript","hcl"].contains l && (c == '$' || (l == "hcl" && c == '%')) && ch a (p+1) == '{' then 2
        else if ["python","csharp"].contains l && c == '{' && runChar a p (min hi (p+q.braces)) '{' == p+q.braces then q.braces
        else 0
      if h == 0 then p := p+1
      else
        let j := closeHole a (p+h) hi q.braces
        bits := piece bits start p
        holes := piece holes (p+h) j
        p := min hi (j+q.braces)
        start := p
  let k := if q.flavor == "char" then "char" else "str"
  return {atom a i last k with
          flavor := q.flavor, body := ⟨lo,ending⟩,
          parts := (piece bits start ending).reverse, holes := holes.reverse, braces := q.braces}

def blockEnd (nested : Bool) (a : Chars) (i hi : Nat) : Nat := Id.run do
  let mut p := i+2
  let mut d := 1
  for _ in [p:hi] do
    if p ≥ hi then break
    if nested && atText a p "/*" then
      p := p+2
      d := d+1
    else if atText a p "*/" then
      p := min hi (p+2)
      d := d-1
      if d == 0 then return p
    else p := p+1
  return hi

def heredoc (a : Chars) (i hi : Nat) : Option Tok := Id.run do
  let lo := if ch a (i+2) == '-' then i+3 else i+2
  let j := scanTo a lo hi fun c => !(ident1 c || c == '-')
  if j == lo then return none
  let key := substr a lo j
  let off := afterNL a (lineEnd a j hi) hi
  let mut p := off
  let mut b := off
  let mut bits : List Span := []
  let mut holes : List Span := []
  let mut last := hi
  let mut ending := hi
  for _ in [off:hi] do
    if p ≥ hi then break
    if p == off || ch a (p-1) == '\n' then
      let z := lineEnd a p hi
      if (substr a p z).trimAscii.toString == key then
        ending := p
        last := z
        break
    if (ch a p == '$' || ch a p == '%') && ch a (p+1) == ch a p && ch a (p+2) == '{' then
      p := p+3
    else if (ch a p == '$' || ch a p == '%') && ch a (p+1) == '{' then
      let z := closeHole a (p+2) hi 1
      bits := piece bits b p
      holes := piece holes (p+2) z
      p := min hi (z+1)
      b := p
    else p := p+1
  return some {atom a i last "str" with
    flavor := "heredoc", body := ⟨off,ending⟩,
    parts := (piece bits b ending).reverse, holes := holes.reverse}

def regexEnd (a : Chars) (i hi : Nat) : Nat := Id.run do
  let mut p := i+1
  let mut cls := false
  for _ in [p:hi] do
    if p ≥ hi then break
    let c := ch a p
    if c == '\n' then break
    if c == '/' && !cls then return scanTo a (p+1) hi (!·.isAlpha)
    if c == '\\' then p := p+2
    else
      if c == '[' then cls := true
      if c == ']' then cls := false
      p := p+1
  return i

def punctEnd (a : Chars) (i hi : Nat) :=
  let opts := ["...","..=","::","->","=>",":=","==","!=","<=",">=","&&","||","++","--",
               "+=","-=","*=","/=","**","//","..","?.","??","<-"]
  match opts.find? (atText a i) with
  | some op => min hi (i+op.length)
  | none => i+1

def nextToken (l : String) (a : Chars) (i hi : Nat) (prev : Tok) : Tok := Id.run do
  let c := ch a i
  let slash := l != "python"
  let hash := ["python","hcl"].contains l
  if (hash && c == '#') || (slash && atText a i "//") then
    let doc := l == "rust" && (atText a i "//!" || (atText a i "///" && ch a (i+3) != '/'))
    let z := lineEnd a i hi
    return atom a i (if doc then afterNL a z hi else z) (if doc then "doc" else "comment")
  if slash && atText a i "/*" then
    let doc := l == "rust" && (atText a i "/*!" || (atText a i "/**" && !['*','/'].contains (ch a (i+3))))
    return atom a i (blockEnd (l == "rust") a i hi) (if doc then "doc" else "comment")
  if l == "hcl" && atText a i "<<" then
    if let some t := heredoc a i hi then return t
  if l == "c" && prev.val == "include" && c == '<' then
    let j := scanTo a (i+1) hi fun d => d == '>' || d == '\n'
    let z := if ch a j == '>' then j+1 else j
    return {atom a i z "str" with flavor := "include", body := ⟨i+1,j⟩, parts := [⟨i+1,j⟩]}
  if let some q := quoteAt l a i hi then return quoted l a i hi q
  if l == "typescript" && c == '/' && ["","=",":",",","(","[","!","return","=>",";"].contains prev.val then
    let j := regexEnd a i hi
    if i < j then return atom a i j "regex"
  if ident0 c || (l == "typescript" && c == '$') ||
      (l == "csharp" && c == '@' && ident0 (ch a (i+1))) then
    let p := if l == "rust" && atText a i "r#" && ident0 (ch a (i+2)) then i+2 else i+1
    let j := scanTo a p hi fun d => !(ident1 d || (l == "typescript" && d == '$') || (l == "hcl" && d == '-'))
    return atom a i j "word"
  if c.isDigit then
    let j := scanTo a (i+1) hi (!ident1 ·)
    let z := if ch a j == '.' && (ch a (j+1)).isDigit then scanTo a (j+1) hi (!ident1 ·) else j
    return atom a i z "num"
  return atom a i (punctEnd a i hi) "sym"

def lex (l : String) (a : Chars) (lo hi : Nat) : Array Tok := Id.run do
  let mut ts := #[]
  let mut i := lo
  for _ in [lo:hi] do
    if i ≥ hi then break
    if (ch a i).isWhitespace then
      i := scanTo a (i+1) hi (!·.isWhitespace)
    else
      let t := nextToken l a i hi (ts.back?.getD default)
      ts := ts.push t
      i := max (i+1) t.stop
  return ts

end Srgn.LangLex
