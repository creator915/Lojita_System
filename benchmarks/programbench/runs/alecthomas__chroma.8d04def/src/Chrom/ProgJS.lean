import Chrom.Types
import Chrom.ProgScan
import Chrom.ProgWords
namespace Chrom.ProgJS

open Chrom.Types Chrom.ProgScan Chrom.ProgWords

inductive Mode where | templateLit | templateExpr | tag | attrExpr
  deriving Inhabited, BEq
structure St where
  stack : List Mode := []
  regexAllowed : Bool := true
  initial : Bool := true
  deriving Inhabited

def jsStart (ts : Bool) (c : Char) := c == '$' || (if ts then asciiStart c else idStart c)
def jsWord (c : Char) := ident c || c == '$'
def tagWord (c : Char) := ident c || c == '.' || c == '$'

def regexLen (cs : Cs) : Option Nat :=
  let rec body : Cs → Bool → Nat → Option Nat
    | [], _, _ => none
    | '\n' :: _, _, _ => none
    | '\\' :: d :: rest, cls, n => if d == '\n' then none else body rest cls (n+2)
    | '/' :: rest, false, n =>
      let m := count (charIn "gimuy") rest
      if ident (atC rest m) then none else some (n+1+m)
    | '[' :: rest, _, n => body rest true (n+1)
    | ']' :: rest, _, n => body rest false (n+1)
    | _ :: rest, cls, n => body rest cls (n+1)
  body (cs.drop 1) false 1

def number (ts : Bool) (s : Cs) : String × Nat := Id.run do
  if let some v := baseNum s (if ts then "x" else "xX") "LiteralNumberHex" hex then return v
  if !ts then
    if let some v := baseNum s "bB" "LiteralNumberBin" binary then return v
    if let some v := baseNum s "oO" "LiteralNumberOct" octal then return v
  let n := count decimal s
  let r := s.drop n
  if has r '.' && (!ts || decimal (atC r 1)) then
    let m := 1+count decimal (r.drop 1)
    let e := if ts && charIn "eE" (atC r m) && decimal (atC r (m+1)) then 1+count decimal (r.drop (m+1)) else 0
    return ("LiteralNumberFloat",n+m+e)
  let e := if ts then 0 else exponent r
  if e > 0 then return ("LiteralNumberFloat",n+e)
  return ("LiteralNumberInteger",if ts then n else count (fun c => decimal c || c == '_') s)

def isEscape (s : Cs) := starts s "\\u" && exactHex (s.drop 2) 4
def idLen (s : Cs) (ts : Bool) : Nat :=
  let rec go : Cs → Nat → Nat
    | [], n => n
    | '\\' :: 'u' :: a :: b :: c :: d :: rest, n =>
      if !ts && [a,b,c,d].all hex then go rest (n+6) else n
    | c :: rest, n => if jsWord c then go rest (n+1) else n
  go s 0

def tagLead (s : Cs) : Option (List Tok × Cs × Bool) := Id.run do
  if starts s "<>" then return some ([token "Punctuation" "<>"],s.drop 2,false)
  if starts s "</>" then return some ([token "Punctuation" "</>"],s.drop 3,false)
  let close := atC s 1 == '/'
  let m := if close then 2 else 1
  let r := s.drop m
  let n := count tagWord r
  if n == 0 || (close && atC r n != '>') then return none
  let front := [token "Punctuation" (getS s m),token "NameTag" (getS r n)]
  return some (if close then (front ++ [token "Punctuation" ">"],r.drop (n+1),false) else (front,r.drop n,true))

def ops := [">>>=",">>>","===","!==","**=","<<=",">>=","==","!=","<=",">=","++","--","||","&&","<<",">>","+=","-=","*=","/=","%=","^=","|=","&=","**"]

def step (ts : Bool) (st : St) (c : Char) (tail : Cs) : St × Frag := Id.run do
  let s := c::tail
  let put := fun ms (rx : Bool) f => ((⟨ms,rx,false⟩ : St),f)
  let take := fun rx k n => put st.stack rx (part k s n)
  let push := fun mode rx k n => put (mode :: st.stack) rx (part k s n)
  let backtick := Char.ofNat 96
  match st.stack with
  | .templateLit :: modes =>
    if c == backtick then return put modes false (part "LiteralStringBacktick" s 1)
    if starts s "${" then return push .templateExpr true "LiteralStringInterpol" 2
    if c == '\\' then
      if !tail.isEmpty && (!ts || atC tail == '\\' || atC tail == backtick) then return take false "LiteralStringBacktick" 2
      return take false (if ts then "Error" else "LiteralStringBacktick") 1
    return take false "LiteralStringBacktick" (1+count (fun d => d != backtick && d != '\\' && d != '$') tail)
  | .tag :: modes =>
    if c == '>' || starts s "/>" then return put modes false (part "Punctuation" s (if c == '>' then 1 else 2))
    if c == '<' then
      if let some (toks,r,enter) := tagLead s then
        return put (if enter then .tag :: st.stack else st.stack) false ⟨toks,r⟩
    if white c then return take false "Text" (count white s)
    if tagWord c then
      let n := count (fun d => tagWord d || d == '-') s
      let r := s.drop n
      let m := count white r
      if atC r m == '=' then
        let after := r.drop (m+1)
        let w := count white after
        let val := after.drop w
        let f := if charIn "'\"" (atC val) then
            part "LiteralString" val (1+(endDelim (String.singleton (atC val)) false false (val.drop 1)).getD 0)
          else if has val '{' then part "Punctuation" val 1 else ⟨[],val⟩
        return put (if has val '{' then .attrExpr :: st.stack else st.stack) false
          (prepend "NameAttribute" (getS s (n+m)) (prepend "Operator" "=" (prepend "Text" (getS after w) f)))
      return take false "NameAttribute" n
    return take false (if charIn "{}," c then "Punctuation" else "Error") 1
  | mode :: modes =>
    if c == '}' then return put modes false (part (if mode == .templateExpr then "LiteralStringInterpol" else "Punctuation") s 1)
  | [] => pure ()
  if white c then
    let n := count white s
    return take (st.regexAllowed || atC s (n-1) == '\n') "Text" n
  if !ts && st.initial && starts s "#!" then return take true "CommentHashbang" (lineLen s true)
  if starts s "//" then return take true "CommentSingle" (lineLen s true)
  if starts s "/*" then
    if let some n := endDelim "*/" false false (s.drop 2) then return take st.regexAllowed "CommentMultiline" (2+n)
  if c == '/' && st.regexAllowed then
    if let some n := regexLen s then return take false "LiteralStringRegex" n
    return take false "Error" (lineLen s)
  if charIn "'\"" c then
    if let some n := endDelim (String.singleton c) true false tail then
      return take false (if c == '"' then "LiteralStringDouble" else "LiteralStringSingle") (n+1)
    return take false "Error" 1
  if c == backtick then return push .templateLit false "LiteralStringBacktick" 1
  if ts && c == '<' then
    if let some (toks,r,enter) := tagLead s then
      return put (if enter then .tag :: st.stack else st.stack) false ⟨toks,r⟩
  if ts && c == '@' && jsStart true (atC tail) then return take false "KeywordDeclaration" (1+count jsWord tail)
  if decimal c then
    let (k,n) := number ts s
    return take false k n
  if jsStart ts c || (!ts && isEscape s) then
    let n := count ident s
    let k := classify (getS s n) "NameOther" (if ts then tsGroups else jsGroups)
    if k != "NameOther" then return take (k == "Keyword" || k == "KeywordDeclaration") k n
    if ts then
      let m := count (fun d => tagWord d || d == '?') s
      let r := s.drop m
      let w := count white r
      if atC r w == ':' then
        let m2 := w+1+count white (r.drop (w+1))
        let v := r.drop m2
        let n2 := count tagWord v
        if n2 > 0 then return put st.stack false (prepend "NameOther" (getS s m) (prepend "Text" (getS r m2) (part "KeywordType" v n2)))
      if starts r "() {" then return take false "NameOther" (m+4)
    return take false "NameOther" (idLen s ts)
  if starts s "=>" then return take ts (if ts then "Operator" else "Punctuation") 2
  if charIn ",;([{" c then return take true "Punctuation" 1
  if charIn ")]}." c then return take false "Punctuation" 1
  if c == '\\' && has tail '\n' then return take false "Operator" 1
  if charIn "?:+-*/~!%&|^=<>" c then return take true "Operator" ((findOp s ops).map String.length |>.getD 1)
  return take false "Error" 1

def lex (ts : Bool) (src : String) : List Tok := runSteps (step ts) {} src true

end Chrom.ProgJS

