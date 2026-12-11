import Ag.Types
import Ag.OtherYaml
namespace Ag.OtherMatch

open Ag.Types Ag.OtherYaml

-- Prefix matching for the common filter expressions: literals, ^ $, |, .,
-- escapes, character classes and the three single-character quantifiers.
def classMem (x : Char) : List Char → Bool
  | a :: '-' :: b :: more => (x >= a && x <= b) || classMem x more
  | a :: more => x == a || classMem x more
  | [] => false

def charSet (p : List Char) : (Char → Bool) × List Char := match p with
  | '.' :: xs => (fun x => x != '\n', xs)
  | '[' :: xs =>
    let chars := xs.takeWhile (· != ']')
    let neg := chars.head? == some '^'
    (fun x => (classMem x (if neg then chars.drop 1 else chars)) != neg, xs.drop (chars.length+1))
  | '\\' :: x :: xs =>
    (match x with | 'd' => Char.isDigit | 's' => Char.isWhitespace
                  | 'w' => fun c => c.isAlphanum || c == '_'
                  | _ => (· == x), xs)
  | x :: xs => ((· == x),xs)
  | [] => (fun _ => false,[])

def rePrefix : Nat → List Char → List Char → Bool
  | 0, p, _ => p.isEmpty
  | n+1, p, s => Id.run do
    if p.isEmpty then return true
    if p == ['$'] then return s.isEmpty
    let (pred,rest) := charSet p
    let quant := rest.headD '\x00'
    if quant == '*' || quant == '?' || quant == '+' then
      let k := (s.takeWhile pred).length
      let maxK := if quant == '?' then min k 1 else k
      return (List.range (maxK+1)).any fun i => (quant != '+' || i != 0) && rePrefix n (rest.drop 1) (s.drop i)
    else
      return (s.head?.map pred).getD false && rePrefix n rest (s.drop 1)

def regex (expr src : String) : Bool := Id.run do
  let insens := expr.startsWith "(?i)"
  let expr := if insens then ((expr.drop 4).toString).toLower else expr
  let src := if insens then src.toLower else src
  let expr := (expr.replace "(" "").replace ")" ""
  let cs := src.toList
  return (expr.splitOn "|").any fun branch =>
    let pat := branch.toList
    if pat.head? == some '^' then rePrefix (pat.length+1) (pat.drop 1) cs
    else (List.range (cs.length+1)).any fun i => rePrefix (pat.length+1) pat (cs.drop i)

structure Tok where
  text : String
  lo : Nat
  hi : Nat
  deriving Inhabited

def word (c : Char) := c.isAlphanum || c == '_' || c == '$' || c.toNat > 127

def stringLen (q : Char) : List Char → Nat
  | [] => 0
  | '\\' :: _ :: xs => 2 + stringLen q xs
  | c :: xs => if c == q then 1 else 1 + stringLen q xs

def untilComment : List Char → Nat
  | [] => 0
  | '*' :: '/' :: _ => 2
  | _ :: xs => 1 + untilComment xs

def tokenize (src : String) : List Tok := Id.run do
  let mut pos := 0
  let mut cs := src.toList
  let mut ts := []
  for _ in [:cs.length] do
    let some c := cs.head? | break
    let xs := cs.drop 1
    let comment := (c == '/' && (xs.head? == some '/' || xs.head? == some '*')) || c == '#'
    let n := if c == '/' && xs.head? == some '*' then 2 + untilComment (xs.drop 1)
             else if comment then (cs.takeWhile (· != '\n')).length
             else if c == '"' || c == '\'' || c == '`' then 1 + stringLen c xs
             else if word c then (cs.takeWhile word).length
             else if c.isWhitespace then (cs.takeWhile Char.isWhitespace).length
             else if (xs.head? == some '=' && "=!<>+-*/".toList.contains c) then
               (if xs[1]? == some '=' && (c == '!' || c == '=') then 3 else 2)
             else if xs.head? == some c && "&|+-".toList.contains c || c == '=' && xs.head? == some '>' then 2 else 1
    let t := String.ofList (cs.take n)
    let next := pos+t.utf8ByteSize
    if !c.isWhitespace && !comment then ts := ⟨t,pos,next⟩ :: ts
    cs := cs.drop n
    pos := next
  return ts.reverse

def varName (s : String) := (s.toList.dropWhile (· == '$') |> String.ofList)
def metavar (t : String) := t.startsWith "$" && (varName t).toList.all fun c => c.isUpper || c.isDigit || c == '_'
def opener (s : String) := ["(","[","{"].contains s
def closer (s : String) := [")","]","}"].contains s

def substitutions (fix src : String) (caps : List (String × Span)) : String := Id.run do
  let mut out := ""
  let mut cs := fix.toList
  for _ in [:cs.length] do
    let some x := cs.head? | break
    if x != '$' then out := out.push x; cs := cs.drop 1
    else
      let dollars := cs.takeWhile (· == '$')
      let name := (cs.drop dollars.length).takeWhile fun c => c.isUpper || c.isDigit || c == '_'
      let chunk := String.ofList (dollars ++ name)
      out := out ++ ((caps.lookup (String.ofList name)).map (slice src)).getD chunk
      cs := cs.drop (dollars.length+name.length)
  return out

def capLengths (ts : List Tok) (allowComma : Bool) (src : String) : List Nat := Id.run do
  let mut depth := 0
  let mut ks := if allowComma then [0] else []
  let mut prev : Option Tok := none
  for (t,k) in ts.zipIdx do
    if depth == 0 && (closer t.text || t.text == ";" || (!allowComma && t.text == ",")) then break
    if depth == 0 then
      if let some p := prev then
        if (slice src ⟨p.hi,t.lo⟩).contains "\n" then break
    if opener t.text then depth := depth + 1 else if closer t.text then depth := depth - 1
    if depth == 0 then ks := (k+1) :: ks
    prev := some t
  return ks.reverse

def matchTokens (src : String) : List Tok → List Tok → List (String × Span) → Option (Nat × List (String × Span))
  | [], _, caps => some (0,caps)
  | p :: ps, ts, caps => Id.run do
    if !metavar p.text then
      let some t := ts.head? | return none
      if p.text != t.text then return none
      return (matchTokens src ps (ts.drop 1) caps).map (fun (n,cs) => (1+n,cs))
    let name := varName p.text
    let ks := capLengths ts (p.text.startsWith "$$$") src
    let mut ks := if ps.isEmpty then ks.reverse else ks
    if ps.isEmpty && !p.text.startsWith "$$$" then
      let simple := ts.takeWhile fun t => !["&&","||",",",";"].contains t.text
      ks := ks.filter (· ≤ simple.length)
    for k in ks do
      let lo := (ts.head?.map Tok.lo).getD 0
      let hi := if k == 0 then lo else (ts[k-1]?.map Tok.hi).getD lo
      let span := { lo, hi : Span }
      if !name.isEmpty && !name.startsWith "_" then
        if let some old := caps.lookup name then
          if (slice src old) != (slice src span) then continue
      let next := if name.isEmpty then caps else (name,span)::caps
      if let some (n,cs) := matchTokens src ps (ts.drop k) next then return some (k+n,cs)
    return none

def patternHits (src pat : String) (lang : String) : List Hit := Id.run do
  let ts := tokenize src
  let ps := tokenize pat
  if ps.isEmpty then return []
  let decl := ["var","let","const","return","throw"].contains ((ps.head?.map Tok.text).getD "") &&
    ["js","javascript","ts","typescript","tsx"].contains lang.toLower && (ps.getLast?.map Tok.text) != some ";"
  let mut rest := ts
  let mut hits := []
  for t in ts do
    if let some (n,caps) := matchTokens src ps rest [] then
      let n := if decl && (rest[n]?.map Tok.text) == some ";" then n+1 else n
      if n != 0 then hits := {span := ⟨t.lo,(rest[n-1]?.map Tok.hi).getD t.hi⟩, single := caps : Hit} :: hits
    rest := rest.drop 1
  return hits.reverse

def kindHits (src k lang : String) : List Hit := Id.run do
  if k == "call_expression" || k == "call" then
    return patternHits src "$FN($$$ARGS)" lang
  if k == "variable_declaration" then return patternHits src "var $A = $B" lang
  if k == "debugger_statement" then return patternHits src "debugger;" lang
  if k == "lexical_declaration" then
    return (patternHits src "let $A = $B" lang) ++ (patternHits src "const $A = $B" lang)
  let ts := tokenize src
  return ts.filterMap fun t => Id.run do
    let ch := t.text.toList.headD ' '
    let ok := if ["identifier","property_identifier","type_identifier","name"].contains k then
                (ch.isAlpha || ch == '_' || ch == '$') && !(["if","else","function","var","let","class","return","const","def"].contains t.text)
              else if ["number","integer","float","integer_literal"].contains k then ch.isDigit
              else if ["string","string_literal"].contains k then ch == '\'' || ch == '"'
              else k == t.text
    return if ok then some {span := ⟨t.lo,t.hi⟩} else none

def findIn (fuel : Nat) (v : Val) (src lang : String) : List Hit := match fuel with
  | 0 => []
  | n+1 => Id.run do
    let mut hits := if let some p := v.field? "pattern" then patternHits src (p.str (p.get "context")) lang
                    else if let some k := v.field? "kind" then kindHits src k.str lang
                    else if v.has "any" then (v.field "any").items.flatMap fun a => findIn n a src lang
                    else if let some first := (v.field "all").items.find? (fun x => x.has "kind" || x.has "pattern" || x.has "any") then
                      findIn n first src lang
                    else []
    let tests := v :: (v.field "all").items
    for r in tests do
      if let some re := r.field? "regex" then hits := hits.filter fun h => regex re.str (slice src h.span)
      if r.has "not" then
        let bad := findIn n (r.field "not") src lang
        hits := hits.filter fun h => !bad.any (fun b => b.span == h.span)
      if r.has "kind" && r.has "pattern" then
        let kinds := kindHits src (r.get "kind") lang
        hits := hits.filter fun h => kinds.any (fun b => b.span == h.span)
    return hits

def defaultMatcher (rule code : Doc) : List Hit := Id.run do
  let cfg := parse rule.src
  let mut hits := findIn 30 (cfg.field "rule") code.src code.lang
  for (k,v) in (cfg.field "constraints").pairs do
    hits := hits.filter fun h => Id.run do
      let some sp := h.single.lookup k | return false
      let src := slice code.src sp
      if let some re := v.field? "regex" then return regex re.str src
      return !(findIn 30 v src code.lang).isEmpty
  return hits.map fun h =>
    { h with replacement := (cfg.field? "fix").map fun f => substitutions (f.str (f.get "template")) code.src h.single }

end Ag.OtherMatch
