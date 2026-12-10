import Yj.Types
namespace Yj.HclLex

open Yj.Types

structure Pos where
  line : Nat := 1
  col : Nat := 1
  deriving Inhabited

def Pos.step (p : Pos) (c : Char) : Pos :=
  if c == '\n' then ⟨p.line + 1, 1⟩ else ⟨p.line, p.col + 1⟩

def Pos.after (p : Pos) (cs : List Char) := cs.foldl Pos.step p

def Pos.showPos (p : Pos) : String := toString p.line ++ ":" ++ toString p.col

structure Tok where
  kind : String
  raw : String
  val : String
  pos : Pos
  err : String := ""
  deriving Inhabited

def Tok.display (t : Tok) := t.pos.showPos ++ " " ++ t.kind ++ " " ++ t.raw

def eofTok (p : Pos) : Tok := ⟨"EOF", "", "", p, ""⟩

structure Next where
  out : Option Tok
  pos : Pos
  rest : List Char

def lexTok (p : Pos) (kind : String) (read rest : List Char)
    (value : Option String := none) (err : String := "") : Next :=
  let raw := String.ofList read
  ⟨some ⟨kind,raw,value.getD raw,p,err⟩, p.after read, rest⟩

-- Scanner errors point at the offending rune (or EOF), not necessarily at
-- the beginning of the token. Keep the resume position independent.
def lexError (p loc : Pos) (kind : String) (read rest : List Char) (msg : String) : Next :=
  let n := lexTok p kind read rest none msg
  { n with out := n.out.map (fun t => { t with pos := loc }) }

def skip (p : Pos) (read rest : List Char) : Next := ⟨none, p.after read, rest⟩

def spanChars (q : Char → Bool) (cs : List Char) : List Char × List Char :=
  (cs.takeWhile q, cs.dropWhile q)

def hexVal (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48)
  else if c >= 'a' && c <= 'f' then some (c.toNat - 87)
  else if c >= 'A' && c <= 'F' then some (c.toNat - 55)
  else none

def readDigits (base : Nat) : Nat → Nat → List Char → Option (Nat × List Char)
  | 0, n, cs => some (n, cs)
  | _+1, _, [] => none
  | m+1, n, c::cs => do
    let d ← hexVal c
    if d >= base then none else readDigits base m (n * base + d) cs

def scalar (n : Nat) := n < 0xd800 || (n > 0xdfff && n <= 0x10ffff)

def escapeChar (json : Bool) (c : Char) (cs : List Char) :
    Option (Char × List Char) := do
  let plain := fun (a : Char) => some (a,cs)
  match c with
  | '"' | '\\' => plain c
  | '/' => if json then plain '/' else none
  | 'n' => plain '\n'
  | 'r' => plain '\r'
  | 't' => plain '\t'
  | 'b' => plain (Char.ofNat 8)
  | 'f' => plain (Char.ofNat 12)
  | 'a' => if json then none else plain (Char.ofNat 7)
  | 'v' => if json then none else plain (Char.ofNat 11)
  | 'u' | 'U' =>
    if json && c == 'U' then none else
    let (n,tail) ← readDigits 16 (if c == 'U' then 8 else 4) 0 cs
    if scalar n then some (Char.ofNat n, tail)
    else if json && n >= 0xd800 && n <= 0xdbff then
      match tail with
      | '\\'::'u'::more =>
        match readDigits 16 4 0 more with
        | some (lo,rem) =>
          if lo >= 0xdc00 && lo <= 0xdfff then
            some (Char.ofNat (0x10000 + (n - 0xd800)*1024 + lo - 0xdc00),rem)
          else some (Char.ofNat 0xfffd,tail)
        | none => some (Char.ofNat 0xfffd,tail)
      | _ => some (Char.ofNat 0xfffd,tail)
    else if json || n <= 0xdfff then some (Char.ofNat 0xfffd,tail) else none
  | 'x' =>
    if json then none else
    let (n,tail) ← readDigits 16 2 0 cs
    some (Char.ofNat n,tail)
  | _ =>
    if json || !c.isDigit then none else
    let (n,tail) ← readDigits 8 3 0 (c::cs)
    if n > 255 then none else some (Char.ofNat n,tail)

-- Scan the whole literal before decoding escapes. Quotes in an interpolation's
-- expression belong to that expression, not to the enclosing HCL string.
def quoted (json : Bool) : List Char → Nat → Bool → List Char →
    List Char × List Char × Bool
  | [], _, _, rev => (rev.reverse, [], false)
  | '\\'::a::cs, n, q, rev => quoted json cs n q (a::'\\'::rev)
  | '$'::'{'::cs, 0, _, rev => quoted json cs (if json then 0 else 1) false ('{'::'$'::rev)
  | c::cs, n, q, rev =>
    if !json && c == '\n' && n == 0 then (rev.reverse, c::cs, false)
    else if c == '"' && n == 0 then (rev.reverse, cs, true)
    else
      let m := if n != 0 && !q && c == '{' then n+1
        else if n != 0 && !q && c == '}' then n-1 else n
      quoted json cs m (if n != 0 && c == '"' then !q else q) (c::rev)

def unquoteAux (json : Bool) : Nat → List Char → Nat → Bool → List Char → Except Nat String
  | 0, cs, _, _, _ => .error cs.length
  | _+1, [], _, _, rev => .ok (String.ofList rev.reverse)
  | f+1, '\\'::a::cs, n, q, rev =>
    if n != 0 then unquoteAux json f cs n q (a::'\\'::rev)
    else match escapeChar json a cs with
      | some (v,tail) => unquoteAux json f tail n q (v::rev)
      | none => .error (cs.length+1)
  | f+1, '$'::'{'::cs, 0, _, rev =>
    unquoteAux json f cs (if json then 0 else 1) false ('{'::'$'::rev)
  | f+1, c::cs, n, q, rev =>
    if json && c.toNat < 32 then .error (cs.length+1) else
    let m := if n != 0 && !q && c == '{' then n+1
      else if n != 0 && !q && c == '}' then n-1 else n
    unquoteAux json f cs m (if n != 0 && c == '"' then !q else q) (c::rev)

-- A raw LF ends a native literal unless it occurs in an interpolation.
-- When scanning continues, a dangling quote on a later line reports that
-- line's end instead. Keep the source coordinates, including at EOF.
private def recoveryPos (p : Pos) (tail : List Char) : Pos := Id.run do
  let mut loc := p
  let mut quotedLine := false
  let mut touched := false
  let mut escaped := false
  for c in tail do
    if c == '\n' && touched then return (if quotedLine then loc else p)
    if c == '"' && !escaped then
      quotedLine := !quotedLine
      touched := true
    escaped := quotedLine && c == '\\' && !escaped
    loc := loc.step c
  return if quotedLine then loc else p

def quotedToken (json : Bool) (p : Pos) (cs : List Char) : Next :=
  let (inside,tail,closed) := quoted json cs 0 false []
  let read := '"' :: (inside ++ (if closed then ['"'] else []))
  if !closed then lexError p (if json then p.after read else recoveryPos (p.after read) tail) "STRING" read tail "literal not terminated"
  else match unquoteAux json (inside.length+1) inside 0 false [] with
    | .ok s => lexTok p "STRING" read tail (some s)
    | .error rem =>
      let loc := (p.step '"').after (inside.take (inside.length - rem))
      lexError p loc "STRING" read tail "illegal char escape"

def blockComment (p : Pos) : List Char → Next
  | [] => ⟨some ⟨"ILLEGAL","","",p,"comment not terminated"⟩, p, []⟩
  | '*'::'/'::cs => ⟨none, p.after ['*','/'], cs⟩
  | c::cs => blockComment (p.step c) cs

def indSpace (c : Char) := c == ' ' || c == '\t'

-- Preserve non-ASCII names, but don't treat Unicode punctuation, pictographs,
-- or emoji as the start of an identifier.
def identStart (c : Char) :=
  let n := c.toNat
  c.isAlpha || c == '_' ||
    (n >= 0xc0 && !(n >= 0x2000 && n <= 0x2bff) && !(n >= 0x1f000 && n <= 0x1fbff) &&
     n != 0xd7 && n != 0xf7 && n != 0xfeff)

def identCont (c : Char) := identStart c || c.isDigit || c == '.' || c == '-'

private def docFail (loc : Pos) (tail : List Char) (msg : String) : Next :=
  ⟨some ⟨"HEREDOC","","",loc,msg⟩,loc,tail⟩

private def cleanLine (cs : List Char) : List Char :=
  if cs.getLast? == some '\r' then cs.dropLast else cs

def docLines (marker : String) (strip : Bool) (start : Pos) : Nat →
    Pos → List Char → List (List Char) → Next
  | 0, p, cs, _ => docFail p cs "heredoc not terminated"
  | f+1, p, cs, rev =>
    let (raw,rem) := spanChars (· != '\n') cs
    let last := p.after raw
    let pos := last.step '\n'
    let line := cleanLine raw
    let pref := line.takeWhile indSpace
    if rem.isEmpty then docFail last [] "heredoc not terminated"
    else if (!strip || !pref.isEmpty) && String.ofList (line.drop pref.length) == marker then
      let lines := rev.reverse
      let lines := if strip && lines.all (fun l => l.take pref.length == pref) then
        lines.map (fun l => l.drop pref.length) else lines
      let body := String.join (lines.map (fun l => String.ofList l ++ "\n"))
      let value := if strip then body else body ++ String.ofList pref
      ⟨some ⟨"HEREDOC",value,value,start,""⟩, pos, rem.drop 1⟩
    else docLines marker strip start f pos (rem.drop 1) (line::rev)

def docToken (p : Pos) (cs : List Char) : Next :=
  let (raw,rem) := spanChars (· != '\n') cs
  let head := cleanLine raw
  let strip := head.head? == some '-'
  let anchor := if strip then head.drop 1 else head
  let valid := anchor.takeWhile (fun c => identStart c || c.isDigit)
  let loc := (p.after (if strip then ['<','<','-'] else ['<','<'])).after valid
  if valid.length < anchor.length then docFail loc rem "invalid characters in heredoc anchor"
  else if anchor.isEmpty then docFail loc rem "zero-length heredoc anchor"
  else if rem.isEmpty then docFail loc [] "heredoc not terminated"
  else docLines (String.ofList anchor) strip p (rem.length+1)
    (((p.after ['<','<']).after raw).step '\n') (rem.drop 1) []

def signPart (cs : List Char) : List Char × List Char :=
  match cs with
  | c::rest => if c == '-' || c == '+' then ([c],rest) else ([],cs)
  | _ => ([],cs)

def numToken (json : Bool) (p : Pos) (cs : List Char) : Next := Id.run do
  let (sign,us) := signPart cs
  if !json then
    if let '0'::x::rest := us then
      if x == 'x' || x == 'X' then
        let (ds,tail) := spanChars (fun c => (hexVal c).isSome) rest
        let read := sign ++ ['0',x] ++ ds
        if ds.isEmpty then return lexError p (p.after read) "NUMBER" read tail "illegal hexadecimal number"
        return lexTok p "NUMBER" read tail
  let (whole,rest) := spanChars Char.isDigit us
  let (frac,rest) := match rest with
    | '.'::more => let (ds,tail) := spanChars Char.isDigit more; ('.'::ds,tail)
    | _ => ([],rest)
  let (ex,rest) := match rest with
    | e::more =>
      if e == 'E' || e == 'e' then
        let (es,tail) := signPart more
        let (ds,tail) := spanChars Char.isDigit tail
        (e::(es ++ ds),tail)
      else ([],rest)
    | _ => ([],rest)
  let read := sign ++ whole ++ frac ++ ex
  let integral := frac.isEmpty && ex.isEmpty
  if !json && integral && whole.head? == some '0' && whole.any (· > '7') then
    return lexError p (p.after read) "NUMBER" read rest "illegal octal number"
  return lexTok p (if integral then "NUMBER" else "FLOAT") read rest

def punctKind (c : Char) : String :=
  match c with
  | '=' => "ASSIGN" | '[' => "LBRACK" | ']' => "RBRACK" | '{' => "LBRACE" | '}' => "RBRACE"
  | ',' => "COMMA" | ':' => "COLON" | '+' => "ADD" | '-' => "SUB" | '.' => "PERIOD"
  | _ => "ILLEGAL"

def lexOne (json : Bool) (p : Pos) (cs : List Char) : Next := Id.run do
  let c::rest := cs | return ⟨some (eofTok p),p,[]⟩
  if c.isWhitespace then
    let (w,tail) := spanChars Char.isWhitespace rest
    return skip p (c::w) tail
  if !json then
    if c == '#' || (c == '/' && rest.head? == some '/') then
      let (line,tail) := spanChars (· != '\n') cs
      return skip p line tail
    if c == '/' && rest.head? == some '*' then
      return blockComment (p.after ['/','*']) (rest.drop 1)
    if c == '<' && rest.head? == some '<' then return docToken p (rest.drop 1)
  if c == '"' then return quotedToken json p rest
  let signed := c == '-'
  let nextDigit := (rest.head?.map Char.isDigit).getD false
  if c.isDigit || (signed && (nextDigit || (!json && rest.head? == some '.'))) ||
      (!json && c == '.' && nextDigit) then return numToken json p cs
  if identStart c then
    let (letters,tail) := spanChars identCont rest
    let read := c::letters
    let s := String.ofList read
    let kind := if s == "true" || s == "false" then "BOOL"
      else if json && s == "null" then "NULL" else "IDENT"
    if json && kind == "IDENT" then
      let loc := p.after (if tail.isEmpty then read else read.dropLast)
      return lexError p loc "ILLEGAL" read tail "illegal char"
    return lexTok p kind read tail
  let k := punctKind c
  if !json && k == "COLON" then return lexTok p "ILLEGAL" [c] rest none "illegal char"
  if json && (k == "ILLEGAL" || k == "ADD" || k == "ASSIGN" || k == "PERIOD" || k == "SUB") then
    return lexTok p "ILLEGAL" [c] rest none ("illegal char: " ++ String.singleton c)
  return lexTok p k [c] rest none (if k == "ILLEGAL" then "illegal char" else "")

def lexAux (json : Bool) : Nat → Pos → List Char → List Tok → List Tok
  | 0, p, _, acc | _+1, p, [], acc => (eofTok p :: acc).reverse
  | f+1, p, cs, acc =>
    let n := lexOne json p cs
    lexAux json f n.pos n.rest (match n.out with | some t => t::acc | none => acc)

def tokenize (json : Bool) (cs : List Char) : List Tok := lexAux json (cs.length+1) {} cs []

end Yj.HclLex
