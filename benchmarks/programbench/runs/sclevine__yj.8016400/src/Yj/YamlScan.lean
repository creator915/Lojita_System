import Yj.Types
import Yj.YamlScalar
namespace Yj.YamlScan
open Yj.Types Yj.YamlScalar

structure Cur where
  xs : List Char
  line : Nat := 0
  col : Nat := 0
  deriving Inhabited

def horiz (c : Char) : Bool := c == ' ' || c == '\t'
def lineBreak (c : Char) : Bool := c == '\n' || c.toNat == 0x2028 || c.toNat == 0x2029
def sep (cs : List Char) : Bool := match cs with
  | [] => true
  | c :: _ => horiz c || lineBreak c
def delim (c : Char) : Bool := "[],{}".toList.contains c
def flowSep (cs : List Char) : Bool := sep cs || cs.head?.any delim
def indic (cur : Cur) (c : Char) (flow := false) : Bool :=
  match cur.xs with
  | h :: xs => h == c && (if flow then flowSep xs else sep xs)
  | [] => false
def docStart (cur : Cur) : Bool := cur.col == 0 && match cur.xs with
  | '-' :: '-' :: '-' :: xs => sep xs | _ => false
def docEnd (cur : Cur) : Bool := cur.col == 0 && match cur.xs with
  | '.' :: '.' :: '.' :: xs => sep xs | _ => false
def marker (cur : Cur) : Bool := docStart cur || docEnd cur
def atEnd (cur : Cur) : Bool := cur.xs.isEmpty || marker cur
def inlineEnd (cur : Cur) : Bool :=
  match cur.xs with | [] => true | h :: _ => h == '#' || lineBreak h

def adv (c : Cur) : Cur :=
  match c.xs with
  | [] => c
  | h :: xs => if lineBreak h then ⟨xs,c.line+1,0⟩ else ⟨xs,c.line,c.col+1⟩

def across (c : Cur) (n : Nat) : Cur := ⟨c.xs.drop n,c.line,c.col+n⟩
def skipH (c : Cur) : Cur := across c (c.xs.takeWhile horiz).length
def skipLine (c : Cur) : Cur := across c (c.xs.takeWhile (!lineBreak ·)).length

def skipAux (flow : Bool) : List Char → Nat → Nat → Bool → Cur
  | [], line, col, _ => ⟨[],line,col⟩
  | h :: xs, line, col, comment =>
    if lineBreak h then skipAux flow xs (line+1) 0 false else
    if comment || h == '#' || h == ' ' then skipAux flow xs line (col+1) (comment || h == '#') else
    if h == '\t' && flow then
      skipAux flow xs line (col+1) false
    else ⟨h :: xs,line,col⟩

def skip (c : Cur) (flow := false) : Cur := skipAux flow c.xs c.line c.col false

def errorAt (c : Cur) (msg : String) (scanner := false) (context : Nat := 0) : String :=
  let ln := c.line + (if !scanner && c.xs.isEmpty && c.col > 0 then 1 else 0)
  let ln := if context > 0 then context + (if scanner then 1 else 0) else if scanner && ln > 0 then ln+1 else ln
  "Error parsing YAML: yaml: " ++ (if ln == 0 then "" else "line " ++ toString ln ++ ": ") ++ msg

def tokenError (c : Cur) := errorAt c "found character that cannot start any token" true
def tooDeep := "Error parsing YAML: yaml: exceeded max depth"

-- Look ahead only on the simple-key line. Quotes in an unquoted block key are data.
def keyScan : List Char → Nat → Char → Bool → Bool → Bool
  | [], _, _, _, _ => false
  | h :: xs, n, q, first, blank =>
    if lineBreak h then false else if q == '"' && h == '\\' then match xs with
      | [] => false
      | e :: tl => if lineBreak e then false else keyScan tl n q false false
    else if q == '\'' && h == '\'' && xs.head? == some '\'' then
      match xs with | _ :: tl => keyScan tl n q false false | [] => false
    else if q != '\x00' then keyScan xs n (if q == h then '\x00' else q) false false
    else if (h == '"' || h == '\'') && (first || n > 0) then keyScan xs n h false false
    else if h == '#' && blank then false
    else if (h == '[' || h == '{') && (first || n > 0) then keyScan xs (n+1) q false false
    else if n > 0 && (h == ']' || h == '}') then keyScan xs (n-1) q false false
    else if n == 0 && h == ':' && sep xs then true
    else keyScan xs n q false (horiz h)

def afterPropLook (c : Cur) : Cur :=
  if c.xs.head? == some '!' || c.xs.head? == some '&' then
    skipH (across c (c.xs.takeWhile (fun k => !horiz k && !lineBreak k && !delim k)).length)
  else c

def isMap (c : Cur) : Bool :=
  if indic c '?' || indic c ':' then true else
  let d := afterPropLook (afterPropLook c)
  keyScan d.xs 0 '\x00' true true || (c.col != d.col && keyScan c.xs 0 '\x00' true true &&
    !(d.xs.head? == some '[' || d.xs.head? == some '{'))

def colon (c : Char) (xs : List Char) (flow : Bool) : Bool :=
  c == ':' && (if flow then flowSep xs else sep xs)

structure Cfg where
  flow : Bool := false
  multi : Bool := true
  minIndent : Nat := 0

def chunk (flow : Bool) : List Char → Nat → Nat → Bool → List Char → (List Char × Cur)
  | [], l, k, _, rev => (rev,⟨[],l,k⟩)
  | h :: xs, l, k, blank, rev =>
    if lineBreak h || (h == '#' && blank) || (flow && delim h) || colon h xs flow then
      (rev,⟨h :: xs,l,k⟩)
    else chunk flow xs l (k+1) (horiz h) (h :: rev)

structure Gap where
  next : Cur
  breaks : List Char
  earlyTab : Option Cur

-- Collect the inter-line whitespace of a flow/plain scalar. Preserve hard
-- Unicode separators (LS and PS), unlike the ordinary folded line feed.
def gapAux (minIndent : Nat) : List Char → Nat → Nat → List Char → Option Cur → Gap
  | [],l,k,rev,t => ⟨⟨[],l,k⟩,rev.reverse,t⟩
  | h :: xs,l,k,rev,t =>
    if lineBreak h then gapAux minIndent xs (l+1) 0 (h :: rev) t
    else if horiz h then
      let t := if t.isNone && h == '\t' && k < minIndent && !rev.isEmpty then some ⟨h :: xs,l,k⟩ else t
      gapAux minIndent xs l (k+1) rev t
    else ⟨⟨h :: xs,l,k⟩,rev.reverse,t⟩

def gap (c : Cur) (minIndent : Nat := 0) : Gap := gapAux minIndent c.xs c.line c.col [] none

def foldBreaks : List Char → List Char
  | ['\n'] => [' ']
  | '\n' :: rest => rest
  | xs => xs

def plainLines (cfg : Cfg) (origin : Cur) : Nat → Cur → List String → Except String (String × Cur)
  | 0,_,_ => throw tooDeep
  | f+1, c, rev => do
    let (r,d) := chunk cfg.flow c.xs c.line c.col true []
    let rev := String.ofList (r.dropWhile horiz).reverse :: rev
    if !cfg.multi || !d.xs.head?.any lineBreak then return (String.join rev.reverse,d)
    let g := gap d cfg.minIndent
    if let some tab := g.earlyTab then
      throw (errorAt tab "found a tab character that violates indentation" true origin.line)
    let e := g.next
    if atEnd e || e.col < cfg.minIndent || inlineEnd e || (cfg.flow && e.xs.head?.any delim) ||
        indic e ':' cfg.flow then return (String.join rev.reverse,d)
    plainLines cfg origin f e (String.ofList (foldBreaks g.breaks) :: rev)

def plainStart (cur : Cur) (flow : Bool) : Bool :=
  match cur.xs with
  | [] => false
  | h :: xs => !(horiz h || lineBreak h || "#,[]{}&*!|>'\"%@`".toList.contains h ||
    (h == '-' && sep xs) || ((h == '?' || h == ':') && (if flow then true else sep xs)))

def hexEscape (cs : List Char) (k : Nat) (origin p : Cur) : Except String Char := do
  let err := errorAt p "did not find expected hexadecimal number" true origin.line
  if cs.length < k then throw err
  let some n := fromDigits 16 (cs.take k) | throw err
  if n > 0x10ffff || (n >= 0xd800 && n < 0xe000) then
    throw (errorAt p "found invalid Unicode character escape code" true origin.line)
  return Char.ofNat n

def escChar : Char → Option Char
  | '0' => some (Char.ofNat 0) | 'a' => some (Char.ofNat 7)
  | 'b' => some (Char.ofNat 8) | 't' | '\t' => some '\t'
  | 'n' => some '\n' | 'v' => some (Char.ofNat 11)
  | 'f' => some (Char.ofNat 12) | 'r' => some '\r'
  | 'e' => some (Char.ofNat 27) | ' ' => some ' '
  | '"' => some '"' | '\\' => some '\\'
  | 'N' => some (Char.ofNat 0x85) | '_' => some (Char.ofNat 0xa0)
  | 'L' => some (Char.ofNat 0x2028) | 'P' => some (Char.ofNat 0x2029)
  | _ => none

def quotedAux (q : Char) (origin : Cur) : Nat → Cur → List Char → Except String (String × Cur)
  | 0, _, _ => throw tooDeep
  | f+1,c,acc => do
    let h :: xs := c.xs | throw (errorAt c "found unexpected end of stream" true origin.line)
    if marker c then throw (errorAt c "found unexpected document indicator" true origin.line)
    let d := adv c
    if h == q then
      if h == '\'' && xs.head? == some '\'' then quotedAux q origin f (adv d) (h :: acc)
      else return (String.ofList acc.reverse,d)
    else if horiz h then
      let blanks := c.xs.takeWhile horiz
      let d := across c blanks.length
      if d.xs.head?.any lineBreak then
        let g := gap d
        quotedAux q origin f g.next ((foldBreaks g.breaks).reverse ++ acc)
      else quotedAux q origin f d (blanks.reverse ++ acc)
    else if lineBreak h then
      let g := gap c
      quotedAux q origin f g.next ((foldBreaks g.breaks).reverse ++ acc)
    else if h == '\\' && q == '"' then
      let a :: rest := xs | throw (errorAt c "found unknown escape character" true origin.line)
      if lineBreak a then
        let g := gap d
        quotedAux q origin f g.next ((g.breaks.drop 1).reverse ++ acc)
      else if a == 'x' || a == 'u' || a == 'U' then
        let k := if a == 'x' then 2 else if a == 'u' then 4 else 8
        let v ← hexEscape (rest.take k) k origin c
        quotedAux q origin f (across c (k+2)) (v :: acc)
      else
        let some v := escChar a | throw (errorAt c "found unknown escape character" true origin.line)
        quotedAux q origin f (across c 2) (v :: acc)
    else quotedAux q origin f d (h :: acc)

def quoted (f : Nat) (c : Cur) := quotedAux (c.xs.headD '"') c f (adv c) []

def anchorChar (c : Char) : Bool := c.isAlphanum || c == '-' || c == '_'
def nameToken (c : Cur) : Except String (String × Cur) := do
  let xs := c.xs.drop 1
  let n := xs.takeWhile anchorChar
  let d := across c (n.length+1)
  if n.isEmpty || !(flowSep d.xs || d.xs.head?.any (fun k => "?:%@`".toList.contains k)) then
    throw (errorAt d "did not find expected alphabetic or numeric character" true c.line)
  return (String.ofList n,d)

abbrev Handles := List (String × String)

def uriBytes : List Char → Option (List UInt8)
  | '%' :: a :: b :: xs => do
    let n ← fromDigits 16 [a,b]
    return UInt8.ofNat n :: (← uriBytes xs)
  | '%' :: _ => none
  | a :: xs => do return (String.singleton a).toUTF8.data.toList ++ (← uriBytes xs)
  | [] => some []

def decodeUri (s : String) : Option String := do
  if !(s.toList.contains '%') then return s
  let b ← uriBytes s.toList
  String.fromUTF8? (ByteArray.mk b.toArray)

def tagToken (c : Cur) (handles : Handles) : Except String (String × Cur) := do
  let uriErr := errorAt c "did not find URI escaped octet" true
  if (c.xs.take 2) == ['!','<'] then
    let u := ((c.xs.drop 2).takeWhile (fun k => !horiz k && !lineBreak k && k != '>'))
    let d := across c (2+u.length)
    if d.xs.head? != some '>' then throw (errorAt d "did not find the expected '>'" true c.line)
    let some url := decodeUri (String.ofList u) | throw uriErr
    return (shortTag url,adv d)
  let x := (c.xs.drop 1).takeWhile (fun k => !horiz k && !lineBreak k && !delim k)
  let d := across c (1+x.length)
  let pre := x.takeWhile (· != '!')
  let hasHandle := pre.length < x.length
  let h := if hasHandle then "!" ++ String.ofList pre ++ "!" else "!"
  let suf := String.ofList (if hasHandle then x.drop (pre.length+1) else x)
  let some suf := decodeUri suf | throw uriErr
  if !hasHandle && suf == "" then return ("!",d)
  if let some (_,url) := handles.find? (fun p => p.1 == h) then return (shortTag (url ++ suf),d)
  if h == "!!" || h == "!" then return (h ++ suf,d)
  throw (errorAt c "found undefined tag handle")

structure Props where
  tag : String := ""
  anchor : Option String := none
  deriving Inhabited

def getProps (handles : Handles) (flow : Bool) : Nat → Cur → Props → Except String (Props × Cur)
  | 0, c, p => return (p,c)
  | f+1, c, p => do
    let ws := fun d => if flow then skip d true else skipH d
    if c.xs.head? == some '!' && p.tag == "" then
      let (t,d) ← tagToken c handles
      getProps handles flow f (ws d) {p with tag := t}
    else if c.xs.head? == some '&' && p.anchor.isNone then
      let (a,d) ← nameToken c
      getProps handles flow f (ws d) {p with anchor := some a}
    else return (p,c)

structure BL where
  s : String
  more : Bool
  br : Option Char

def inferIndent (lo : Nat) (origin : Cur) : Nat → Cur → Nat → Except String Nat
  | 0,_,_ => throw tooDeep
  | f+1,c,n =>
    let k := (c.xs.takeWhile (· == ' ')).length
    let d := across c k
    let n := max k n
    if d.xs.head?.any lineBreak then inferIndent lo origin f (adv d) n
    else if d.xs.head? == some '\t' then
      throw (errorAt d "found a tab character where an indentation space is expected" true origin.line)
    else pure (max lo n)

def bodyLines (ind : Nat) (origin : Cur) : Nat → Cur → List BL → Except String (List BL × Cur)
  | 0,_,_ => throw tooDeep
  | f+1,c,acc =>
    if c.xs.isEmpty then pure (acc.reverse,c) else
    let pad := (c.xs.takeWhile (· == ' ')).length
    let d := across c pad
    let blank := d.xs.isEmpty || d.xs.head?.any lineBreak
    if !blank && pad < ind then
      if d.xs.head? == some '\t' then throw (errorAt d "found a tab character where an indentation space is expected" true origin.line)
      else pure (acc.reverse,c)
    else
    let txt := ((c.xs.drop (min ind pad)).takeWhile (!lineBreak ·))
    let e := across c (min ind pad + txt.length)
    let bl := ⟨String.ofList txt, txt.head?.any horiz, e.xs.head?⟩
    bodyLines ind origin f (adv e) (bl :: acc)

def folded (ls : List BL) (fold : Bool) (chomp : Char) : String := Id.run do
  let mut parts := []
  let mut pending : List Char := []
  let mut prev : Option Bool := none
  for l in ls do
    if !l.s.isEmpty then
      let bs := pending.reverse
      let b := String.ofList (if fold && prev == some false && !l.more then foldBreaks bs else bs)
      parts := l.s :: b :: parts
      pending := []
      prev := some l.more
    if let some br := l.br then pending := br :: pending
  let keep := if chomp == '+' then pending.reverse else if chomp == '-' || prev.isNone then [] else pending.reverse.take 1
  return String.join ((String.ofList keep :: parts).reverse)

def blockScalar (fuel : Nat) (parent : Option Nat) (c : Cur) : Except String (String × Cur) := do
  let mut d := adv c
  let mut ind := 0
  let mut chomp := ' '
  for _ in [0,1] do
    let h := d.xs.headD '\n'
    if chomp == ' ' && (h == '+' || h == '-') then
      chomp := h
      d := adv d
    else if ind == 0 && h.isDigit then
      ind := digit h
      if ind == 0 then throw (errorAt d "found an indentation indicator equal to 0" true c.line)
      d := adv d
  let separated := d.xs.head?.any horiz
  d := skipH d
  if !inlineEnd d || (!separated && d.xs.head? == some '#') then throw (errorAt d "did not find expected comment or line break" true c.line)
  let first := adv (skipLine d)
  let indent ← if ind > 0 then pure (parent.getD 0 + ind) else inferIndent (parent.getD 0 + 1) c fuel first 0
  let (ls,next) ← bodyLines indent c fuel first []
  return (folded ls (c.xs.head? == some '>') chomp,next)

end Yj.YamlScan
