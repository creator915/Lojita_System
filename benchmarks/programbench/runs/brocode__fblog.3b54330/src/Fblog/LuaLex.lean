import Fblog.LuaNum
import Fblog.LuaPat
namespace Fblog.LuaLex
open Fblog.LuaPat (Bytes bytes)

structure SynErr where
  line : Nat
  msg : String
  deriving Repr, Inhabited

inductive Kind where | eof | name | kw | sym | lit | num deriving BEq, Repr, Inhabited

structure Tok where
  kind : Kind
  text : String
  line : Nat
  data : Bytes := #[]
  deriving Repr, Inhabited

def words := ["and","break","do","else","elseif","end","false","for","function","goto","if","in",
              "local","nil","not","or","repeat","return","then","true","until","while"]
def nameStart (c : Char) := c.isAlpha || c == '_'
def nameBody (c : Char) := nameStart c || c.isDigit
def isNL (c : Char) := c == '\n' || c == '\r'
def afterNL (c : Char) : List Char → List Char
  | d::ds => if isNL d && c != d then ds else d::ds
  | [] => []
def ws (c : Char) := Fblog.LuaPat.space c.toNat
def near (t : Tok) := if t.kind == .eof then "<eof>" else "'" ++ t.text ++ "'"
abbrev R := Except SynErr
def errAt {α : Type} (line : Nat) (s : String) : R α := throw ⟨line,s⟩

def bracketStart (cs : List Char) (delim : Char) : Option (Nat × List Char) := do
  let n := (cs.takeWhile (· == '=')).length
  let d::tail := cs.drop n | none
  if d == delim then return (n,tail) else none

def scanLong (n line : Nat) (comment : Bool) (cs : List Char) : R (List Char × List Char × Nat) :=
  let rec go : Nat → List Char → Nat → List Char → R (List Char × List Char × Nat)
    | 0, _, l, _ | _, [], l, _ => errAt l ("unfinished long " ++ (if comment then "comment" else "string") ++
        " (starting at line " ++ toString line ++ ") near <eof>")
    | k+1, c::tail, l, acc =>
      if c == ']' && ((bracketStart tail ']').map Prod.fst) == some n then
        pure (acc.reverse,tail.drop (n+1),l)
      else if isNL c then go k (afterNL c tail) (l+1) ('\n'::acc)
      else go k tail l (c::acc)
  match cs with
  | c::t => if isNL c then go (t.length+2) (afterNL c t) (line+1) []
            else go (cs.length+1) cs line []
  | [] => go 0 [] line []

def skipSpace : Nat → List Char → Nat → List Char × Nat
  | k+1, c::cs, l => if isNL c then skipSpace k (afterNL c cs) (l+1)
    else if ws c then skipSpace k cs l else (c::cs,l)
  | _, cs, l => (cs,l)

def escaped (c : Char) : Option Nat :=
  match c with
  | 'a' => some 7 | 'b' => some 8 | 'f' => some 12 | 'n' => some 10 | 'r' => some 13
  | 't' => some 9 | 'v' => some 11 | '"' => some 34 | '\'' => some 39 | '\\' => some 92 | _ => none

def scanQuote (q : Char) (cs : List Char) (line : Nat) : R (Bytes × List Char × Nat) :=
  let rec go : Nat → List Char → Nat → Bytes → R (Bytes × List Char × Nat)
    | 0, _, l, _ | _, [], l, _ => errAt l "unfinished string near <eof>"
    | k+1, c::t, l, acc => do
      if c == q then return (acc,t,l)
      if isNL c then return ← errAt l ("unfinished string near '" ++ String.ofList (q::cs.takeWhile (fun x => !isNL x)) ++ "'")
      if c != '\\' then return ← go k t l (acc ++ bytes (String.singleton c))
      let d::u := t | errAt l "unfinished string near <eof>"
      if let some v := escaped d then return ← go k u l (acc.push (UInt8.ofNat v))
      if isNL d then return ← go k (afterNL d u) (l+1) (acc.push 10)
      if d == 'z' then
        let (rest,l') := skipSpace k u l
        return ← go k rest l' acc
      if d.isDigit then
        let ds := (d::u).take 3 |>.takeWhile Char.isDigit
        let v := (Fblog.LuaNum.parseDigits 10 ds).getD 0
        if v > 255 then return ← errAt l "decimal escape too large"
        return ← go k (t.drop ds.length) l (acc.push (UInt8.ofNat v))
      if d == 'x' then
        let ds := u.take 2
        let v := Fblog.LuaNum.parseDigits 16 ds
        if ds.length != 2 || v.isNone then return ← errAt l "hexadecimal digit expected"
        return ← go k (u.drop 2) l (acc.push (UInt8.ofNat (v.getD 0)))
      if d == 'u' then
        let '{'::ds := u | errAt l "missing '{'"
        let xs := ds.takeWhile (fun x => Fblog.LuaNum.digVal x < 16)
        if xs.isEmpty then return ← errAt l "hexadecimal digit expected"
        let '}'::rest := ds.drop xs.length | errAt l "missing '}'"
        let v := (Fblog.LuaNum.parseDigits 16 xs).getD 0
        if v > 0x10ffff then return ← errAt l "UTF-8 value too large"
        return ← go k rest l (acc ++ bytes (String.singleton (Char.ofNat v)))
      return ← errAt l ("invalid escape sequence near '" ++ String.ofList (q :: (cs.take (cs.length - t.length + 1))) ++ "'")
  go (cs.length+1) cs line #[]

def numChars (hex : Bool) : Bool → List Char → List Char × List Char
  | prevExp, c::cs =>
    if nameBody c || c == '.' || ((c == '+' || c == '-') && prevExp) then
      let (rest,tail) := numChars hex (c.toLower == (if hex then 'p' else 'e')) cs
      (c::rest,tail)
    else ([],c::cs)
  | _, [] => ([],[])

def lexLoop : Nat → List Char → Nat → List Tok → R (List Tok)
  | _, [], l, acc => return (⟨.eof,"<eof>",l,#[]⟩ :: acc).reverse
  | 0, _, l, _ => errAt l "too many tokens"
  | k+1, c::cs, l, acc => do
    if isNL c then return ← lexLoop k (afterNL c cs) (l+1) acc
    if ws c then return ← lexLoop k cs l acc
    if c == '-' && cs.head? == some '-' then
      let rest := cs.drop 1
      if rest.head? == some '[' then
        if let some (n,body) := bracketStart (rest.drop 1) '[' then
          let (_,tail,l') ← scanLong n l true body
          return ← lexLoop k tail l' acc
      return ← lexLoop k (rest.dropWhile fun x => !isNL x) l acc
    if nameStart c then
      let nm := String.ofList (c::cs.takeWhile nameBody)
      return ← lexLoop k (cs.dropWhile nameBody) l (⟨if words.contains nm then .kw else .name,nm,l,#[]⟩ :: acc)
    if c.isDigit || (c == '.' && (cs.head?.any Char.isDigit)) then
      let hex := c == '0' && (cs.head?.any (fun d => d.toLower == 'x'))
      let (ds,tail) := numChars hex false cs
      let s := String.ofList (c::ds)
      if (Fblog.LuaNum.read s).isNone then return ← errAt l ("malformed number near '" ++ s ++ "'")
      return ← lexLoop k tail l (⟨.num,s,l,#[]⟩::acc)
    if c == '\'' || c == '"' then
      let (data,rest,l') ← scanQuote c cs l
      let raw := String.ofList (c::cs.take (cs.length-rest.length))
      return ← lexLoop k rest l' (⟨.lit,raw,l,data⟩::acc)
    if c == '[' then
      if let some (n,body) := bracketStart cs '[' then
        let (data,rest,l') ← scanLong n l false body
        let raw := String.ofList (c::cs.take (cs.length-rest.length))
        return ← lexLoop k rest l' (⟨.lit,raw,l,bytes (String.ofList data)⟩::acc)
      if cs.head? == some '=' then return ← errAt l "invalid long string delimiter near '[='"
    let two := String.ofList (c::cs.take 1)
    let triple := String.ofList (c::cs.take 2)
    let n := if triple == "..." then 3
             else if ["==","~=","//","<=",">=","<<",">>","::",".."].contains two then 2 else 1
    return ← lexLoop k (cs.drop (n-1)) l (⟨.sym,String.ofList (c::cs.take (n-1)),l,#[]⟩::acc)

def lex (s : String) : R (List Tok) := lexLoop (s.length+1) s.toList 1 []

end Fblog.LuaLex
