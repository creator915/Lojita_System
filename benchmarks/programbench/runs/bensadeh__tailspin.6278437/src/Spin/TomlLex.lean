import Spin.Types
import Spin.TomlBase
namespace Spin.TomlLex

open Spin.Types Spin.TomlBase

def isH (c : Char) : Bool := c == ' ' || c == '\t'
def hspace (s : Chars) := span isH s
def eol (s : Chars) := span (fun c => c != '\n' && c != '\r') s
def white (c : Char) := isH c || c == '\n' || c == '\r'

def triviaAux (s : Chars) : Nat → Nat → Nat
  | 0, i => i
  | n+1, i =>
    let j := span white s i
    if atC s j == '#' then triviaAux s n (eol s j) else j

def trivia (s : Chars) (i : Nat) := triviaAux s (s.size-i+1) i

def hexDigit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48)
  else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then some (c.toLower.toNat-87)
  else none

def digitsVal (base : Nat) (cs : List Char) : Option Nat :=
  cs.foldlM (fun n c => do
    let d ← hexDigit c
    if d < base then some (base*n+d) else none) 0

def escapeAt (s : Chars) (i : Nat) : Result (Char × Nat) := do
  let c := atC s i
  let simple : List (Char × Char) := [('b','\x08'), ('t','\t'), ('n','\n'), ('f','\x0c'), ('r','\r'),
    ('"','"'), ('\\','\\')]
  if let some r := simple.lookup c then return (r,i+1)
  if c == 'u' || c == 'U' then
    let len := if c == 'u' then 4 else 8
    let cs := (s.extract (i+1) (i+1+len)).toList
    let ds := cs.takeWhile (fun d => (hexDigit d).isSome)
    if ds.length < len then
      return ← failAt (i+1+ds.length) (i+2+ds.length) "too few unicode value digits, expected unicode hexadecimal value"
    let d := (digitsVal 16 ds).getD 0
    if d > 0x10ffff || (d ≥ 0xd800 && d ≤ 0xdfff) then
      return ← failAt (i+1) (i+2) "invalid value, expected unicode hexadecimal value"
    return (Char.ofNat d,i+1+len)
  failAt i (i+1) "missing escaped value, expected `b`, `f`, `n`, `r`, `\\`, `\"`, `u`, `U`"

def readStrAux (s : Chars) (q : Char) (multi : Bool) :
    Nat → Nat → List Char → Result (String × Nat)
  | 0, i, _ => failAt i i "invalid string"
  | fuel+1, i, acc => do
    let c := atC s i
    if i ≥ s.size || (!multi && (c == '\n' || c == '\r')) then
      let kind := (if multi then "multi-line " else "") ++ (if q == '"' then "basic" else "literal")
      return ← failAt i i ("invalid " ++ kind ++ " string, expected `" ++ String.singleton q ++ "`")
    if c == q then
      if !multi then return (String.ofList acc.reverse, i+1)
      let j := span (· == q) s i
      let n := min 5 (j-i)
      if n ≥ 3 then return (String.ofList ((List.replicate (n-3) q ++ acc).reverse), i+n)
      return ← readStrAux s q multi fuel j (List.replicate n q ++ acc)
    if c == '\\' && q == '"' then
      let j := hspace s (i+1)
      if multi && (atC s j == '\n' || atC s j == '\r') then
        return ← readStrAux s q multi fuel (span white s j) acc
      let (d, next) ← escapeAt s (i+1)
      return ← readStrAux s q multi fuel next (d :: acc)
    if c == '\r' && atC s (i+1) == '\n' then
      return ← readStrAux s q multi fuel (i+2) ('\n' :: acc)
    if (c.toNat < 32 && c != '\n' && c != '\t') || c.toNat == 127 then
      let msg := if multi then
        if q == '"' then "invalid multi-line basic string, expected `\\`, characters"
        else "invalid multi-line literal string, expected non-single-quote characters"
      else if q == '"' then "invalid basic string, expected non-double-quote visible characters, `\\`"
      else "invalid literal string, expected non-single-quote visible characters"
      return ← failAt i (i+1) msg
    readStrAux s q multi fuel (i+1) (c :: acc)

def readStr (s : Chars) (i : Nat) (allowMulti : Bool) : Result (String × Nat) :=
  let q := atC s i
  let multi := allowMulti && atC s (i+1) == q && atC s (i+2) == q
  let j := i + (if multi then 3 else 1)
  let start := if multi && atC s j == '\n' then j+1 else
    if multi && atC s j == '\r' && atC s (j+1) == '\n' then j+2 else j
  readStrAux s q multi (s.size-i+1) start []

def keyChar (c : Char) := c.isAlphanum || c == '-' || c == '_'

def readKey (s : Chars) (i : Nat) : Result (Key × Nat) := do
  if atC s i == '"' || atC s i == '\'' then
    let (k, j) ← readStr s i false
    return (⟨⟨i,j⟩, k⟩,j)
  let delim := fun c => white c || ".=[],\"'#{}".toList.contains c
  let j := span (fun c => !delim c) s i
  if i == j then
    let empty := i ≥ s.size || ".[]=,{}#\r\n".toList.contains (atC s i)
    return ← failAt i i ((if empty then "unquoted keys cannot be empty" else "invalid unquoted key") ++
      ", expected letters, numbers, `-`, `_`")
  pure (⟨⟨i,j⟩,sub s i j⟩,j)

def validKeys (s : Chars) (keys : List Key) : Result Unit := do
  for k in keys do
    if atC s k.lo != '"' && atC s k.lo != '\'' then
      let j := span keyChar s k.lo
      if j < k.hi then return ← failAt j j "invalid unquoted key, expected letters, numbers, `-`, `_`"

def pathAux (s : Chars) : Nat → Nat → List Key → Result (List Key × Nat)
  | 0, i, _ => failAt i i "invalid key"
  | n+1, i, acc => do
    let (k,j) ← readKey s (hspace s i)
    let l := hspace s j
    if atC s l == '.' then pathAux s n (l+1) (k :: acc)
    else pure ((k :: acc).reverse,j)

def path (s : Chars) (i : Nat) := pathAux s (s.size-i+1) i []

def bareErr {α : Type} (p : Loc) : Result α :=
  bad p "string values must be quoted, expected literal string"

def asDate (t : String) : Bool :=
  let cs := t.toList
  let ds := cs.takeWhile Char.isDigit
  !ds.isEmpty && [some '-',some ':'].contains (cs[ds.length]?)

def datePart (s : Chars) (pos : Nat) := span Char.isDigit s pos

def component (p : Loc) (s : Chars) (i j n : Nat) (kind key fmt : String) : Result Nat := do
  let expected := "invalid " ++ kind ++ ", expected "
  if i == j then return ← bad p (expected ++ key)
  if j-i != n then
    return ← bad p (expected ++ (if n == 4 then "a four-digit " else "a two-digit ") ++ key ++ " (" ++ fmt ++ ")")
  return (sub s i j).toNat?.getD 0

def checkDate (p : Loc) (t : String) : Result V := do
  let s := t.toList.toArray
  let first := datePart s 0
  let hasDate := atC s first == '-'
  let mut i := 0
  if hasDate then
    let m := first+1
    let d := datePart s m
    if m == d then return ← bad p "invalid date, expected month"
    if atC s d != '-' then return ← bad p "invalid date, expected `-` (MM-DD)"
    let j := datePart s (d+1)
    let year ← component p s 0 first 4 "date" "year" "YYYY"
    let month ← component p s m d 2 "date" "month" "MM"
    let day ← component p s (d+1) j 2 "date" "day" "DD"
    if month == 0 || month > 12 then return ← bad p "invalid date, expected month between 01 and 12"
    let leap := year % 400 == 0 || (year % 4 == 0 && year % 100 != 0)
    let maxDay := if month == 2 then (if leap then 29 else 28) else if [4,6,9,11].contains month then 30 else 31
    if day == 0 || day > maxDay then return ← bad p ("invalid date, expected day between 01 and " ++ toString maxDay)
    if j == s.size then return .date p
    if !['T','t',' '].contains (atC s j) then return ← bad p "invalid date-time, expected `T` between date and time"
    i := j+1
  let a := datePart s i
  if a == i then return ← bad p "invalid time, expected hour"
  if atC s a != ':' then return ← bad p "invalid time, expected `:` (HH:MM)"
  let b := datePart s (a+1)
  if b == a+1 then return ← bad p "invalid time, expected minute"
  if atC s b != ':' then return ← bad p "invalid time, expected `:` (MM:SS)"
  let c := datePart s (b+1)
  let hour ← component p s i a 2 "time" "hour" "HH"
  let min ← component p s (a+1) b 2 "time" "minute" "MM"
  let sec ← component p s (b+1) c 2 "time" "second" "SS"
  if hour > 23 then return ← bad p "invalid time, expected hour between 00 and 23"
  if min > 59 then return ← bad p "invalid time, expected minute between 00 and 59"
  if sec > 60 then return ← bad p "invalid time, expected second between 00 and 60"
  let frac := atC s c == '.'
  let z := if frac then datePart s (c+1) else c
  if frac && z == c+1 then return ← bad p "invalid time, expected nanosecond"
  if z == s.size then return .date p
  if !hasDate then return ← bad p "invalid datetime"
  if ['z','Z'].contains (atC s z) && z+1 == s.size then return .date p
  if !['+','-'].contains (atC s z) then return ← bad p "invalid datetime"
  let j := datePart s (z+1)
  if j == z+1 then return ← bad p "invalid offset, expected hour"
  if atC s j != ':' then return ← bad p "invalid offset, expected `:` (HH:MM)"
  let endPos := datePart s (j+1)
  let h ← component p s (z+1) j 2 "offset" "hour" "HH"
  let m ← component p s (j+1) endPos 2 "offset" "minute" "MM"
  if h > 23 then return ← bad p "invalid offset, expected hours between 00 and 23"
  if m > 59 then return ← bad p "invalid offset, expected minutes between 00 and 59"
  if endPos != s.size then return ← bad p "invalid datetime"
  return .date p

def parseNum (p : Loc) (t : String) : Result V := do
  let signed := t.startsWith "-" || t.startsWith "+"
  let offset := if signed then 1 else 0
  let u := (t.drop offset).toString
  let cs := u.toList
  let us := cs.toArray
  let base := if u.startsWith "0x" then 16 else if u.startsWith "0o" then 8 else if u.startsWith "0b" then 2 else 10
  let radix := atC us 1
  if atC us 0 == '0' && ['X','O','B'].contains radix then
    if signed then return ← failAt p.lo (p.lo+1) "integers with a radix cannot be signed, expected nothing"
    return ← failAt p.lo (p.lo+2) ("radix must be lowercase, expected `0" ++ String.singleton radix.toLower ++ "`")
  let letter := fun c => ((hexDigit c).getD 100) < base
  if u.endsWith "." && !u.startsWith "." then return ← failAt p.hi p.hi "invalid fraction, expected digits"
  for i in [0:us.size] do
    if atC us i == '_' && (i == 0 || !letter (atC us (i-1)) || !letter (atC us (i+1))) then
      let j := if atC us (i+1) == '_' then i+1 else i
      let j := if i == 2 && base != 10 then 0 else j
      let msg := "`_` may only go between digits" ++
        (if i+1 ≥ us.size || j == 0 then ", expected nothing" else "")
      return ← failAt (p.lo+offset+j) (p.lo+offset+j+1) msg
  if base != 10 then
    if signed then return ← failAt p.lo (p.lo+1) "integers with a radix cannot be signed, expected nothing"
    let ds := (cs.drop 2).filter (· != '_')
    if ds.isEmpty then return ← bad p "integer number overflowed"
    if let some n := digitsVal base ds then
      if n ≥ 2^128 then return ← bad p "integer number overflowed"
      return .num p false (toString n)
    let i := p.lo + 2 + ((cs.drop 2).takeWhile (fun c => c == '_' || letter c)).length
    return ← failAt i (i+1) ("invalid " ++ (if base == 16 then "hexadecimal" else if base == 8 then "octal" else "binary") ++ " number")
  let norm := cs.filter (· != '_')
  let ds := norm.takeWhile Char.isDigit
  let rest := norm.drop ds.length
  if ds.isEmpty then
    if rest.head? == some '.' then return ← failAt p.lo (p.lo+1) "invalid mantissa, expected digits"
    return ← bareErr p
  if ds.length > 1 && ds.head? == some '0' && (rest.isEmpty || [some '.',some 'e',some 'E'].contains rest.head?) then
    return ← failAt (p.lo+offset) (p.lo+offset+1) "unexpected leading zero, expected nothing"
  let neg := if t.startsWith "-" then "-" else ""
  let whole := String.ofList ds
  if rest.isEmpty then
    let val := whole.toNat?.getD 0
    if val ≥ 2^128 || (!neg.isEmpty && val > 2^127) then return ← bad p "integer number overflowed"
    return .num p false (if whole == "0" then "0" else neg ++ whole)
  let point := rest.head? == some '.'
  let frac := if point then rest.tail.takeWhile Char.isDigit else []
  if point && frac.isEmpty then
    let idx := p.lo+offset+(cs.takeWhile (· != '.')).length+1
    return ← failAt idx (idx+1) "invalid fraction, expected digits"
  let exp := if point then rest.drop (1+frac.length) else rest
  if !exp.isEmpty && exp.head? != some 'e' && exp.head? != some 'E' then
    if point then return ← failAt (p.hi-exp.length) p.hi "invalid float, expected nothing"
    return ← bareErr p
  let es := exp.tail
  let es := if es.head? == some '+' then es.tail else es
  let some n := (if exp.isEmpty then some (0 : Int) else (String.ofList es).toInt?) |
    let i := p.lo+offset+(cs.takeWhile (fun c => c.toLower != 'e')).length+1
    let usign := exp.tail.head? == some '+' || exp.tail.head? == some '-'
    let eDigits := if usign then exp.tail.tail else exp.tail
    let prefixLen := (eDigits.takeWhile Char.isDigit).length
    let j := i + (if usign then 1 else 0) + prefixLen
    if prefixLen > 0 then return ← failAt j p.hi "invalid float, expected nothing"
    return ← failAt j (j+1) "invalid exponent, expected digits"
  let start := (ds.length : Int) + n
  let digs := ds ++ frac
  if start - (digs.takeWhile (· == '0')).length > 309 && digs.any (· != '0') then return ← bad p "floating-point number overflowed"
  let canonical := if start < -324 || digs.all (· == '0') then neg ++ "0.0" else Id.run do
    let (a,b) := if start < 0 then (['0'], List.replicate start.natAbs '0' ++ digs)
      else if start.toNat ≥ digs.length then (digs ++ List.replicate (start.toNat-digs.length) '0', [])
      else (digs.take start.toNat, digs.drop start.toNat)
    let a := a.dropWhile (· == '0')
    let b := (b.reverse.dropWhile (· == '0')).reverse
    return neg ++ String.ofList (if a.isEmpty then ['0'] else a) ++ "." ++ String.ofList (if b.isEmpty then ['0'] else b)
  pure (.num p true canonical)

def scalar (s : Chars) (i j : Nat) : Result V := do
  let t := (sub s i j).trimAsciiEnd.toString
  let p := (⟨i,i+t.length⟩ : Loc)
  if t == "true" || t == "false" then return .bool p (t == "true")
  if ["inf","+inf","-inf","nan","+nan","-nan"].contains t then
    return .num p true (if t.endsWith "nan" then "NaN" else if t.startsWith "-" then "-inf" else "inf")
  if asDate t then return ← checkDate p t
  if t.toList.any white then return ← bareErr p
  let first := (t.toList.head?.getD ' ').toLower
  if first == 't' || first == 'f' then return ← bad p ("invalid boolean, expected `" ++ (if first == 't' then "true" else "false") ++ "`")
  if first == 'i' || first == 'n' then return ← bad p ("invalid float, expected `" ++ (if first == 'i' then "inf" else "nan") ++ "`")
  if first.isDigit || ['.','+','-','_'].contains first then return ← parseNum p t
  bareErr p

end Spin.TomlLex

