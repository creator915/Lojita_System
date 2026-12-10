import Fig.Types
import Std.Data.HashMap.Basic
namespace Fig.Control

/- A control table holds point translations (including negative FIGcodes) and
   closed ranges. Keep ranges symbolic: a control file can describe a large
   interval in one line. Each definition has a stamp for resolving overlaps. -/
structure Span where
  first : Int
  last : Int
  deriving Inhabited

structure Rule where
  src : Span
  dst : Span
  stamp : Nat
  deriving Inhabited

structure Table where
  points : Std.HashMap Int (Nat × Int) := {}
  ranges : List Rule := []
  size : Nat := 0
  deriving Inhabited

private def put (t : Table) (src dst : Span) : Table :=
  let k := t.size + 1
  if src.last < src.first then t
  else if src.first == src.last then
    let pts := if t.points.contains src.first then t.points
               else t.points.insert src.first (k, dst.first)
    { t with size := k, points := pts }
  else
    { t with size := k, ranges := ⟨src, dst, k⟩ :: t.ranges }

/- Select the earliest matching stamp across both kinds of definition. -/
private def rangeLookup (n : Int) (p : Option (Nat × Int)) : List Rule → Option Int
  | [] => p.map Prod.snd
  | r :: rs =>
    let earlier := match p with
      | none => true
      | some (k, _) => decide (r.stamp < k)
    if earlier && r.src.first ≤ n && n ≤ r.src.last then
      rangeLookup n (some (r.stamp, r.dst.first + (n - r.src.first))) rs
    else rangeLookup n p rs

private def lookup (t : Table) (n : Int) : Option Int :=
  rangeLookup n t.points[n]? t.ranges

inductive Encoding where
  | bytes | utf8 | iso2022 | hz | sjis | big5
  deriving BEq, Inhabited

/- A missing designation denotes the original byte representation. Otherwise
   the ISO final byte occupies bits 16 and above of the table key. -/
structure Charset where
  finalByte : Nat
  wide : Bool := false
  is96 : Bool := false
  deriving Inhabited

structure Registers where
  sets : Array (Option Charset) := #[some ⟨66,false,false⟩, some ⟨65,false,true⟩, none, none]
  left : Nat := 0
  right : Nat := 1
  deriving Inhabited

structure State where
  encoding : Encoding := .bytes
  registers : Registers := {}
  tables : Array Table := #[]
  deriving Inhabited

def initial : State := {}

private abbrev Token := List Char

private def isWS (c : Char) : Bool :=
  c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13)

private def wordsAux (xs : List Char) (cur : Token) (acc : List Token) : List Token :=
  match xs with
  | [] => (if cur.isEmpty then acc else cur.reverse :: acc).reverse
  | c :: cs =>
    if isWS c then wordsAux cs [] (if cur.isEmpty then acc else cur.reverse :: acc)
    else wordsAux cs (c :: cur) acc

private def digit (c : Char) : Nat :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then n - 48
  else if 65 ≤ n && n ≤ 70 then n - 65 + 10
  else if 97 ≤ n && n ≤ 102 then n - 97 + 10
  else 16

private def digitsTail (base value : Nat) : Token → Nat × Token
  | [] => (value, [])
  | c :: cs =>
    let d := digit c
    if d < base then digitsTail base (value * base + d) cs
    else (value, c :: cs)

private def digits (base : Nat) : Token → Option (Nat × Token)
  | [] => none
  | c :: cs =>
    let d := digit c
    if d < base then some (digitsTail base d cs) else none

private def unsigned : Token → Option (Nat × Token)
  | '0' :: 'x' :: cs | '0' :: 'X' :: cs => digits 16 cs
  | '0' :: cs => some (digitsTail 8 0 cs)
  | cs => digits 10 cs

private def numeral : Token → Option (Int × Token)
  | '-' :: cs => (unsigned cs).map fun (p : Nat × Token) => (-(Int.ofNat p.1), p.2)
  | '+' :: cs => (unsigned cs).map fun (p : Nat × Token) => (Int.ofNat p.1, p.2)
  | cs => (unsigned cs).map fun (p : Nat × Token) => (Int.ofNat p.1, p.2)

private def wholeNumber (cs : Token) : Option Int := do
  let (n, []) ← numeral cs | none
  some n

private def quoted (c : Char) : Int :=
  match c with
  | 'n' => 10
  | 't' => 9
  | 'r' => 13
  | _ => c.toNat

/- Consume one character, not one word. Only a backslash introduces a
   numeric code; a bare digit in a t command denotes its ASCII character. -/
private def readCode : Token → Option (Int × Token)
  | [] => none
  | '\\' :: c :: cs =>
    let num : Option (Int × Token) := match c with
      | 'x' | 'X' => (digits 16 cs).map fun (p : Nat × Token) => (Int.ofNat p.1, p.2)
      | _ => numeral (c :: cs)
    some (num.getD (quoted c, cs))
  | c :: cs => if isWS c then none else some (Int.ofNat c.toNat, cs)

private def single (n : Int) : Span := ⟨n, n⟩

private def translation (cs : Token) : Option (Span × Int) := do
  let (a, rest) ← readCode (cs.dropWhile isWS)
  let (src, tail) ← match rest with
    | '-' :: more => (readCode more).map fun (p : Int × Token) => ((⟨a, p.1⟩ : Span), p.2)
    | _ => some (single a, rest)
  let (d, _) ← readCode (tail.dropWhile isWS)
  return (src, d)

private def regIndex (s : Token) : Option Nat := do
  let n ← wholeNumber s
  if 0 ≤ n && n < 4 then some n.toNat else none

def designate (r : Registers) (i : Nat) (s : Charset) : Registers :=
  { r with sets := r.sets.setIfInBounds i (some s) }

private def gCommand (r : Registers) : List Token → Option Registers
  | ['L'] :: n :: _ | ['l'] :: n :: _ => do
    let i ← regIndex n
    some {r with left := i}
  | ['R'] :: n :: _ | ['r'] :: n :: _ => do
    let i ← regIndex n
    some {r with right := i}
  | n :: typ :: tag :: _ => do
    let i ← regIndex n
    let sz := String.ofList typ
    let wide := !(sz == "94" || sz == "96")
    let is96 := sz.startsWith "96"
    let (fin, _) ← readCode tag
    some (designate r i ⟨fin.toNat, wide, is96⟩)
  | _ => none

private structure Building where
  s : State
  tab : Table := {}

/- Empty groups have no effect. Committed groups remain in file order for
   rewrite's left fold; the next group starts with an independent table. -/
private def flush (b : Building) : Building :=
  if b.tab.size == 0 then b
  else { s := { b.s with tables := b.s.tables.push b.tab } }

-- Legacy mapping tables accept A..F as digit values even in a number
-- with a decimal or octal radix. The next field starts at the first
-- byte that is neither a digit nor part of the radix prefix.
private def mapDigits (base acc : Nat) : Token → Nat × Token
  | [] => (acc, [])
  | c :: cs =>
    let d := digit c
    if d < 16 then mapDigits base (min 0xffffffffffffffff (acc * base + d)) cs
    else (acc,c :: cs)

private def mapNumber (cs : Token) : Int × Token :=
  let cs := cs.dropWhile isWS
  let (neg,ds) := match cs with
    | '-' :: r => (true,r)
    | r => (false,r)
  let (v,r) := match ds with
    | '0' :: 'x' :: xs | '0' :: 'X' :: xs => mapDigits 16 0 xs
    | '0' :: xs => mapDigits 8 0 xs
    | xs => mapDigits 10 0 xs
  (if neg then -(Int.ofNat v) else Int.ofNat v, r)

private def readLine (b : Building) : Token → Building
  | 'f' :: _ => flush b
  | 't' :: cs =>
    match translation cs with
    | some (src, d) => { b with tab := put b.tab src (single d) }
    | none => b
  | 'u' :: _ => { b with s.encoding := .utf8 }
  | 'h' :: _ => { b with s.encoding := .hz }
  | 'j' :: _ => { b with s.encoding := .sjis }
  | 'b' :: _ => { b with s.encoding := .big5 }
  | 'g' :: cs =>
    match gCommand b.s.registers (wordsAux cs [] []) with
    | some regs => { b with s.registers := regs, s.encoding := .iso2022 }
    | none => b
  | '#' :: _ => b
  | c :: cs =>
    if c.isDigit then
      let (src, rest) := mapNumber (c :: cs)
      let (dst, _) := mapNumber rest
      { b with tab := put b.tab (single src) (single dst) }
    else b
  | [] => b

private def readRows (b : Building) : List UInt8 → Token → Building
  | [], row => readLine b row.reverse
  | c :: cs, row =>
    if c == 10 || c == 13 then readRows (readLine b row.reverse) cs []
    else readRows b cs (Char.ofNat c.toNat :: row)

def load (state : State) (data : List UInt8) : Except String State :=
  let body := match data with
    | 239 :: 187 :: 191 :: rest => rest
    | _ => data
  .ok (flush (readRows { s := state } body [])).s

private def germanize : Int → Int
  | 91 => 196
  | 92 => 214
  | 93 => 220
  | 123 => 228
  | 124 => 246
  | 125 => 252
  | 126 => 223
  | n => n

def rewrite (state : State) (german : Bool) (code : Int) : Int :=
  state.tables.foldl (fun n t => (lookup t n).getD n)
    (if german then germanize code else code)

end Fig.Control
