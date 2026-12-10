import Spin.Types
import Std.Data.HashMap.Basic
namespace Spin.Json
open Spin.Types

private def whitespace (c : Char) : Bool :=
  c == ' ' || c == '\n' || c == '\r' || c == '\t'

private def digitVal (c : Char) : Nat := c.toNat - '0'.toNat

private def hexVal (c : Char) : Option Nat :=
  if c.isDigit then some (digitVal c)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

private def quad (s : Chars) (i : Nat) : Option Nat := do
  let a ← hexVal (atC s i)
  let b ← hexVal (atC s (i+1))
  let c ← hexVal (atC s (i+2))
  let d ← hexVal (atC s (i+3))
  return ((a*16 + b)*16 + c)*16 + d

-- i is immediately after the backslash. Isolated UTF-16 surrogates are not scalars.
private def escapeAt (s : Chars) (i : Nat) : Option (Char × Nat) :=
  match atC s i with
  | '"' => some ('"', i+1)
  | '\\' => some ('\\', i+1)
  | '/' => some ('/', i+1)
  | 'b' => some (Char.ofNat 8, i+1)
  | 'f' => some (Char.ofNat 12, i+1)
  | 'n' => some ('\n', i+1)
  | 'r' => some ('\r', i+1)
  | 't' => some ('\t', i+1)
  | 'u' => do
    let a ← quad s (i+1)
    if 0xd800 ≤ a && a < 0xdc00 then
      guard (atC s (i+5) == '\\' && atC s (i+6) == 'u')
      let b ← quad s (i+7)
      guard (0xdc00 ≤ b && b < 0xe000)
      return (Char.ofNat (0x10000 + (a-0xd800)*1024 + (b-0xdc00)), i+11)
    else
      guard (!(0xdc00 ≤ a && a < 0xe000))
      return (Char.ofNat a, i+5)
  | _ => none

private def stringLoop (s : Chars) : Nat → Nat → List Char → Option (String × Nat)
  | 0, _, _ => none
  | fuel+1, i, acc =>
    match atC s i with
    | '"' => some (String.ofList acc.reverse, i+1)
    | '\\' => do
      let (c, j) ← escapeAt s (i+1)
      stringLoop s fuel j (c :: acc)
    | c =>
      if c.toNat < 32 then none else stringLoop s fuel (i+1) (c :: acc)

private def stringAt (s : Chars) (i : Nat) : Option (String × Nat) :=
  if atC s i == '"' then stringLoop s (s.size - i) (i+1) [] else none

private def natDigits (xs : List Char) : Nat :=
  xs.foldl (fun n c => n*10 + digitVal c) 0

private def trimEndZeros (xs : List Char) : List Char :=
  (xs.reverse.dropWhile (· == '0')).reverse

private def zeros (n : Nat) : String := String.ofList (List.replicate n '0')

-- digits is a nonempty unsigned significand without redundant zeros; ord is
-- the power of ten of its first digit. Integral floats retain their ".0".
private def floatText (digits : List Char) (ord : Int) : String :=
  if -5 ≤ ord && ord < 16 then
    if ord < 0 then "0." ++ zeros (-ord-1).toNat ++ String.ofList digits
    else
      let cut := ord.toNat + 1
      if cut < digits.length then
        String.ofList (digits.take cut) ++ "." ++ String.ofList (digits.drop cut)
      else String.ofList digits ++ zeros (cut-digits.length) ++ ".0"
  else
    let sig := match digits with
      | a :: b :: rest => String.singleton a ++ "." ++ String.ofList (b :: rest)
      | _ => String.ofList digits
    sig ++ "e" ++ toString ord

private def nearestEven (a b : Nat) : Nat :=
  let q := a / b
  let r := 2 * (a % b)
  if r > b || (r == b && q % 2 == 1) then q+1 else q

-- Round a positive rational to the nearest finite binary64.
private def rounded (a b : Nat) : Option (Nat × Int) :=
  if a == 0 then some (0, 0)
  else
    let guess := Int.ofNat a.log2 - Int.ofNat b.log2
    let k := if a * 2 ^ (-guess).toNat < b * 2 ^ guess.toNat then guess-1 else guess
    let e := max (-1074) (k-52)
    let m := nearestEven (a * 2 ^ (-e).toNat) (b * 2 ^ e.toNat)
    let carry := m == 2^53
    let e := if carry then e+1 else e
    if e > 971 then none else some (if carry then m/2 else m, e)

-- Decimal parsing uses a bounded unsigned significand. First round it and
-- the positive power of ten separately, then round the multiply/divide.
private def mantissa : List Char → Nat → Nat → Nat × Nat
  | [], m, n => (m,n)
  | c::cs, m, n =>
    let v := 10*m + digitVal c
    if v > 18446744073709551615 then (m,n) else mantissa cs v (n+1)

private def adjust (me : Nat × Int) (k : Nat) (divide : Bool) : Option (Nat × Int) := do
  let (p,e) ← rounded (10^k) 1
  let (a,b,ep) := if divide then (me.1,p,me.2-e) else (me.1*p,1,me.2+e)
  rounded (a * 2^ep.toNat) (b * 2^(-ep).toNat)

private def toBinary (digits : List Char) (ord : Int) : Option (Nat × Int) := do
  if ord > 308 then none
  else if ord < -324 then some (0,0)
  else
    let (m,n) := mantissa digits 0 0
    let base ← rounded m 1
    let pow := ord+1-Int.ofNat n
    if pow == 0 then return base
    else if pow > 0 then adjust base pow.toNat false
    else
      let k := (-pow).toNat
      if k ≤ 308 then adjust base k true
      else
        let reduced ← adjust base 308 true
        adjust reduced (k-308) true

-- Starting at the largest decimal unit, take the first grid point that lies
-- in the binary number's rounding interval. Even significands own both ties.
private def shortest (den : Nat) (closed : Bool) :
    Nat → Nat → Nat → Nat → Int → Nat × Int
  | 0, _, mid, _, k => (nearestEven mid den, k)
  | n+1, lo, mid, hi, k =>
    let d := nearestEven mid den
    let x := d*den
    let d := if x < lo || (x == lo && !closed) then d+1
             else if hi < x || (x == hi && !closed) then d-1 else d
    let x := d*den
    if (lo < x || (closed && lo == x)) && (x < hi || (closed && x == hi)) then (d, k)
    else shortest den closed n (lo*10) (mid*10) (hi*10) (k-1)

private def binaryText (m : Nat) (e ord : Int) : String :=
  if m == 0 then "0.0" else
    let a := m * 2 ^ e.toNat
    let b := 2 ^ (-e).toNat
    let below := fun (p : Int) => a * 10 ^ (-p).toNat < b * 10 ^ p.toNat
    let q := if below ord then ord-1 else if below (ord+1) then ord else ord+1
    let scale := 2 ^ (e-2).toNat * 10 ^ (-q).toNat
    let den := 2 ^ (2-e).toNat * 10 ^ q.toNat
    let down := if m == 2^52 && e > -1074 then 1 else 2
    let (d, k) := shortest den (m % 2 == 0) 17 ((4*m-down)*scale)
      (4*m*scale) ((4*m+2)*scale) q
    let ds := (toString d).toList
    floatText (trimEndZeros ds) (k + Int.ofNat ds.length - 1)

private def numberAt (s : Chars) (i : Nat) : Option (String × Nat) := do
  let neg := atC s i == '-'
  let a := if neg then i+1 else i
  let first := atC s a
  guard first.isDigit
  let b := if first == '0' then a+1 else span Char.isDigit s (a+1)
  let frac := atC s b == '.'
  let c := if frac then b+1 else b
  let d := if frac then span Char.isDigit s c else c
  guard (!frac || c < d)
  let hasExp := atC s d == 'e' || atC s d == 'E'
  let ep := if hasExp then d+1 else d
  let eneg := atC s ep == '-'
  let startExp := if hasExp && (eneg || atC s ep == '+') then ep+1 else ep
  let j := if hasExp then span Char.isDigit s startExp else d
  guard (!hasExp || startExp < j)
  if !frac && !hasExp && !(neg && first == '0') then
    if b-a < 19 then return (sub s i j, j)
    if b-a ≤ 20 then
      let limit := if neg then 9223372036854775808 else 18446744073709551615
      if natDigits (s.extract a b).toList ≤ limit then return (sub s i j, j)
  let digits := ((s.extract a b).toList ++ (s.extract c d).toList).dropWhile (· == '0')
  let sign := if neg then "-" else ""
  if digits.isEmpty then return (sign ++ "0.0", j)
  let en := (s.extract startExp j).foldl (fun n ch => min (s.size+2048) (n*10 + digitVal ch)) 0
  let ex := if eneg then -Int.ofNat en else Int.ofNat en
  let ord := ex + Int.ofNat digits.length - Int.ofNat (d-c) - 1
  match toBinary digits ord with
  | some (m, e) => return (sign ++ binaryText m e ord, j)
  | none => none

private inductive Value where
  | scalar (s : String)
  | quoted (s : String)
  | array (items : Array Value)
  | object (fields : Array (String × Value))

-- The array fixes insertion order. The map only indexes it; iteration order
-- of the map never affects rendering. Keys are compared *after* decoding.
private structure Members where
  entries : Array (String × Value) := #[]
  slots : Std.HashMap String Nat := {}

private def putMember (st : Members) (k : String) (v : Value) : Members :=
  match st.slots[k]? with
  | some i => { st with entries := st.entries.setIfInBounds i (k, v) }
  | none => { slots := st.slots.insert k st.entries.size, entries := st.entries.push (k, v) }

private inductive Frame where
  | array (prior : Array Value)
  | member (prior : Members) (key : String)

private inductive Phase where
  | value
  | key (prior : Members)
  | completed (v : Value)

-- At entry to value/key a token is required, even if the previous token
-- was a comma. Closing an empty container is recognized only on opening it.
-- Nonfinal steps always advance the input cursor.
private def parseLoop (s : Chars) : Nat → Nat → List Frame → Phase → Option Value
  | 0, _, _, _ => none
  | fuel+1, start, stack, phase =>
    let i := span whitespace s start
    match phase with
    | .value =>
      match atC s i with
      | '[' =>
        if stack.length ≥ 127 then none else
        let j := span whitespace s (i+1)
        if atC s j == ']' then parseLoop s fuel (j+1) stack (.completed (.array #[]))
        else parseLoop s fuel j (.array #[] :: stack) .value
      | '{' =>
        if stack.length ≥ 127 then none else
        let j := span whitespace s (i+1)
        if atC s j == '}' then parseLoop s fuel (j+1) stack (.completed (.object #[]))
        else parseLoop s fuel j stack (.key {})
      | '"' => do
        let (v, j) ← stringAt s i
        parseLoop s fuel j stack (.completed (.quoted v))
      | 't' | 'f' | 'n' =>
        let lit := if atC s i == 't' then "true" else if atC s i == 'f' then "false" else "null"
        let j := i + lit.length
        if sub s i j == lit then parseLoop s fuel j stack (.completed (.scalar lit)) else none
      | _ => do
        let (v, j) ← numberAt s i
        parseLoop s fuel j stack (.completed (.scalar v))
    | .key members => do
      let (k, afterKey) ← stringAt s i
      let j := span whitespace s afterKey
      guard (atC s j == ':')
      parseLoop s fuel (j+1) (.member members k :: stack) .value
    | .completed v =>
      match stack with
      | [] => if i == s.size then some v else none
      | .array items :: rest =>
        let items := items.push v
        match atC s i with
        | ']' => parseLoop s fuel (i+1) rest (.completed (.array items))
        | ',' => parseLoop s fuel (i+1) (.array items :: rest) .value
        | _ => none
      | .member st k :: rest =>
        let st := putMember st k v
        match atC s i with
        | '}' => parseLoop s fuel (i+1) rest (.completed (.object st.entries))
        | ',' => parseLoop s fuel (i+1) rest (.key st)
        | _ => none

private structure Ink where
  quote : Piece
  colon : Piece
  comma : Piece
  lbrace : Piece
  rbrace : Piece
  lsquare : Piece
  rsquare : Piece
  key : String → Piece

private def ink (o : Options) : Ink :=
  let punct := (o.styles.lookup "json.punctuation").getD "2"
  { quote := o.paint "json.quote_token" "2" "\""
    colon := o.paint "json.colon" punct ":"
    comma := o.paint "json.comma" punct ","
    lbrace := o.paint "json.curly_bracket" punct "{"
    rbrace := o.paint "json.curly_bracket" punct "}"
    lsquare := o.paint "json.square_bracket" punct "["
    rsquare := o.paint "json.square_bracket" punct "]"
    key := o.paint "json.key" "2" }

private inductive Visit where
  | value (v : Value)
  | items (xs : Array Value) (i : Nat)
  | fields (xs : Array (String × Value)) (i : Nat)

private def sep (p : Ink) (i : Nat) (acc : Run) : Run :=
  if i == 0 then acc else .plain " " :: p.comma :: acc

-- Emit in one traversal with a reverse accumulator. Separating syntax atoms
-- from plain scalar text lets subsequent matchers touch values but not keys.
private def emitLoop (p : Ink) : Nat → List Visit → Run → Option Run
  | 0, _, _ => none
  | _+1, [], acc => some acc.reverse
  | n+1, .value v :: rest, acc =>
    match v with
    | .scalar s => emitLoop p n rest (.plain s :: acc)
    | .quoted s => emitLoop p n rest (p.quote :: .plain s :: p.quote :: acc)
    | .array xs => emitLoop p n (.items xs 0 :: rest) (p.lsquare :: acc)
    | .object xs => emitLoop p n (.fields xs 0 :: rest) (.plain " " :: p.lbrace :: acc)
  | n+1, .items xs i :: rest, acc =>
    match xs[i]? with
    | none => emitLoop p n rest (p.rsquare :: acc)
    | some v => emitLoop p n (.value v :: .items xs (i+1) :: rest) (sep p i acc)
  | n+1, .fields xs i :: rest, acc =>
    match xs[i]? with
    | none =>
      let acc := if i == 0 then acc else .plain " " :: acc
      emitLoop p n rest (p.rbrace :: acc)
    | some (k, v) =>
      let acc := .plain " " :: p.colon :: p.quote :: p.key k :: p.quote :: sep p i acc
      emitLoop p n (.value v :: .fields xs (i+1) :: rest) acc

/-- Parse exactly one entire JSON value. The caller decides whether the JSON
    pass is enabled; no partially formatted prefix escapes on a syntax error. -/
def parseLine (o : Options) (line : String) : Option Run := do
  let s := line.toList.toArray
  let v ← parseLoop s (s.size+1) 0 [] .value
  -- Each retained node costs one visit, one parent-entry step (except root),
  -- and at most one close step. There are at most s.size nodes.
  emitLoop (ink o) (3*s.size+1) [.value v] []

end Spin.Json

