import LojitaCtx.Posix.Types
namespace Amber.ConfigToml

/-- Atomic data needed by ambr. Other TOML values are syntax-checked but not interpreted. -/
inductive Scalar where
  | boolean (v : Bool)
  | integer (v : Int)
  | other

private abbrev Chars := List Char

private def hspace (c : Char) := c == ' ' || c == '\t'
private def spaces (cs : Chars) := cs.dropWhile hspace
private def badControl (c : Char) := c.toNat < 32 && c != '\t' || c.toNat == 127

private def afterComment (cs : Chars) : Option Chars := do
  let body := cs.takeWhile (· != '\n')
  if body.any badControl then none else some ((cs.drop body.length).drop 1)

private def endLine (cs : Chars) : Option Chars :=
  match spaces cs with
  | [] => some []
  | '\n' :: rest => some rest
  | '#' :: rest => afterComment rest
  | _ => none

private def digit (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 16

private def decodeEscape (cs : Chars) : Option (Char × Chars) := do
  let c :: r := cs | none
  match c with
  | 'b' => return ('\x08',r)
  | 't' => return ('\t',r)
  | 'n' => return ('\n',r)
  | 'f' => return ('\x0c',r)
  | 'r' => return ('\r',r)
  | '"' => return ('"',r)
  | '\\' => return ('\\',r)
  | _ =>
    let n := if c == 'u' then 4 else if c == 'U' then 8 else 0
    let ds := r.take n
    if n == 0 || ds.length != n || ds.any (fun d => digit d ≥ 16) then none else
      let cp := ds.foldl (fun x d => 16*x + digit d) 0
      if cp > 0x10ffff || (0xd800 ≤ cp && cp ≤ 0xdfff) then none
      else return (Char.ofNat cp, r.drop n)

-- A step consumes at least one source character. Multiline escapes consume
-- the line break as well as surrounding continuation whitespace.
private def stringBody (q : Char) (multi : Bool) : Nat → Chars → Chars → Option (String × Chars)
  | 0, _, _ => none
  | _+1, [], _ => none
  | fuel+1, c::cs, acc =>
    if c == q && !multi then some (String.ofList acc.reverse, cs)
    else if c == q && multi && cs.take 2 == [q,q] then
      let r := cs.drop 2
      let more := (r.take 2).takeWhile (· == q)
      some (String.ofList (more ++ acc).reverse, r.drop more.length)
    else if c == '\\' && q == '"' then
      if multi && (spaces cs).head? == some '\n' then
        stringBody q multi fuel ((spaces cs).dropWhile (fun x => hspace x || x == '\n')) acc
      else do
        let (x, r) ← decodeEscape cs
        stringBody q multi fuel r (x::acc)
    else if badControl c && !(multi && c == '\n') then none
    else stringBody q multi fuel cs (c::acc)

private def quoted (fuel : Nat) (q : Char) (allowMulti : Bool) (cs : Chars) : Option (String × Chars) :=
  if allowMulti && cs.take 2 == [q,q] then
    let r := cs.drop 2
    stringBody q true fuel (if r.head? == some '\n' then r.drop 1 else r) []
  else stringBody q false fuel cs []

private def keyChar (c : Char) :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || c.isDigit || c == '_' || c == '-'

private def keyPart (fuel : Nat) (cs : Chars) : Option (String × Chars) :=
  match spaces cs with
  | '"' :: r => quoted fuel '"' false r
  | '\'' :: r => quoted fuel '\'' false r
  | xs =>
    let k := xs.takeWhile keyChar
    if k.isEmpty then none else some (String.ofList k, xs.drop k.length)

private def keyPath : Nat → Chars → List String → Option ((List String) × Chars)
  | 0, _, _ => none
  | fuel+1, cs, acc => do
    let (k, r) ← keyPart (fuel+1) cs
    match spaces r with
    | '.' :: tail => keyPath fuel tail (k::acc)
    | tail => return ((k::acc).reverse, tail)

private def digitsRest (base : Nat) (lastDigit : Bool) : Chars → Bool
  | [] => lastDigit
  | '_'::xs => lastDigit && digitsRest base false xs
  | c::xs => digit c < base && digitsRest base true xs

private def digitsOK (base : Nat) (xs : Chars) := digitsRest base false xs
private def decimalOK (xs : Chars) := digitsOK 10 xs && (xs == ['0'] || xs.head? != some '0')

private def unsignedPart : Chars → Chars
  | '+'::xs | '-'::xs => xs
  | xs => xs

private def integer? (xs : Chars) : Option Int := do
  let (base, ds) := match xs with
    | '0'::'x'::r => (16,r)
    | '0'::'o'::r => (8,r)
    | '0'::'b'::r => (2,r)
    | cs => (10,unsignedPart cs)
  if !(if base == 10 then decimalOK ds else digitsOK base ds) then none else
    let negative := xs.head? == some '-'
    let lim := if negative then 9223372036854775808 else 9223372036854775807
    let n ← ds.foldlM (m := Option) (fun acc c =>
      let v := if c == '_' then acc else base*acc + digit c
      if v > lim then none else some v) 0
    return if negative then -(Int.ofNat n) else Int.ofNat n

private def floatOK (xs : Chars) : Bool :=
  let v := unsignedPart xs
  if v == "inf".toList || v == "nan".toList then true else
    let m := v.takeWhile (fun c => c != 'e' && c != 'E')
    let expn := v.drop m.length
    let i := m.takeWhile (· != '.')
    let frac := m.drop i.length
    decimalOK i && (!expn.isEmpty || !frac.isEmpty) &&
      (frac.isEmpty || digitsOK 10 (frac.drop 1)) &&
      (expn.isEmpty || digitsOK 10 (unsignedPart (expn.drop 1)))

private def decimal (xs : Chars) := xs.foldl (fun n c => 10*n + digit c) 0

private def validDate : Chars → Bool
  | [a,b,c,d,'-',e,f,'-',g,h] =>
    let y := decimal [a,b,c,d]
    let m := decimal [e,f]
    let day := decimal [g,h]
    let leap := y % 400 == 0 || y % 4 == 0 && y % 100 != 0
    let days := if m == 2 then (if leap then 29 else 28) else if [4,6,9,11].contains m then 30 else 31
    [a,b,c,d,e,f,g,h].all Char.isDigit && m ≥ 1 && m ≤ 12 && day ≥ 1 && day ≤ days
  | _ => false

private def zoneOK : Chars → Bool
  | ['z'] | ['Z'] => true
  | [sign,a,b,':',c,d] => (sign == '+' || sign == '-') && [a,b,c,d].all Char.isDigit &&
                             decimal [a,b] < 24 && decimal [c,d] < 60
  | _ => false

private def validTime (zone : Bool) : Chars → Bool
  | a::b::':'::c::d::':'::e::f::xs =>
    let hasFrac := xs.head? == some '.'
    let ds := if hasFrac then (xs.drop 1).takeWhile Char.isDigit else []
    let r := if hasFrac then xs.drop (ds.length+1) else xs
    [a,b,c,d,e,f].all Char.isDigit && decimal [a,b] < 24 && decimal [c,d] < 60 && decimal [e,f] ≤ 60 &&
      (!hasFrac || !ds.isEmpty) && (r.isEmpty || zone && zoneOK r)
  | _ => false

private def atomChar (c : Char) :=
  !(hspace c || c == '\n' || c == '#' || c == ',' || c == ']' || c == '}')

private def atom (cs : Chars) : Option (Scalar × Chars) :=
  let w := cs.takeWhile atomChar
  let r := cs.drop w.length
  if w == "true".toList then some (.boolean true, r)
  else if w == "false".toList then some (.boolean false, r)
  else if let some n := integer? w then some (.integer n, r)
  else if floatOK w || validTime false w then some (.other, r)
  else if validDate (w.take 10) then
    match w.drop 10 with
    | [] =>
      match r with
      | ' ' :: tail =>
        let t := tail.takeWhile atomChar
        some (.other, if validTime true t then tail.drop t.length else r)
      | _ => some (.other, r)
    | ('T' :: t) | ('t' :: t) => if validTime true t then some (.other,r) else none
    | _ => none
  else none

-- Keep table identity as well as the projected scalar, so a duplicate
-- assignment or an attempt to extend an inline value invalidates the file.
private inductive TableMode where | implied | dotted | declared
  deriving DecidableEq

private inductive Node where
  | scalar (v : Scalar)
  | table (mode : TableMode) (entries : List (String × Node))
  | arrayTable (latest : List (String × Node))

private abbrev Members := List (String × Node)
private inductive Entry where | assign (v : Scalar) | header | arrayHeader

private def isAssignment : Entry → Bool
  | .assign _ => true
  | _ => false

private def update (ns : Members) (k : String) (f : Option Node → Option Node) : Option Members := do
  let v ← f ((ns.find? (·.1 == k)).map Prod.snd)
  return (k,v) :: ns.filter (·.1 != k)

private def leaf : Entry → Option Node → Option Node
  | .assign v, none => some (.scalar v)
  | .header, none => some (.table .declared [])
  | .header, some (.table .implied vs) => some (.table .declared vs)
  | .arrayHeader, none | .arrayHeader, some (.arrayTable _) => some (.arrayTable [])
  | _, _ => none

private def insert (op : Entry) : List String → Members → Option Members
  | [], _ => none
  | k::rest, ns => update ns k fun old => do
    if rest.isEmpty then leaf op old else
      match old with
      | none =>
        return .table (if isAssignment op then .dotted else .implied) (← insert op rest [])
      | some (.scalar _) => none
      | some (.table mode children) =>
        if isAssignment op && mode == .declared then none else
          return .table (if isAssignment op then .dotted else mode) (← insert op rest children)
      | some (.arrayTable children) =>
        if isAssignment op then none else return .arrayTable (← insert op rest children)

private def inTable (f : Members → Option Members) : List String → Members → Option Members
  | [], ns => f ns
  | k::ks, ns => update ns k fun old => do
    match old with
    | some (.table mode xs) => return .table mode (← inTable f ks xs)
    | some (.arrayTable xs) => return .arrayTable (← inTable f ks xs)
    | _ => none

private def arraySpace : Nat → Chars → Option Chars
  | 0, _ => none
  | fuel+1, cs =>
    match cs.dropWhile (fun c => hspace c || c == '\n') with
    | '#'::xs => do arraySpace fuel (← afterComment xs)
    | xs => some xs

mutual
  private def value : Nat → Chars → Option (Scalar × Chars)
    | 0, _ => none
    | fuel+1, input => do
      match spaces input with
      | '"' :: xs =>
        let (_, rest) ← quoted (fuel+1) '"' true xs
        return (.other,rest)
      | '\'' :: xs =>
        let (_, rest) ← quoted (fuel+1) '\'' true xs
        return (.other,rest)
      | '[' :: xs => return (.other, ← arrayTail fuel xs)
      | '{' :: xs => match spaces xs with
        | '}'::tail => return (.other, tail)
        | head => return (.other, ← inlinePairs fuel head [])
      | xs => atom xs

  private def arrayTail : Nat → Chars → Option Chars
    | 0, _ => none
    | fuel+1, cs => do
      let xs ← arraySpace (fuel+1) cs
      if xs.head? == some ']' then return xs.drop 1
      let (_, r) ← value fuel xs
      match ← arraySpace (fuel+1) r with
      | ']' :: tail => return tail
      | ',' :: tail => arrayTail fuel tail
      | _ => none

  private def inlinePairs : Nat → Chars → Members → Option Chars
    | 0, _, _ => none
    | fuel+1, cs, ns => do
      let (ks, '=' :: xs) ← keyPath (fuel+1) cs [] | none
      let (v,r) ← value fuel xs
      let ms ← insert (.assign v) ks ns
      match spaces r with
      | '}' :: tail => return tail
      | ',' :: tail => inlinePairs fuel tail ms
      | _ => none
end

private def readHeader (fuel : Nat) (double : Bool) (cs : Chars) : Option ((List String) × Chars) := do
  let (ks, ']' :: r) ← keyPath fuel cs [] | none
  if double then
    let ']' :: tail := r | none
    return (ks, ← endLine tail)
  else return (ks, ← endLine r)

private def document : Nat → Chars → List String → Members → Option Members
  | 0, _, _, _ => none
  | fuel+1, cs, scope, ns => do
    match spaces cs with
    | [] => return ns
    | '\n' :: rest => document fuel rest scope ns
    | '#' :: rest => document fuel (← afterComment rest) scope ns
    | '[' :: rest =>
      let arr := rest.head? == some '['
      let (ks, tail) ← readHeader (fuel+1) arr (if arr then rest.drop 1 else rest)
      let ms ← insert (if arr then .arrayHeader else .header) ks ns
      document fuel tail ks ms
    | xs =>
      let (ks, '=' :: r) ← keyPath (fuel+1) xs [] | none
      let (v, tail) ← value (fuel+1) r
      let rest ← endLine tail
      let ms ← inTable (insert (.assign v) ks) scope ns
      document fuel rest scope ms

/-- Return just the root fields (not fields of subtables). Bounds on parser
    recursion come from input size; no external decoding or I/O is used. -/
def parse? (s : String) : Option (List (String × Scalar)) := do
  let cs := (s.replace "\r\n" "\n").toList
  let xs := if cs.head? == some (Char.ofNat 0xfeff) then cs.drop 1 else cs
  let ns ← document (2*xs.length+4) xs [] []
  return ns.map fun (k,v) =>
    (k, match v with | .scalar x => x | _ => .other)

end Amber.ConfigToml
