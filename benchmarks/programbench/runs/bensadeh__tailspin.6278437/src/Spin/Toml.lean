import Spin.Types
import Spin.TomlBase
import Spin.TomlLex
namespace Spin.Toml

open Spin.Types Spin.TomlBase Spin.TomlLex

def inlineLine {α : Type} (s : Chars) (i : Nat) : Result α :=
  if atC s i == '#' then failAt i (eol s i) "comments are unsupported in inline tables, expected nothing"
  else failAt i (i+1) "newlines are unsupported in inline tables, expected nothing"

def structChar (c : Char) : Bool := "\r\n#[]=,\"'{}".toList.contains c

mutual
  def value (s : Chars) : Nat → Nat → Result (V × Nat)
    | 0, i => failAt i i "value nested too deeply"
    | n+1, i => do
      let c := atC s i
      if c == '"' || c == '\'' then
        let (st,j) ← readStr s i true
        return (.str ⟨i,j⟩ st,j)
      if c == '{' then return ← table s n i (i+1) []
      if c == '[' then return ← array s n i (i+1) []
      if c == ']' then return ← failAt i (i+1) "missing array opening, expected `[`"
      if c == '}' then return ← failAt i (i+1) "missing inline table opening, expected `{`"
      let j := span (fun k => !structChar k) s i
      let v ← scalar s i j
      pure (v,j)
  def array (s : Chars) : Nat → Nat → Nat → List V → Result (V × Nat)
    | 0, _, i, _ => failAt i i "array nested too deeply"
    | n+1, start, index, vs => do
      let i := trivia s index
      if i ≥ s.size then return ← failAt i i "unclosed array, expected `]`"
      if atC s i == ']' then return (.arr ⟨start,i+1⟩ false vs,i+1)
      if atC s i == ',' then return ← failAt i (i+1) "extra comma in array, expected value"
      if atC s i == '=' then return ← failAt i (i+1) "unexpected `=` in array, expected value, `]`"
      let (v,j) ← value s n i
      let l := trivia s j
      if atC s l == ']' then return (.arr ⟨start,l+1⟩ false (v :: vs),l+1)
      if atC s l == ',' then return ← array s n start (l+1) (v :: vs)
      if atC s l == '=' then return ← failAt l (l+1) "unexpected `=` in array, expected value, `]`"
      if l ≥ s.size then return ← failAt l l "unclosed array, expected `]`"
      failAt l (l+1) "missing comma between array elements, expected `,`"
  def table (s : Chars) : Nat → Nat → Nat → List (Key × V) → Result (V × Nat)
    | 0, _, i, _ => failAt i i "table nested too deeply"
    | n+1, start, index, fields => do
      let i := hspace s index
      if atC s i == '}' then return (.tab ⟨start,i+1⟩ .inlineTab fields,i+1)
      if i ≥ s.size then return ← failAt i i "unclosed inline table, expected `}`"
      if atC s i == ',' then return ← failAt i (i+1) "extra comma in inline table, expected key"
      if "#\r\n".toList.contains (atC s i) then return ← inlineLine s i
      if atC s i == '[' || atC s i == '{' then
        return ← failAt i (i+1) "missing key for inline table element, expected key"
      let (keys,j) ← path s i
      let eq := hspace s j
      if eq ≥ s.size then return ← failAt eq eq "unclosed inline table, expected `}`"
      if atC s eq == ',' then return ← failAt eq (eq+1) "extra comma in inline table, expected `=`"
      if atC s eq == '}' then return ← failAt eq (eq+1) "trailing commas are not supported in inline tables, expected nothing"
      if atC s eq != '=' then return ← failAt eq (eq+1) "missing assignment between key-value pairs, expected `=`"
      validKeys s keys
      let k := hspace s (eq+1)
      if "#\r\n".toList.contains (atC s k) then return ← inlineLine s k
      if atC s k == '=' then return ← failAt k (k+1) "extra assignment between key-value pairs, expected value"
      let (v,l) ← value s n k
      let kv ← insert .assign v keys fields
      let z := hspace s l
      if atC s z == '}' then return (.tab ⟨start,z+1⟩ .inlineTab kv,z+1)
      if atC s z == ',' then
        let a := hspace s (z+1)
        if atC s a == '}' then return ← failAt z (z+1) "trailing commas are not supported in inline tables, expected nothing"
        return ← table s n start (z+1) kv
      if "#\r\n".toList.contains (atC s z) then return ← inlineLine s z
      if atC s z == ']' then return ← failAt z (z+1) "invalid inline table element, expected `,`"
      if z ≥ s.size then return ← failAt z z "unclosed inline table, expected `}`"
      if atC s z == '=' then return ← failAt z (z+1) "extra assignment between key-value pairs, expected `,`"
      failAt z (z+1) "missing comma between key-value pairs, expected `,`"
end

def endOfItem (s : Chars) (offset : Nat) : Result Nat := do
  let i := hspace s offset
  if i ≥ s.size then return i
  if atC s i == '#' then return eol s i
  if atC s i == '\n' || atC s i == '\r' then return i
  failAt i (i+1) "unexpected key or value, expected newline, `#`"

def parseAux (s : Chars) : Nat → Nat → List Key → List (Key × V) → Result (List (Key × V))
  | 0, _, _, kv => pure kv
  | n+1, offset, ctx, kv => do
    let i := trivia s offset
    if i ≥ s.size then return kv
    if atC s i == '[' then
      let many := atC s (i+1) == '['
      let (keys,j) ← path s (i + (if many then 2 else 1))
      let k := hspace s j
      if atC s k != ']' then
        return ← failAt j (j+1) (if many then "unclosed array table, expected `]]`" else "unclosed table, expected `]`")
      if many && atC s (k+1) != ']' then
        return ← failAt (k+1) (k+2) "unclosed array table, expected `]`"
      let endIdx := k + (if many then 2 else 1)
      let l ← endOfItem s endIdx
      validKeys s keys
      let kv ← insert (if many then .arrayHeader else .header) (.tab ⟨i,endIdx⟩ .header []) keys kv
      return ← parseAux s n l keys kv
    let (keys,j) ← path s i
    let eq := hspace s j
    if atC s eq != '=' then return ← failAt eq (eq+1) "key with no value, expected `=`"
    validKeys s keys
    let start := hspace s (eq+1)
    if atC s start == '=' then return ← failAt start (start+1) "extra `=`, expected nothing"
    if atC s start == ',' then return ← failAt start (start+1) "unexpected key or value, expected newline, `#`"
    let (v,k) ← value s (2*(s.size-start)+3) start
    let l ← endOfItem s k
    let kv ← setIn keys v ctx kv
    parseAux s n l ctx kv

def parse (s : Chars) : Result (List (Key × V)) := do
  for i in [0:s.size] do
    if atC s i == '\r' && atC s (i+1) != '\n' then
      return ← failAt (i+1) (i+2) "carriage return must be followed by newline, expected newline"
  parseAux s (s.size+1) (if atC s 0 == Char.ofNat 0xfeff then 1 else 0) [] []

end Spin.Toml

