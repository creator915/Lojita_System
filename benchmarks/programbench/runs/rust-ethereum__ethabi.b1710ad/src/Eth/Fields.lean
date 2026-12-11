import Eth.Types
namespace Eth.Fields

open Eth.Types

-- All scanner positions count characters. The substring operation below deliberately
-- interprets the two positions as byte offsets, as in the observed tokenizer.
private structure Cursor where
  outer : Nat := 0
  inner : Int := 0
  quoted : Bool := false
  fieldStart : Nat := 1
  innerStart : Nat := 0
  skipSep : Bool := false
  rev : List String := []

private def field (s : String) (bs : ByteArray) (loc : Option String) (lo hi : Nat) : R String :=
  checkedSlice s bs (loc.map ("/workspace/ethabi/src/token/mod.rs:" ++ ·)) lo hi

-- A separator suppressed by an already-emitted composite does *not* advance
-- fieldStart. Thus [(x),y] has fields "(x)" and "(x),y".
private def separate (arr closing : Bool) (s : String) (bs : ByteArray)
    (k : Cursor) (i : Nat) : R Cursor := do
  if k.outer == 1 && !k.skipSep then
    let loc := if arr then (if closing then "223:25" else "239:22")
               else (if closing then "132:25" else "148:22")
    let v ← field s bs (some loc) k.fieldStart i
    return { k with fieldStart := i + 1, rev := v :: k.rev }
  else
    return { k with skipSep := false }

private def step (arr : Bool) (s : String) (bs : ByteArray)
    (k : Cursor) (i : Nat) (c : Char) : R Cursor := do
  if c == '"' then return { k with quoted := !k.quoted }
  if k.quoted then return k
  if c == (if arr then '(' else '[') then
    return { k with inner := k.inner + 1,
                    innerStart := if k.inner == 0 then i else k.innerStart }
  if c == (if arr then ')' else ']') then
    if arr && k.inner == 0 then throw "Invalid data"
    let k := { k with inner := k.inner - 1 }
    if k.inner == 0 && (arr || k.outer == 0) then
      let v ← field s bs (some (if arr then "197:24" else "105:24")) k.innerStart (i + 1)
      return { k with skipSep := !k.skipSep, rev := v :: k.rev }
    else return k
  if k.inner != 0 then return k
  if c == (if arr then '[' else '(') then return { k with outer := k.outer + 1 }
  if c == (if arr then ']' else ')') then
    if k.outer == 0 then throw "Invalid data"
    let k ← separate arr true s bs k i
    return { k with outer := k.outer - 1 }
  if c == ',' then separate arr false s bs k i else return k

private def scan (arr : Bool) (s : String) (bs : ByteArray) :
    List Char → Nat → Cursor → R (List String)
  | [], _, k => if k.quoted then .error "Invalid data" else .ok k.rev.reverse
  | c :: cs, i, k =>
    match step arr s bs k i c with
    | .error e => .error e
    | .ok k' => scan arr s bs cs (i + 1) k'

/-- Split an array (`arr = true`) or tuple into raw fields. Neither quotes
    nor whitespace are stripped. There is no element-type or arity check. -/
def split (arr : Bool) (s : String) : R (List String) :=
  if !(s.startsWith (if arr then "[" else "(") && s.endsWith (if arr then "]" else ")")) then
    .error "Invalid data"
  else if s.utf8ByteSize == 2 then .ok []
  else scan arr s s.toUTF8 s.toList 0 {}

end Eth.Fields
