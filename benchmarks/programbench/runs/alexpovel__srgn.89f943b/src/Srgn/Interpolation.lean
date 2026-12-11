import Srgn.Types
namespace Srgn.Interpolation
open Srgn.Types

private def digit (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - 48
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 87
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 55
  else 16

private def numeral (xs : List Char) (base : Nat) : Option Nat :=
  xs.foldlM (init := 0) fun n c => if digit c < base then some (base*n+digit c) else none

private def simple : Char → Option Char
  | '\\' => some '\\' | '"' => some '"' | '\'' => some '\''
  | 'n' => some '\n' | 't' => some '\t' | 'r' => some '\r'
  | 'b' => some (Char.ofNat 8) | 'f' => some (Char.ofNat 12)
  | _ => none

private def unquote (a : Array Char) : Option String := do
  let mut i := 0
  let mut acc := ""
  for _ in [0:a.size] do
    if i ≥ a.size then break
    let get := fun (j : Nat) => a[j]?.getD '\x00'
    let c := get i
    if c != '\\' then
      i := i+1
      acc := acc.push c
    else
      let d ← a[i+1]?
      if d == 'x' || d == 'u' then
        let n := if d == 'x' then 2 else 4
        if i+2+n > a.size then none else
          let v ← numeral (a.extract (i+2) (i+2+n)).toList 16
          if v ≥ 0xd800 && v < 0xe000 then none else
            acc := acc.push (Char.ofNat v)
            i := i+2+n
      else if digit d < 8 then
        let n := if digit d < 4 && digit (get (i+3)) < 8 then 3 else 2
        if i+1+n > a.size then none else
          let v ← numeral (a.extract (i+1) (i+1+n)).toList 8
          acc := acc.push (Char.ofNat v)
          i := i+1+n
      else
        let x ← simple d
        acc := acc.push x
        i := i+2
  return acc

def escaped (kind text : String) : Except String String :=
  match unquote text.toList.toArray with
  | some s => .ok s
  | none => .error ("Error: Failed building " ++ kind ++ " string\n\nCaused by:\n    Contains invalid escape sequences: '" ++ text ++ "'\n")

def varErr (why key : String) : String :=
  "Error: Error applying: Error in an action: Action failed in replacement: Error in variable expressions: " ++
    why ++ ": '" ++ key ++ "'\n"

private def sigil (c : Char) := c.isAlpha || c == '_'

def interpolate (s : String) (groups : List (String × String)) : Except String String := do
  if groups.isEmpty || !s.contains '$' then return s
  let a := s.toList.toArray
  let mut pos := 0
  let mut out := ""
  for _ in [0:a.size] do
    if pos ≥ a.size then break
    let get := fun (i : Nat) => a[i]?.getD '\x00'
    let c := get pos
    if c != '$' then
      pos := pos+1
      out := out.push c
    else if get (pos+1) == '$' then
      pos := pos+2
      out := out.push '$'
    else
      let brace := get (pos+1) == '{'
      let start := if brace then pos+2 else pos+1
      let first := get start
      if first.isDigit || sigil first then
        let mut i := start+1
        for _ in [i:a.size] do
          let d := get i
          if d.isDigit || (!first.isDigit && sigil d) then i := i+1 else break
        let raw := substr a start i
        let key := if first.isDigit then toString (raw.toNat?.getD 0 % 18446744073709551616) else raw
        if brace && get i != '}' then throw (varErr "Mismatched braces for variable" key)
        let some (_,v) := groups.find? (fun kv => kv.1 == key)
          | throw (varErr "Undefined variable, unable to substitute" key)
        out := out ++ v
        pos := i + (if brace then 1 else 0)
      else
        let endPos := min a.size (start+1)
        out := out ++ substr a pos endPos
        pos := endPos
  return out

end Srgn.Interpolation
