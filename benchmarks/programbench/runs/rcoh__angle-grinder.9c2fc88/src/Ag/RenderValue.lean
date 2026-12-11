import Ag.Types
import Ag.RenderNum
namespace Ag.RenderValue

open Ag.Types

private def hex (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48+n else 87+n)

/- JSON escapes every C0 control, but passes other Unicode scalars through. -/
def jsonString (s : String) : String :=
  let body := s.foldl (init := "\"") fun out c =>
    match c with
    | '"' => out ++ "\\\""
    | '\\' => out ++ "\\\\"
    | '\n' => out ++ "\\n"
    | '\r' => out ++ "\\r"
    | '\t' => out ++ "\\t"
    | _ =>
      let n := c.toNat
      if n == 8 then out ++ "\\b"
      else if n == 12 then out ++ "\\f"
      else if n < 32 then ((out ++ "\\u00").push (hex (n/16))).push (hex (n%16))
      else out.push c
  body.push '"'

inductive Style where
  | text
  | rowJson
  | tableJson
  deriving DecidableEq

def sortedPairs {α : Type} (xs : List (String × α)) : List (String × α) :=
  xs.mergeSort (fun a b => a.1 ≤ b.1)

def jsonObject (kvs : List (String × String)) : String :=
  "{" ++ String.intercalate "," (kvs.map fun (k,s) => jsonString k ++ ":" ++ s) ++ "}"

private def dateText (iso : String) :=
  ((iso.replace "T" " ").replace "+00:00" " UTC").replace "Z" " UTC"

def durationText := Ag.Types.durText

/- JSON durations retain nanoseconds, writing the total seconds with only
   the necessary fractional digits. -/
def durationIso (nanos : Int) : String :=
  if nanos == 0 then "P0D" else
  let n := nanos.natAbs
  let whole := toString (n / 1000000000)
  let frac := n % 1000000000
  let tail := if frac == 0 then "" else
    let nine := ((toString (1000000000 + frac)).drop 1).toString
    "." ++ (nine.dropEndWhile (· == '0')).toString
  (if nanos < 0 then "-PT" else "PT") ++ whole ++ tail ++ "S"

mutual
  def value (st : Style) : V → String
    | .null => if st == .text then "None" else "null"
    | .bool b => toString b
    | .int i => toString i
    | .flt f => if st == .text then Ag.RenderNum.fixed2 f else Ag.RenderNum.jsonFloat f
    | .str s => if st == .text then s else jsonString s
    | .date s => match st with
      | .text => dateText s
      | .rowJson => jsonString (s.replace "Z" "+00:00")
      | .tableJson => jsonString (s.replace "Z" "+00:00")
    | .dur n => if st == .text then durationText n else jsonString (durationIso n)
    | .arr vs =>
      let delim := if st == .text then ", " else ","
      "[" ++ String.intercalate delim (elements st vs) ++ "]"
    | .obj fs =>
      let kvs := entries st fs
      let kvs := if st == .rowJson then kvs else sortedPairs kvs
      if st == .text then
        "{" ++ String.intercalate ", " (kvs.map fun (k,s) => k ++ ":" ++ s) ++ "}"
      else jsonObject kvs

  def elements (st : Style) : List V → List String
    | [] => []
    | v::vs => value st v :: elements st vs

  def entries (st : Style) : Fields → List (String × String)
    | [] => []
    | (k,v)::rest => (k, value st v) :: entries st rest
end

end Ag.RenderValue
