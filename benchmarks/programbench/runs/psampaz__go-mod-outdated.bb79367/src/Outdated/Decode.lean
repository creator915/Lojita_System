import Outdated.Types
namespace Outdated.Decode
open Outdated.Types

structure Fields where
  path : String := ""
  version : String := ""
  main : Bool := false
  indirect : Bool := false
  time : Option Int := none
  deriving Inhabited

inductive Module where
  | mk (fields : Fields) (update replace : Option Module)
  deriving Inhabited

def blank : Module := .mk {} none none

abbrev TimeParser := ByteArray → Except String Int

/-- Ordinary Go field type errors are saved, but a custom time decoder can
    still return a fatal error that takes precedence in the same object. -/
private abbrev ReaderM := StateT (Option String) (Except String)

private def jsonKind : Json → String
  | .null => "null"
  | .bool _ => "bool"
  | .num _ => "number"
  | .str .. => "string"
  | .arr _ => "array"
  | .obj _ => "object"

private def mismatch (j : Json) (p : List String) (ty : String)
    (structName : String := "Module") : ReaderM Unit := do
  if (← get).isNone then
    let dest := if p.isEmpty then "Go value" else
      "Go struct field " ++ structName ++ "." ++ String.intercalate "." p.reverse
    set (some ("json: cannot unmarshal " ++ jsonKind j ++ " into " ++ dest ++ " of type " ++ ty))

private def stringField (j : Json) (p : List String) (old : String)
    (structName : String := "Module") : ReaderM String := do
  match j with
  | .str v _ => return v
  | .null => return old
  | _ => mismatch j p "string" structName; return old

private def boolField (j : Json) (p : List String) (old : Bool) : ReaderM Bool := do
  match j with
  | .bool v => return v
  | .null => return old
  | _ => mismatch j p "bool"; return old

private def fieldKey (s : String) : String :=
  s.map fun c => if c == 'ſ' then 's' else if c == 'K' then 'k' else c.toLower

private def errorField (j : Json) (p : List String) : ReaderM Unit := do
  match j with
  | .obj fields =>
    for (name,val) in fields do
      if fieldKey name == "err" then
        let _ ← stringField val ("Err" :: p) "" "ModuleError"
  | .null => return ()
  | _ => mismatch j p "mod.ModuleError"

private def versionsField (j : Json) (p : List String) : ReaderM Unit := do
  match j with
  | .arr xs =>
    for x in xs do
      let _ ← stringField x p ""
  | .null => return ()
  | _ => mismatch j p "[]string"

private def timeField (parseTime : TimeParser) (j : Json) : ReaderM (Option Int) := do
  match j with
  | .null => return none
  | .str _ raw =>
    match parseTime raw with
    | .error msg => throw msg
    | .ok t => return some t
  | _ => throw "Time.UnmarshalJSON: input is not a JSON string"

/-- Decode over the same maximum container depth as the wire grammar.
    Repeated pointer fields merge objects, while a null clears the pointer. -/
private def readModule (parseTime : TimeParser) :
    Nat → List String → Module → Json → ReaderM Module
  | 0, _, _, _ => throw "invalid JSON nesting depth"
  | depth+1, p, old, .obj fields => fields.foldlM (init := old) fun
    | m@(.mk f u r), (key, v) => do
      match fieldKey key with
      | "path" =>
        let x ← stringField v ("Path"::p) f.path
        return .mk {f with path := x} u r
      | "version" =>
        let x ← stringField v ("Version"::p) f.version
        return .mk {f with version := x} u r
      | "main" =>
        let b ← boolField v ("Main"::p) f.main
        return .mk {f with main := b} u r
      | "indirect" =>
        let b ← boolField v ("Indirect"::p) f.indirect
        return .mk {f with indirect := b} u r
      | "time" =>
        let t ← timeField parseTime v
        return .mk {f with time := t} u r
      | "update" =>
        match v with
        | .null => return .mk f none r
        | _ =>
          let sub ← readModule parseTime depth ("Update" :: p) (u.getD blank) v
          return .mk f (some sub) r
      | "replace" =>
        match v with
        | .null => return .mk f u none
        | _ =>
          let sub ← readModule parseTime depth ("Replace" :: p) (r.getD blank) v
          return .mk f u (some sub)
      | "dir" => let _ ← stringField v ("Dir"::p) ""; return m
      | "gomod" => let _ ← stringField v ("GoMod"::p) ""; return m
      | "goversion" => let _ ← stringField v ("GoVersion"::p) ""; return m
      | "versions" => versionsField v ("Versions"::p); return m
      | "error" => errorField v ("Error"::p); return m
      | _ => return m
  | _+1, _, old, .null => return old
  | _+1, p, old, j => do mismatch j p "mod.Module"; return old

def decode (parseTime : TimeParser) (j : Json) : Except String Module := do
  let (m,err) ← (readModule parseTime 10001 [] blank j).run none
  match err with
  | some e => throw e
  | none => return m

end Outdated.Decode
