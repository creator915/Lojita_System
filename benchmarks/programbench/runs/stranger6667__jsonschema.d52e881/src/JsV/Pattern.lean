import JsV.Types
import JsV.RegexSyntax
import JsV.RegexMatch
import JsV.NetFormat
import JsV.UriFormat
import JsV.ScalarFormat
namespace JsV.Pattern

open JsV.Types

def validPattern (pattern : String) : Bool := (JsV.RegexSyntax.parse pattern).isSome

def matchesPattern (pattern subject : String) : Bool :=
  (JsV.RegexSyntax.parse pattern).any fun rx => JsV.RegexMatch.accepts rx subject

def renderedEscape (xs : List Char) : String :=
  let spaces := String.ofList ([32,9,10,13,11,12,160,65279,8195,8233].map Char.ofNat)
  match xs with
  | '\\'::'c'::c::cs =>
    (if JsV.RegexSyntax.letter c then String.singleton (Char.ofNat (c.toNat%32)) else "\\c" ++ String.singleton c) ++ renderedEscape cs
  | '\\'::c::cs =>
    let t := match c with
      | 'd' => "[0-9]" | 'D' => "[^0-9]"
      | 's' => "[" ++ spaces ++ "]" | 'S' => "[^" ++ spaces ++ "]"
      | 'w' => "[A-Za-z0-9_]" | 'W' => "[^A-Za-z0-9_]"
      | _ => String.ofList ['\\',c]
    t ++ renderedEscape cs
  | c::cs => String.singleton c ++ renderedEscape cs
  | [] => ""

-- A missing checker is an annotation, not a failed assertion.
def checker (draft : Nat) : String → Option (String → Bool)
  | "date-time" => some JsV.ScalarFormat.dateTime
  | "date" => some JsV.ScalarFormat.date
  | "time" => some JsV.ScalarFormat.time
  | "duration" => if draft ≥ 2019 then some JsV.ScalarFormat.duration else none
  | "email" => some (fun s => JsV.NetFormat.email s false)
  | "idn-email" => some (fun s => JsV.NetFormat.email s true)
  | "hostname" => some (fun s => JsV.NetFormat.domain s false)
  | "idn-hostname" => if draft ≥ 7 then some (fun s => JsV.NetFormat.domain s true) else none
  | "ipv4" => some JsV.NetFormat.ipv4
  | "ipv6" => some JsV.NetFormat.ipv6
  | "uri" => some (fun s => JsV.UriFormat.uri s false false)
  | "uri-reference" => if draft ≥ 6 then some (fun s => JsV.UriFormat.uri s false true) else none
  | "iri" => if draft ≥ 7 then some (fun s => JsV.UriFormat.uri s true false) else none
  | "iri-reference" => if draft ≥ 7 then some (fun s => JsV.UriFormat.uri s true true) else none
  | "uri-template" => if draft ≥ 6 then some JsV.UriFormat.uriTemplate else none
  | "uuid" => if draft ≥ 2019 then some JsV.ScalarFormat.uuid else none
  | "json-pointer" => if draft ≥ 6 then some JsV.ScalarFormat.pointer else none
  | "relative-json-pointer" => if draft ≥ 7 then some JsV.ScalarFormat.relativePointer else none
  | "regex" => some (fun s => (JsV.RegexSyntax.parse s true).isSome)
  | _ => none

def applyKey (cfg : Cfg) (sch inst : J) (loc : Loc) (k : String) : Option Node := do
  let .str v ← sch.get? k | none
  let l := loc.kw k
  match k with
  | "pattern" =>
    if let .str s := inst then
      let rx := JsV.RegexSyntax.parse v
      if !rx.any (fun r => JsV.RegexMatch.accepts r s) then
        let pat := if rx.any (fun r => JsV.RegexSyntax.backtracking r.root) then v else renderedEscape v.toList
        return leaf l k [inst.render ++ " does not match \"" ++ pat ++ "\""]
    return leaf l k
  | "format" =>
    let test := if cfg.formats then checker cfg.draft v else none
    match test with
    | none => none
    | some f =>
      if let .str s := inst then
        if !f s then return leaf l k [inst.render ++ " is not a \"" ++ v ++ "\""]
      return leaf l k
  | _ => none

end JsV.Pattern
