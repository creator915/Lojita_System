import JsV.Types
import JsV.Reference
import JsV.Engine
import JsV.Meta
import JsV.Scalar
import JsV.Container
import JsV.Pattern
import JsV.Parse
namespace JsV.Validate
open JsV.Types JsV.Reference

def digit64 (c : Char) : Option Nat :=
  if 'A' ≤ c && c ≤ 'Z' then some (c.toNat - 65)
  else if 'a' ≤ c && c ≤ 'z' then some (c.toNat - 71)
  else if c.isDigit then some (c.toNat + 4)
  else if c == '+' then some 62 else if c == '/' then some 63 else none
def decode64 : List Char → Option (List UInt8)
  | [] => some []
  | [a,b,'=','='] => do
    let x ← digit64 a
    let y ← digit64 b
    guard (y%16 == 0)
    return [UInt8.ofNat (x*4+y/16)]
  | [a,b,c,'='] => do
    let x ← digit64 a
    let y ← digit64 b
    let z ← digit64 c
    guard (z%4 == 0)
    return [UInt8.ofNat (x*4+y/16),UInt8.ofNat (y*16+z/4)]
  | a::b::c::d::xs => do
    let x ← digit64 a
    let y ← digit64 b
    let z ← digit64 c
    let w ← digit64 d
    let more ← decode64 xs
    return UInt8.ofNat (x*4+y/16)::UInt8.ofNat (y*16+z/4)::UInt8.ofNat (z*64+w)::more
  | _ => none

-- JSON media validation runs on UTF-8 text after base64 conversion.
-- Track the prefix accepted so that encoding failures have a byte offset.
def utf8Issue (bs : List UInt8) : Option String := Id.run do
  let mut start := 0
  let mut need := 0
  let mut lo := 128
  let mut hi := 191
  for (b,i) in bs.zipIdx do
    let c := b.toNat
    if need != 0 then
      if c < lo || c > hi then
        return some ("invalid utf-8 sequence of " ++ toString (i-start) ++ " bytes from index " ++ toString start)
      need := need - 1
      lo := 128
      hi := 191
    else if c ≥ 128 then
      if c < 194 || c > 244 then
        return some ("invalid utf-8 sequence of 1 bytes from index " ++ toString i)
      start := i
      need := if c < 224 then 1 else if c < 240 then 2 else 3
      lo := if c == 224 then 160 else if c == 240 then 144 else 128
      hi := if c == 237 then 159 else if c == 244 then 143 else 191
  if need > 0 then return some ("incomplete utf-8 byte sequence from index " ++ toString start)
  return none

def content (cfg : Cfg) (s i : J) (l : Loc) (k : String) : Option Node := do
  guard (cfg.draft == 7 || cfg.draft == 6)
  let enc := s.has "contentEncoding"
  let media := s.has "contentMediaType"
  guard (k == (if media then "contentMediaType" else "contentEncoding"))
  guard (!enc || (s.get "contentEncoding").asStr == "base64")
  guard (!media || (s.get "contentMediaType").asStr == "application/json")
  let kw := l.kw k
  let .str st := i | return leaf kw k
  let some bs := (if enc then decode64 st.toList else some st.toUTF8.data.toList) |
    return leaf kw "contentEncoding" [i.render ++ " is not compliant with \"base64\" content encoding"]
  if media && enc then
    if let some err := utf8Issue bs then return leaf kw "contentEncoding" [err]
  if media && !(JsV.Parse.parseBytes bs).isOk then
    return leaf kw "contentMediaType" [i.render ++ " is not compliant with \"application/json\" media type"]
  return leaf kw k

def applyK : JsV.Engine.Apply := fun cfg go s i l k marks =>
  if ["pattern","format"].contains k then JsV.Pattern.applyKey cfg s i l k
  else if ["contentEncoding","contentMediaType"].contains k then content cfg s i l k
  else if ["required","dependentRequired","additionalProperties","properties","patternProperties","propertyNames","items",
      "prefixItems","additionalItems","dependentSchemas","dependencies","contains","unevaluatedItems","unevaluatedProperties"].contains k then
    JsV.Container.applyKey cfg go s i l k marks
  else JsV.Scalar.applyKey cfg s i l k

def draftFor (s : J) : Option Nat := Id.run do
  let .str u := s.get "$schema" | return some 2020
  let n := (u.dropSuffix "#").toString.replace "https://" "http://"
  return ([4,6,7,2019,2020] : List Nat).find? fun d => (JsV.Meta.metaUri d).replace "https://" "http://" == n

def vocabIndex (d : Nat) : Table :=
  ((JsV.Meta.resources d).foldl (fun x (uri,j) => addDocument x d uri j) {}).docs
def stock : Table := ([4,6,7,2019,2020] : List Nat).flatMap vocabIndex
def metaNode (d : Nat) (schema : J) : Node :=
  JsV.Engine.evaluate applyK {draft := d, formats := d ≤ 7} stock (JsV.Meta.metaSchema d) schema (JsV.Meta.metaUri d)
def typeComplaint (j : J) (t : String) := j.render ++ " is not of type " ++ quote t
def badNames (v : J) : Option String := Id.run do
  if v.kind != "array" then return some (typeComplaint v "array")
  for a in v.elems do
    if a.kind != "string" then return some (typeComplaint a "string")
  return none

-- Referenced resources are compiled as schemas, not revalidated as instances
-- of the complete metaschema. Check the argument types used by each compiler.
def compileArg (d : Nat) (formats : Bool) (s : J) (k : String) (v : J) : Option String := Id.run do
  let expect := fun t => if v.kind != t then some (typeComplaint v t) else none
  if k == "type" then
    let tys := ["null","array","boolean","number","integer","object","string"]
    match v with
    | .str t => if !tys.contains t then return some "Unexpected type"
    | .arr xs =>
      for j in xs do
        if j.kind != "string" then return some (typeComplaint j "string")
        if !tys.contains j.asStr then
          return some (if xs.length == 1 then "Unexpected type" else
            j.render ++ " is not one of \"array\", \"boolean\" or 5 other candidates")
    | _ => return some (v.render ++ " is not of types \"array\", \"string\"")
  if k == "required" then return badNames v
  if ["minItems","maxItems","minProperties","maxProperties","minLength","maxLength"].contains k ||
      d ≥ 2019 && s.has "contains" && ["maxContains","minContains"].contains k then
    if !JsV.Scalar.integerValue v then return some (typeComplaint v "integer")
    if ["maxContains","minContains"].contains k && v.render.startsWith "-" && v.render != "-0" then
      return some (v.render ++ " is less than the minimum of 0")
  if ["pattern","$ref"].contains k || formats && k == "format" || (refKeys d).contains k then return expect "string"
  if ["minimum","maximum","multipleOf"].contains k ||
      d != 4 && ["exclusiveMinimum","exclusiveMaximum"].contains k then return expect "number"
  if ["allOf","anyOf","oneOf","enum"].contains k || k == "prefixItems" && d ≥ 2020 then return expect "array"
  if ["properties","patternProperties","dependencies"].contains k ||
      ["dependentRequired","dependentSchemas"].contains k && d ≥ 2019 then
    if v.kind != "object" then return expect "object"
    for (_,j) in v.members do
      if k == "dependentRequired" || k == "dependencies" && j.kind == "array" then
        if let some e := badNames j then return some e
  return none

def regexCheck (d : Nat) (formats : Bool) (docs : Table) : Nat → List String → String → J → Option String
  | 0, _, _, _ => none
  | n+1, seen, parent, s => Id.run do
    let base := schemaBase d parent s
    if !s.has "$ref" || d >= 2019 then
      for (k,v) in s.members do
        if let some e := compileArg d formats s k v then return some e
      if let .str pat := s.get "pattern" then
        if !JsV.Pattern.validPattern pat then return some (quote pat ++ " is not a \"regex\"")
      for (pat,v) in (s.get "patternProperties").members do
        if !JsV.Pattern.validPattern pat then return some (v.render ++ " is not a \"regex\"")
      for sub in childSchemas d s false do
        if let some e := regexCheck d formats docs n seen base sub then return some e
    for k in refKeys d do
      if let .str raw := s.get k then
        let r := refText k raw
        let tag := joinURI base r ++ "#" ++ (splitFirst r "#").2
        if !seen.contains tag then
          if let .ok t := target docs base r d then
            if let some e := regexCheck d formats docs n (tag::seen) t.base t.sch then return some e
    return none

end JsV.Validate
