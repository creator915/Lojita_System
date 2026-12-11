import JsV.Types
namespace JsV.Meta

open JsV.Types

private abbrev Fields := List (String × J)
private def obj (ps : Fields) := J.obj (sortPairs ps)
private def str := J.str
private def arr := J.arr
private def num (n : Nat) := J.num (toString n)
private def strings (xs : List String) := arr (xs.map str)
private def ty (t : String) := obj [("type", str t)]
private def refJ (u : String) := obj [("$ref", str u)]
private def anyJ (xs : List J) := obj [("anyOf", arr xs)]
private def unitObj := obj []
private def dObject := ty "object"
private def dString := ty "string"
private def dNumber := ty "number"
private def dBool := ty "boolean"
private def dFalse := obj [("type", str "boolean"), ("default", .bool false)]
private def schemaTypes := strings ["object", "boolean"]
private def typeNames := strings ["array","boolean","integer","null","number","object","string"]
private def formatString (fmt : String) := obj [("type", str "string"), ("format", str fmt)]
private def nonNegInt := obj [("type", str "integer"), ("minimum", num 0)]
private def mapVals (value : J) (extra : Fields := []) : J :=
  obj ([("type", str "object"), ("additionalProperties", value)] ++ extra)
private def schemaMap (value : J) := mapVals value [("default", unitObj)]
private def schemaArray (item : J) := obj [("type", str "array"), ("minItems", num 1), ("items", item)]
private def typeRule (simple : J) :=
  anyJ [simple, obj [("type", str "array"), ("items", simple), ("minItems", num 1), ("uniqueItems", .bool true)]]

/-- Canonical (fragmentless) retrieval URI. The legacy metas themselves use an empty fragment. -/
def metaUri (draft : Nat) : String :=
  match draft with
  | 4 => "http://json-schema.org/draft-04/schema"
  | 6 => "http://json-schema.org/draft-06/schema"
  | 7 => "http://json-schema.org/draft-07/schema"
  | 2019 => "https://json-schema.org/draft/2019-09/schema"
  | _ => "https://json-schema.org/draft/2020-12/schema"

private def drafts := [4,6,7,2019,2020]
private def withoutEmptyFragment (s : String) := (s.dropSuffix "#").toString

def unknownMetaError (u : String) := "Unknown meta-schema: '" ++ u ++
  "'. Custom meta-schemas must be registered in the registry before use"

/-- Retrieval request for a host with a custom meta-schema registry. A miss must not be
silently interpreted as the default dialect. Built-in metas require no retrieval. -/
def requestedMeta? (sch : J) : Option String := do
  let .str u ← sch.get? "$schema" | none
  if drafts.any (fun d => metaUri d == withoutEmptyFragment u) then none else some u

/-- A forced dialect supersedes the in-document indicator. Non-string indicators are
left for meta-validation rather than interpreted as URI strings. -/
def detect (sch : J) (forced : Option Nat) : Except String Nat :=
  match forced with
  | some d =>
    if drafts.contains d then .ok d else .error ("Unsupported draft: " ++ toString d)
  | none =>
    match sch.get? "$schema" with
    | some (.str u) =>
      match drafts.find? (fun d => metaUri d == withoutEmptyFragment u) with
      | some d => .ok d
      | none => .error (unknownMetaError u)
    | _ => .ok 2020

private def commonValidationProps (draft : Nat) (defs : String) : Fields :=
  let old := draft == 4
  let nn := refJ (defs ++ (if old then "positiveInteger" else "nonNegativeInteger"))
  let nn0 := refJ (defs ++ (if old then "positiveIntegerDefault0" else "nonNegativeIntegerDefault0"))
  let univ := if draft ≤ 6 then unitObj else J.bool true
  [("multipleOf", if old then obj [("type", str "number"), ("minimum", num 0), ("exclusiveMinimum", .bool true)]
                  else obj [("type", str "number"), ("exclusiveMinimum", num 0)]),
   ("maximum", dNumber), ("minimum", dNumber),
   ("exclusiveMaximum", if old then dFalse else dNumber),
   ("exclusiveMinimum", if old then dFalse else dNumber),
   ("maxLength", nn), ("minLength", nn0), ("pattern", formatString "regex"),
   ("maxItems", nn), ("minItems", nn0), ("uniqueItems", dFalse),
   ("maxProperties", nn), ("minProperties", nn0), ("required", refJ (defs ++ "stringArray")),
   ("enum", if draft ≤ 6 then ty "array" else obj [("type", str "array"), ("items", univ)]),
   ("type", typeRule (refJ (defs ++ "simpleTypes")))] ++
  (if old then [] else [("const", univ)])

private def validationDefs (draft : Nat) : Fields :=
  let old := draft == 4
  let modern := draft ≥ 2019
  let n := if old then "positiveInteger" else "nonNegativeInteger"
  let path := (if modern then "#/$defs/" else "#/definitions/") ++ n
  let nn0 := if modern then obj [("$ref", str path), ("default", num 0)]
             else obj [("allOf", arr [refJ path, obj [("default", num 0)]])]
  [(n, nonNegInt), (n ++ "Default0", nn0),
   ("simpleTypes", obj [("enum", typeNames)]),
   ("stringArray", obj ([("type", str "array"), ("items", dString), ("uniqueItems", .bool true)] ++
     (if old then [("minItems", num 1)] else [("default", arr [])])))]

private def legacyMeta (draft : Nat) : J :=
  let uri := str (metaUri draft ++ "#")
  let old := draft == 4
  let ref := refJ "#"
  let sa := refJ "#/definitions/schemaArray"
  let idKey := if old then "id" else "$id"
  let univ := if draft ≤ 6 then unitObj else J.bool true
  let additional := if old then obj [("anyOf", arr [dBool, ref]), ("default", unitObj)] else ref
  let defMap := schemaMap ref
  let patMap := if old then defMap else mapVals ref
    [("default", unitObj), ("propertyNames", obj [("format", str "regex")])]
  let props :=
    [(idKey, if old then dString else formatString "uri-reference"),
     ("$schema", if old then dString else formatString "uri"),
     ("title", dString), ("description", dString), ("default", univ), ("format", dString),
     ("additionalItems", additional), ("additionalProperties", additional),
     ("items", obj [("anyOf", arr [ref, sa]), ("default", univ)]),
     ("definitions", defMap), ("properties", defMap), ("patternProperties", patMap),
     ("dependencies", mapVals (anyJ [ref, refJ "#/definitions/stringArray"])),
     ("allOf", sa), ("anyOf", sa), ("oneOf", sa), ("not", ref)] ++
    commonValidationProps draft "#/definitions/" ++
    (if old then [] else [("$ref", formatString "uri-reference"),
      ("propertyNames", ref), ("contains", ref), ("examples", obj [("type", str "array"), ("items", univ)])]) ++
    (if draft != 7 then [] else [("$comment", dString), ("readOnly", dFalse), ("writeOnly", dFalse),
      ("contentEncoding", dString), ("contentMediaType", dString), ("if", ref), ("then", ref), ("else", ref)])
  obj ([(idKey, uri), ("$schema", uri),
        (if old then "description" else "title", str "Core schema meta-schema"),
        ("definitions", obj (("schemaArray", schemaArray ref) :: validationDefs draft)),
        ("type", if old then str "object" else schemaTypes),
        ("properties", obj props), ("default", univ)] ++
       (if old then [("dependencies", obj [("exclusiveMinimum", strings ["minimum"]),
         ("exclusiveMaximum", strings ["maximum"])])] else []))

private def baseUri (d : Nat) :=
  if d == 2019 then "https://json-schema.org/draft/2019-09/" else "https://json-schema.org/draft/2020-12/"
private def vocabNames (d : Nat) :=
  if d == 2019 then ["core","applicator","validation","meta-data","format","content"]
  else ["core","applicator","unevaluated","validation","meta-data","format-annotation","content"]
private def anchorField (d : Nat) : String × J :=
  if d == 2019 then ("$recursiveAnchor", .bool true) else ("$dynamicAnchor", str "meta")
private def recursive (d : Nat) :=
  if d == 2019 then obj [("$recursiveRef", str "#")] else obj [("$dynamicRef", str "#meta")]
private def idPattern := "^[^#]*#?$"
private def anchorPattern (d : Nat) :=
  if d == 2019 then "^[A-Za-z][-A-Za-z0-9.:_]*$" else "^[A-Za-z_][-A-Za-z0-9._]*$"
private def anchorStr (d : Nat) := obj [("type", str "string"), ("pattern", str (anchorPattern d))]

private def modernRoot (d : Nat) : J :=
  let ns := vocabNames d
  let r := recursive d
  let dep := [("type", str "object"), ("additionalProperties", anyJ [r, refJ "meta/validation#/$defs/stringArray"])]
  let deprecated : Fields := if d == 2019 then [] else [("deprecated", .bool true)]
  let deps := obj (([("$comment", str (if d == 2019 then
      "\"dependencies\" is no longer a keyword, but schema authors should avoid redefining it to facilitate a smooth transition to \"dependentSchemas\" and \"dependentRequired\""
    else "\"dependencies\" has been split and replaced by \"dependentSchemas\" and \"dependentRequired\" in order to serve their differing semantics."))] ++ dep) ++
    (if d == 2019 then [] else deprecated ++ [("default", unitObj)]))
  let defs := mapVals r ([("$comment", str (if d == 2019 then "While no longer an official keyword as it is replaced by $defs, this keyword is retained in the meta-schema to prevent incompatible extensions as it remains in common use." else "\"definitions\" has been replaced by \"$defs\"."))] ++ deprecated ++ [("default", unitObj)])
  let compat := if d == 2019 then [] else
    [("$recursiveAnchor", obj [("$comment", str "\"$recursiveAnchor\" has been replaced by \"$dynamicAnchor\"."),
       ("$ref", str "meta/core#/$defs/anchorString"), ("deprecated", .bool true)]),
     ("$recursiveRef", obj [("$comment", str "\"$recursiveRef\" has been replaced by \"$dynamicRef\"."),
       ("$ref", str "meta/core#/$defs/uriReferenceString"), ("deprecated", .bool true)])]
  obj ([("$schema", str (metaUri d)), ("$id", str (metaUri d)),
    ("$vocabulary", obj (ns.map fun k => (baseUri d ++ "vocab/" ++ k, .bool (k != "format")))),
    anchorField d, ("title", str "Core and Validation specifications meta-schema"),
    ("allOf", arr (ns.map fun k => refJ ("meta/" ++ k))),
    ("type", schemaTypes)] ++ (if d == 2019 then [] else
    [("$comment", str "This meta-schema also defines keywords that have appeared in previous drafts in order to prevent incompatible extensions as they remain in common use.")]) ++
    [("properties", obj ([("definitions", defs), ("dependencies", deps)] ++ compat))])

private def modernCore (d : Nat) : Fields × Fields :=
  let old := d == 2019
  let uri := if old then formatString "uri" else refJ "#/$defs/uriString"
  let ur := if old then formatString "uri-reference" else refJ "#/$defs/uriReferenceString"
  let a := if old then anchorStr d else refJ "#/$defs/anchorString"
  let idRule := obj (ur.members ++ [("$comment", str "Non-empty fragments not allowed."), ("pattern", str idPattern)])
  let p := [("$id", idRule), ("$schema", uri), ("$ref", ur), ("$anchor", a),
    ("$vocabulary", mapVals dBool [("propertyNames", uri)]), ("$comment", dString),
    ("$defs", if old then schemaMap (recursive d) else mapVals (recursive d))] ++
    (if old then [("$recursiveRef", ur), ("$recursiveAnchor", dFalse)]
     else [("$dynamicRef", ur), ("$dynamicAnchor", a)])
  (p, if old then [] else [("anchorString", anchorStr d), ("uriString", formatString "uri"),
     ("uriReferenceString", formatString "uri-reference")])

private def unevalProps (d : Nat) : Fields :=
  [("unevaluatedItems", recursive d), ("unevaluatedProperties", recursive d)]

private def modernApplicator (d : Nat) : Fields × Fields :=
  let r := recursive d
  let sa := refJ "#/$defs/schemaArray"
  let p := [("contains", r), ("additionalProperties", r), ("properties", schemaMap r),
    ("patternProperties", mapVals r [("propertyNames", obj [("format", str "regex")]), ("default", unitObj)]),
    ("dependentSchemas", if d == 2019 then mapVals r else schemaMap r), ("propertyNames", r), ("if", r), ("then", r), ("else", r),
    ("allOf", sa), ("anyOf", sa), ("oneOf", sa), ("not", r)] ++
    (if d == 2019 then [("additionalItems", r), ("items", anyJ [r, sa])] ++ unevalProps d
     else [("prefixItems", sa), ("items", r)])
  (p, [("schemaArray", schemaArray r)])

private def vocabParts (d : Nat) (key : String) : String × Fields × Fields :=
  match key with
  | "core" => ("Core vocabulary meta-schema", modernCore d)
  | "applicator" => ("Applicator vocabulary meta-schema", modernApplicator d)
  | "unevaluated" => ("Unevaluated applicator vocabulary meta-schema", unevalProps d, [])
  | "validation" =>
    ("Validation vocabulary meta-schema",
     commonValidationProps d "#/$defs/" ++
     [("minContains", obj [("$ref", str "#/$defs/nonNegativeInteger"), ("default", num 1)]),
      ("maxContains", refJ "#/$defs/nonNegativeInteger"),
      ("dependentRequired", mapVals (refJ "#/$defs/stringArray"))], validationDefs d)
  | "meta-data" => ("Meta-data vocabulary meta-schema",
    [("title", dString), ("description", dString), ("default", .bool true), ("deprecated", dFalse),
     ("readOnly", dFalse), ("writeOnly", dFalse), ("examples", obj [("type", str "array"), ("items", .bool true)])], [])
  | "content" => ("Content vocabulary meta-schema",
    [("contentEncoding", dString), ("contentMediaType", dString), ("contentSchema", recursive d)], [])
  | "format" => ("Format vocabulary meta-schema", [("format", dString)], [])
  | "format-assertion" => ("Format vocabulary meta-schema for assertion results", [("format", dString)], [])
  | _ => ("Format vocabulary meta-schema for annotation results", [("format", dString)], [])

private def vocabSchema (d : Nat) (k : String) : J :=
  let (title,p,defs) := vocabParts d k
  obj ([("$schema", str (metaUri d)), ("$id", str (baseUri d ++ "meta/" ++ k)),
    ("$vocabulary", obj [(baseUri d ++ "vocab/" ++ k, .bool true)]),
    anchorField d, ("title", str title), ("type", schemaTypes), ("properties", obj p)] ++
    (if defs.isEmpty then [] else [("$defs", obj defs)]))

/-- Meta-schema to apply to the schema document as an instance. -/
def metaSchema (draft : Nat) := if draft < 2019 then legacyMeta draft else modernRoot draft

/-- Local resources keyed by canonical retrieval URI. No network or file lookup is needed
to follow the references in the standard dialects' meta-schemas. -/
def resources (draft : Nat) : List (String × J) :=
  let ks := if draft < 2019 then [] else vocabNames draft ++ (if draft == 2019 then [] else ["format-assertion"])
  (metaUri draft, metaSchema draft) :: ks.map fun k => (baseUri draft ++ "meta/" ++ k, vocabSchema draft k)

end JsV.Meta
