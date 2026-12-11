import JsV.Types
namespace JsV.Reference
open JsV.Types

def splitFirst (s sep : String) : String × String :=
  match s.splitOn sep with
  | [] => ("","")
  | a::xs => (a,String.intercalate sep xs)

def docPart (s : String) := (splitFirst s "#").1

def normPath (s : String) : String := Id.run do
  let abs := s.startsWith "/"
  let segs := (s.splitOn "/").drop (if abs then 1 else 0)
  let mut acc := []
  for k in segs do
    if k == ".." then acc := acc.drop 1
    else if k != "." then acc := k :: acc
  if s.endsWith "/." || s.endsWith "/.." then acc := "" :: acc
  return (if abs then "/" else "") ++ String.intercalate "/" acc.reverse

def uriParts (s : String) : String × String :=
  let (before,q) := splitFirst s "?"
  let suffix := if s.contains '?' then "?" ++ q else ""
  match before.splitOn "://" with
  | scheme :: h :: hs =>
    let (host,p) := splitFirst (String.intercalate "://" (h::hs)) "/"
    (scheme ++ "://" ++ host,"/" ++ p ++ suffix)
  | _ => ("",s)
def hasScheme (s : String) : Bool :=
  let (scheme,_) := splitFirst s ":"
  s.contains ':' && (scheme.toList.head?.any Char.isAlpha) &&
    scheme.toList.all (fun c => c.isAlphanum || ['+', '-', '.'].contains c)
def hexVal (c : Char) : Option Nat :=
  let n := c.toNat
  if c.isDigit then some (n-48) else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then some (c.toLower.toNat-87) else none

def normOctets : List Char → List Char
  | '%'::a::b::rest =>
    let tail := normOctets rest
    match hexVal a, hexVal b with
    | some h, some l =>
      let c := Char.ofNat (16*h+l)
      if c.isAlphanum || ['-','.','_','~'].contains c then c :: tail
      else '%'::a.toUpper::b.toUpper::tail
    | _,_ => '%'::a::b::tail
  | c::rest => c :: normOctets rest
  | [] => []
def normPercent (s : String) := String.ofList (normOctets s.toList)
def normAuth (scheme auth : String) : String := Id.run do
  let (user, hp) := if auth.contains '@' then
      let (u,h) := splitFirst auth "@"; (u ++ "@",h)
    else ("",auth)
  let hp := hp.toLower
  let terms := hp.splitOn ":"
  let port := terms.getLast?.getD ""
  if terms.length > 1 && (port.isEmpty || scheme == "http" && port.toNat? == some 80 ||
      scheme == "https" && port.toNat? == some 443) then
    return user ++ String.intercalate ":" terms.dropLast
  return user ++ hp

def normAbsolute (r : String) : String :=
  let t := normPercent (docPart r)
  let (sc,after) := splitFirst t ":"
  let scheme := sc.toLower
  let (p,q) := splitFirst after "?"
  let suffix := if after.contains '?' then "?" ++ q else ""
  if p.startsWith "//" then
    let hp := (p.drop 2).toString
    let (auth,tail) := splitFirst hp "/"
    scheme ++ "://" ++ normAuth scheme auth ++ (if hp.contains '/' then normPath ("/" ++ tail) else "") ++ suffix
  else scheme ++ ":" ++ (if p.startsWith "/" then normPath p else p) ++ suffix

def joinURI (base r : String) : String :=
  if hasScheme r then normAbsolute r else
  let (origin,bp) := uriParts (docPart base)
  let refPath := normPercent (docPart r)
  let (rp,q) := splitFirst refPath "?"
  let bp := (splitFirst bp "?").1
  if refPath.isEmpty then docPart base
  else if refPath.startsWith "//" then normAbsolute ((splitFirst origin ":").1 ++ ":" ++ refPath)
  else origin ++ normPath (if rp.isEmpty then bp else if rp.startsWith "/" then rp else
      String.intercalate "/" ((bp.splitOn "/").dropLast ++ [rp])) ++
    (if refPath.contains '?' then "?" ++ q else "")

def fileUriPath (uri : String) :=
  let rest := (splitFirst ((uri.drop 5).toString) "?").1
  if rest.startsWith "//" then
    let hp := (rest.drop 2).toString
    if hp.contains '/' then "/" ++ (splitFirst hp "/").2 else ""
  else rest

def digitHex (c : UInt8) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then some (n-48) else if 65 ≤ n && n ≤ 70 then some (n-55)
  else if 97 ≤ n && n ≤ 102 then some (n-87) else none

def decodePct : List UInt8 → List UInt8
  | 37::a::b::xs =>
      match digitHex a, digitHex b with
      | some u, some v => UInt8.ofNat (u*16+v) :: decodePct xs
      | _, _ => 37 :: decodePct (a::b::xs)
  | x::xs => x :: decodePct xs
  | [] => []
def unpct (s : String) := (String.fromUTF8? (decodePct s.toUTF8.data.toList).toByteArray).getD s
def pathURI (cwd path : String) : String :=
  let p := normPath (if path.startsWith "/" then path else cwd ++ "/" ++ path)
  "file://" ++ String.join (p.toUTF8.data.toList.map fun x =>
    let c := Char.ofNat x.toNat
    if c.isAlphanum || "-._~/!-._~/!$&'()*+,;=:@'()*+,;=:@[]|^".toList.contains c then String.singleton c
    else "%" ++ String.ofList [(hexDigit (x.toNat / 16)).toUpper,(hexDigit (x.toNat % 16)).toUpper])
def badUri (s : String) : Option String := Id.run do
  let mut frag := false
  let bs := s.toUTF8.data.toList
  let lead := String.ofList (s.toList.takeWhile (fun c => !['/','?','#'].contains c))
  let scheme := (splitFirst s ":").1
  let invalid := fun (i : Nat) => some ("Invalid URI reference '" ++ s ++ "': unexpected character at index " ++ toString i)
  if lead.contains ':' && !hasScheme s then
    return invalid (if scheme.toList.head?.any (fun c => c == '%') then scheme.length else 0)
  let start := if s.startsWith "//" then 2 else if s.startsWith (scheme ++ "://") then scheme.length+3 else bs.length
  let auth := (bs.drop start).takeWhile (fun b => ![47,63,35].contains b)
  let host := if auth.contains 64 then ((auth.dropWhile (· != 64)).drop 1) else auth
  let hostBase := start+auth.length-host.length
  let after := if host.head? == some 91 then (host.dropWhile (· != 93)).drop 1 else host.dropWhile (· != 58)
  let port := after.drop 1
  let mut sawUser := false
  for (a,i) in bs.zipIdx do
    if start ≤ i && i < start+auth.length && a == 64 then
      if sawUser then return invalid i
      sawUser := true
    if i ≥ hostBase+host.length-port.length && i < start+auth.length && !(48 ≤ a && a ≤ 57) then return invalid i
    if [91,93].contains a && !(host.head? == some 91 && hostBase ≤ i && i < start+auth.length) then return invalid i
    if a == 37 && !(digitHex (bs[i+1]?.getD 0)).isSome || a == 37 && !(digitHex (bs[i+2]?.getD 0)).isSome then
      return some ("Invalid URI reference '" ++ s ++ "': invalid percent-encoded octet at index " ++ toString i)
    if a < 33 || a >= 127 || a == 35 && frag || [34,60,62,92,94,96,123,124,125].contains a then
      return some ("Invalid URI reference '" ++ s ++ "': unexpected character at index " ++ toString i)
    if a == 35 then frag := true
  return none

def embeddedDraft (s : J) : Option Nat := do
  let .str u := s.get "$schema" | none
  let p := (u.dropSuffix "#").toString.replace "https://" "http://"
  match p with
  | "http://json-schema.org/draft-04/schema" => some 4
  | "http://json-schema.org/draft-06/schema" => some 6
  | "http://json-schema.org/draft-07/schema" => some 7
  | "http://json-schema.org/draft/2019-09/schema" => some 2019
  | "http://json-schema.org/draft/2020-12/schema" => some 2020
  | _ => none

def idKey (d : Nat) := if d == 4 then "id" else "$id"
def schemaBase (d : Nat) (base : String) (s : J) :=
  match s.get (idKey d) with
  | .str id => joinURI base id
  | _ => base
def childSchemas (draft : Nat) (s : J) (defs := true) : List J := Id.run do
  let mut a : List J := []
  for (k,v) in s.members do
    if ["properties","patternProperties"].contains k || (draft >= 2019 && k == "dependentSchemas") ||
        (defs && (k == "definitions" || k == "$defs" && draft >= 2019)) then
      a := a ++ v.members.map Prod.snd
    else if k == "dependencies" then a := a ++ ((v.members.map Prod.snd).filter (fun j => j.kind != "array"))
    else if ["allOf","anyOf","oneOf"].contains k || (k == "prefixItems" && draft ≥ 2020) ||
         (k == "items" && v.kind == "array") then a := a ++ v.elems
    else if ["not","items","additionalProperties"].contains k ||
        (draft < 2020 && k == "additionalItems" && (defs || (s.get "items").kind == "array")) ||
        (draft >= 6 && ["contains","propertyNames"].contains k) ||
        (draft >= 7 && ["if","then","else"].contains k && (defs || s.has "if" && (s.has "then" || s.has "else"))) ||
        (draft >= 2019 && (["unevaluatedProperties","unevaluatedItems"].contains k || k == "contentSchema" && defs)) then
      if defs || !["items","propertyNames"].contains k || ["boolean","object"].contains v.kind then a := a ++ [v]
  return a
abbrev Table := List (String × J)
def parentKey (uri : String) := "\nparent:" ++ uri
def parentAt (docs : Table) (uri fallback : String) : String :=
  match docs.lookup (parentKey uri) with
  | some (.str p) => p
  | _ => fallback
structure Index where
  docs : Table := []
  refs : List String := []
  issue : Option String := none
  deriving Inhabited

def refKeys (draft : Nat) := ["$ref"] ++ (if draft == 2019 then ["$recursiveRef"] else if draft == 2020 then ["$dynamicRef"] else [])
-- A recursive reference always starts by looking up the current
-- resource, unlike a dynamic reference with a statically selected anchor.
def refText (k raw : String) := if k == "$recursiveRef" then "#" else raw

def resolveIssue (base ref : String) : Option String := Id.run do
  if let some e := badUri ref then return some e
  if hasScheme base && !hasScheme ref && !(docPart ref).isEmpty then
    let path := (splitFirst (splitFirst base ":").2 "?").1
    if !path.isEmpty && !path.startsWith "/" then
      return some ("Failed to resolve '" ++ ref ++ "' against '" ++ base ++ "': when base has a rootless path and no authority, reference should either have scheme, be empty or start with '#'")
  return none

def indexGo (d : Nat) : Nat → String → J → Index → Index
  | 0, _, _, x => x
  | n+1, parent, sch, x => Id.run do
    let mut r := x
    let base := schemaBase d parent sch
    if let .str id := sch.get (idKey d) then
      let frag := (splitFirst id "#").2
      let name := base ++ (if frag.isEmpty then "" else "#" ++ frag)
      r := {r with docs := (name,sch)::(parentKey name,.str parent)::r.docs, issue := r.issue <|> resolveIssue parent id}
    for k in ["$anchor","$dynamicAnchor"] do
      if let .str a := sch.get k then
        let name := base ++ "#" ++ a
        r := {r with docs := (name,sch)::(parentKey name,.str parent)::r.docs}
    for k in refKeys d do
      if let .str raw := sch.get k then
        let ref := refText k raw
        let uri := joinURI base ref
        r := {r with refs := if r.refs.contains uri then r.refs else r.refs ++ [uri], issue := r.issue <|> resolveIssue base ref}
    for j in childSchemas d sch do
      r := indexGo d n base j r
    return r
def addDocument (x : Index) (d : Nat) (uri : String) (j : J) : Index :=
  indexGo d 512 uri j { x with docs := (uri,j)::x.docs }

def atScopedPointer (j : J) (p raw : String) (draft : Nat) (start : String) : Except String (J × String) := do
  let mut base := start
  let mut d := draft
  let mut isSchema := true
  let mut isMap := false
  let mut first := true
  let mut v := j
  for seg in (p.splitOn "/").drop 1 do
    let k := (seg.replace "~1" "/").replace "~0" "~"
    if isSchema then
      d := (embeddedDraft v).getD d
      if !first then base := schemaBase d base v
    first := false
    let entersMap := isSchema && (["$defs","definitions","properties","patternProperties","dependentSchemas","dependencies","allOf","anyOf","oneOf","prefixItems"].contains k || k == "items" && (v.get k).kind == "array")
    isSchema := isMap || isSchema && ["items","not","if","then","else","contains","propertyNames","additionalProperties","additionalItems","unevaluatedProperties","unevaluatedItems","contentSchema"].contains k && !entersMap
    isMap := entersMap
    let next ← match v with
      | .arr xs =>
        match k.toNat? with
        | none => throw ("Failed to parse array index '" ++ k ++ "' in pointer '" ++ raw ++ "'")
        | some i => pure xs[i]?
      | _ => pure (v.get? k)
    match next with
    | some a => v := a
    | none => throw ("Pointer '" ++ raw ++ "' does not exist")
  return (v,base)
structure Target where
  sch : J
  base : String
  ptr : String

-- A retrieved document may also have a canonical identifier. The
-- registry indexes both names, but the initial traversal stays relative to
-- the name used to look up the resource (not a second application of its id).
def withoutId (d : Nat) (s : J) : J :=
  if s.has (idKey d) then .obj (s.members.filter (fun p => p.1 != idKey d)) else s

def target (docs : Table) (base ref : String) (d := 2020) : Except String Target := do
  let uri := joinURI base ref
  let frag := normPercent (splitFirst ref "#").2
  let some root := docs.lookup uri |
    throw ("Resource '" ++ uri ++ "' is not present in a registry and retrieving it failed: Retrieving external resources is not supported once the registry is populated")
  let parent := parentAt docs uri uri
  let canonical := schemaBase d parent root
  if frag.isEmpty then
    if canonical == uri then return ⟨root, parent, ""⟩
    return ⟨withoutId d root, uri, ""⟩
  if frag.startsWith "/" then
    let (sch,p) ← atScopedPointer root (unpct frag) (splitFirst ref "#").2 d uri
    return ⟨sch, p, frag⟩
  let name := uri ++ "#" ++ frag
  if let some a := docs.lookup name then return ⟨a,parentAt docs name uri,""⟩
  if canonical != uri then
    if let some a := docs.lookup (canonical ++ "#" ++ frag) then
      return ⟨withoutId d a,uri,""⟩
  if frag.contains '/' then throw ("Anchor '" ++ frag ++ "' is invalid")
  throw ("Anchor '" ++ frag ++ "' does not exist")

def checkRefsGo (d : Nat) (docs : Table) : Nat → List String → String → J → Option String
  | 0, _, _, _ => none
  | n+1, seen, parent, s => Id.run do
    let base := schemaBase d parent s
    if !(["boolean","object"].contains s.kind) then return some (s.render ++ " is not of types \"boolean\", \"object\"")
    for k in refKeys d do
      if let .str raw := s.get k then
        let r := refText k raw
        let abs := joinURI base r ++ "#" ++ (splitFirst r "#").2
        if !seen.contains abs then
          match target docs base r d with
          | .error e => return some e
          | .ok t =>
            if let some e := checkRefsGo d docs n (abs::seen) t.base t.sch then return some e
    if !(s.has "$ref" && d < 2019) then
      for j in childSchemas d s false do
        if let some e := checkRefsGo d docs n seen base j then return some e
    return none

end JsV.Reference
