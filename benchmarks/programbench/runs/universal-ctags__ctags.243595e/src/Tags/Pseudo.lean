import Tags.Types
import Tags.Registry
import Tags.Config
import Tags.Render
namespace Tags.Pseudo
open Tags.Types Tags.Registry Tags.Config Tags.Render

def row (c : Cfg) (key val desc : String) (lang := "") (kind := "") : List String := Id.run do
  if !c.ptags.any (fun a => col a 0 == key && col a 1 == "on") then return []
  if c.fmt == "json" then
    if ["TAG_FILE_FORMAT","TAG_OUTPUT_MODE"].contains key then return []
    let mut a := [kv "_type" "ptag",kv "name" key]
    if lang != "" then a := a ++ [kv "parserName" lang]
    if kind != "" then a := a ++ [kv "kindName" kind]
    a := a ++ [kv "path" val, kv "pattern" desc]
    return ["{" ++ String.intercalate ", " a ++ "}\n"]
  let name := "!_" ++ key ++ (if lang != "" then "!" ++ lang else "") ++ if kind != "" then "!" ++ kind else ""
  let msg := desc.replace "/" "\\/"
  return [name ++ "\t" ++ val ++ "\t/" ++ msg ++ "/" ++ (if c.field "E" then ";\"\textras:pseudo" else "") ++ "\n"]

def descriptions (c : Cfg) (l : String) : List String :=
  let lang := if l == "" then "NONE" else l
  let enabled := fun r => col r 2 == "yes" && col r 3 == lang && col r 1 != "NONE"
  let order := fun (s : String) (rs : Rows) => (rs.filter enabled).mergeSort fun a b =>
    (letters s).idxOf (col a 0) ≤ (letters s).idxOf (col b 0)
  (order "NFPCflntziamSZprExeTo" c.fields).flatMap (fun a => row c "TAG_FIELD_DESCRIPTION" (col a 1) (col a 8) l) ++
  (order "Ffgpqrs-z" c.extras).flatMap (fun a => row c "TAG_EXTRA_DESCRIPTION" (col a 1) (col a 6) l)

def common (c : Cfg) (cwd : String) : List String :=
  if !c.withPseudo || !["u-ctags","e-ctags","json"].contains c.fmt then [] else
  let format := c.opt "format" "2"
  let encoding := c.opt "output-encoding" (if c.has "input-encoding" then "UTF-8" else "")
  row c "JSON_OUTPUT_VERSION" "1.0" "in development" ++
  row c "TAG_FILE_FORMAT" format (if format == "2" then "extended format; --format=1 will not append ;\" to lines" else if format == "1" then "original ctags format" else "unknown format") ++
  row c "TAG_FILE_SORTED" (toString c.sort) "0=unsorted, 1=sorted, 2=foldcase" ++
  row c "TAG_PROGRAM_AUTHOR" "Universal Ctags Team" "" ++
  row c "TAG_PROGRAM_NAME" "Universal Ctags" "Derived from Exuberant Ctags" ++
  row c "TAG_PROGRAM_URL" "https://ctags.io/" "official site" ++
  row c "TAG_PROGRAM_VERSION" "6.2.0" "1cdb801" ++
  (if encoding == "" then [] else row c "TAG_FILE_ENCODING" encoding "") ++
  descriptions c "" ++
  row c "TAG_OUTPUT_MODE" c.fmt "u-ctags or e-ctags" ++
  row c "TAG_OUTPUT_FILESEP" "slash" "slash or backslash" ++
  row c "TAG_PATTERN_LENGTH_LIMIT" (c.opt "pattern-length-limit" "96") "0 for no limit" ++
  row c "TAG_PROC_CWD" (cwd ++ "/") "" ++
  row c "TAG_OUTPUT_EXCMD" c.excmd "number, pattern, mixed, or combineV2" ++
  row c "TAG_OUTPUT_VERSION" "1.1" "current.age"

def perLang (c : Cfg) (l : String) : List String :=
  if !c.withPseudo || !["u-ctags","e-ctags","json"].contains c.fmt then [] else
  let kinds := (c.kindOrder l).filter (col · 3 == "yes")
  let rs := c.roles.filter (fun a => col a 0 == l && col a 3 == "on")
  let ro := ["imported","namespace","indirectlyImported","foreigndecl","foreigncall","system","local"]
  kinds.flatMap (fun a => row c "TAG_KIND_DESCRIPTION" (col a 1 ++ "," ++ col a 2) (col a 8) l) ++
  descriptions c l ++
  kinds.flatMap (fun k =>
    let roles := (rs.filter (fun a => left (col a 1) "/" == col k 1)).mergeSort (fun a b => ro.idxOf (col a 2) ≤ ro.idxOf (col b 2))
    roles.flatMap (fun a => row c "TAG_ROLE_DESCRIPTION" (col a 2) (col a 5) l (col k 2))) ++
  row c "TAG_PARSER_VERSION" (langVersion l) "current.age" l ++
  c.opts.flatMap (fun (k,v) => if k == "_scopesep-" ++ l then row c "TAG_KIND_SEPARATOR" (left v ":") (right v ":") l else [])

end Tags.Pseudo
