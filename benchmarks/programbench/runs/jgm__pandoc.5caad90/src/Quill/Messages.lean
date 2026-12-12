import Quill.Types
import Quill.Wire
namespace Quill.Messages
open Quill.Types Quill.Wire

def location (o : Opt) (n : Nat) :=
  let file := o.files.headD "-"
  (if file == "-" then "" else file ++ " ") ++ "line " ++ toString n ++ " column 1"

def positions (o : Opt) (s : String) (warnings : List String) : List String := Id.run do
  if warnings.isEmpty && !(s.contains "[^") then return []
  let ls := s.splitOn "\n"
  let mut out := []
  if o.ext "footnotes" then
    for line in ls, i in [:ls.length] do
      if line.startsWith "[^" && line.contains "]:" then
        let key := (splitOnce "]:" (drop 2 line)).1
        if key != "" && (s.splitOn ("[^" ++ key ++ "]")).length == 2 then
          out := ("[WARNING] Note with key '" ++ key ++ "' defined at " ++ location o (i+1) ++ " but not used.\n")::out
  let mut seen := []
  for w in warnings do
    if !w.startsWith "[WARNING] Duplicate" then
      out := w :: out
      continue
    let k := (w.splitOn "'")[1]?.getD ""
    let heading := w.contains "identifier"
    let note := w.contains "note reference"
    let needle := if heading then "#" ++ k else (if note then "[^" else "[") ++ k ++ "]:"
    let mut n := 1
    let mut hits := 0
    for l in ls, i in [:ls.length] do
      if l.contains needle then
        n := i+1
        hits := hits+1
        if hits >= seen.count w + 2 then break
    seen := w::seen
    if heading then
      let rest := (ls.drop n).dropWhile (trim · == "")
      n := if rest.isEmpty then max (ls.length+1) (n+3) else ls.length - rest.length + 1
    let msg := if !heading && !note then (trim w).replace ("'" ++ k ++ "'") ("'[" ++ k ++ "]'") else trim w
    out := (msg ++ " at " ++ location o n ++ "\n")::out
  return out.reverse

def entry (s : String) : Option String := Id.run do
  let mut typ := ""
  let mut attrs : KV := []
  let pretty := (trim (splitOnce "\nFailing because" s).1).replace "\n  " "\n"
  if pretty.startsWith "Could not deduce format" then
    typ := "CouldNotDeduceFormat"
    let (ext,fmt) := splitOnce "\nDefaulting to " (splitOnce "file extension " pretty).2
    let vals := String.intercalate ",\n            " ((ext.splitOn " or ").map quote)
    attrs := [("extensions","[\n            " ++ vals ++ "\n        ]"),("format",quote fmt)]
  else if pretty.startsWith "Could not convert TeX math " then
    typ := "CouldNotConvertTeXMath"
    attrs := [("contents",quote (splitOnce ", rendering as TeX" (drop 27 pretty)).1),("message","\"\"")]
  else if pretty.startsWith "Citeproc: " then
    typ := "CiteprocWarning"
    attrs := [("message",quote (drop 10 pretty))]
  else if pretty.startsWith "Duplicate" || pretty.startsWith "Note with key" then
    let note := pretty.startsWith "Note with key"
    typ := if note then "NoteDefinedButNotUsed" else if pretty.contains "identifier" then "DuplicateIdentifier"
      else if pretty.contains "link" then "DuplicateLinkReference" else "DuplicateNoteReference"
    let v := quote ((pretty.splitOn "'")[1]?.getD "")
    let loc := (splitOnce " at " pretty).2
    let (src,num) := splitOnce "line " loc
    attrs := [("source", quote (trim src)),("line",(words num).headD "1"),("column","1")]
    attrs := if note then attrs ++ [("key",v)] else ("contents",v)::attrs
  else return none
  let kvs := [("type",quote typ),("verbosity","\"WARNING\"")] ++ attrs ++ [("pretty",quote pretty)]
  return some ("    {\n" ++ String.intercalate ",\n" (kvs.map fun (k,v) => "        " ++ quote k ++ ": " ++ v) ++ "\n    }")

def logJson (s : String) : String :=
  let xs := ((s.splitOn "[WARNING] ").drop 1).filterMap entry
  if xs.isEmpty then "[]" else "[\n" ++ String.intercalate ",\n" xs ++ "\n]"

end Quill.Messages
