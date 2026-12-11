import Std
import Ag.Types
import Ag.Yaml
import Ag.RenderBase
namespace Ag.RenderJson
open Ag.Types Ag.RenderBase

-- Keep the published field order; pretty match arrays have unindented object roots.
abbrev J := Bool → Nat → String

def hexDigit (n : Nat) := Char.ofNat (if n < 10 then n+48 else n-10+97)

def quoted (s : String) : String := Id.run do
  let mut acc := "\""
  for c in s.toList do
    acc := match c with
    | '"' => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\t' => acc ++ "\\t"
    | '\r' => acc ++ "\\r"
    | _ =>
      if c.toNat == 8 then acc ++ "\\b"
      else if c.toNat == 12 then acc ++ "\\f"
      else if c.toNat < 32 then ((acc ++ "\\u00").push (hexDigit (c.toNat / 16))).push (hexDigit (c.toNat % 16))
      else acc.push c
  return acc.push '"'

def str (s : String) : J := fun _ _ => quoted s
def num (n : Nat) : J := fun _ _ => toString n
def nul : J := fun _ _ => "null"

def container (l r : String) (parts : List J) : J := fun pretty ind =>
  if parts.isEmpty then l ++ r else
    let sep := if pretty then "\n" ++ spaces (ind+2) else ""
    let closeSep := if pretty then "\n" ++ spaces ind else ""
    l ++ sep ++ String.intercalate ("," ++ sep) (parts.map (fun x => x pretty (ind+2))) ++ closeSep ++ r

def arr := container "[" "]"

def obj (fields : List (String × J)) : J :=
  container "{" "}" <| fields.map fun (k,v) pretty ind =>
    quoted k ++ (if pretty then ": " else ":") ++ v pretty ind

def fromYaml : Nat → Ag.Yaml.Val → J
  | 0,_ => nul
  | _,.nil => nul
  | _,.str s => str s
  | _,.atom s => fun _ _ => if s.toLower == "true" || s.toLower == "false" then s.toLower else ((s.toInt?.map toString).getD s)
  | n+1,.arr vs => arr (vs.map (fromYaml n))
  | n+1,.obj vs => obj (vs.map (fun (k,v) => (k, fromYaml n v)))

def offsets (r : Span) := obj [("start", num r.lo), ("end", num r.hi)]
def point (s : Source) (off : Nat) := obj [("line", num (s.line off)), ("column", num (s.column off))]
def rangeJ (s : Source) (r : Span) :=
  obj [("byteOffset", offsets r), ("start", point s r.lo), ("end", point s r.hi)]
def nodeFields (s : Source) (r : Span) : List (String × J) :=
  [("text", str (s.view r)), ("range", rangeJ s r)]
def nodeJ (s : Source) (r : Span) := obj (nodeFields s r)
def labelJ (s : Source) (style : String) (r : Span) :=
  obj (nodeFields s r ++ [("style", str style)])

def matchJ (o : Opts) (d : Doc) (s : Source) (h : Hit) : J := Id.run do
  let r := h.span
  let w := if o.cmd == "scan" then s.window r 0 0 else s.window r (before o) (after o)
  let mut fields := nodeFields s r ++ [
    ("file", str (displayPath o d)), ("lines", str (s.view w)),
    ("charCount", obj [("leading", num (sub s w.lo r.lo).length), ("trailing", num (sub s r.hi w.hi).length)])]
  if let some v := h.replacement then
    fields := fields ++ [("replacement", str v), ("replacementOffsets", offsets h.editSpan)]
  fields := fields ++ [("language", str d.lang)]
  let multi := if !h.secondary.isEmpty && (lookup h.multi "secondary").isNone then
      h.multi ++ [("secondary", h.secondary)]
    else h.multi
  if !(h.single.isEmpty && multi.isEmpty && h.transformed.isEmpty) then
    let single := obj (h.single.map fun (k,v) => (k, nodeJ s v))
    let many := obj (multi.map fun (k,vs) => (k, arr (vs.map (nodeJ s))))
    let trans := obj (h.transformed.map fun (k,v) => (k, str v))
    fields := fields ++ [("metaVariables", obj [("single", single), ("multi", many), ("transformed", trans)])]
  if let some rule := h.ruleId then
    let marks := h.highlights.map (fun m => obj (nodeFields s m.span ++ m.message.toList.map (fun v => ("message",str v)) ++ [("style",str m.style)]))
    fields := fields ++ [("ruleId", str rule), ("severity", str h.severity), ("note", h.note.elim nul str),
                         ("message", str h.message)] ++ (if marks.isEmpty then [] else [("labels", arr marks)])
    if o.has "include-metadata" then
      if let some md := h.metadataValue then fields := fields ++ [("metadata",fromYaml 128 md)]
      else if !h.metadata.isEmpty then fields := fields ++ [("metadata",obj (h.metadata.map fun (k,v) => (k,str v)))]
  return obj fields

def json (o : Opts) (files : List Found) : String :=
  let style := o.get "json" "pretty"
  let pretty := style != "compact" && style != "stream"
  let objects := files.flatMap (fun f =>
    let s := source f.doc.src
    f.hits.map fun h => matchJ o f.doc s h pretty 0)
  if style == "stream" then String.join (objects.map (· ++ "\n"))
  else if objects.isEmpty then "[]\n"
  else if pretty then "[\n" ++ String.intercalate ",\n" objects ++ "\n]\n"
  else "[" ++ String.intercalate "," objects ++ "]\n"

def sarifResult (path : String) (s : Source) (h : Hit) : J := Id.run do
  let r := h.span
  let txt := fun t => obj [("text", str t)]
  let loc := obj [("uri", str path)]
  let general := [("byteLength", num (r.hi-r.lo)), ("byteOffset", num r.lo),
                  ("endColumn", num (s.column r.hi+1)), ("endLine", num (s.line r.hi+1))]
  let startFields := [("startColumn", num (s.column r.lo+1)), ("startLine", num (s.line r.lo+1))]
  let region := obj (general ++ [("snippet", txt (s.view r))] ++ startFields)
  let phys := obj [("physicalLocation", obj [("artifactLocation",loc), ("region", region)])]
  let level := if h.severity == "info" || h.severity == "hint" then "note" else h.severity
  let fields := [("level", str level), ("locations", arr [phys]), ("message", txt h.message), ("ruleId", str (h.ruleId.getD ""))]
  if let some v := h.replacement then
    let rep := obj [("deletedRegion", obj (general ++ startFields)), ("insertedContent", txt v)]
    let change := obj [("artifactLocation",loc), ("replacements", arr [rep])]
    let fix := obj [("artifactChanges", arr [change]), ("description", txt "Apply suggested fix")]
    return obj (("fixes", arr [fix]) :: fields)
  return obj fields

def sarif (o : Opts) (files : List Found) : String :=
  let results := arr <| files.flatMap fun f =>
    let s := source f.doc.src
    f.hits.map (sarifResult (displayPath o f.doc) s)
  let driver := obj [("name", str "ast-grep")]
  let run := obj [("results", results), ("tool", obj [("driver", driver)])]
  obj [("runs", arr [run]), ("version", str "0.42.1")] true 0 ++ "\n"

end Ag.RenderJson
