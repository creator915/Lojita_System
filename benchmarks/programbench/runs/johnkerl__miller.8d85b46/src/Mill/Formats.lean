import Mill.Types
import Mill.Regex
import Mill.Table
import Mill.Json
import Mill.More
namespace Mill.Formats
open Mill.Types

def tableConfig (c : Cmd) : Cmd :=
  match c.name with
  | "asv" | "usv" | "tsvlite" =>
    let (fs,rs) := if c.name == "asv" then ("\x1f","\x1e") else if c.name == "usv" then ("␟","␞") else ("\t","\n")
    {c with name := "csvlite",opts := [("--ifs",fs),("--irs",rs),("--ofs",fs),("--ors",rs)] ++ c.opts}
  | _ => c
def splitComments (c : Cmd) (s : String) : String × String := Id.run do
  let mut leader := ""
  let mut pass := false
  for (k,v) in c.opts do
    if k.startsWith "--pass-comments" || k.startsWith "--skip-comments" then
      leader := if k.endsWith "-with" then v else "#"
      pass := k.startsWith "--pass"
  if leader.isEmpty then return (s,"")
  let (comments,lines) := (s.splitOn "\n").partition (·.startsWith leader)
  return (String.intercalate "\n" lines,if pass then String.join (comments.map (· ++ "\n")) else "")

def parseMd (s : String) : Result := Id.run do
  let mut head := []
  let mut rows := #[]
  let mut skip := false
  for line in s.splitOn "\n" do
    let t := line.trimAscii.toString
    if t == "" then head := []; continue
    if skip then skip := false; continue
    let parts := ((t.drop (if t.startsWith "|" then 1 else 0)).dropEnd (if t.endsWith "|" then 1 else 0)).toString.splitOn "|"
    let values := parts.map fun x => x.trimAscii.toString
    if head.isEmpty then head := values; skip := true
    else rows := rows.push {fs := head.zip (values.map infer)}
  return ok rows.toList
def parseBlocks (yaml : Bool) (s : String) : Result := Id.run do
  let mut fs : Fields := []
  let mut rows : Array Row := #[]
  for line in s.splitOn "\n" do
    if line.trimAscii.isEmpty || (yaml && (line.startsWith "---" || line.startsWith "- ")) then
      if !fs.isEmpty then rows := rows.push {fs}
      fs := []
    let t := (line.drop (if yaml && line.startsWith "- " then 2 else 0)).toString.trimAscii.toString
    if t == "" || (yaml && t.startsWith "#") then continue
    let k::vs := t.splitOn ":" | continue
    if vs.isEmpty then
      if let some (key,v) := fs.getLast? then fs := set fs key (str (v.s ++ "\n" ++ t))
    else
      let value := (String.intercalate ":" vs).trimAscii.toString
      let v := if yaml then (Mill.Json.parseValue value).toOption.getD (infer value) else infer value
      fs := set fs (if yaml then k.replace "\"" "" else k) v
  if !fs.isEmpty then rows := rows.push {fs}
  return ok rows.toList
def parse (c : Cmd) (s file : String) : Result := Id.run do
  let s := if c.has "--irs" then s else s.replace "\r\n" "\n"
  let (s,comments) := splitComments c s
  let mut c := tableConfig c
  let mut data := s
  for (opt,actual,delim) in [("--ifs-regex","--ifs","\x01"),("--ips-regex","--ips","\x02")] do
    let p := c.opt opt
    let p := match p with
      | "whitespace" => "[ \t]+"
      | "spaces" => " +"
      | "tabs" => "\t+"
      | _ => if c.has opt then p else ""
    if p != "" && ["dkvp","csvlite","nidx","pprint"].contains c.name then
      data := String.intercalate "\n" ((data.splitOn "\n").map (Mill.Regex.replace p delim · true))
      c := {c with opts := c.opts ++ [(actual,delim)]}
  let r : Result := match c.name with
    | "json" | "jsonl" => match Mill.Json.parse data with
      | .ok fs => ok (fs.map fun xs => {fs := xs})
      | .error err => {err,code := 1}
    | "markdown" => parseMd data
    | "dcf" | "yaml" => parseBlocks (c.name == "yaml") data
    | _ => Mill.Table.parse c data file
  return {r with out := comments}

def mdLine (ks : List String) := "| " ++ String.intercalate " | " ks ++ " |\n"
def markdown (rs : Rows) : String := Id.run do
  let mut prev := []
  let mut out := ""
  for r in rs do
    if prev != r.keys then
      if !prev.isEmpty then out := out ++ "\n"
      prev := r.keys
      out := out ++ mdLine prev ++ mdLine (prev.map fun _ => "---")
    out := out ++ mdLine (r.fs.map (fun p => p.2.s))
  return out
def yamlText (s : String) :=
  if s.isEmpty || ["null","~","y","n","on","off","yes","no","true","false"].contains s.toLower ||
    (infer s).numeric || (readFloat s).isSome || s.contains ": " || s.contains "\n" || s.startsWith "#" then Mill.Json.quote s else s
def yamlDoc (c : Cmd) (rs : Rows) : String :=
  let wrap := !c.has "--no-yarray"
  let doc := fun (r : Row) =>
    let fs := r.fs.mergeSort (fun a b => a.1 <= b.1)
    let lines := fs.map fun (k,v) => yamlText k ++ ": " ++
      (if v.k == "empty" then "null" else if v.k == "string" then yamlText v.s else Mill.Json.render v)
    (if wrap then "- " else "") ++ String.intercalate (if wrap then "\n  " else "\n") lines ++ "\n"
  String.intercalate (if wrap then "" else "---\n") (rs.map doc)
def isJson (s : String) := s == "json" || s == "jsonl"
def jsonDoc (c : Cmd) (rs : Rows) : String := Id.run do
  if rs.isEmpty then return ""
  let mut pretty := c.name == "json"
  let mut wrap := pretty
  if pretty then
    for (k,_) in c.opts do
      if k == "--jvstack" then pretty := true
      if k == "--no-jvstack" then pretty := false
      if k == "--jlistwrap" then wrap := true
      if k == "--no-jlistwrap" then wrap := false
  let parts := rs.map fun r =>
    let v := V.obj r.fs
    let v := if c.has "--jvquoteall" then Mill.Json.foldV (fun _ s => str s) V.arr V.obj v else v
    Mill.Json.render v pretty c
  return if wrap then "[\n" ++ String.intercalate ",\n" parts ++ "\n]\n" else String.intercalate "\n" parts ++ "\n"

def renderBlock (c : Cmd) (input : String) (rows : Rows) : Result := Id.run do
  let json := isJson c.name
  let flat := !json && !c.has "--no-auto-flatten"
  let unflat := c.name == "json" && !isJson input && !c.has "--no-auto-unflatten"
  let sep := c.opt "--flatsep" "."
  let fmt := c.opt "--ofmt"
  let rs := rows.map fun row =>
    let fs := if flat then Mill.Json.flatten row.fs sep else row.fs
    let fs := fs.map fun (k,v) =>
      let v := if !fmt.isEmpty && v.k == "float" then V.atom "float" (Mill.More.render fmt v true)
               else if !json && (v.k == "map" || v.k == "array") then str (Mill.Json.render v true) else v
      (k,v)
    {row with fs := if unflat then Mill.Json.unflatten fs sep else fs}
  match c.name with
  | "json" | "jsonl" => return {out := jsonDoc c rs}
  | "markdown" => return {out := markdown rs}
  | "yaml" => return {out := yamlDoc c rs}
  | "dcf" => return {out := String.join (rs.map fun r => String.join (r.fs.map fun (k,v) => k ++ ": " ++ v.s ++ "\n") ++ "\n")}
  | _ => return Mill.Table.render (tableConfig c) rs
def raw (r : Row) : Option String :=
  match r.fs with
  | [("",.atom "raw" s)] => some s
  | _ => none
def render (c : Cmd) (input : String) (rs : Rows) : Result := Id.run do
  if !rs.any (fun r => (raw r).isSome) then return renderBlock c input rs
  let mut buf := #[]
  let mut out := ""
  for r in rs do
    if let some s := raw r then
      out := out ++ (renderBlock c input buf.toList).out ++ s
      buf := #[]
    else buf := buf.push r
  let ans := renderBlock c input buf.toList
  return {ans with out := out ++ ans.out}
-- For streams which preserve order, reinsert comment lines between data lines.
def interleave (c : Cmd) (source result : String) : String := Id.run do
  let pre := c.opt "--pass-comments-with" "#"
  let mut out := ""
  let mut lines := result.splitOn "\n"
  let mut skip := c.has "skip-heading"
  for line in (source.splitOn "\n") do
    if line.startsWith pre then out := out ++ line ++ "\n"
    else if skip then skip := false
    else if !(lines.drop 1).isEmpty then
      out := out ++ lines.headD "" ++ "\n"
      lines := lines.drop 1
  return out ++ String.intercalate "\n" lines
end Mill.Formats
