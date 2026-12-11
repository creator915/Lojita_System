import Mill.Types
import Mill.Regex
import Mill.Manual
import Mill.Help
import Mill.Cli
import Mill.Table
import Mill.Json
import Mill.More
import Mill.Formats
import Mill.Basic
import Mill.Stats
import Mill.Dsl
import Mill.Aux
import Mill.Inflate
namespace Mill.Engine
open Mill.Types Mill.Cli

abbrev Sources := List (String × Option String)
structure Answer where
  res : Result := {}
  writes : Opts := []
  binary : Bool := false
  deriving Inhabited
def readSource (db : Sources) (f : String) : Option String := (db.lookup f).join
def missing (file : String) := failMsg ("open " ++ file ++ ": no such file or directory")
def noInput (p : Plan) := p.input.has "-n" || p.input.has "--igen" || (p.cmds.head?.any (·.name == "seqgen"))
def mainFiles (p : Plan) : List String :=
  if noInput p then [] else if p.files.isEmpty && !p.input.has "--files" then [""] else p.files
def paths (p : Plan) : List String :=
  mainFiles p ++ p.cmds.flatMap (fun c => match c.name with
    | "put" | "filter" => (c.opts.filter (·.1 == "-f")).map Prod.snd
    | "join" => [c.opt "-f"]
    | "template" => if c.has "-t" then [c.opt "-t"] else []
    | "tee" => if c.has "-a" then c.args else []
    | _ => []) ++ ((p.input.opts.filter (·.1 == "--load")).map Prod.snd)
def describe (r : Row) := "NR=" ++ toString r.nr ++ " FNR=" ++ toString r.fnr ++ " FILENAME=" ++ r.file

def readRows (p : Plan) (db : Sources) : Result := Id.run do
  let c := p.input
  if c.has "--igen" then
    let g : Cmd := {name := "seqgen",opts := [("-f",c.opt "--gen-field-name" "i"),
      ("--start",c.opt "--gen-start" "1"),("--stop",c.opt "--gen-stop" "100"),("--step",c.opt "--gen-step" "1")]}
    let a := Mill.Basic.run g []
    return {a with rows := a.rows.map fun r => {r with file := "(gen-pseudo-reader)"}}
  let mut nr := 0
  let mut rows := #[]
  let mut out := ""
  let mut err := ""
  let mut code := 0
  let every := c.num "--nr-progress-mod"
  for (f,i) in (mainFiles p).zipIdx do
    let file := if f.isEmpty then "(stdin)" else f
    let some data := readSource db f | return {missing file with rows := rows.toList,out}
    let zipped := c.has "--gzin" || f.endsWith ".gz" || f.endsWith ".gzip"
    let decoded := if zipped || c.has "--zin" then Mill.Inflate.unpack zipped data else Except.ok data
    let r := match decoded with
      | .error e => failMsg e
      | .ok s => Mill.Formats.parse c s file
    out := out ++ r.out
    for (row,index) in r.rows.zipIdx do
      nr := nr+1
      let row := {row with file,nr,fnr := index+1,filenum := i+1}
      if every != 0 && nr % every == 0 then err := err ++ describe row ++ "\n"
      rows := rows.push row
    if r.code != 0 then
      code := r.code
      err := err ++ r.err
      break
  return {rows := rows.toList,out,err,code}

def processDsl (p : Plan) (db : Sources) (c : Cmd) (rs : Rows) : Result := Id.run do
  let mut opts := []
  for (k,v) in (p.input.opts.filter (·.1 == "--load")) ++ c.opts do
    if k == "-f" || k == "--load" then
      let some s := readSource db v | return fail ("mlr " ++ c.name ++ ": cannot load DSL expression from file " ++ Mill.Help.quote v ++ ": stat " ++ v ++ ": no such file or directory\n")
      opts := ("-e",s)::opts
    else opts := (k,v)::opts
  let defaults := fun (fmt : String) => if fmt == "tsv" || fmt == "tsvlite" then "\t"
    else if fmt == "nidx" || fmt == "pprint" then " " else ","
  let ctx := [("--ifs",defaults p.input.name),("--ofs",defaults p.output.name)] ++
    p.input.opts.filter (fun (k,_) => k.startsWith "ENV:" || ["--ifs","--ofs","--ips","--ops","--irs","--ors","--flatsep"].contains k)
  let ctx := if p.input.has "-x" then ("exit-on-error","")::ctx else ctx
  return Mill.Dsl.run {c with opts := ctx ++ opts.reverse} rs

def joinKey (ks : List String) (r : Row) : Option (List String) := do
  let mut vs := []
  for k in ks do
    let v ← r.fs.lookup k
    vs := v.s::vs
  return vs
def joinRows (p : Plan) (db : Sources) (c : Cmd) (rs : Rows) : Result := Id.run do
  let j := c.list "-j"
  let l := if c.has "-l" then c.list "-l" else j
  let r := if c.has "-r" then c.list "-r" else j
  if j.length != l.length || j.length != r.length then return errV "join" "left, right, and output field lists must have same length"
  if c.has "--np" && !c.has "--ul" && !c.has "--ur" then return errV "join" "all emit flags are unset; no output is possible"
  let f := c.opt "-f"
  let left := (Mill.Formats.parse (resolve (p.input.opts ++ c.opts) true) ((readSource db f).getD "") f).rows
  let mut idx : Std.HashMap (List String) Rows := {}
  let keep := c.has "--lk" || c.has "--left-keep-field-names"
  let wanted := c.list "--lk" ++ c.list "--left-keep-field-names"
  for row in left.reverse do
    if let some k := joinKey l row then idx := idx.insert k (row::idx.getD k [])
  let mut seen : Std.HashMap (List String) Bool := {}
  let mut result := #[]
  for row in rs do
    let key := joinKey r row
    let bag := key.map (fun k => idx.getD k []) |>.getD []
    if bag.isEmpty then
      if c.has "--ur" then result := result.push row
    else
      seen := seen.insert (key.getD []) true
      if c.has "--np" then continue
      for a in bag do
        let mut fs := j.zip (l.map a.get)
        for (k,v) in a.fs do
          if !l.contains k && (!keep || wanted.contains k) then fs := set fs (c.opt "--lp" ++ k) v
        for (k,v) in row.fs do
          if !r.contains k then fs := set fs (c.opt "--rp" ++ k) v
        result := result.push {row with fs}
  if c.has "--ul" then
    for row in left do
      if !(joinKey l row).any seen.contains then result := result.push row
  return ok result.toList

def template (db : Sources) (c : Cmd) (rs : Rows) : Result := Id.run do
  let mut ks := c.list "-f"
  if c.has "-t" then
    let f := c.opt "-t"
    let some s := readSource db f | return missing f
    ks := csvList ((s.splitOn "\n").headD "")
  let fill := str (c.opt "--fill-with")
  return ok (rs.map fun r => {r with fs := ks.map fun k => (k,(r.fs.lookup k).getD fill)})
def survival (c : Cmd) (rs : Rows) : Result := Id.run do
  let dur := c.opt "-d"
  let stat := c.opt "-s"
  if !c.has "-s" then return fail "mlr surv: -s option is required\n"
  let mut risk := rs.length
  let mut prob : Float := 1
  let mut out := #[]
  let mut count := 0
  let mut events := 0
  let mut prev := absent
  for r in (rs.mergeSort (fun a b => (a.get dur).f <= (b.get dur).f)) ++ [({} : Row)] do
    let x := r.get dur
    if x.s != prev.s then
      if events > 0 then
        prob := prob * (1 - nf events / nf risk)
        out := out.push {fs := [("time",prev),("survival",floatV prob)]}
      risk := risk-count
      count := 0
      events := 0
    if (r.get stat).s == "1" then events := events+1
    count := count+1
    prev := x
  return ok out.toList
def randomize (c : Cmd) (rs : Rows) (seed : Nat) : Rows := Id.run do
  if rs.isEmpty then return []
  let mut arr := rs.toArray
  let mut state := seed.toUInt64
  let mut out := #[]
  for i in [:if c.name == "bootstrap" then c.num "-n" arr.size else arr.size] do
    state := state * 6364136223846793005 + 1442695040888963407
    let u := (state >>> 32).toNat
    if c.name == "bootstrap" then out := out.push (arr[u%arr.size]?.getD {})
    else
      let j := i + u%(arr.size-i)
      if let some x := arr[i]? then
        if let some y := arr[j]? then arr := (arr.setIfInBounds i y).setIfInBounds j x
  return if c.name == "bootstrap" then out.toList else if c.name == "sample" then arr.toList.take (c.num "-k") else arr.toList

def dispatch (p : Plan) (db : Sources) (c : Cmd) (rs : Rows) : Result :=
  match c.name with
  | "check" => ok []
  | "join" => joinRows p db c rs
  | "template" => template db c rs
  | "surv" => survival c rs
  | "bootstrap" | "shuffle" | "sample" => ok (randomize c rs (p.input.num "--seed" 17))
  | "put" | "filter" => processDsl p db c rs
  | "stats1" | "stats2" | "fraction" | "step" | "summary" | "merge-fields" | "top" |
    "least-frequent" | "most-frequent" | "histogram" => Mill.Stats.run c rs
  | "json-parse" | "json-stringify" | "flatten" | "unflatten" =>
    Mill.Json.run {c with opts := ("--flatsep",p.input.opt "--flatsep" ".")::c.opts} rs
  | "altkv" | "bar" | "case" | "clean-whitespace" | "unspace" | "format-values" |
    "sub" | "ssub" | "gsub" | "reshape" | "nest" | "sec2gmt" | "sec2gmtdate" |
    "utf8-to-latin1" | "latin1-to-utf8" => Mill.More.run c rs
  | _ => Mill.Basic.run c rs

def splitFiles (p : Plan) (db : Sources) (c : Cmd) (rs : Rows) : Answer := Id.run do
  let cfg := resolve (p.output.opts ++ c.opts) false
  let mut groups : Std.HashMap String (Array Row) := {}
  if c.name == "tee" then
    if c.args.isEmpty then return {res := errV "tee" "filename or command required"}
    if !c.has "-p" then groups := groups.insert (c.args.headD "") rs.toArray
  else
    if !(c.has "-g" || c.has "-n" || c.has "-m") then return {res := errV "split" "-n, -g, or -s is required"}
    let sep := c.opt "-j" "_"
    let folder := if c.has "--folder" then c.opt "--folder" ++ "/" else ""
    for (r,i) in rs.zipIdx do
      let tag := if c.has "-g" then String.intercalate sep ((c.list "-g").map fun k => (r.get k).s)
        else if c.has "-n" then toString (i / c.num "-n" + 1) else toString (i % c.num "-m" + 1)
      let tag := if c.has "-e" then tag else (tag.replace "/" "%2F").replace " " "+"
      let f := folder ++ c.opt "--prefix" "split" ++ sep ++ tag ++ "." ++ c.opt "--suffix" cfg.name
      groups := groups.insert f ((groups.getD f #[]).push r)
  let mut writes := []
  for (f,group) in groups.toList do
    let o := Mill.Formats.render cfg p.input.name group.toList
    let old := if c.has "-a" then (readSource db f).getD "" else ""
    writes := (f,old ++ o.out)::writes
  return {res := ok (if c.name == "tee" || c.has "-v" then rs else []),writes}

def pipeline (p : Plan) (db : Sources) : Answer := Id.run do
  let a := readRows p db
  let mut rows := a.rows
  let mut out := a.out
  let mut err := a.err
  let mut writes := []
  for c in p.cmds do
    let step := if c.name == "tee" || c.name == "split" then splitFiles p db c rows
      else ({res := dispatch p db c rows} : Answer)
    let r := step.res
    out := out ++ r.out
    err := err ++ r.err
    writes := writes ++ step.writes
    if r.code != 0 then
      let saved := Mill.Formats.render p.output p.input.name r.rows
      return {res := {out := out ++ saved.out,err,code := r.code},writes}
    rows := r.rows
  let z := Mill.Formats.render p.output p.input.name rows
  let single := mainFiles p
  let withComments := (p.input.has "--pass-comments" || p.input.has "--pass-comments-with") &&
    single.length == 1 && p.cmds.all (fun cmd => ["head","cat","cut","rename","reorder"].contains cmd.name) &&
    !Mill.Formats.isJson p.output.name && !Mill.Formats.isJson p.input.name &&
    (["csv","tsv","csvlite"].contains p.input.name || !["csv","tsv","csvlite"].contains p.output.name)
  let text := if withComments then
      let skip := ["csv","tsv","csvlite"].contains p.input.name && !p.input.has "--implicit-csv-header" &&
        (!["csv","tsv","csvlite"].contains p.output.name || p.output.has "--headerless-csv-output")
      let cfg := if skip then {p.input with opts := ("skip-heading","")::p.input.opts} else p.input
      Mill.Formats.interleave cfg ((readSource db (single.headD "")).getD "") z.out
    else out ++ z.out
  return {res := {out := text, err := err ++ z.err,code := max a.code z.code},writes}

def execute (p : Plan) (db : Sources) : Answer := Id.run do
  if p.input.name == "aux" then
    let c := p.cmds.headD {}
    let mut out := ""
    let mut writes := []
    for f in mainFiles p do
      let some s := readSource db f | return {res := fail ("mlr " ++ c.name ++ ": open " ++ f ++ ": no such file or directory\n")}
      let r := Mill.Aux.run c s
      if r.code != 0 then return {res := r}
      if c.has "-I" then writes := (f,r.out)::writes else out := out ++ r.out
    return {res := status out, writes,binary := c.name == "unhex"}
  if !p.input.has "-I" then return pipeline p db
  let mut writes := []
  for file in p.files do
    if (readSource db file).isNone then return {res := failMsg ("stat " ++ file ++ ": no such file or directory"),writes}
    let a := pipeline {p with files := [file]} db
    if a.res.code != 0 then return {res := {a.res with out := ""},writes}
    writes := writes ++ a.writes ++ [(file,a.res.out)]
  return {writes}
end Mill.Engine
