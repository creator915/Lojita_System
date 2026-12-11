import Scc.Types
import Scc.Driver
import Scc.Frontend
import Scc.Process
import Scc.Table
import Scc.Formats
import Scc.Reporting
import Scc.Walk
import Scc.DetectNames
import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic
import Scc.WalkPattern
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
namespace Scc.Engine
open Scc.Types Scc.Driver Scc.Frontend Scc.Process LojitaCtx.Posix

abbrev Wanted := Config → String → Bool

def report (fmt : String) (cfg : Config) (files : List FileStat) : String :=
  if Scc.Reporting.dataFormats.contains fmt then Scc.Formats.render fmt cfg files else
  Scc.Table.render (put (put cfg "wide" (toString (fmt == "wide"))) "format" fmt) files

def tagLine (stamp kind msg : String) : String := kind ++ " " ++ stamp ++ ": " ++ msg ++ "\n"

def stamp (ns : Nat) := (Scc.Formats.utc (ns / 1000000000)).replace " " "T" ++ "Z"

def optsList (ls : List String) : String := "[" ++ String.intercalate " " ls ++ "]"

def debugLines (c : Config) (stamp : String) (last : Bool := false) : String := Id.run do
  if !c.flag "debug" then return ""
  let dirs := optsList (c.items "exclude-dir" [".git",".hg",".svn"])
  let sf := fun k => toString (c.flag k)
  let sortKey := c.get "sort" "files"
  let lines := if last then ["NumCPU: " ++ c.get "cpus" "32","SortBy: " ++ sortKey,"PathDenyList: " ++ dirs]
    else ["Path Deny List: " ++ dirs,"Sort By: " ++ sortKey,"White List: " ++ optsList (c.items "include-ext"),
       "Files Output: " ++ sf "by-file","Verbose: " ++ sf "verbose","Duplicates Detection: " ++ sf "no-duplicates",
       "Complexity Calculation: " ++ toString (!c.flag "no-complexity"),"Wide: " ++ sf "wide",
       "Average Wage: " ++ c.get "avg-wage" "56286","Cocomo: " ++ toString (!c.flag "no-cocomo"),
       "Locomo: " ++ sf "locomo","Minified/Generated Detection: " ++ sf "min" ++ "/" ++ sf "gen",
       "Ignore Minified/Generated: " ++ sf "no-min" ++ "/" ++ sf "no-gen","IncludeSymLinks: " ++ sf "include-symlinks",
       "Uloc: " ++ sf "uloc","Dryness: " ++ sf "dryness"]
  return String.join (lines.map (tagLine stamp "DEBUG"))

def regexError (s : String) : Option String :=
  if (Scc.WalkPattern.regex s).isSome then none else Id.run do
  let why :=
    if s.contains "[" && !s.contains "]" then "missing closing ]: " ++ reprStr s
    else if s.contains "(" && !s.contains ")" then "missing closing ): " ++ reprStr s
    else if s.contains ")" && !s.contains "(" then "unexpected ): " ++ reprStr s
    else if ["*","+","?"].any (fun k => s.startsWith k) then "missing argument to repetition operator: " ++ reprStr ((s.take 1).toString)
    else if s.endsWith "\\" then "trailing backslash at end of expression: " ++ reprStr ""
    else "invalid regexp: " ++ reprStr s
  return some ("error parsing regexp: " ++ why.replace "\"" (String.singleton (Char.ofNat 96)))

def fractionSeconds (elapsedMs : Nat) : String :=
  let digits := toString ((elapsedMs % 1000)+1000)
  toString (elapsedMs / 1000) ++ "." ++ (digits.drop 1).toString

def scan (det : Detect) (cnt : Count) (want : Wanted) (cfg : Config) :=
  Scc.Walk.fold cfg ({} : Batch) (Scc.Process.add det cnt cfg) (want cfg)

def analysis (det : Detect) (cnt : Count) (want : Wanted) (cfg : Config) :=
  (scan det cnt want (normalize cfg)).map (·.map (fun r => r.1.results.toList))

def aliasLines (cfg : Config) (ts : String) : String := Id.run do
  if !cfg.flag "debug" then return ""
  let mut idx := Scc.DetectNames.tables.suffix
  let mut ls := #[]
  for rule in (cfg.get "count-as").toLower.splitOn "," do
    if let [k,lang] := rule.splitOn ":" then
      if let some name := Scc.DetectNames.tables.language.get? lang then
        idx := idx.insert k [name]
        ls := ls.push ("set to count extension: " ++ k ++ " as language " ++ name ++ " by language")
      else if let some vals := idx.get? lang then
        ls := ls.push ("set to count extension: " ++ k ++ " as language " ++ optsList vals ++ " by extension")
        idx := idx.insert k vals
  return String.join (ls.toList.map (tagLine ts "DEBUG"))

def traceStart (cfg : Config) : FreeSys CoreCaps (Nat × Nat) := do
  let t ← realtimeFree
  if !cfg.flag "trace" then return (t,0)
  let ix := Scc.DetectNames.withAliases (cfg.get "count-as")
  if ix.isEmpty then return (t,0)
  let doneT ← realtimeFree
  return (t,doneT-t)

def traceFiles (cfg : Config) (ts : String) (timings : List Scc.Walk.Timing)
    (files : Array FileStat) : String := Id.run do
  if !cfg.flag "trace" then return ""
  let mut known : Std.HashSet String := {}
  let mut out := #[]
  for tm in timings do
    let f := files.find? (fun s => s.location == tm.path)
    let langs := match f with
      | some s => s.possible
      | none => ((Scc.DetectNames.candidate cfg (fname tm.path)).map Scc.DetectNames.Candidate.langs).getD []
    for lang in langs do
      if !known.contains lang then
        out := out.push ("nanoseconds to build language " ++ lang ++ " features: " ++ toString tm.featureNs)
        known := known.insert lang
    out := out.push ("nanoseconds read into memory: " ++ tm.path ++ ": " ++ toString tm.readNs)
    if let some st := f then
      for (row,i) in st.traceLines.zipIdx do
        out := out.push (tm.path ++ " line " ++ toString (i+1) ++ row)
    out := out.push ("nanoseconds process: " ++ tm.path ++ ": " ++ toString tm.processNs)
  return String.join (out.toList.map (tagLine ts "TRACE"))

def run (det : Detect) (cnt : Count) (want : Wanted) (cfg : Config) :=
  (PosixMachine.ofFree (traceStart cfg)).bind fun (t0,prep) =>
    (scan det cnt want cfg).bind fun res =>
    (PosixMachine.ofFree realtimeFree).bind fun t1 =>
      let ts := stamp t0
      let traceIntro := if cfg.flag "trace" then
        tagLine ts "TRACE" ("nanoseconds build extension to language: " ++ toString prep) ++
        tagLine ts "TRACE" "configured to lazy load language features" else ""
      let debugHeader := aliasLines cfg ts ++ traceIntro ++ debugLines cfg ts
      let errs := (cfg.items "not-match").filterMap regexError
      let invalid := if errs.isEmpty then [] else [(Sink.fd 2,String.join (errs.map (tagLine ts "ERROR")))]
      match res with
      | .error msg =>
        choose <| .inl <| emit ([(.fd 1, debugHeader ++ msg)]) 1
      | .ok (batch,walkNotes,timings) =>
        choose <| .inr <|
        let elapsedMs := t1/1000000-t0/1000000
        let elapsed := if batch.results.isEmpty then 0 else elapsedMs
        let cfg := put (put cfg "now" (toString (t1/1000000000))) "elapsed" (fractionSeconds elapsed)
        let pre := [(Sink.fd 1,debugHeader ++ debugLines cfg ts true)] ++ invalid
        let logs := walkNotes.map fun (isErr,msg) =>
          if isErr then (Sink.fd 2,tagLine (stamp t1) "ERROR" msg) else (.fd 1,tagLine (stamp t1) "WARN" msg)
        let warns := String.join (batch.warnings.toList.map (tagLine (stamp t1) "WARN"))
        let outs := Scc.Reporting.makeOutputs report cfg batch.results.toList
        (PosixMachine.ofFree realtimeFree).bind fun t2 =>
          let durations := if cfg.flag "debug" then
            tagLine (stamp t1) "DEBUG" ("milliseconds reading files into memory: " ++
              toString (if batch.results.isEmpty then t1/1000000 else elapsedMs)) ++
            tagLine (stamp t2) "DEBUG" ("milliseconds to build formatted string: " ++ toString (t2/1000000-t1/1000000))
            else ""
          emit (pre ++ logs ++ [(.fd 1,warns ++ traceFiles cfg (stamp t1) timings batch.results ++ durations)] ++ outs)

end Scc.Engine

