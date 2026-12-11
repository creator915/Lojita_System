import Scc.Types
import Scc.Driver
import Scc.Frontend
import Std.Data.HashSet.Basic
namespace Scc.Process
open Scc.Types Scc.Frontend Scc.Driver

abbrev Detect := Config → RawFile → Option FileStat
abbrev Count := Config → RawFile → FileStat → Option FileStat

structure Batch where
  results : Array FileStat := #[]
  warnings : Array String := #[]
  visited : Std.HashSet (Nat × List UInt8) := {}
  loaded : Std.HashSet String := {}

def warn (b : Batch) (msg : String) : Batch := { b with warnings := b.warnings.push msg }

def unrestricted (c : Config) : Config :=
  { c with opts := c.opts.filter (fun p => !(["include-ext","exclude-ext"].contains p.1)) }

def allowIgnored (c : Config) : Config :=
  { c with opts := [("no-min","false"),("no-gen","false"),("no-min-gen","false"),("no-large","false")] ++ c.opts }

def basicName (name : String) : Bool := !(name.drop 1).toString.contains '.'

def mapMatch (cfg : Config) (key lang : String) (raw : RawFile) : Bool :=
  let s := cfg.get key
  if s.isEmpty then false else
  let head := String.ofList ((raw.data.take 1000).map (fun b => Char.ofNat b.toNat))
  (s.splitOn ",").any fun pair => match pair.splitOn ":" with
    | [k,t] => t == lang && head.contains (String.ofList (k.toUTF8.data.toList.map (fun b => Char.ofNat b.toNat)))
    | _ => false

def guessLog (b : Batch) (s : FileStat) (hard soft : Bool) : Batch := Id.run do
  let mut logs := b
  if s.possible.contains "#!" then
    logs := warn logs ("possible #! file: " ++ s.filename)
    if !hard && !soft then logs := warn logs ("detected #! " ++ s.lang ++ " for " ++ s.location)
  if !hard && !soft && s.possible.length > 1 && !["JSON","YAML","TeX"].contains s.lang then
    logs := warn logs ("guessing language " ++ s.lang ++ " for file " ++ s.filename)
  if hard || soft then
    logs := warn logs ((if hard then "hard" else "unknown") ++ " remapping: " ++ s.location ++ " to " ++ s.lang)
  return logs

def notDetected (det : Detect) (cfg : Config) (f : RawFile) (b : Batch) : Batch := Id.run do
  let name := fname f.path
  let acts := cfg.items "include-ext"
  if !acts.isEmpty || !(cfg.items "exclude-ext").isEmpty then
    if let some s := det (unrestricted cfg) f then
      if !acts.isEmpty && !acts.contains s.ext then
        return warn b ("skipping file as not in allow list: " ++ name)
      return warn b ("skipping file as in exclude list: " ++ name)
  if basicName name && acts.isEmpty then
    let b := warn b ("possible #! file: " ++ name)
    return warn b ("unable to determine #! language for " ++ f.path)
  return warn b ("skipping file unknown extension: " ++ name)

def flagsLog (st : Batch) (c : Config) (f : FileStat) : Batch :=
  if f.generated then warn st (f.filename ++ " identified as isGenerated with heading comment")
  else if f.minified then warn st (f.filename ++ " identified as minified/generated with average line byte length of " ++
    toString (f.bytes / f.lines) ++ " >= " ++ c.get "min-gen-line-length" "255") else st

def filteredLog (cnt : Count) (c : Config) (raw : RawFile) (initial : FileStat) (st : Batch) : Batch := Id.run do
  if c.flag "no-large" && raw.data.length >= c.num "large-byte-count" 1000000 then
    return warn st ("skipping large file due to byte size: " ++ raw.path)
  if let some s := cnt (allowIgnored c) raw initial then
    if c.flag "no-large" && s.lines >= c.num "large-line-count" 40000 then
      return warn st ("skipping large file due to line length: " ++ raw.path)
    let b := flagsLog st c s
    if s.generated then return warn b ("skipping generated file: " ++ raw.path)
    if s.minified then return warn b ("skipping minified file: " ++ raw.path)
    return b
  return warn st ("skipping file identified as binary: " ++ raw.path)

def add (det : Detect) (cnt : Count) (cfg : Config) (st : Batch) (raw : RawFile) : Batch := Id.run do
  let v := cfg.flag "verbose"
  let some init := det cfg raw | do
    if !cfg.flag "count-ignore" && [".gitignore",".ignore"].contains (fname raw.path).toLower then return st
    return if v then notDetected det cfg raw st else st
  let omitted := cfg.items "exclude-file" ["package-lock.json","Cargo.lock","yarn.lock","pubspec.lock","Podfile.lock","pnpm-lock.yaml"]
  if omitted.any (fun x => init.filename.contains x) then
    return if v then warn st ("skipping file as in exclude file list: " ++ init.filename) else st
  let hard := mapMatch cfg "remap-all" init.lang raw
  let soft := !hard && init.possible == ["#!"] && mapMatch cfg "remap-unknown" init.lang raw
  let mapped := hard || soft
  let langs := init.possible.foldl (fun a l => a.insert l) st.loaded
  let opts := if mapped && !langs.contains init.lang then put cfg "scan-language" "" else cfg
  let st := {st with loaded := if !mapped then langs.insert init.lang else langs}
  let st := if v then guessLog st init hard soft else st
  let some f := cnt opts raw init | return if v then filteredLog cnt opts raw init st else st
  let mut st := if v then flagsLog st cfg f else st
  if cfg.flag "no-duplicates" then
    let sig := (f.bytes, f.signature)
    if st.visited.contains sig then
      return if v then warn st ("skipping duplicate file: " ++ f.location) else st
    st := { st with visited := st.visited.insert sig }
  return { st with results := st.results.push {f with signature := []} }

def stats (det : Detect) (cnt : Count) (cfg : Config) (files : List RawFile) : Batch :=
  files.foldl (add det cnt cfg) {}

end Scc.Process


