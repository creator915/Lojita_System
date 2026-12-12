import Err.Types
import Err.Eff
import Err.Load
import Err.Diag
import Err.Go
import Err.Expr
import Err.Check
import Err.Cli
import LojitaCtx.Posix.Program
namespace Err.Main
open Err.Types Err.Eff Err.Go Err.Load Err.Expr Err.Check LojitaCtx.Posix

structure Marker where
  start : Nat
  file : String
  line : Nat
  col : Nat

def tidyPath (p : String) : String := Id.run do
  let mut parts := []
  for d in p.splitOn "/" do
    if d == ".." then parts := parts.drop 1
    else if d != "" && d != "." then parts := d :: parts
  return "/" ++ String.intercalate "/" parts.reverse

-- //line directives change the logical file and may suppress column information.
def markers (s : Source) : List Marker := Id.run do
  let mut maps : List Marker := []
  let mut file := s.file
  let dir := String.intercalate "/" (s.file.splitOn "/").dropLast
  for line in s.lines, i in [2:s.lines.size+2] do
    if !line.startsWith "//line " then continue
    let vals := ((line.drop 7).dropSuffix "\r").toString.splitOn ":"
    let final :: middle :: rest := vals.reverse | continue
    let some n := final.toNat? | continue
    if n == 0 then continue
    let two := !rest.isEmpty && middle.toNat?.isSome
    let row := if two then middle.toNat?.getD 0 else n
    if row == 0 then continue
    let name := String.intercalate ":" (if two then rest.reverse else rest.reverse ++ [middle])
    file := if name == "" then (if two then file else "") else tidyPath (absolute dir name)
    maps := ⟨i,file,row,if two then n else 0⟩ :: maps
  return maps

def logical (files : List Source) (maps : List Marker) (x : Issue) : Issue := Id.run do
  let some d := maps.find? (·.start <= x.line) | return x
  let line := x.line - d.start + d.line
  let col := if d.col == 0 then 0 else if x.line == d.start then x.col+d.col-1 else x.col
  let ref := files.find? (·.file == d.file)
  let source := match ref.bind (fun s => s.lines[line-1]?) with
    | some str => str.trimAscii.toString
    | none => "??"
  return {x with file := d.file, line, col, source}

def before (a b : Issue) : Bool :=
  if a.file != b.file then a.file < b.file
  else if a.line != b.line then a.line < b.line
  else a.col <= b.col

def report (fl : Flags) (cwd : String) (ps : List Pkg) (issues : List Issue) : Output := Id.run do
  let mut out := ""
  let mut prev := ""
  for x in issues.mergeSort before do
    let path := if fl.abspath then x.file else relative cwd x.file
    let pos := (if path.isEmpty then "" else path ++ ":") ++ toString x.line ++
      (if x.col == 0 then "" else ":" ++ toString x.col)
    if x.col != 0 && pos == prev then continue
    prev := pos
    let sig := if fl.verbose && !x.fn.isEmpty then x.fn ++ "\t" else ""
    out := out ++ pos ++ ":\t" ++ sig ++ x.source ++ "\n"
  let mut err := ""
  if fl.verbose then
    for p in roots ps do
      err := err ++ "checking " ++ p.path ++ "\n"
  return {code := if issues.isEmpty then 0 else 1, out, err}

structure Project where
  db : Symbols := {}
  files : List Source := []
  imports : List Source := []

def indexFiles (ps : List Pkg) :=
  let names := ps.map fun p => (p.path,p.name)
  let check := (roots ps).map (·.path)
  foldMch (sources ps) ({} : Project) fun pr (pkg,file) =>
    (readSource file).map fun text =>
      let s := source names pkg file text
      let db := declarations pr.db s
      if check.contains pkg then {pr with db, files := s :: pr.files}
      else {pr with db, imports := s :: pr.imports}

def analyze (cfg : Config) (cwd : String) (ps : List Pkg) (pr : Project) : Output :=
  let index := pr.imports.reverse.foldl inferGlobals pr.db
  let db := pr.files.reverse.foldl inferGlobals index
  let found := pr.files.flatMap fun s =>
    let issues := checkFile cfg db s
    if issues.isEmpty then [] else
      let maps := markers s
      if maps.isEmpty then issues else issues.map (logical pr.files maps)
  report cfg.flags cwd ps found

def checkPackages (cfg : Config) (cwd : String) :=
  seqM (packages cfg.flags cwd) fun r =>
    branch <| match r with
    | .error e => .inl e
    | .ok ps => .inr <|
      seqM (Err.Diag.diagnose cwd ps) fun problem =>
        branch <| match problem with
        | some e => .inl e
        | none => .inr <| (indexFiles ps).map (analyze cfg cwd ps)

def run (args : List String) (cwd : String) :=
  branch <| match Err.Cli.parse args with
  | .error err => .inl ({code := 2,err} : Output)
  | .ok flags => .inr <| seqM (readExcludes flags.exclude) fun r =>
      branch <| match r with
      | .error e => .inl e
      | .ok extra => .inr (checkPackages (config flags extra) cwd)

def app :=
  seqM (PosixMachine.ofFree setup) fun (args,cwd) => seqM (run args cwd) emit

end Err.Main
