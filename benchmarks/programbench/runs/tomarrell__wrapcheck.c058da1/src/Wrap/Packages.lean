import Std.Data.HashMap
import Wrap.Types
import Wrap.Driver
import Wrap.Syntax
import Wrap.Decl
import Wrap.Analyze
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Oracle.PosixFunctor
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace Wrap.Packages
open Wrap.Types Wrap.Syntax Wrap.Decl Wrap.Analyze Wrap.Driver
open LojitaCtx.Posix LojitaCtx.Oracle

structure Package where
  id : String
  name : String := ""
  dir : String := ""
  dep : Bool := false
  forTest : String := ""
  files : List String := []
  imports : List String := []
  stack : List String := []
  pos : String := ""
  err : String := ""
  deriving Inhabited

def pkgPath (id : String) := (id.splitOn " [").headD id

def Package.synthetic (p : Package) :=
  p.name == "main" && p.id.endsWith ".test" && p.files.all (·.startsWith "/")

def pathJoin (dir base : String) : String :=
  if base.startsWith "/" || dir == "" then base else dir ++ "/" ++ base

def listField (s : String) := (s.splitOn "|").filter (!·.isEmpty)

def parsePkg (s : String) : Option Package := do
  let row := (s.splitOn "@END@").headD s
  let id :: name :: dir :: dep :: forTest :: files :: cgos :: imports :: other := row.splitOn "\t" | none
  let (stack,pos,err) := match other with
    | stack :: pos :: rest => (listField stack,pos,String.intercalate "\t" rest)
    | _ => ([],"","")
  let files := (listField files ++ listField cgos).map (pathJoin dir)
  return {id,name,dir,dep := dep == "true",forTest,files,imports := listField imports,stack,pos,err}

def failure (s : String) : Output := {code := 1,stderr := "wrapcheck: " ++ s ++ "\n"}

def noMatch (opts : Options) : Output :=
  failure (String.intercalate " " opts.targets ++ " matched no packages")

def fileDir (target : String) : String :=
  let dir := String.intercalate "/" (target.splitOn "/").dropLast
  if dir.isEmpty then "." else if dir.startsWith "/" || dir.startsWith "." then dir else "./" ++ dir

-- Go's package driver supports explicit "file=" and "pattern=" queries.
def queries (opts : Options) : Except Output (List String) := do
  let mut targets := []
  for s in opts.targets do
    if s.startsWith "file=" then targets := fileDir (s.drop 5).toString :: targets
    else if s.startsWith "pattern=" then targets := (s.drop 8).toString :: targets
    else if s.contains "=" && ((s.splitOn "=").headD "").toList.all Char.isAlpha then
      throw (failure ("invalid query type \"" ++ (s.splitOn "=").headD "" ++ "\" in query pattern \"" ++ s ++ "\""))
    else targets := s :: targets
  return targets.reverse

def template : String := "@PKG@{{.ImportPath}}\t{{.Name}}\t{{.Dir}}\t{{.DepOnly}}\t{{.ForTest}}\t{{join .GoFiles \"|\"}}\t{{join .CgoFiles \"|\"}}\t{{join .Imports \"|\"}}\t{{if .Error}}{{join .Error.ImportStack \"|\"}}\t{{.Error.Pos}}\t{{.Error.Err}}{{end}}@END@"

def goArgs (opts : Options) (targets : List String) : List String :=
  ["list","-e","-deps","-compiled","-export","-p=6","-test=" ++ toString opts.test,
    "-f",template,"--"] ++ targets

def readListing (opts : Options) (code : Nat) (data : String) : Except Output (List Package) := do
  if code != 0 then
    if data.startsWith "go: go.mod file not found" then throw (noMatch opts)
    if data.startsWith "named files must all be in one directory" then
      return [{id := "command-line-arguments",err := data.trimAscii.toString}]
    throw (failure ("err: exit status " ++ toString code ++ ": stderr: " ++ data.trimAsciiEnd.toString))
  let pkgs := ((data.splitOn "@PKG@").drop 1).filterMap parsePkg
  if pkgs.all (·.dep) then throw (noMatch opts)
  for p in pkgs do
    if p.id == "" && !p.err.isEmpty then throw (failure ("-: " ++ p.err))
  for t in opts.targets do
    if t.startsWith "file=" then
      let name := ((t.drop 5).toString.splitOn "/").getLast?.getD ""
      if !pkgs.any (fun p => p.files.any (·.endsWith ("/" ++ name))) then
        throw (noMatch opts)
  return pkgs

structure Database where
  idx : Index := {}
  units : Map UnitFile := {}
  deriving Inhabited

structure Job where
  pkg : String
  path : String
  keep : Bool

def plan (pkgs : List Package) : Database × List Job := Id.run do
  let mut roots : Map Bool := {}
  let mut names : Map String := {}
  let mut direct : Map Bool := {}
  let mut needed : Map Bool := {}
  for p in pkgs do
    names := names.insert (pkgPath p.id) p.name
    if !p.dep && !p.synthetic then
      roots := roots.insert (pkgPath p.id) true
      for i in p.imports do direct := direct.insert (pkgPath i) true
      for path in p.files do needed := needed.insert path true
  let mut indirect : Map Bool := {}
  for p in pkgs do
    if direct.contains (pkgPath p.id) then
      for i in p.imports do
        if !i.startsWith "internal/" && !["runtime","reflect","syscall","unsafe"].contains i then
          indirect := indirect.insert i true
  let mut jobs := []
  let mut seen : Map Bool := {}
  for p in pkgs do
    let pkg := pkgPath p.id
    if p.synthetic || (p.dep && !direct.contains pkg && !indirect.contains pkg && p.dir.startsWith "/usr/local/go/src/") then continue
    for path in p.files do
      if seen.contains path then continue
      seen := seen.insert path true
      jobs := {pkg,path,keep := needed.contains path || !p.err.isEmpty || !p.dir.startsWith "/usr/local/go/src/" : Job} :: jobs
  return ({idx := {names,roots}},jobs.reverse)

def addFile (db : Database) (j : Job) (text : String) : Database :=
  let src := load j.pkg j.path text db.idx.names
  let (idx,bodies) := declarations src db.idx
  let units := if j.keep then db.units.insert j.path {src,bodies} else db.units
  {idx,units}

abbrev ReadState := Database × List Job × Option (Fd × LojitaCtx.Io.ReadProgress)

def readSources (pkgs : List Package) : PosixMachine CoreCaps ReadState Database :=
  let (db,jobs) := plan pkgs
  ⟨(db,jobs,none), fun
    | (db,[],_) => pure (.inr db)
    | (db,j :: js,r) =>
      ((readText j.path).step r).bind fun
        | .inl r => pure (.inl (db,j::js,r))
        | .inr val => pure (.inl (addFile db j (val.getD ""),js,none))⟩

end Wrap.Packages
