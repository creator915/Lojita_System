import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Posix.Errno
import Reviser.Types
import Reviser.Flags
import Reviser.Platform
import Reviser.Paths
import Reviser.Engine
namespace Reviser.Main
open LojitaCtx.Posix Reviser.Types Reviser.Platform Reviser.Paths Reviser.Engine

def two (n : Nat) : String := if n < 10 then "0" ++ toString n else toString n

/-- Convert days since the Unix epoch to a Gregorian date by decomposing
    March-based years in each complete 400-year cycle. -/
def timestamp (ns : Nat) : String :=
  let t := ns / 1000000000
  let z := t / 86400 + 719468
  let era := z / 146097
  let d := z % 146097
  let y := (d - d / 1460 + d / 36524 - d / 146096) / 365
  let dy := d - (365*y + y/4 - y/100)
  let m := (5*dy + 2)/153
  let year := era*400+y + (if m >= 10 then 1 else 0)
  let month := if m < 10 then m + 3 else m - 9
  let day := dy - (153*m+2)/5 + 1
  toString year ++ "/" ++ two month ++ "/" ++ two day ++ " " ++
    two (t/3600%24) ++ ":" ++ two (t/60%60) ++ ":" ++ two (t%60)

def logLine (msg : String) : Sys Unit := do
  put 2 (timestamp (← clock) ++ " " ++ msg ++ "\n")

structure Session where
  base : String
  cfg : Config
  targets : List String
  changed : Bool := false

structure Walk where
  session : Session
  cfg : Config
  root : String
  target : String
  todo : List (String × Bool)
  patterns : List String
  dirty : List String := []

inductive State where
  | init
  | next (s : Session)
  | walk (w : Walk)

abbrev Step := Sys (Sum State UInt32)

def fail (msg : String) : Step := do
  logLine msg
  return .inr 1

def start : Step := do
  match Reviser.Flags.parse (← args) with
  | .error exit =>
    put 1 exit.out
    put 2 exit.err
    if exit.logMsg != "" then logLine exit.logMsg
    return .inr exit.code
  | .ok cfg =>
    logLine ("Paths: [" ++ String.intercalate " " cfg.paths ++ "]")
    return .inl (.next {base := ← cwd, cfg, targets := cfg.paths})

def finish (s : Session) : Step := do
  if !s.cfg.filePath.isEmpty then
    logLine "-file-path is deprecated. Put file name(s) as last argument to the command(Example: goimports-reviser -rm-unused -set-alias -format goimports-reviser/main.go)"
  if !s.cfg.localPkg.isEmpty then
    logLine "-local is deprecated and will be removed soon. Use -company-prefixes instead."
  if !s.cfg.filePath.isEmpty || !s.cfg.localPkg.isEmpty then
    return ← fail "All changes to file are applied, but command-line syntax should be fixed"
  return .inr (if s.changed && s.cfg.setStatus then 1 else 0)

def writeError (path : String) (e : Errno) : Step :=
  fail ("failed to write fixed result to file(" ++ path ++ "): open " ++ path ++ ": " ++ describe e)

def single (s : Session) (cfg : Config) (path : String) : Step := do
  if cfg.cache then
    let cache := "/root/.cache/goimports-reviser"
    match ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none (b cache) 0o755))).toSys hFs with
    | .err .EEXIST => pure ()
    | .err e => return ← fail ("Failed to create cache directory: mkdir " ++ cache ++ ": " ++ describe e)
    | _ => pure ()
  let r ← fix cfg path
  if let .error e := r then return ← fail ("Failed to fix file: " ++ e)
  let .ok result := r | return .inr 1
  let output := if path == "<standard-input>" then "stdout" else cfg.output
  let listing := cfg.listDiff && result.changed && !(path == "<standard-input>" && cfg.output == "write")
  if !listing || output == "write" then
    if output == "stdout" then put 1 result.content
    else if output == "file" || output == "write" then
      match ← write path result.content with
      | .err e => return ← writeError path e
      | _ => pure ()
    else return ← fail ("invalid output " ++ reprStr output ++ " specified")
  if listing || (cfg.listDiff && (output == "file" || output == "write")) then
    put 1 (path ++ "\n")
  return .inl (.next {s with changed := s.changed || result.changed})

def target (s : Session) : Step := do
  let p :: tail := s.targets | return ← finish s
  logLine ("Processing " ++ p)
  let s := {s with targets := tail}
  let allDirs := p == "./..."
  let rel := if allDirs then "." else clean p
  let path := if p == "<standard-input>" then p else full s.base rel
  let dir ← if p == "" then pure false else isDir path
  let dir ← if dir then do
      match ← FreeSys.call (PolyOp.getAttr (.access none (b path) 4 true)).toSys hFs with
      | .err .EACCES => pure false
      | _ => pure true
    else pure false
  let mut cfg := s.cfg
  if cfg.project.isEmpty then
    match ← (if p.isEmpty then pure (.error "path is not set") else discover (if dir then rel else parent rel)) with
    | .error e =>
      put 2 Reviser.Flags.usage
      return ← fail ("Could not determine project name for path " ++ p ++ ": " ++ e)
    | .ok name => cfg := {cfg with project := name}
  if !dir then return ← single s cfg path
  cfg := {cfg with recursive := cfg.recursive || allDirs}
  let visit ← isDir path false
  return .inl (.walk {
    session := s, cfg, root := path, target := p
    todo := if visit || path.endsWith ".go" then [(".",visit)] else []
    patterns := excludePatterns cfg.excludes })

def walkErr (w : Walk) (e : String) : Step :=
  let msg := if w.cfg.listDiff then "Failed to find unformatted files " else "Failed to fix directory "
  fail (msg ++ w.target ++ ": failed to walk dif: " ++ e)

def traverse (w : Walk) : Step := do
  let (rel,dir) :: rest := w.todo
    | if w.cfg.listDiff then
        for name in w.dirty.reverse do put 1 (name ++ "\n")
        return .inr (if w.cfg.setStatus && !w.dirty.isEmpty then 1 else 0)
      return .inl (.next w.session)
  let w := {w with todo := rest}
  if w.patterns.any (fun pat => glob pat rel) then return .inl (.walk w)
  let path := if rel == "." then w.root else join w.root rel
  if dir then
    match ← listDir path with
    | .ok entries =>
      let xs := entries.filterMap fun e =>
        let sub := str e.name
        let directory := decide (e.kind = .directory)
        if (directory && w.cfg.recursive) || (!directory && sub.endsWith ".go") then
          some (join rel sub, directory)
        else none
      let sorted := xs.mergeSort (fun a b => decide (a.1 ≤ b.1))
      return .inl (.walk {w with todo := sorted ++ rest})
    | .err .EACCES => return .inl (.walk w)
    | .err e => return ← walkErr w ("open " ++ path ++ ": " ++ describe e)
    | _ => return ← walkErr w ("open " ++ path)
  match ← fix w.cfg path with
  | .error err => return ← walkErr w ("failed to fix " ++ path ++ ": " ++ err)
  | .ok result =>
    if result.changed then
      if w.cfg.listDiff then return .inl (.walk {w with dirty := path :: w.dirty})
      match ← write path result.content with
      | .err e => return ← writeError path e
      | _ => pure ()
    return .inl (.walk w)

def app : PosixMachine CoreCaps State UInt32 :=
  ⟨.init, fun
    | .init => start
    | .next s => target s
    | .walk w => traverse w⟩

end Reviser.Main
