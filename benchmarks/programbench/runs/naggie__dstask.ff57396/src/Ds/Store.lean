import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Ds.Types
import Ds.Info
import Ds.Host
import Ds.Repo
import Ds.Dates
import Ds.Yaml
namespace Ds.Store
open LojitaCtx.Posix Ds.Types Ds.Info Ds.Host Ds.Repo Ds.Dates Ds.Yaml

def dbOrder := ["active","pending","delegated","deferred","paused","recurring","template"]

def taskPath (repo : String) (t : Task) :=
  repo ++ "/" ++ t.status ++ "/" ++ t.uuid ++ ".yml"

def validUuid (s : String) : Bool :=
  let parts := s.splitOn "-"
  parts.map String.length == [8,4,4,4,12] &&
    parts.all fun part => part.toList.all fun c => c.isDigit || (c.toLower ≥ 'a' && c.toLower ≤ 'f')

def loadTask (repo status file : String) : Job (Except String Task) := letI := jobMonad; do
  let bad := "filename does not encode UUID " ++ file
  if file.length != 40 then return .error (bad ++ " (wrong length)")
  let uuid := (file.take 36).toString
  if !validUuid uuid then return .error bad
  let .ok bytes ← run (.read (repo ++ "/" ++ status ++ "/" ++ file))
    | return .error ("failed to read " ++ file)
  let .ok t := Yaml.parse uuid status (str bytes)
    | return .error ("failed to unmarshal " ++ file)
  if !t.subtasks.isEmpty then return .error ("failed to unmarshal " ++ file)
  if !t.dependencies.all validUuid then return .error "invalid dependency UUID4"
  let priority := if t.priority == "" then "P2" else t.priority
  unless priorities.contains priority do return .error "invalid priority specified"
  let created ← if t.created == zeroTime then do pure (nowStr (← clock)) else pure t.created
  return .ok { t with
    created, priority, project := t.project.toLower,
    tags := (t.tags.map String.toLower).eraseDups.mergeSort }

def report (err : String) : Job Unit := letI := jobMonad; do
  let now := nowStr (← clock)
  let ts := (((now.take 19).toString).replace "-" "/").replace "T" " "
  printErr (ts ++ " error loading task: " ++ err ++ "\n")

def readDirTasks (repo status : String) : Job (List Task) := letI := jobMonad; do
  let .ok es ← run (.ls (repo ++ "/" ++ status)) | return []
  let mut tasks := []
  for file in (es.map fun e => str e.name).mergeSort do
    unless file.startsWith "." do
      match ← loadTask repo status file with
      | .ok t => tasks := t :: tasks
      | .error e => report e
  return tasks.reverse

def freeId (ts : List Task) : Nat :=
  let used := (ts.map (·.id)).mergeSort
  used.foldl (fun n x => if n == x then n + 1 else n) 1

def idPath (repo : String) := repo ++ "/.git/dstask/local-ids"

def cache (repo : String) (ts : List Task) : Job Unit := letI := jobMonad; do
  let content := String.join <| ts.map fun t =>
    if t.id == 0 || t.status == "resolved" then "" else t.uuid ++ " " ++ toString t.id ++ "\n"
  let _ ← run (.write (idPath repo) (b content))
  return ()

def parseId (line : String) : Option (String × Nat) := do
  let [u,n] := line.splitOn " " | none
  return (u, ← n.toNat?)

def assign (ts : List Task) (saved : List (String × Nat)) : List Task := Id.run do
  let known := ts.map fun t => {t with id := (saved.lookup t.uuid).getD 0}
  let mut used := (known.map (·.id)).mergeSort
  let mut next := 1
  let mut acc := []
  for t in known do
    if t.id != 0 then acc := t :: acc
    else
      for u in used do
        if u > next then break
        if u == next then next := next + 1
      used := used.dropWhile (· < next)
      acc := {t with id := next} :: acc
      next := next + 1
  return acc.reverse

def load (repo : String) (resolved : Bool) : Job (List Task) := letI := jobMonad; do
  let mut ts := []
  for st in dbOrder do
    ts := ts ++ (← readDirTasks repo st)
  let old ← run (.read (idPath repo))
  let ids := match old with
    | .ok data => ((str data).splitOn "\n").filterMap parseId
    | _ => []
  let assigned := assign ts ids
  if !assigned.isEmpty || !ids.isEmpty then cache repo assigned
  if resolved then return assigned ++ (← readDirTasks repo "resolved")
  return assigned

def hex (n : Nat) : Char :=
  Char.ofNat (if n < 10 then n + 48 else n + 87)

def uuid4 : Job String := letI := jobMonad; do
  let .ok bs ← call (.observe (.entropy 16)) hClock | return ""
  let mut s := ""
  for byte in bs.data.toList, i in [:16] do
    if [4,6,8,10].contains i then s := s ++ "-"
    let n := byte.toNat
    let a := if i == 6 then 4 else if i == 8 then n / 16 % 4 + 8 else n / 16
    s := (s.push (hex a)).push (hex (n % 16))
  return s

end Ds.Store
