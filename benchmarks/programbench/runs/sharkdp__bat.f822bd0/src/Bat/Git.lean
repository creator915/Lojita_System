import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Bat.Types
import Bat.Select
namespace Bat.Git
open LojitaCtx.Posix LojitaCtx.Io Bat.Types Bat.Select

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hNet : .netCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

def close (fd : Fd) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo

def reap (child : Fd) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.observe (.childReap child false)).toSys hProc
  close child

def start (path : String) : FreeSys CoreCaps (Option (Fd × Fd)) := do
  let .ok (parent,child) ← FreeSys.call (PolyOp.acquire (.socketPair false false true)).toSys hNet
    | return none
  let .ok discard ← FreeSys.call (PolyOp.acquire (.openFile none (bytes "/dev/null")
      {access := .readWrite, cloexec := true} 0)).toSys hFs
    | close parent
      close child
      return none
  let (dir,base) := FsLib.parentAndName (bytes path)
  let argv := ["git","--no-pager","--literal-pathspecs","-c","core.fsmonitor=false",
    "-c","core.hooksPath=/dev/null","diff","--no-ext-diff","--no-textconv","--no-color",
    "--no-renames","--unified=0","--"]
  let req : SpawnSpec := {
    program := bytes "/usr/bin/git"
    cwd := if dir.isEmpty then none else some dir
    argv := argv.map bytes ++ [base]
    fdMap := [(discard,0),(child,1),(discard,2)]
    newProcessGroup := true }
  let r ← FreeSys.call (PolyOp.acquire (.spawnChild req)).toSys hProc
  close child
  close discard
  match r with
  | .ok handle => return some (handle,parent)
  | _ => close parent; return none

def segment (s : String) :=
  let parts := (s.drop 1).toString.splitOn ","
  ((parts.headD "").toNat?.getD 0, (parts[1]?.bind String.toNat?).getD 1)

def hunk (acc : Marks) (s : String) : Marks := Id.run do
  if !s.startsWith "@@ -" then return acc
  let _ :: a :: b :: _ := s.splitOn " " | return acc
  let (_,removed) := segment a
  let (n,count) := segment b
  if count == 0 then return (max 1 n, if n == 0 then "‾" else "_") :: acc
  let mark := if removed == 0 then "+" else "~"
  let mut marks := acc
  for i in [n:n+count] do marks := (i,mark) :: marks
  return marks

def parseMarks (bs : Bytes) : Marks :=
  (bs.splitOn 10).foldl (fun acc row => if row.head? == some 64 then hunk acc (str row) else acc) []

end Bat.Git
