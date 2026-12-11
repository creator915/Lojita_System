import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Std.Data.TreeMap.Basic
import Nom.Types
namespace Nom.Files
open LojitaCtx.Posix LojitaCtx.Io Nom.Types

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def bytes (s : String) : Bytes := s.toUTF8.data.toList
def str (b : Bytes) : String := (String.fromUTF8? b.toByteArray).getD ""
abbrev Machine := PosixMachine CoreCaps
abbrev Call := FreeSys CoreCaps

-- Keep the continuation machine produced at a transition, rather than
-- recomputing (in particular) a compiled regex or file plan every round.
def thenDo {S T A B : Type} (p : Machine S A) (f : A → Machine T B) :
    Machine (S ⊕ (T × (T → Call (T ⊕ B)))) B :=
  ⟨.inl p.init, fun
    | .inl s => do
      match ← p.step s with
      | .inl s' => return .inl (.inl s')
      | .inr a =>
        let m := f a
        return .inl (.inr (m.init, m.step))
    | .inr (t, k) => do
      match ← k t with
      | .inl t' => return .inl (.inr (t', k))
      | .inr b => return .inr b⟩

def choose {S T A : Type} (p : Machine S A ⊕ Machine T A) : Machine (S ⊕ T) A :=
  match p with
  | .inl m => ⟨.inl m.init, fun
    | .inl s => Functor.map (fun | .inl s' => .inl (.inl s') | .inr a => .inr a) (m.step s)
    | .inr _ => Functor.map (fun | .inl s' => .inl (.inl s') | .inr a => .inr a) (m.step m.init)⟩
  | .inr m => ⟨.inr m.init, fun
    | .inr t => Functor.map (fun | .inl t' => .inl (.inr t') | .inr a => .inr a) (m.step t)
    | .inl _ => Functor.map (fun | .inl t' => .inl (.inr t') | .inr a => .inr a) (m.step m.init)⟩

def orValue {S A : Type} (p : A ⊕ Machine S A) : Machine (A ⊕ S) A :=
  match p with
  | .inl a => ⟨.inl a, fun _ => pure (.inr a)⟩
  | .inr m => ⟨.inr m.init, fun
    | .inl a => pure (.inr a)
    | .inr s => Functor.map (fun | .inl s' => .inl (.inr s') | .inr a => .inr a) (m.step s)⟩

def message (e : Errno) : String :=
  let tag := match e with
    | .EPERM => "Operation not permitted"
    | .ENOENT => "No such file or directory"
    | .EINTR => "Interrupted system call"
    | .EIO => "Input/output error"
    | .EBADF => "Bad file descriptor"
    | .EAGAIN => "Resource temporarily unavailable"
    | .EACCES => "Permission denied"
    | .EEXIST => "File exists"
    | .EXDEV => "Invalid cross-device link"
    | .ENOTDIR => "Not a directory"
    | .EISDIR => "Is a directory"
    | .EINVAL => "Invalid argument"
    | .EMFILE => "Too many open files"
    | .ENOSPC => "No space left on device"
    | .EROFS => "Read-only file system"
    | .EPIPE => "Broken pipe"
    | .ENAMETOOLONG => "File name too long"
    | .ENOTEMPTY => "Directory not empty"
    | .ELOOP => "Too many levels of symbolic links"
    | .ENXIO => "No such device or address"
    | .other 16 => "Device or resource busy"
    | .other 27 => "File too large"
    | _ => "Unknown error " ++ toString e.code
  tag ++ " (os error " ++ toString e.code ++ ")"

def toResult {A : Type} : Ret A → Except String A
  | .ok a => .ok a
  | .err e => .error (message e)
  | .wouldBlock _ => .error (message .EAGAIN)

def chdir (path : String) : Call (Except String Unit) := do
  let r ← FreeSys.call (PolyOp.setAttr (.chdir (.path (bytes path)))).toSys hFs
  return toResult r

def readText (path : String) :=
  (FsLib.readFileAll hIo hFs (bytes path)).map fun r => do
    let b ← toResult r
    match String.fromUTF8? b.toByteArray with
    | some s => pure s
    | none => throw "stream did not contain valid UTF-8"

def writeText (path : String) (s : String) :=
  (FsLib.writeFileTrunc hIo hFs (bytes path) (bytes s)).map toResult

def printBoth (out err : String) (code : UInt32) :=
  (writeAll hIo {fd := 2, remaining := bytes err}).andThen
    ((writeAll hIo {fd := 1, remaining := bytes out}).map (fun _ => code))

def extension (path : String) : String :=
  let name := ((path.splitOn "/").getLast?).getD ""
  match (name.splitOn ".").reverse with
  | last :: p :: ps =>
    if (p.isEmpty && ps.isEmpty) || name == ".." then "" else "." ++ last
  | _ => ""

-- Return the parent spelling and final component used by Path::with_file_name.
def parentName (path : String) : String × Option String := Id.run do
  let parts := (path.splitOn "/").reverse.dropWhile fun s => s == "." || s == ""
  match parts with
  | [] => return (path, none)
  | name :: rest =>
    let parents := rest.dropWhile fun s => s.isEmpty || s == "."
    let dir := match parents with
      | [] => if path.startsWith "/" then "/" else if path.startsWith "./" then "." else ""
      | _ => String.intercalate "/" parents.reverse
    if name == ".." then return (path, none)
    return (dir, some name)

def join (dir name : String) : String :=
  if dir.isEmpty || dir.endsWith "/" then dir ++ name else dir ++ "/" ++ name

def nextName (path : String) : String :=
  let (dir, name) := parentName path
  join dir ("_" ++ name.getD "")

def hasNul (s : String) : Bool := s.contains (Char.ofNat 0)

def existsPath (path : String) : Call Bool := do
  if hasNul path then return false
  match ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes path) true))).toSys hFs with
  | .ok _ => return true
  | _ => return false

def mkdirParents (dst : String) : Call Unit := do
  let (dir, _) := parentName dst
  if dir.isEmpty || hasNul dir then return ()
  let _ ← (FsLib.mkdirP hFs (bytes dir)).step ()
  return ()

def renameFile (src dst : String) : Call (Except String Unit) := do
  if hasNul src || hasNul dst then return .error "file name contained an unexpected NUL byte"
  let r ← FreeSys.call (PolyOp.mutate (.graph (.rename none (bytes src) none (bytes dst) false false))).toSys hFs
  return toResult r

abbrev Pairs := List (String × String)
-- The loaded JSON object is unordered. The reference uses process-seeded
-- iteration; its successful inverse map, in contrast, is ordered by output.
def mapOrder (pairs : Pairs) : Call Pairs := do
  if pairs.length ≤ 1 then return pairs
  let r ← FreeSys.call (PolyOp.observe (.entropy 8)).toSys hClock
  let k : UInt64 := match r with
    | .ok buf => buf.foldl (fun n b => 256*n+b.toUInt64) 0
    | _ => 0
  let ranked := pairs.map fun kv =>
    let x := (hash kv.1) ^^^ k
    let x := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9
    let x := (x ^^^ (x >>> 27)) * 0x94d049bb133111eb
    (x ^^^ (x >>> 31), kv)
  return (ranked.mergeSort (fun a b => decide (a.1 ≤ b.1))).map Prod.snd

structure Journal where
  inverse : Std.TreeMap String String := {}
  failures : List String := []

structure Cursor where
  todo : Pairs
  candidate : Option String := none
  journal : Journal := {}

def renameAll (cfg : Config) (pairs : Pairs) : Machine Cursor Journal :=
  ⟨{todo := pairs}, fun cur => do
    match cur.todo with
    | [] => return .inr cur.journal
    | (src, proposed) :: todo =>
      let log := cur.journal
      let dst := cur.candidate.getD proposed
      let record := fun (j : Journal) => Sum.inl ({ todo, journal := j } : Cursor)
      let success := fun _ : Unit => record {log with inverse := log.inverse.insert dst src}
      if src == proposed then return success ()
      if !cfg.overwrite && (← existsPath dst) then
        return .inl {cur with candidate := some (nextName dst)}
      if cfg.mkdir then mkdirParents dst
      if cfg.test then return success ()
      match ← renameFile src dst with
      | .ok _ => return success ()
      | .error e =>
        let line := "[error] unable to rename '" ++ src ++ "': " ++ e ++ "\n"
        return record {log with failures := line :: log.failures}⟩

end Nom.Files
