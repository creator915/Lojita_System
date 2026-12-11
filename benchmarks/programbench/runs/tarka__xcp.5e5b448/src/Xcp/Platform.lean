import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Xcp.Types
namespace Xcp.Platform
open LojitaCtx.Posix LojitaCtx.Io Xcp.Types

abbrev F := FreeSys CoreCaps
def ioCap : .fdIoCap ∈ CoreCaps := .head _
def fsCap : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def ttyCap : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def timeCap : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def envCap : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def procCap : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

def bytes (s : String) : Bytes := s.toUTF8.data.toList
def str (xs : Bytes) := (String.fromUTF8? xs.toByteArray).getD ""
def quoted (s : String) := reprStr s

def value {α : Type} (r : Ret α) (d : α) : α :=
  match r with | .ok a => a | _ => d
def asOpt {α : Type} (r : Ret α) : Option α :=
  match r with | .ok a => some a | _ => none
def fault {α : Type} (r : Ret α) : Errno :=
  match r with | .err e => e | _ => .EAGAIN

def osError (e : Errno) : String :=
  let msg := match e with
    | .ENOENT => "No such file or directory"
    | .EACCES => "Permission denied"
    | .EPERM => "Operation not permitted"
    | .EISDIR => "Is a directory"
    | .ENOTDIR => "Not a directory"
    | .EEXIST => "File exists"
    | .EIO => "Input/output error"
    | .EINVAL => "Invalid argument"
    | .EROFS => "Read-only file system"
    | .ENOSPC => "No space left on device"
    | .ENAMETOOLONG => "File name too long"
    | .ELOOP => "Too many levels of symbolic links"
    | .EMFILE => "Too many open files"
    | .ENXIO => "No such device or address"
    | .EOPNOTSUPP => "Operation not supported"
    | .EBADF => "Bad file descriptor"
    | .EPIPE => "Broken pipe"
    | .ESPIPE => "Illegal seek"
    | .EAGAIN => "Resource temporarily unavailable"
    | .EINTR => "Interrupted system call"
    | _ => "Unknown error"
  msg ++ " (os error " ++ toString e.code ++ ")"

def stat (p : String) (follow := true) : F (Ret StatObs) :=
  FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes p) follow))).toSys fsCap
def fstat (fd : Fd) : F (Ret StatObs) :=
  FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys ioCap
def readLink (p : String) : F (Ret Bytes) :=
  FreeSys.call (PolyOp.getAttr (.readlink none (bytes p))).toSys fsCap
def graph (op : GraphEdit) : F (Ret Unit) :=
  match op with
  | .mkdir d p m => FreeSys.call (PolyOp.mutate (.graph (.mkdir d p m))).toSys fsCap
  | .mkfifo d p m => FreeSys.call (PolyOp.mutate (.graph (.mkfifo d p m))).toSys fsCap
  | .unlink d p r => FreeSys.call (PolyOp.mutate (.graph (.unlink d p r))).toSys fsCap
  | .symlink t d p => FreeSys.call (PolyOp.mutate (.graph (.symlink t d p))).toSys fsCap
  | .hardlink d p e q f => FreeSys.call (PolyOp.mutate (.graph (.hardlink d p e q f))).toSys fsCap
  | .rename d p e q n x => FreeSys.call (PolyOp.mutate (.graph (.rename d p e q n x))).toSys fsCap
def openFile (p : String) (flags : OpenFlags := {}) (mode := 0o666) : F (Ret Fd) :=
  FreeSys.call (PolyOp.acquire (.openFile none (bytes p) {flags with cloexec := true} mode)).toSys fsCap
def close (fd : Fd) : F Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys ioCap

def isDir (r : Ret StatObs) : Bool :=
  match r with | .ok st => st.kind == .directory | _ => false

def join (p q : String) : String :=
  if p.isEmpty || q.startsWith "/" then q
  else if p.endsWith "/" || q.isEmpty then p ++ q
  else p ++ "/" ++ q

def parts (s : String) : List String :=
  (s.splitOn "/").filter (!·.isEmpty)

-- Path equality ignores repeated separators and interior "." components,
-- but the initial "./" is a distinct component.
def norm (s : String) : String :=
  let start := if s.startsWith "/" then "/" else if (parts s).head? == some "." then "./" else ""
  start ++ String.intercalate "/" ((parts s).filter (· != "."))

def baseName (p : String) : String :=
  let name := (parts (norm p)).getLast?.getD ""
  if name == "." || name == ".." then "" else name

def parent (s : String) : String :=
  let p := String.ofList ((s.toList.reverse.dropWhile (· != '/')).reverse)
  if p.isEmpty then "." else p

def createDirs (path : String) : F (Ret Unit) := do
  if let .err .ENOTDIR ← stat path then return .err .ENOTDIR
  let mut cur := if path.startsWith "/" then "/" else ""
  for part in parts path do
    cur := join cur part
    if !(isDir (← stat cur)) then
      let r ← graph (.mkdir none (bytes cur) 0o777)
      if (asOpt r).isNone && !(isDir (← stat cur)) then return r
  return .ok ()

-- Resolve components one by one, interpreting link targets relative to the
-- containing directory, not to the original current directory.
def resolve (cwd path : String) : F (Except Errno String) :=
  go 41 "/" (parts (join cwd path)) where
  go (links : Nat) (dir : String) (rest : List String) : F (Except Errno String) := do
    match links, rest with
    | 0, _ => return .error .ELOOP
    | _, [] => return .ok dir
    | n+1, x :: xs =>
      if x == "." then go (n+1) dir xs
      else if x == ".." then go (n+1) ("/" ++ String.intercalate "/" (parts dir).dropLast) xs
      else
        let p := join dir x
        let r ← stat p false
        let .ok st := r | return .error (fault r)
        if st.kind == .symlink then
          let l ← readLink p
          let .ok bs := l | return .error (fault l)
          let tgt := str bs
          go n (if tgt.startsWith "/" then "/" else dir) (parts tgt ++ xs)
        else go (n+1) p xs
  termination_by (links, rest.length)

def writeBytes (fd : Fd) (data : ByteArray) (pos : Option Nat := none) : F (Ret Unit) :=
  go (data.size + 8) 0 where
  go : Nat → Nat → F (Ret Unit)
    | 0, _ => pure (.err .EIO)
    | n+1, done => do
      if done >= data.size then return .ok ()
      let buf := if done == 0 then data else data.extract done data.size
      let r : Ret Nat ← match pos with
        | none => FreeSys.call (PolyOp.mutate (.stream fd buf none)).toSys ioCap
        | some x => FreeSys.call (PolyOp.mutate (.stream fd buf (some (x + done)))).toSys ioCap
      match r with
      | .ok 0 => return .err .EIO
      | .ok k => go n (done+k)
      | .err .EINTR => go n done
      | _ => return .err (fault r)

def emit (fd : Fd) (s : String) : F Unit := do
  if !s.isEmpty then
    let _ ← writeBytes fd s.toUTF8

def output (out : Output) : F UInt32 := do
  emit 1 out.stdout
  emit 2 out.stderr
  return out.code

def clock (wall := false) : F Nat := do
  if wall then return value (← FreeSys.call (PolyOp.getAttr (.clock true)).toSys timeCap) 0
  else return value (← FreeSys.call (PolyOp.getAttr (.clock false)).toSys timeCap) 0

def pad2 (n : Nat) : String := (if n < 10 then "0" else "") ++ toString n

def hhmmss (sec : Nat) : String :=
  pad2 (sec / 3600 % 24) ++ ":" ++ pad2 (sec / 60 % 60) ++ ":" ++ pad2 (sec % 60)

structure Context where
  o : Options
  cwd : String
  color : Bool
  width : Nat
  started : Nat
  deriving Inhabited

def logLine (c : Context) (level msg : String) : F Unit := do
  let code := match level with | "INFO" => "34" | "WARN" => "33" | "ERROR" => "31" | _ => "36"
  let label := "[" ++ level ++ "] "
  let label := if c.color then "\x1b[0m\x1b[" ++ code ++ "m" ++ label ++ "\x1b[0m" else label
  let t ← clock true
  emit (if level == "ERROR" then 2 else 1) (hhmmss (t/1000000000) ++ " " ++ label ++ msg ++ "\n")

def info (c : Context) (s : String) : F Unit :=
  if c.o.verbose > 0 then logLine c "INFO" s else pure ()

def debugMsg (c : Context) (tid : Nat) (name msg : String) : F Unit :=
  if c.o.verbose > 1 then logLine c "DEBUG" ("(" ++ toString tid ++ ") " ++ name ++ ": " ++ msg)
  else pure ()

def received (c : Context) (s : String) : F UInt32 := do
  logLine c "ERROR" ("Received error: " ++ s)
  output (failure s)

-- A traversal may suspend to run a complete, descriptor-bracketed directory
-- or ignore-file read. Only the result, never a borrowed fd, reaches k.
inductive Pending (S : Type) where
  | run (st : S)
  | listing (p : Bytes) (st : Option (Fd × List DirEntry)) (k : Ret (List DirEntry) → S)
  | reading (p : Bytes) (st : Option (Fd × ReadProgress)) (k : Ret Bytes → S)

abbrev Step (S A : Type) := F (Pending S ⊕ A)

def drive {S A : Type} (init : S) (act : S → Step S A) : PosixMachine CoreCaps (Pending S) A :=
  ⟨.run init, fun
  | .run st => act st
  | .listing p st k => do
    match ← (FsLib.readDir ioCap fsCap p).step st with
    | .inl next => return .inl (.listing p next k)
    | .inr result => return .inl (.run (k result))
  | .reading p st k => do
    match ← (FsLib.readFileAll ioCap fsCap p).step st with
    | .inl next => return .inl (.reading p next k)
    | .inr result => return .inl (.run (k result))⟩

end Xcp.Platform
