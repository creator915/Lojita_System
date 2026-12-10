import Argc.Process
import Argc.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace Argc.Actions

open LojitaCtx.Posix LojitaCtx.Io Argc.Types

def capIo : .fdIoCap ∈ CoreCaps := .head _
def capFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def capEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def bytes (s : String) : Bytes := s.toUTF8.data.toList
def string (xs : Bytes) := (String.fromUTF8? xs.toByteArray).getD ""

structure Config where
  args : List String
  env : Env
  cwd : String
  deriving Inhabited

def initConfig : FreeSys CoreCaps Config := do
  let args ← FreeSys.call (PolyOp.getAttr .args).toSys capEnv
  let env ← FreeSys.call (PolyOp.getAttr .environ).toSys capEnv
  let cwd ← FreeSys.call (PolyOp.getAttr .cwd).toSys capFs
  return {
    args := (match args with | .ok a => a.map string | _ => [])
    env := (match env with | .ok e => e.map (fun (k,v) => (string k,string v)) | _ => [])
    cwd := (match cwd with | .ok p => string p | _ => ".")
  }

inductive WritePolicy where
  | exclusive | append
  deriving BEq

inductive Effect where
  | display (fd : Nat) (text : String)
  | read (path : String)
  | save (path data : String) (mode : Nat)
  | writeAs (path data : String) (mode : Nat) (policy : WritePolicy)
  | entries (path : String)
  | stat (path : String)
  | mkdirs (path : String)
  | input
  | utility (cmd : Argc.Process.Command)
  | queryDirectory (m : PosixMachine CoreCaps (Option (Fd × List DirEntry)) String)

def Effect.Reply : Effect → Type
  | .display .. | .mkdirs .. | .save .. | .writeAs .. => Ret Unit
  | .read .. | .input => Ret Bytes
  | .entries .. => Ret (List DirEntry)
  | .utility _ => Argc.Process.Output
  | .queryDirectory _ => String
  | .stat .. => Ret StatObs

def Effect.StateTy : Effect → Type
  | .display .. => WriteProgress
  | .mkdirs .. | .stat .. => Unit
  | .read .. => Option (Fd × ReadProgress)
  | .save .. | .writeAs .. => Option (Fd × WriteProgress)
  | .utility _ => Argc.Process.Phase
  | .queryDirectory _ | .entries .. => Option (Fd × List DirEntry)
  | .input => ReadProgress

def Effect.machine : (e : Effect) → PosixMachine CoreCaps e.StateTy e.Reply
  | .display fd s => (writeAll capIo ⟨fd,bytes s,0⟩).map Prod.fst
  | .read p => FsLib.readFileAll capIo capFs (bytes p)
  | .save p s mode => FsLib.writeFileTrunc capIo capFs (bytes p) (bytes s) mode
  | .writeAs p s mode policy =>
    FsLib.withFd capIo (FreeSys.call (PolyOp.acquire (.openFile none (bytes p)
      {access := .writeOnly,create := true,excl := policy == .exclusive,append := policy == .append,cloexec := true} mode)).toSys capFs)
      fun fd => (writeAll capIo ⟨fd,bytes s,0⟩).map Prod.fst
  | .utility cmd => Argc.Process.invoke cmd
  | .queryDirectory m => m
  | .entries p => FsLib.readDir capIo capFs (bytes p)
  | .stat p => PosixMachine.ofFree (FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes p) true))).toSys capFs)
  | .mkdirs p => FsLib.mkdirP capFs (bytes p)
  | .input => (readAll capIo { fd := 0 }).map Prod.fst

inductive Job where
  | done (code : UInt32)
  | batch (tasks : List Job)
  | ask (e : Effect) (next : e.Reply → Job)

inductive Cursor where
  | select (job : Job)
  | working (e : Effect) (next : e.Reply → Job) (progress : e.StateTy)

inductive Turn where
  | nextStep (c : Cursor)
  | logged (fd : Nat) (s : String) (c : Cursor)
  | finished (rc : UInt32)
  | fork (tasks : List Job)

def tick (buffered : Bool) : Cursor → FreeSys CoreCaps Turn
  | .select (.done rc) => pure (.finished rc)
  | .select (.batch tasks) => pure (.fork tasks)
  | .select (.ask eff k) => match eff with
    | .display fd text => if buffered then pure (.logged fd text (.select (k (.ok ())))) else
        pure (.nextStep (.working (.display fd text) k (Effect.machine (.display fd text)).init))
    | e => pure (.nextStep (.working e k e.machine.init))
  | .working e k pos => do
    match ← e.machine.step pos with
    | .inl p => return .nextStep (.working e k p)
    | .inr a => return .nextStep (.select (k a))

structure Slot where
  idx : List Nat
  cur : Cursor
  revLog : List (Nat × String) := []

abbrev Transcript := List (List Nat × List (Nat × String))

structure Batch where
  ready : List Slot
  rotated : List Slot := []
  logs : Transcript := []
  failed : Bool := false

inductive Schedule where
  | single (c : Cursor)
  | many (batchState : Batch)

private def forkSlots (stem : List Nat) (jobs : List Job) : List Slot :=
  jobs.zipIdx.map fun (j,n) => {idx := stem ++ [n],cur := .select j}

private def flushLogs (logs : Transcript) (rc : UInt32) : Job :=
  let sorted := logs.mergeSort (fun a b => a.1 ≤ b.1)
  (sorted.flatMap (fun row => row.2.reverse)).foldr (fun (fd,v) tailJob =>
    Job.ask (.display fd v) (fun _ => tailJob)) (.done rc)

-- Each scheduler turn executes one finite narrow-waist round. Process-backed
-- commands use non-blocking reaps; their work can overlap in separate groups.
def engine (initial : Job) : PosixMachine CoreCaps Schedule UInt32 :=
  ⟨.single (.select initial), fun
    | .single c => do
      match ← tick false c with
      | .finished rc => return .inr rc
      | .nextStep d | .logged _ _ d => return .inl (.single d)
      | .fork js => return .inl (.many {ready := forkSlots [] js})
    | .many b => do
      match b.ready with
      | [] =>
        if b.rotated.isEmpty then
          return .inl (.single (.select (flushLogs b.logs (if b.failed then 1 else 0))))
        return .inl (.many {b with ready := b.rotated.reverse,rotated := []})
      | slot :: rest =>
        let b := {b with ready := rest}
        match ← tick true slot.cur with
        | .nextStep c => return .inl (.many {b with rotated := {slot with cur := c} :: b.rotated})
        | .logged fd t c =>
          let slot := {slot with cur := c, revLog := (fd,t) :: slot.revLog}
          return .inl (.many {b with rotated := slot :: b.rotated})
        | .finished rc =>
          return .inl (.many {b with failed := b.failed || rc != 0,logs := (slot.idx,slot.revLog) :: b.logs})
        | .fork js =>
          return .inl (.many {b with ready := rest ++ forkSlots slot.idx js,logs := (slot.idx,slot.revLog) :: b.logs})⟩

def output (s : String) (n : UInt32 := 0) : Job :=
  .ask (.display 1 s) (fun _ => .done n)
def failure (s : String) (n : UInt32 := 1) : Job :=
  .ask (.display 2 (s ++ "\n")) (fun _ => .done n)

def baseName (path : String) := (path.splitOn "/").getLast?.getD ""
def dirName (path : String) :=
  let d := String.intercalate "/" (path.splitOn "/").dropLast
  if d.isEmpty then (if path.startsWith "/" then "/" else ".") else d
def joinPath (dir name : String) :=
  if name.startsWith "/" then name else if dir.isEmpty || dir.endsWith "/" then dir ++ name else dir ++ "/" ++ name
def errDesc (e : Errno) : String :=
  (match e with
    | .ENOENT => "No such file or directory" | .ENOTDIR => "Not a directory"
    | .EISDIR => "Is a directory" | .EACCES | .EPERM => "Permission denied"
    | .EEXIST => "File exists" | .EROFS => "Read-only file system"
    | .ENOSPC => "No space left on device" | .ELOOP => "Too many levels of symbolic links"
    | .ENAMETOOLONG => "File name too long" | _ => "Input/output error") ++ " (os error " ++ toString e.code ++ ")"

end Argc.Actions
