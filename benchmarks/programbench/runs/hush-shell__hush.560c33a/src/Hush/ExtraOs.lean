import Hush.Types
import Hush.Runtime
import Hush.RandomStream
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
namespace Hush.ExtraOs
open Hush.Types Hush.Runtime LojitaCtx.Posix

def clockCap : .clockCap ∈ CoreCaps := by decide

def syscall {cls : OpClass} (op : PolyOp cls) (cap : op.cap ∈ CoreCaps) :
    FreeSys CoreCaps (Ret op.Result) := FreeSys.call op.toSys cap

def retryIntr {α : Type} (act : FreeSys CoreCaps (Ret α)) : Nat → FreeSys CoreCaps (Ret α)
  | 0 => act
  | n+1 => do
    match ← act with
    | .err .EINTR => retryIntr act n
    | v => return v

def osMessage (e : Errno) : String :=
  let s := match e with
    | .ENOENT => "No such file or directory"
    | .EACCES => "Permission denied"
    | .ENOTDIR => "Not a directory"
    | .EISDIR => "Is a directory"
    | .EINVAL => "Invalid argument"
    | .EINTR => "Interrupted system call"
    | .EBADF => "Bad file descriptor"
    | .ENAMETOOLONG => "File name too long"
    | .ELOOP => "Too many levels of symbolic links"
    | .ERANGE => "Numerical result out of range"
    | .EPERM => "Operation not permitted"
    | .EAGAIN => "Resource temporarily unavailable"
    | .EIO => "Input/output error"
    | _ => "OS error"
  s ++ " (os error " ++ toString e.code ++ ")"

def returned {α : Type} (ctx : Val) (ok : α → Val) : Ret α → Val
  | .ok v => ok v
  | .err e => .error (osMessage e) ctx
  | .wouldBlock _ => .error (osMessage .EAGAIN) ctx

def cwd : R Val := do
  return returned .nil (fun bytes => .str (unb bytes))
    (← liftM (retryIntr (syscall (.getAttr .cwd) hFs) 128))

def cd (path : String) : R Val := do
  if path.contains '\x00' then return .error "file name contained an unexpected NUL byte" .nil
  return returned .nil (fun _ => .nil)
    (← liftM (retryIntr (syscall (.setAttr (.chdir (.path (b path)))) hFs) 128))

-- No setenv syscall exists in the frozen ABI. Keep a VM-global export table
-- out of the lexical environment: a private, unnamed cell roots a heap object.
private def exportCell : String := "\x00std.export"
private def table (s : St) : Option Nat :=
  s.cells.findSome? fun
    | .iter k i => if k == exportCell then some i else none
    | _ => none

def exportKV (k v : String) : R Val := do
  if k.contains '=' || k.contains '\x00' then return .error "invalid export key" (.str k)
  if v.contains '\x00' then return .error "invalid export value" (.str v)
  let s ← get
  match table s with
  | some i =>
    let o := obj s i
    putObj i {o with fields := (k,.str v) :: o.fields.filter (fun kv => kv.1 != k)}
  | none =>
    let i ← alloc {fields := [(k,.str v)]}
    modify fun t => {t with cells := t.cells.push (.iter exportCell i)}
  return .nil

def env (k : String) : R Val := do
  let s ← get
  if let some i := table s then
    if let some value := (obj s i).fields.lookup k then return value
  return returned (.str k)
    (fun raw => ((raw.lookup (b k)).map (fun v => Val.str (unb v))).getD .nil)
    (← liftM (syscall (.getAttr .environ) hEnv))

-- Pass this result as SpawnSpec.envOverride when starting children of the VM.
-- Unchanged host entries keep their original bytes; re-exports replace rather
-- than duplicate a name.
def envOverride : R (Option (List (Bytes × Bytes))) := do
  let s ← get
  let some i := table s | return none
  let fs := (obj s i).fields.filterMap fun
    | (k, .str v) => some (b k,b v)
    | _ => none
  let host ← liftM (syscall (.getAttr .environ) hEnv)
  match host with
  | .ok es => return some (fs ++ es.filter fun e => (fs.lookup e.1).isNone)
  | .err e => throw (.panic (osMessage e))
  | .wouldBlock _ => throw (.panic (osMessage .EAGAIN))

private def readByte : FreeSys CoreCaps (Ret ByteArray) := do
  let act := syscall (.observe (.stream 0 1 none)) hIo
  match ← retryIntr act 128 with
  | .wouldBlock _ =>
    match ← retryIntr (syscall (.await (.poll [⟨0,1⟩] none false)) hIo) 128 with
    | .ok _ => retryIntr act 128
    | .err e => return .err e
    | .wouldBlock w => return .wouldBlock w
  | r => return r

-- Single-byte reads don't steal the next line from another call or a child.
private def line (keepLF : Bool) : Nat → Bytes → FreeSys CoreCaps (Ret Bytes)
  | 0, _ => pure (.err .ERANGE)
  | n+1, rev => do
    match ← readByte with
    | .ok buf =>
      let some byte := buf.data[0]? | return .ok rev.reverse
      if byte == 10 then return .ok (if keepLF then (byte::rev).reverse else rev.reverse)
      line keepLF n (byte::rev)
    | .err e => return .err e
    | .wouldBlock w => return .wouldBlock w

def readLine (keepLF := false) : R Val := do
  return returned .nil (fun bs => .str (unb bs)) (← liftM (line keepLF 16777217 []))

def sleepNs (ns : Nat) : R Val := do
  return returned .nil (fun _ => .nil) (← liftM (syscall (.await (.sleep ns)) clockCap))

-- State 1 is Runtime.St's unseeded sentinel. Other live states pack a u64
-- seed and word cursor, so a repeated explicit seed restarts the exact stream.
def reseed (seed : Int) : R Val := do
  modify fun s => {s with seed := RandomStream.initial (seed % (2^64 : Int)).toNat + 2}
  return .nil

private def initial : R Nat := do
  match ← liftM (retryIntr (syscall (.observe (.entropy 8)) clockCap) 128) with
  | .ok bs => return bs.data.foldl (fun x y => x*256+y.toNat) 0
  | _ =>
    match ← liftM (syscall (.getAttr (.clock false)) clockCap) with
    | .ok t => return Nat.mod t (2^64)
    | _ => return 1

private def nextWord : R Nat := do
  let s ← get
  let packed ← if s.seed < 2 then do pure (RandomStream.initial (← initial)) else pure (s.seed-2)
  let (w,newState) := RandomStream.draw packed
  modify fun t => {t with seed := newState + 2}
  return w

def rand : R Val := do return .float (RandomStream.unitFloat (← nextWord))

private def sample (width : Nat) : Nat → R Nat
  | 0 => throw (.panic "random sampler exhausted")
  | n+1 => do
    let prod := (← nextWord) * width
    -- Multiply-high with rejection, so ranges not dividing 2^64 are unbiased.
    if width == 2^64 then return prod / 2^64
    let zone := width * 2^(63-width.log2) - 1
    if prod % 2^64 > zone then sample width n else return prod / 2^64

def randint (lo hi : Int) : R Val := do
  if hi < lo then return .error "empty range" .nil
  let width := (hi-lo+1).toNat
  if width > 2^64 then return .error "range too large" .nil
  return .int (lo + (← sample width 1024))

end Hush.ExtraOs

