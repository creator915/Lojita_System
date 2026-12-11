import Xq.Types
import Xq.Cli
import Xq.Codec
import Xq.Pager
import Xq.Convert
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
namespace Xq.Main
open Xq.Types LojitaCtx.Posix LojitaCtx.Io

def fdCap : .fdIoCap ∈ CoreCaps := .head _
def fsCap : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def ttyCap : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def envCap : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def bytes (s : String) : Bytes := s.toUTF8.data.toList
def eno : Errno → String
  | .ENOENT => "no such file or directory" | .EACCES => "permission denied"
  | .ENOTDIR => "not a directory" | .EISDIR => "is a directory" | .EROFS => "read-only file system"
  | .EPERM => "operation not permitted" | .ENOSPC => "no space left on device"
  | .ENAMETOOLONG => "file name too long" | .EMFILE => "too many open files"
  | .ELOOP => "too many levels of symbolic links" | .EIO => "input/output error"
  | e => "errno " ++ toString e.code

abbrev Files := List (String × Fd)
abbrev Output := List (Fd × Bytes)

structure Job extends Opts where
  pager : Bool := false
  pages : List Bytes := []

inductive St where
  | page (state : Xq.Pager.State)
  | start
  | opening (opts : Job) (names : List String) (rev : Files)
  | nextFile (opts : Job) (remaining : Files) (code : UInt32)
  | reading (opts : Job) (file : String) (fd : Fd) (more : Files) (s : ReadProgress)
  | emit (opts : Job) (more : Files) (parts : Output) (code : UInt32)
  | writing (opts : Job) (more : Files) (parts : Output) (code : UInt32) (fd : Fd) (s : WriteProgress)

def send (r : Result) (o : Job := {}) (more : Files := []) : St :=
  .emit o more [(1,r.payload),(2,bytes r.err)] r.code

def stderrFail (msg : String) : Result := {err := "Error: " ++ msg ++ "\n",code := 1}

def close (fd : Fd) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys fdCap
  return ()

def closeInputs (fs : Files) : FreeSys CoreCaps Unit := do
  for (_,fd) in fs do
    if fd != 0 then close fd

def argError := stderrFail "query option (-q) is missed for attribute selection"

def ready (o : Job) (fs : Files) : FreeSys CoreCaps St := do
  if o.inPlace && (fs.length != 1 || fs.head?.map Prod.snd == some 0) then
    closeInputs fs
    return send (stderrFail "in-place formatting requires a file path (and only one file path)")
  if o.query.isEmpty && !o.attr.isEmpty then
    closeInputs fs
    return send argError
  return .nextFile o fs 0

def osBool (r : Ret Bool) := match r with | .ok v => v | _ => false

def initApp : FreeSys CoreCaps St := do
  let .ok args ← FreeSys.call (PolyOp.getAttr .args).toSys envCap | return send (stderrFail "cannot read arguments")
  match Xq.Cli.parse (args.map (fun b => Xq.Codec.utf8 b)) with
  | .error r => return send r
  | .ok (opts,names) =>
    let ttyIn ← FreeSys.call (PolyOp.getAttr (.isatty 0)).toSys ttyCap
    if names.isEmpty && osBool ttyIn then
      match Xq.Cli.parse ["--help"] with
      | .error r => return send r
      | .ok _ => return send (ok "")
    let ttyOut ← FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys ttyCap
    let vars ← FreeSys.call (PolyOp.getAttr .environ).toSys envCap
    let env := match vars with | .ok xs => xs | _ => []
    let var := fun (k : String) => env.lookup (bytes k)
    let color := !opts.inPlace && (var "NO_COLOR").getD [] == [] && (opts.color || (osBool ttyOut && !opts.noColor && var "TERM" != some (bytes "dumb")))
    let o : Job := {toOpts := {opts with color}, pager := !opts.inPlace && var "PAGER" == some (bytes "less")}
    if names.isEmpty then ready o [("",0)] else return .opening o names []

def readError (o : Job) (path : String) (e : Errno) : Result :=
  let msg := "read " ++ path ++ ": " ++ eno e
  if !o.query.isEmpty || !o.xpath.isEmpty || !o.extract.isEmpty then fail msg
  else if o.json then fail ("error while reading content: " ++ msg) else if o.html then fail msg else fail "unknown content type: 3"

def finished (o : Job) (path : String) (fd : Fd) (more : Files) (r : Result) : FreeSys CoreCaps St := do
  if fd != 0 then close fd
  if o.pager then
    if !more.isEmpty then
      let s := if r.code == 1 then bytes ((r.out.take r.written).toString) else r.payload
      return .nextFile {o with pages := s::o.pages} more 0
    if r.code != 0 then
      let s := (r.out.drop r.written).toString
      return send {r with out := s}
    return .page (.launch (r.payload::o.pages).reverse.flatten)
  if !o.inPlace then
    if !more.isEmpty && r.code == 1 then
      let s := (r.out.take r.written).toString
      return send (ok s) o more
    return send r o more
  if r.code != 0 then
    return send {r with out := (r.out.drop r.written).toString} o more
  let output ← FreeSys.call (PolyOp.acquire (.openFile none (bytes path) {access := .writeOnly, trunc := true, create := true, cloexec := true} 0o666)).toSys fsCap
  match output with
  | .ok dst => return .emit o more [(dst,r.payload)] 0
  | .err e => return send (fail ("open " ++ path ++ ": " ++ eno e)) o more
  | _ => return send (fail ("open " ++ path ++ ": resource temporarily unavailable")) o more

def step : St → FreeSys CoreCaps (St ⊕ UInt32)
  | .page state => do
    match ← Xq.Pager.step state with
    | .inl next => return .inl (.page next)
    | .inr c => return .inr c
  | .start => do return .inl (← initApp)
  | .opening o [] rev => do return .inl (← ready o rev.reverse)
  | .opening o (s::ss) rev => do
    let r ← FreeSys.call (PolyOp.acquire (.openFile none (bytes s) {cloexec := true} 0)).toSys fsCap
    match r with
    | .ok fd => return .inl (.opening o ss ((s,fd)::rev))
    | .err e =>
      closeInputs rev
      return .inl (send (stderrFail ("open " ++ s ++ ": " ++ eno e)))
    | _ =>
      closeInputs rev
      return .inl (send (stderrFail ("open " ++ s ++ ": resource temporarily unavailable")))
  | .nextFile _ [] c => pure (.inr c)
  | .nextFile o ((s,fd)::rest) _ =>
    pure (.inl (.reading o s fd rest (.ready {fd})))
  | .reading o path fd rest s => do
    let r ← (readAll fdCap {fd}).step s
    match r with
    | .inl next => return .inl (.reading o path fd rest next)
    | .inr (r,_) =>
      let out := match r with
        | .ok bs => Xq.Convert.run o.toOpts bs
        | .err e => readError o path e
        | _ => fail "resource temporarily unavailable"
      return .inl (← finished o path fd rest out)
  | .emit o rest [] code => pure (.inl (.nextFile o rest code))
  | .emit o rest ((fd,bs)::msgs) c =>
    pure (.inl (.writing o rest msgs c fd (.ready {fd, remaining := bs})))
  | .writing o rest msgs c fd s => do
    match ← (writeAll fdCap {fd, remaining := []}).step s with
    | .inl next => return .inl (.writing o rest msgs c fd next)
    | .inr (r,_) =>
      if fd > 2 then close fd
      match r with
      | .ok () => return .inl (.emit o rest msgs c)
      | _ => return .inl (.emit o rest msgs 1)

def app : PosixMachine CoreCaps St UInt32 := ⟨.start,step⟩

end Xq.Main
