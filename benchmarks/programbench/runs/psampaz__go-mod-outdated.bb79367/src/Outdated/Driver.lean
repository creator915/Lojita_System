import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Outdated.Types
import Outdated.JsonRead
import Outdated.Decode
import Outdated.Report
namespace Outdated.Driver
open LojitaCtx.Posix LojitaCtx.Io Outdated.Types Outdated.Report

abbrev ReadJson := Outdated.JsonRead.Cursor → Bytes → Bool → Outdated.JsonRead.Scanned
abbrev ReadFlags := String → List String → Except (UInt32 × String) Flags

structure Inbox where
  cursor : Outdated.JsonRead.Cursor := Outdated.JsonRead.start
  pending : Bytes := []
  eof : Bool := false
  table : Summary := {}

inductive Phase where
  | start
  | consume (flags : Flags) (input : Inbox)
  | diagnostic (message : String)
  | readZone (seconds : Nat) (msg : String) (path : Bytes) (state : Option (Fd × ReadProgress))
  | write (code : UInt32) (out : WriteProgress)

private def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
private def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
private def hFd : .fdIoCap ∈ CoreCaps := .head _

private abbrev Round := FreeSys CoreCaps (Phase ⊕ UInt32)

private def emit (fd : Fd) (s : String) (code : UInt32) : Phase :=
  .write code (.ready { fd, remaining := s.toUTF8.data.toList })

private def argString (b : Bytes) := Outdated.JsonRead.repairedText b.toByteArray

private def bytes (s : String) : Bytes := s.toUTF8.data.toList

/-- Resolve the system timezone only when printing a dated diagnostic. -/
private def zonePath : FreeSys CoreCaps (Option Bytes) := do
  let env : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let loc := match env with
    | .ok vars => (vars.find? (fun (kv : Bytes × Bytes) => kv.1 == bytes "TZ")).map (fun (kv : Bytes × Bytes) => argString kv.2)
    | _ => none
  let some name := loc | return some (bytes "/etc/localtime")
  let name := if name.startsWith ":" then (name.drop 1).toString else name
  if name == "/etc/localtime" then return some (bytes name)
  if name.isEmpty || name == "UTC" then return none
  let dir := "/usr/share/zoneinfo/"
  let rel := if name.startsWith dir then (name.drop dir.length).toString else name
  if (rel.splitOn "/").any (fun part => part.isEmpty || part == "." || part == "..") then return none
  return some (bytes (dir ++ rel))

private def start (parseArgs : ReadFlags) : Round := do
  let prg ← FreeSys.call (PolyOp.getAttr .argv0).toSys hEnv
  let args ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let argv0 := match prg with | .ok b => argString b | _ => "go-mod-outdated"
  let xs := match args with | .ok a => a.map argString | _ => []
  match parseArgs argv0 xs with
  | .ok flags => return .inl (.consume flags {})
  | .error (code, message) => return .inl (emit 2 message code)

private def strerror (e : Errno) : String :=
  match e with
  | .EBADF => "bad file descriptor"
  | .EISDIR => "is a directory"
  | .EACCES => "permission denied"
  | .EAGAIN => "resource temporarily unavailable"
  | .EINTR => "interrupted system call"
  | .EIO => "input/output error"
  | .EINVAL => "invalid argument"
  | .EPERM => "operation not permitted"
  | _ => "errno " ++ toString e.code

private def readError (e : Errno) : Phase := .diagnostic ("read /dev/stdin: " ++ strerror e)

private def waitForInput (f : Flags) (s : Inbox) : Round := do
  let p ← FreeSys.call (PolyOp.await (.poll [{fd := 0, events := 1}] none false)).toSys hFd
  match p with
  | .err .EINTR => return .inl (.consume f s)
  | .err e => return .inl (readError e)
  | _ => return .inl (.consume f s)

private def refill (f : Flags) (s : Inbox) : Round := do
  let chunk ← FreeSys.call (PolyOp.observe (.stream 0 65536 none)).toSys hFd
  match chunk with
  | .ok ba => return .inl (.consume f (if ba.isEmpty then {s with eof := true}
      else {s with pending := ba.data.toList}))
  | .err .EINTR => return .inl (.consume f s)
  | .err .EAGAIN | .wouldBlock _ => waitForInput f s
  | .err e => return .inl (readError e)

/-- Reproducible portion of the Go diagnostic. The addresses/argument dumps
    in a native traceback vary even between runs of the reference executable. -/
private def timestampPanic : String :=
  "panic: runtime error: invalid memory address or nil pointer dereference\n" ++
  "[signal SIGSEGV: segmentation violation code=0x1 addr=0x0 pc=...]\n\n" ++
  "goroutine 1 [running]:\n" ++
  "github.com/psampaz/go-mod-outdated/internal/mod.(*Module).InvalidTimestamp(...)\n" ++
  "\t/workspace/internal/mod/mod.go:39 +0x97\n" ++
  "github.com/psampaz/go-mod-outdated/internal/runner.renderTable(...)\n" ++
  "\t/workspace/internal/runner/runner.go:85 +0x3ea\n" ++
  "github.com/psampaz/go-mod-outdated/internal/runner.Run(...)\n" ++
  "\t/workspace/internal/runner/runner.go:42 +0x3f8\n" ++
  "main.main()\n\t/workspace/main.go:19 +0x1a5\n"

private def consume (next : ReadJson) (parseTime : Outdated.Decode.TimeParser)
    (render : String → List Row → String) (f : Flags) (s : Inbox) : Round := do
  match next s.cursor s.pending s.eof with
  | .more resume => refill f {s with cursor := resume, pending := []}
  | .stop =>
    if s.table.missingUpdateTime then
      -- Reproduce the failure without dereferencing a missing timestamp.
      return .inl (emit 2 timestampPanic 2)
    else
      let code := if f.ci && s.table.outdated then 1 else 0
      return .inl (emit 1 (render f.style s.table.rowsRev.reverse) code)
  | .value j rest =>
    match Outdated.Decode.decode parseTime j with
    | .error e => return .inl (.diagnostic e)
    | .ok m => return .inl (.consume f {s with cursor := Outdated.JsonRead.start, pending := rest, table := collect f s.table m})
  | .error e => return .inl (.diagnostic e)

def machine (parseArgs : ReadFlags) (next : ReadJson) (parseTime : Outdated.Decode.TimeParser)
    (render : String → List Row → String) (stamp : Nat → String)
    (offsetAt : ByteArray → Nat → Option Int) : PosixMachine CoreCaps Phase UInt32 :=
  ⟨.start, fun
    | .start => start parseArgs
    | .consume f s => consume next parseTime render f s
    | .diagnostic e => do
      let now : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock
      let sec := match now with | .ok ns => ns / 1000000000 | _ => 0
      match ← zonePath with
      | some path => return .inl (.readZone sec e path none)
      | none => return .inl (emit 2 (stamp sec ++ " " ++ e ++ "\n") 0)
    | .readZone sec e path st => do
      match ← (FsLib.readFileAll hFd hFs path).step st with
      | .inl st' => return .inl (.readZone sec e path st')
      | .inr res =>
        let off := match res with
          | .ok bs => (offsetAt bs.toByteArray sec).getD 0
          | _ => 0
        return .inl (emit 2 (stamp (Int.ofNat sec + off).toNat ++ " " ++ e ++ "\n") 0)
    | .write code w => do
      match ← (writeAll hFd {fd := 1, remaining := []}).step w with
      | .inl w' => return .inl (.write code w')
      | .inr _ => return .inr code⟩

end Outdated.Driver
