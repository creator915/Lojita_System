import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.PosixFunctor
import Tparse.Types
namespace Tparse.Runtime

open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle Tparse.Types

abbrev Reply := UInt32 × String × String
abbrev Writes := List (Fd × Bytes)

structure LineStep (S : Type) where
  state : S
  out : String := ""
  logText : String := ""
  rawEcho : Bool := false
  err : String := ""

structure Driver (S : Type) where
  options : List String → Except Reply Options
  init : S
  line : Options → S → String → Except String (LineStep S)
  valid : Bool → S → Bool
  report : Options → S → Option S → Reply

def bytes (s : String) : Bytes := s.toUTF8.data.toList
private def continuation (x : UInt8) : Bool := 0x80 ≤ x && x ≤ 0xbf

-- Match encoding/json's replacement of each invalid input byte, without
-- losing adjacent well-formed non-ASCII scalars in the same output field.
private def repair (budget : Nat) (bs : Bytes) (out : String) : String :=
  match budget, bs with
  | 0, _ | _, [] => out
  | n+1, a :: xs =>
    if a < 128 then repair n xs (out.push (Char.ofNat a.toNat))
    else if 0xc2 ≤ a && a ≤ 0xdf then
      match xs with
      | b :: tail =>
        if continuation b then
          repair n tail (out.push (Char.ofNat ((a.toNat - 0xc0) * 64 + b.toNat - 0x80)))
        else repair n xs (out.push '�')
      | [] => out.push '�'
    else if 0xe0 ≤ a && a ≤ 0xef then
      match xs with
      | b :: c :: tail =>
        if continuation b && continuation c && (a != 0xe0 || b >= 0xa0) && (a != 0xed || b < 0xa0) then
          repair n tail (out.push (Char.ofNat (((a.toNat - 0xe0) * 64 + b.toNat - 128) * 64 + c.toNat - 128)))
        else repair n xs (out.push '�')
      | _ => repair n xs (out.push '�')
    else if 0xf0 ≤ a && a ≤ 0xf4 then
      match xs with
      | b :: c :: d :: tail =>
        if continuation b && continuation c && continuation d && (a != 0xf0 || b >= 0x90) && (a != 0xf4 || b < 0x90) then
          let code := (((a.toNat - 0xf0) * 64 + b.toNat - 128) * 64 + c.toNat - 128) * 64 + d.toNat - 128
          repair n tail (out.push (Char.ofNat code))
        else repair n xs (out.push '�')
      | _ => repair n xs (out.push '�')
    else repair n xs (out.push '�')

def decode (bs : Bytes) : String :=
  match String.fromUTF8? bs.toByteArray with
  | some s => s
  | none => repair bs.length bs ""

def fdCap : .fdIoCap ∈ CoreCaps := .head _
def fsCap : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def envCap : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

private def closeFd (fd : Fd) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys fdCap
  return ()

private def sysMessage : Errno → String
  | .ENOENT => "no such file or directory"
  | .EINTR => "interrupted system call"
  | .EBADF => "bad file descriptor"
  | .EAGAIN => "resource temporarily unavailable"
  | .EACCES => "permission denied"
  | .ENOTDIR => "not a directory"
  | .EISDIR => "is a directory"
  | .EINVAL => "invalid argument"
  | .EMFILE => "too many open files"
  | .ENOSPC => "no space left on device"
  | .EROFS => "read-only file system"
  | .ENAMETOOLONG => "file name too long"
  | .ELOOP => "too many levels of symbolic links"
  | .EPERM => "operation not permitted"
  | .ENXIO => "no such device or address"
  | _ => "input/output error"

private def readFd (path : String) : FreeSys CoreCaps (Ret Fd) :=
  FreeSys.call (PolyOp.acquire (.openFile none (bytes path) {cloexec := true} 0)).toSys fsCap

private def createFd (path : String) : FreeSys CoreCaps (Ret Fd) :=
  FreeSys.call (PolyOp.acquire (.openFile none (bytes path)
    {access := .writeOnly, create := true, trunc := true, cloexec := true} 0o666)).toSys fsCap

private def writePart : Writes → FreeSys CoreCaps Writes
  | [] => pure []
  | (fd, bs) :: rest => do
    if bs.isEmpty then return rest
    let r : Ret Nat ← FreeSys.call (PolyOp.mutate (.stream fd bs.toByteArray none)).toSys fdCap
    match r with
    | .ok n => if n == 0 || n >= bs.length then return rest
               else return (fd,bs.drop n) :: rest
    | .err .EINTR => return (fd,bs) :: rest
    | .wouldBlock _ =>
      let _ ← FreeSys.call (PolyOp.await (.poll [{fd, events := 4}] none false)).toSys fdCap
      return (fd,bs) :: rest
    | _ => return rest

structure Input (S : Type) where
  opts : Options
  reader : BufReader
  logFd : Option Fd := none
  current : Option S := none
  state : S
  pending : Writes := []

inductive Stage (S : Type) where
  | start
  | scanning (i : Input S)
  | flushing (code : UInt32) (pending : Writes)

private def chunk (fd : Fd) (s : String) : Writes :=
  if s.isEmpty then [] else [(fd, bytes s)]

private def exitWith {S : Type} (r : Reply) : Stage S :=
  .flushing r.1 (chunk 1 r.2.1 ++ chunk 2 r.2.2)

private def closeLog (f : Option Fd) : FreeSys CoreCaps Unit :=
  match f with
  | none => pure ()
  | some fd => closeFd fd

private def prepare {S : Type} (d : Driver S) (o : Options) (logFd : Option Fd) : FreeSys CoreCaps (Stage S) := do
  if !o.file.isEmpty then
    match ← readFd o.file with
    | .ok fd => return .scanning {opts := o, reader := {fd}, logFd, state := d.init}
    | .err e => closeLog logFd; return exitWith (1, "", "open " ++ o.file ++ ": " ++ sysMessage e ++ "\n")
    | _ => closeLog logFd; return exitWith (1, "", "open " ++ o.file ++ ": resource temporarily unavailable\n")
  else
    match ← FreeSys.call (PolyOp.getAttr (.stat (.fd 0))).toSys fdCap with
    | .ok st =>
      if st.kind = .fifo then
        return .scanning {opts := o, reader := {fd := 0}, logFd, state := d.init}
      else
        closeLog logFd
        return exitWith (1,"","stdin must be a pipe, or use -file to open a go test output file\n")
    | _ => closeLog logFd; return exitWith (1,"","stdin must be a pipe, or use -file to open a go test output file\n")

private def start {S : Type} (d : Driver S) : FreeSys CoreCaps (Stage S) := do
  let args ← FreeSys.call (PolyOp.getAttr .args).toSys envCap
  let argv := match args with | .ok as => as.map decode | _ => []
  match d.options argv with
  | .error r => return exitWith r
  | .ok o =>
    let env ← FreeSys.call (PolyOp.getAttr .environ).toSys envCap
    let nc := match env with
      | .ok es => es.any fun (k,v) => k == bytes "NO_COLOR" && !v.isEmpty
      | _ => false
    let o := {o with nocolor := nc || o.nocolor}
    if o.followOutput.isEmpty then prepare d o none
    else
      match ← createFd o.followOutput with
      | .ok fd => prepare d o (some fd)
      | .err e => return exitWith (0,"","open " ++ o.followOutput ++ ": " ++ sysMessage e ++ "\n")
      | _ => return exitWith (0,"","open " ++ o.followOutput ++ ": resource temporarily unavailable\n")

private def warn {S : Type} (d : Driver S) (o : Options) (state : S) (verb : String) : Stage S :=
  let r := d.report o state none
  exitWith (r.1,r.2.1,"warning: failed to " ++ verb ++ " against file: " ++ o.compare ++ "\n" ++ r.2.2)

private def ended {S : Type} (d : Driver S) (i : Input S) (r : Except String S) : FreeSys CoreCaps (Stage S) := do
  if i.current.isSome || !i.opts.file.isEmpty then closeFd i.reader.fd
  closeLog i.logFd
  match i.current with
  | some now =>
    match r with
    | .ok old => if d.valid true old then return exitWith (d.report i.opts now (some old))
                 else return warn d i.opts now "parse"
    | .error _ => return warn d i.opts now "parse"
  | none =>
    match r with
    | .error e => return exitWith (1, "", e ++ "\n")
    | .ok now =>
      if i.opts.compare.isEmpty || !d.valid false now then return exitWith (d.report i.opts now none)
      match ← readFd i.opts.compare with
      | .ok fd => return .scanning {opts := i.opts, reader := {fd}, current := some now, state := d.init}
      | _ => return warn d i.opts now "open"

private def noEol (bs : Bytes) : Bytes :=
  let r := bs.reverse
  let r := match r with | 10 :: t => t | _ => r
  match r with | 13 :: t => t.reverse | _ => r.reverse

private def scan {S : Type} (d : Driver S) (i : Input S) : FreeSys CoreCaps (Stage S) := do
  if !i.pending.isEmpty then return .scanning {i with pending := ← writePart i.pending}
  let tooLong := "received scanning error: bufio.Scanner: token too long"
  match i.reader.inspect .line with
  | some (.ok none, _) => ended d i (.ok i.state)
  | some (.ok (some raw), reader) =>
    if raw.length > 65536 || (raw.length == 65536 && raw.getLast? != some 10) then
      ended d i (.error tooLong)
    else
      let opts := if i.current.isSome then {i.opts with progress := false, follow := false, followVerbose := false, followOutput := ""} else i.opts
      let token := noEol raw
      match d.line opts i.state (decode token) with
      | .error e => ended d i (.error e)
      | .ok u =>
        let echo (fd : Fd) (s : String) : Writes :=
          if u.rawEcho && !s.isEmpty then [(fd, token ++ [10])] else chunk fd s
        let out := echo 1 u.out
        let logWrites := match i.logFd with | some fd => echo fd u.logText | none => []
        return .scanning {i with reader, state := u.state, pending := out ++ logWrites ++ chunk 2 u.err}
  | some _ => ended d i (.error "received scanning error: input/output error")
  | none =>
    if i.reader.buf.size >= 65536 then return ← ended d i (.error tooLong)
    match ← FreeSys.call (PolyOp.observe (.stream i.reader.fd 65536 none)).toSys fdCap with
    | .ok data =>
      let reader := if data.isEmpty then {i.reader with eof := true} else i.reader.ingest data.data.toList
      return .scanning {i with reader}
    | .err .EINTR => return .scanning i
    | .wouldBlock _ =>
      let _ ← FreeSys.call (PolyOp.await (.poll [{fd := i.reader.fd, events := 1}] none false)).toSys fdCap
      return .scanning i
    | .err e =>
      let name := if i.current.isSome then i.opts.compare else if i.opts.file.isEmpty then "/dev/stdin" else i.opts.file
      ended d i (.error ("received scanning error: read " ++ name ++ ": " ++ sysMessage e))

def machine {S : Type} (d : Driver S) : PosixMachine CoreCaps (Stage S) UInt32 :=
  ⟨.start, fun
    | .start => return .inl (← start d)
    | .scanning i => return .inl (← scan d i)
    | .flushing code [] => pure (.inr code)
    | .flushing code ws => return .inl (.flushing code (← writePart ws))⟩

end Tparse.Runtime
