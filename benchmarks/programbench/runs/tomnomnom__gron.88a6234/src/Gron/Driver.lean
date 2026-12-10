import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import Gron.Types
import Gron.Args
import Gron.Process
namespace Gron.Driver
open LojitaCtx.Posix LojitaCtx.Io Gron.Types Gron.Args Gron.Process

def ioCap : .fdIoCap ∈ CoreCaps := .head _
def fsCap : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def envCap : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def ttyCap : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))

def errText (e : Errno) : String := match e with
  | .ENOENT => "no such file or directory" | .EISDIR => "is a directory"
  | .ENOTDIR => "not a directory" | .EPERM => "operation not permitted"
  | .EIO => "input/output error" | .EBADF => "bad file descriptor"
  | .EACCES => "permission denied" | .EINVAL => "invalid argument"
  | .ELOOP => "too many levels of symbolic links"
  | .ENAMETOOLONG => "file name too long" | .EMFILE => "too many open files"
  | .EAGAIN => "resource temporarily unavailable"
  | .ENXIO => "no such device or address" | .EPIPE => "broken pipe"
  | .ENOSPC => "no space left on device"
  | _ => "errno " ++ toString e.code

inductive Scan where
  | waiting
  | atom
  | string (escape : Bool)
  | group (depth : Nat) (quoted escape : Bool)
  | found
  deriving Inhabited

private def isWs (b : UInt8) := b == 32 || b == 9 || b == 10 || b == 13

-- Locate a complete outer value so a producer needn't close an open pipe.
-- Value validation itself is exclusively the JSON decoder's job.
def advance (s : Scan) (b : UInt8) : Scan :=
  match s with
  | .found => .found
  | .waiting =>
    if isWs b then .waiting
    else if b == 123 || b == 91 then .group 1 false false
    else if b == 34 then .string false
    else .atom
  | .atom =>
    if isWs b || b == 93 || b == 125 || b == 123 || b == 91 || b == 34 then .found else .atom
  | .string esc =>
    if esc then .string false else if b == 34 then .found else .string (b == 92)
  | .group d true esc =>
    if esc then .group d true false else .group d (b != 34) (b == 92)
  | .group d false _ =>
    if b == 34 then .group d true false
    else if b == 123 || b == 91 then .group (d+1) false false
    else if b == 125 || b == 93 then if d <= 1 then .found else .group (d-1) false false
    else .group d false false

inductive St (U : Type) where
  | start
  | web (c : Config) (state : U)
  | readInput (c : Config) (fd : Fd) (chunksRev : List ByteArray) (scan : Scan)
  | lines (c : Config) (fd : Fd) (index : Nat) (reader : ReadProgress)
  | write (fd : Fd) (buf : ByteArray) (offset : Nat) (after : St U)
  | close (fd : Fd) (code : UInt32)
  | done (code : UInt32)

private def emit (fd : Fd) (s : String) (after : St U) : St U :=
  if s.isEmpty then after else .write fd s.toUTF8 0 after

private def report (res : Result) (after : St U) : St U :=
  emit 1 res.out (emit 2 res.err after)

private def stdSource (c : Config) : Bool := c.source == "" || c.source == "-"

private def finishFd (c : Config) (fd : Fd) (code : UInt32) : St U :=
  if stdSource c then .done code else .close fd code

private def reportFd (c : Config) (fd : Fd) (res : Result) : St U :=
  report res (finishFd c fd res.code)

private def beginFd (h : Handlers) (c : Config) (fd : Fd) : St U :=
  if !c.opts.ungron && (c.opts.values || c.opts.stream) then
    let body := St.lines c fd 0 (.ready {fd})
    if c.opts.values then body else emit 1 (header h c.opts) body
  else .readInput c fd [] .waiting

private def readFailure (c : Config) (fd : Fd) (e : Errno) : St U :=
  let path := if stdSource c then "/dev/stdin" else c.source
  let msg := "read " ++ path ++ ": " ++ errText e
  let res : Result :=
    if c.opts.ungron then {code := 2, err := "failed to read input statements\n"}
    else if c.opts.values then {}
    else if c.opts.stream then streamErr msg
    else {code := 3, err := "failed to form statements: " ++ msg ++ "\n"}
  reportFd c fd res

private def endWhole (h : Handlers) (c : Config) (fd : Fd) (rev : List ByteArray) : St U :=
  let ba := rev.reverse.foldl ByteArray.append ByteArray.empty
  reportFd c fd (whole h c.opts (decode ba))

private def lineState (h : Handlers) (c : Config) (fd : Fd) (i : Nat)
    (line : Bytes) (reader : BufReader) : St U :=
  let s := decode line.toByteArray
  let s := if s.endsWith "\n" then (s.dropEnd 1).toString else s
  let res : Result := if c.opts.values then
      if s.utf8ByteSize >= 65536 then {}
      else h.reverse c.opts (s ++ "\n")
    else streamLine h c.opts i s
  if c.opts.values && s.utf8ByteSize >= 65536 then finishFd c fd 0
  else if res.code != 0 then reportFd c fd res
  else report res (.lines c fd (i+1) (.ready reader))

private def waitForFd (fd events : Nat) (retry fallback : St U) :
    FreeSys CoreCaps (St U ⊕ UInt32) := do
  match ← FreeSys.call (PolyOp.await (.poll [{fd, events}] none false)).toSys ioCap with
  | .ok _ | .err .EINTR => return .inl retry
  | _ => return .inl fallback

def step (h : Handlers) (isURL : String → Bool)
    (fetch : Config → PosixMachine CoreCaps U (Except String String)) :
    St U → FreeSys CoreCaps (St U ⊕ UInt32)
  | .start => do
    let argv ← FreeSys.call (PolyOp.getAttr .args).toSys envCap
    let outTerm ← FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys ttyCap
    let args := match argv with
      | .ok xs => xs.map fun x => decode x.toByteArray
      | _ => []
    let tty := match outTerm with | .ok t => t | _ => false
    match Gron.Args.parse tty {} args with
    | .inl r => return .inl (report r (.done r.code))
    | .inr c =>
      if stdSource c then return .inl (beginFd h c 0)
      if isURL c.source then return .inl (.web c (fetch c).init)
      let opened ← FreeSys.call
        (PolyOp.acquire (.openFile none c.source.toUTF8.data.toList {cloexec := true} 0)).toSys fsCap
      match opened with
      | .ok fd => return .inl (beginFd h c fd)
      | .err .EINTR => return .inl .start
      | _ =>
        let err := match opened with | .err e => errText e | _ => "resource temporarily unavailable"
        return .inl (emit 2 ("open " ++ c.source ++ ": " ++ err ++ "\n") (.done 1))
  | .web c state => do
    match ← (fetch c).step state with
    | .inl n => return .inl (.web c n)
    | .inr (.error e) => return .inl (emit 2 e (.done 4))
    | .inr (.ok s) =>
      let res := whole h c.opts s
      return .inl (report res (.done res.code))
  | .readInput c fd rev scan => do
    match ← FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys ioCap with
    | .ok chunk =>
      if chunk.isEmpty then return .inl (endWhole h c fd rev)
      let next := if c.opts.ungron then scan else chunk.data.foldl advance scan
      match next with
      | .found => return .inl (endWhole h c fd (chunk::rev))
      | _ => return .inl (.readInput c fd (chunk::rev) next)
    | .err .EINTR => return .inl (.readInput c fd rev scan)
    | .wouldBlock _ | .err .EAGAIN =>
      waitForFd fd 1 (.readInput c fd rev scan) (readFailure c fd .EAGAIN)
    | .err e => return .inl (readFailure c fd e)
  | .lines c fd i progress => do
    let lim := if c.opts.values then 65536 else 1048576
    if let .ready r := progress then
      if r.ready.isEmpty && r.buf.size >= lim then
        return .inl (if c.opts.values then finishFd c fd 0 else reportFd c fd lineTooLong)
    match readStep ioCap .line progress with
    | .done (.ok none, _) => return .inl (finishFd c fd 0)
    | .done (.ok (some line), rdr) => return .inl (lineState h c fd i line rdr)
    | .done (.wouldBlock _, rdr) | .done (.err .EAGAIN, rdr) =>
      waitForFd fd 1 (.lines c fd i (.ready rdr)) (readFailure c fd .EAGAIN)
    | .done (.err e, _) => return .inl (readFailure c fd e)
    | .ask op cap next =>
      let r ← FreeSys.call op cap
      return .inl (.lines c fd i (next r))
  | .write fd buf off after => do
    let chunk := if off == 0 && buf.size <= 65536 then buf else buf.extract off (off+65536)
    match ← FreeSys.call (PolyOp.mutate (.stream fd chunk none)).toSys ioCap with
    | .ok (n : Nat) =>
      if n == 0 then return .inl after
      let pos := off + n
      return .inl (if pos >= buf.size then after else .write fd buf pos after)
    | .err .EINTR => return .inl (.write fd buf off after)
    | .wouldBlock _ | .err .EAGAIN => waitForFd fd 4 (.write fd buf off after) after
    | _ => return .inl after
  | .close fd code => do
    let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys ioCap
    return .inr code
  | .done code => pure (.inr code)

def appWith (h : Handlers) (isURL : String → Bool)
    (fetch : Config → PosixMachine CoreCaps U (Except String String)) :
    PosixMachine CoreCaps (St U) UInt32 := ⟨.start, step h isURL fetch⟩

end Gron.Driver
