import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import Minimap.Types
import Minimap.Decode
import Minimap.Rows
import Minimap.Raster
import Minimap.Completions
namespace Minimap.Driver
open LojitaCtx.Posix Minimap.Types Minimap.Decode Minimap.Rows

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hEnv : .envCap ∈ CoreCaps :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def describe : Errno → String
  | .ENOENT => "No such file or directory"
  | .EACCES => "Permission denied"
  | .EPERM => "Operation not permitted"
  | .EINTR => "Interrupted system call"
  | .EISDIR => "Is a directory"
  | .ENOTDIR => "Not a directory"
  | .EBADF => "Bad file descriptor"
  | .EAGAIN => "Resource temporarily unavailable"
  | .ENXIO => "No such device or address"
  | .EIO => "Input/output error"
  | .ENAMETOOLONG => "File name too long"
  | .EINVAL => "Invalid argument"
  | .ELOOP => "Too many levels of symbolic links"
  | .ENOSPC => "No space left on device"
  | .EPIPE => "Broken pipe"
  | .EMFILE => "Too many open files"
  | .EROFS => "Read-only file system"
  | .ESPIPE => "Illegal seek"
  | .EEXIST => "File exists"
  | .ENOTTY => "Inappropriate ioctl for device"
  | .EOPNOTSUPP => "Operation not supported"
  | .ETIMEDOUT => "Connection timed out"
  | .other 12 => "Cannot allocate memory"
  | .other 19 => "No such device"
  | .other 23 => "Too many open files in system"
  | .other 27 => "File too large"
  | e => "Unknown error " ++ toString e.code

def osMessage (e : Errno) : String :=
  describe e ++ " (os error " ++ toString e.code ++ ")"

/-- The stdin descriptor is borrowed. A successful file open changes owner
    from none to some fd until precisely one closing transition. -/
inductive Phase where
  | arguments
  | opening (cfg : Config) (path : Bytes)
  | input (cfg : Config) (fd : Fd) (owner : Option Fd) (scan : Scan) (group : Group)
  | drawing (cfg : Config) (rows : Array Span) (p : Minimap.Raster.Cursor) (owner : Option Fd) (next : Phase)
  | reportedFault (reason : Minimap.Raster.Fault)
  | sending (toFd : Fd) (buf : ByteArray) (owner : Option Fd) (next : Phase)
  | closing (fd : Fd) (next : Phase)
  | done (code : UInt32)

def emit (fd : Fd) (s : String) (owner : Option Fd) (next : Phase) : Phase :=
  if s.isEmpty then next else .sending fd s.toUTF8 owner next

def stop (owner : Option Fd) (msg : Option String) : Phase :=
  let next := match msg with
    | none => Phase.done 0
    | some s => emit 2 ("code-minimap: " ++ s ++ "\n") none (.done 1)
  match owner with
  | some fd => .closing fd next
  | none => next

def acceptArgs (parse : List String → Action) (args : List Bytes) : Phase :=
  match parse (args.map (fun bs => (String.fromUTF8? bs.toByteArray).getD "")) with
  | .render cfg =>
    match cfg.file with
    | none => .input cfg 0 none {} {}
    | some path => .opening cfg path.toUTF8.data.toList
  | .completion sh => emit 1 (Minimap.Completions.script sh) none (.done 0)
  | .output body => emit 1 body none (.done 0)
  | .error diagnostic => emit 2 diagnostic none (.done 2)

def ingest (cfg : Config) (fd : Fd) (owner : Option Fd)
    (s : Scan) (g : Group) (bytes : ByteArray) : Phase :=
  let eof := bytes.size == 0
  let d := if eof then s.finish cfg.strictUtf8 else s.feed cfg.strictUtf8 bytes
  let all := d.lines.foldl (Group.add cfg.vScale) g
  let (out, keep) := all.take (eof && !d.failed)
  let next := if d.failed then stop owner (some "stream did not contain valid UTF-8")
    else if eof then stop owner none
    else Phase.input cfg fd owner {d with lines := #[]} keep
  if out.isEmpty then next else
    .drawing cfg out {} owner next

def sendFail (fd : Fd) (owner : Option Fd) (msg : String) : Phase :=
  if fd == 2 then .done 1 else stop owner (some msg)

def diagFault (why : Minimap.Raster.Fault) (pid : Nat) : Phase :=
  match why with
  | .allocation n => emit 2 ("memory allocation of " ++ toString n ++ " bytes failed\n") none (.done 134)
  | reason =>
    let msg := match reason with
      | .fieldWidth => "/workspace/src/core.rs:96:26:\nFormatting argument out of range"
      | _ => "library/alloc/src/raw_vec/mod.rs:28:5:\ncapacity overflow"
    let body := "\nthread 'main' (" ++ toString pid ++ ") panicked at " ++ msg ++
      "\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n"
    emit 2 body none (.done 101)

def draw (cfg : Config) (rows : Array Span) (p : Minimap.Raster.Cursor) (owner : Option Fd)
    (next : Phase) : Phase :=
  let (text, progress) := Minimap.Raster.paintChunk cfg rows p
  let k := match progress with
    | .done => next
    | .more pos => .drawing cfg rows pos owner next
    | .fail reason =>
      let r := Phase.reportedFault reason
      match owner with | none => r | some fd => .closing fd r
  emit 1 text owner k

def ask (op : SysOp) (cap : op.cap ∈ CoreCaps) (next : Ret op.Result → Phase) :
    FreeSys CoreCaps (Sum Phase UInt32) :=
  .step op cap fun reply => .pure (.inl (next reply))

def step (parse : List String → Action) :
    Phase → FreeSys CoreCaps (Sum Phase UInt32)
  | .arguments =>
    ask (PolyOp.getAttr .args).toSys hEnv fun
      | .ok args => acceptArgs parse args
      | .err e => stop none (some (osMessage e))
      | .wouldBlock _ => stop none (some (osMessage .EAGAIN))
  | .opening cfg path =>
    ask (PolyOp.acquire (.openFile none path {cloexec := true} 0)).toSys hFs fun
      | .ok fd => .input cfg fd (some fd) {} {}
      | .err .EINTR => .opening cfg path
      | .err e => stop none (some (osMessage e))
      | .wouldBlock _ => stop none (some (osMessage .EAGAIN))
  | .input cfg fd owner s g =>
    ask (PolyOp.observe (.stream fd 32768 none)).toSys hIo fun
      | .ok bytes => ingest cfg fd owner s g bytes
      | .err .EINTR => .input cfg fd owner s g
      | .err e => stop owner (some (osMessage e))
      | .wouldBlock _ => stop owner (some (osMessage .EAGAIN))
  | .drawing cfg rows p owner next => .pure (.inl (draw cfg rows p owner next))
  | .reportedFault why =>
    ask (PolyOp.getAttr .sysInfo).toSys hEnv fun
      | .ok info => diagFault why (info : SysInfo).pid
      | _ => diagFault why 0
  | .sending fd bytes owner next =>
    ask (PolyOp.mutate (.stream fd bytes none)).toSys hIo fun
      | .ok written =>
        let n : Nat := written
        if n == bytes.size then next
        else if n == 0 || n > bytes.size then sendFail fd owner "failed to write whole buffer"
        else .sending fd (bytes.extract n bytes.size) owner next
      | .err .EINTR => .sending fd bytes owner next
      | .err e => sendFail fd owner (osMessage e)
      | .wouldBlock _ => sendFail fd owner (osMessage .EAGAIN)
  | .closing fd next =>
    ask (PolyOp.release (.fd fd)).toSys hIo (fun _ => next)
  | .done n => .pure (.inr n)

def run (parse : List String → Action) : PosixMachine CoreCaps Phase UInt32 :=
  ⟨.arguments, step parse⟩

end Minimap.Driver
