import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Htmlq.Runtime
open LojitaCtx.Posix

structure Reply where
  code : UInt32 := 0
  stdout : String := ""
  stderr : String := ""

inductive Plan where
  | done (r : Reply)
  | filterDoc (input output : Option String) (run : String → Reply)

/-- One replacement character per ill-formed UTF-8 subsequence, with a new
    lead byte reprocessed rather than swallowed by the previous sequence. -/
private def decodeLoop (bs : ByteArray) : Nat → Nat → Nat → Nat → Nat → Nat → String → String
  | 0, _, n, _, _, _, acc => if n == 0 then acc else acc.push '�'
  | k+1, i, n, code, lo, hi, acc =>
    if h : i < bs.size then
      let b := bs[i].toNat
      if n > 0 then
        if b < lo || b > hi then decodeLoop bs k i 0 0 0 0 (acc.push '�')
        else
          let u := code * 64 + b % 64
          decodeLoop bs k (i+1) (n-1) u 128 191 (if n == 1 then acc.push (Char.ofNat u) else acc)
      else if b < 128 then decodeLoop bs k (i+1) 0 0 0 0 (acc.push (Char.ofNat b))
      else if 194 ≤ b && b ≤ 223 then decodeLoop bs k (i+1) 1 (b%32) 128 191 acc
      else if 224 ≤ b && b ≤ 239 then decodeLoop bs k (i+1) 2 (b%16)
        (if b == 224 then 160 else 128) (if b == 237 then 159 else 191) acc
      else if 240 ≤ b && b ≤ 244 then decodeLoop bs k (i+1) 3 (b%8)
        (if b == 240 then 144 else 128) (if b == 244 then 143 else 191) acc
      else decodeLoop bs k (i+1) 0 0 0 0 (acc.push '�')
    else if n == 0 then acc else acc.push '�'

def utf8 (bs : ByteArray) : String :=
  match String.fromUTF8? bs with
  | some s => s
  | none => decodeLoop bs (2*bs.size+1) 0 0 0 0 0 ""

def panic (pid : Nat) (location why : String) : Reply :=
  { code := 101, stderr := "\nthread 'main' (" ++ toString pid ++ ") panicked at " ++ location ++ ":\n" ++ why ++
      "\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n" }

def osError (e : Errno) : String :=
  let (kind, msg) := match e with
    | .ENOENT => ("NotFound", "No such file or directory")
    | .EACCES => ("PermissionDenied", "Permission denied")
    | .EPERM => ("PermissionDenied", "Operation not permitted")
    | .EISDIR => ("IsADirectory", "Is a directory")
    | .ENOTDIR => ("NotADirectory", "Not a directory")
    | .ELOOP => ("FilesystemLoop", "Too many levels of symbolic links")
    | .ENAMETOOLONG => ("InvalidFilename", "File name too long")
    | .EROFS => ("ReadOnlyFilesystem", "Read-only file system")
    | .EINVAL => ("InvalidInput", "Invalid argument")
    | .EMFILE => ("Uncategorized", "Too many open files")
    | .ENOSPC => ("StorageFull", "No space left on device")
    | .EPIPE => ("BrokenPipe", "Broken pipe")
    | .EIO => ("Uncategorized", "Input/output error")
    | .EAGAIN => ("WouldBlock", "Resource temporarily unavailable")
    | _ => ("Uncategorized", "Unknown error")
  "Os { code: " ++ toString e.code ++ ", kind: " ++ kind ++ ", message: \"" ++ msg ++ "\" }"

def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hIo : .fdIoCap ∈ CoreCaps := .head _

def argv : FreeSys CoreCaps (List String × String × Nat) := do
  let a ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let p ← FreeSys.call (PolyOp.getAttr .argv0).toSys hEnv
  let pid ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv
  return (match a with | .ok xs => xs.map (fun x => utf8 x.toByteArray) | _ => [],
    match p with | .ok b => ((utf8 b.toByteArray).splitOn "/").getLast?.getD "executable" | _ => "executable",
    match pid with | .ok s => s.pid | _ => 1)

def acquire (path : Option String) (output : Bool) : FreeSys CoreCaps (Ret Fd) :=
  match path with
  | none | some "-" => pure (.ok (if output then 1 else 0))
  | some s =>
    let fl : OpenFlags := if output then { access := .writeOnly, create := true, trunc := true, cloexec := true }
      else { access := .readOnly, cloexec := true }
    FreeSys.call (PolyOp.acquire (.openFile none s.toUTF8.data.toList fl 0o666)).toSys hFs

private def release (fd : Fd) : FreeSys CoreCaps Unit := do
  if fd > 2 then let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo

structure Target where
  input : Fd
  output : Fd
  run : String → Reply

inductive Phase where
  | boot
  | reading (t : Target) (chunks : Array ByteArray)
  | writing (output : Fd) (buf err : ByteArray) (pos : Nat) (code : UInt32)
  | diagnostic (buf : ByteArray) (pos : Nat) (code : UInt32)

def answer (output : Fd) (r : Reply) : Phase :=
  .writing output r.stdout.toUTF8 r.stderr.toUTF8 0 r.code

def initPlan (pid : Nat) : Plan → FreeSys CoreCaps Phase
  | .done r => pure (answer 1 r)
  | .filterDoc inPath outPath run => do
    match ← acquire inPath false with
    | .ok fd =>
      match ← acquire outPath true with
      | .ok dest => return .reading { input := fd, output := dest, run } #[]
      | er =>
        release fd
        let e := match er with | .err e => e | _ => Errno.EAGAIN
        return answer 1 (panic pid "src/main.rs:202:39" ("should have created output file: " ++ osError e))
    | er =>
      let e := match er with | .err e => e | _ => Errno.EAGAIN
      return answer 1 (panic pid "src/main.rs:196:37" ("should have opened input file: " ++ osError e))

private def sendSome (fd : Fd) (buf : ByteArray) (pos : Nat) : FreeSys CoreCaps Nat := do
  let piece := buf.extract pos (min buf.size (pos+65536))
  match ← FreeSys.call (PolyOp.mutate (.stream fd piece none)).toSys hIo with
  | .ok val =>
    let n : Nat := val
    return if n == 0 then buf.size else pos + n
  | .err .EINTR => return pos
  | _ => return buf.size

private def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))

private def displayError (buf : ByteArray) (code : UInt32) : FreeSys CoreCaps ByteArray := do
  if buf.isEmpty then return buf
  let msg := utf8 buf
  let backtrace := "note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n"
  if code == 101 && msg.endsWith backtrace then
    let env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
    if let .ok es := env then
      let es : List (Bytes × Bytes) := es
      if let some (_,v) := es.find? (fun p => p.1 == "RUST_BACKTRACE".toUTF8.data.toList) then
        if v == "full".toUTF8.data.toList then
          return (msg.replace backtrace "stack backtrace:\n").toUTF8
        if v != [48] then
          return (msg.replace backtrace "stack backtrace:\nnote: Some details are omitted, run with `RUST_BACKTRACE=full` for a verbose backtrace.\n").toUTF8
  else if code == 1 && msg.startsWith "error: " then
    let .ok tty ← FreeSys.call (PolyOp.getAttr (.isatty 2)).toSys hTty | return buf
    let b : Bool := tty
    if b == true then
      let env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
      if let .ok es := env then
        let es : List (Bytes × Bytes) := es
        if es.contains ("TERM".toUTF8.data.toList, "dumb".toUTF8.data.toList) then return buf
      let a := msg.replace "error: " "\x1b[1;31merror:\x1b[0m "
      let b := a.replace " argument '" " argument '\x1b[33m"
      let c := (b.replace "' which wasn't expected" "\x1b[0m' which wasn't expected").replace
        "' requires a value" "\x1b[0m' requires a value"
      return ((c.replace "' was provided more" "\x1b[0m' was provided more").replace
        "For more information try --help" "For more information try \x1b[32m--help\x1b[0m").toUTF8
  return buf

def machine (prepare : List String → String → Nat → Plan) : PosixMachine CoreCaps Phase UInt32 :=
  ⟨.boot, fun
    | .boot => do
      let (args, prog, pid) ← argv
      return .inl (← initPlan pid (prepare args prog pid))
    | .reading t chunks => do
      match ← FreeSys.call (PolyOp.observe (.stream t.input 65536 none)).toSys hIo with
      | .ok bs =>
        if bs.isEmpty then
          release t.input
          let input := utf8 (chunks.foldl (· ++ ·) ByteArray.empty)
          return .inl (answer t.output (t.run input))
        else return .inl (.reading t (chunks.push bs))
      | .err .EINTR => return .inl (.reading t chunks)
      | er =>
        release t.input
        let e := match er with | .err e => e | _ => Errno.EAGAIN
        return .inl (answer t.output { code := 1, stderr := "Error: " ++ osError e ++ "\n" })
    | .writing fd buf err pos code => do
      if pos >= buf.size then
        release fd
        return .inl (.diagnostic (← displayError err code) 0 code)
      return .inl (.writing fd buf err (← sendSome fd buf pos) code)
    | .diagnostic buf pos code => do
      if pos >= buf.size then return .inr code
      return .inl (.diagnostic buf (← sendSome 2 buf pos) code) ⟩

end Htmlq.Runtime

