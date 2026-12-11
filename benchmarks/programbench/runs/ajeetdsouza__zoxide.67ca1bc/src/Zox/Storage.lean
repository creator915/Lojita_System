import Zox.Types
import Zox.Database
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
namespace Zox.Storage
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle Zox.Types

def cause (head detail : String) := head ++ "\n\nCaused by:\n    " ++ detail

def osError (e : Errno) : String :=
  let detail := match e with
    | .EPERM => "Operation not permitted" | .ENOENT => "No such file or directory"
    | .EINTR => "Interrupted system call" | .EIO => "Input/output error"
    | .EBADF => "Bad file descriptor" | .EAGAIN => "Resource temporarily unavailable"
    | .EACCES => "Permission denied" | .EEXIST => "File exists" | .EXDEV => "Invalid cross-device link"
    | .ENOTDIR => "Not a directory" | .EISDIR => "Is a directory" | .EINVAL => "Invalid argument"
    | .EMFILE => "Too many open files" | .ENOSPC => "No space left on device" | .EROFS => "Read-only file system"
    | .ELOOP => "Too many levels of symbolic links" | .ENAMETOOLONG => "File name too long"
    | .ENXIO => "No such device or address" | .EPIPE => "Broken pipe"
    | _ => "Unknown error " ++ toString e.code
  detail ++ " (os error " ++ toString e.code ++ ")"

def environment : Sys (Context × List String × String) := do
  let argsR ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let nameR ← FreeSys.call (PolyOp.getAttr .argv0).toSys hEnv
  let envR ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let wd ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
  let tm : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock
  let args := match argsR with | .ok xs => xs.map string | _ => []
  let name := match nameR with | .ok s => ((string s).splitOn "/").getLast! | _ => "executable"
  let env := match envR with | .ok xs => xs.map fun p => (string p.1, string p.2) | _ => []
  let cwd := match wd with | .ok s => string s | _ => "/"
  let now := match tm with | .ok ns => ns / 1000000000 | _ => 0
  return ({env,cwd,now}, args, name)

private def homeFor (uid : Nat) (data : Bytes) : Option String :=
  ((string data).splitOn "\n").findSome? fun line => do
    let parts := line.splitOn ":"
    let idField ← parts[2]?
    guard (idField.toNat? == some uid)
    let home ← parts[5]?
    guard (!home.isEmpty)
    return home

/-- Fall back to the local account directory if HOME is absent. This is not
    inserted into the environment inherited by a selector subprocess. -/
private def account (ctx : Context) :=
  PosixMachine.doneOr (A := Context) <| if ctx.home?.isSome then .inl ctx else
    .inr <| (PosixMachine.ofFree (FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv)).bind fun info =>
      PosixMachine.doneOr <| match info with
        | .ok info => .inr <| (FsLib.readFileAll hIo hFs (bytes "/etc/passwd")).map fun
          | .ok data => {ctx with accountHome := homeFor info.uid data}
          | _ => ctx
        | _ => .inl ctx

def startup :=
  (PosixMachine.ofFree environment).bind fun (ctx,args,name) =>
    (account ctx).map fun configured => (configured,args,name)

def dataDir (ctx : Context) : Except String String := do
  if let some p := lookup ctx.env "_ZO_DATA_DIR" then
    unless p.startsWith "/" do throw "_ZO_DATA_DIR must be an absolute path"
    return p
  let xdg := ctx.var "XDG_DATA_HOME"
  if xdg.startsWith "/" then return appendPath xdg "zoxide"
  let some home := ctx.home? | throw "could not determine user data directory"
  return appendPath home ".local/share/zoxide"

def readImport (c : Call) :=
  PosixMachine.doneOr (A := Except String Bytes) <|
    if c.cmd != "import" then .inl (.ok []) else
    let path := c.args.headD ""
    let err := fun detail => cause ("could not open database for importing: " ++ path) detail
    .inr <| (FsLib.readFileAll hIo hFs (bytes path)).map fun
      | .ok b => if (String.fromUTF8? b.toByteArray).isSome then .ok b else
          .error (err "stream did not contain valid UTF-8")
      | .err e => .error (err (osError e))
      | .wouldBlock _ => .error (err (osError .EAGAIN))

private def mkdir (dir : String) : Sys (Ret Unit) := do
  let r ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none (bytes dir) 0o777))).toSys hFs
  match r with
  | .ok _ => pure r
  | _ => if ← isDir dir then pure (.ok ()) else pure r

private def mkdirParents (base : String) : List String → Sys (Ret Unit)
  | [] => pure (.ok ())
  | x :: xs => do
    let p := appendPath base x
    match ← mkdir p with
    | .ok () => mkdirParents p xs
    | err => pure err

private def ensureDataDir (dir : String) : Sys (Ret Unit) := do
  match ← mkdir dir with
  | .err .ENOENT =>
    let ps := (dir.splitOn "/").filter (fun x => !x.isEmpty && x != ".")
    match ← mkdirParents "/" ps.dropLast with
    | .ok () => mkdir dir
    | err => pure err
  | other => pure other

def loadDb (dir : String) :=
  let path := appendPath dir "db.zo"
  (FsLib.readFileAll hIo hFs (bytes path)).bind fun r =>
    PosixMachine.doneOr (A := Except String Db) <|
    match r with
    | .ok b => .inl (Zox.Database.decode b)
    | .err .ENOENT =>
      .inr <| (PosixMachine.ofFree (ensureDataDir dir)).map fun
        | .ok _ => .ok []
        | .err e => .error (cause ("unable to create data directory: " ++ dir) (osError e))
        | .wouldBlock _ => .error (cause ("unable to create data directory: " ++ dir) (osError .EAGAIN))
    | .err e => .inl (.error (cause ("could not read from database: " ++ path) (osError e)))
    | .wouldBlock _ => .inl (.error (cause ("could not read from database: " ++ path) (osError .EAGAIN)))

private def randomSuffix (bs : ByteArray) : String :=
  let alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789".toList
  String.ofList (bs.data.toList.map fun u => alphabet[u.toNat % 62]!)

private def writeErr (op path : String) (e : Errno) : String :=
  cause "could not write to database" ("0: " ++ op ++ ": " ++ path ++ "\n    1: " ++ osError e)

private def acquireTemp (dir : String) : PosixMachine CoreCaps Unit (Except String (String × Fd)) :=
  ⟨(), fun _ => do
    let ent ← FreeSys.call (PolyOp.observe (.entropy 12)).toSys hClock
    let .ok ent := ent | return .inr (.error (cause "could not write to database" "could not get entropy"))
    let path := appendPath dir ("tmp_" ++ randomSuffix ent)
    let opened ← FreeSys.call (PolyOp.acquire (.openFile none (bytes path) {
      create := true, excl := true, access := .writeOnly, cloexec := true
    } 0o666)).toSys hFs
    match opened with
    | .ok fd => return .inr (.ok (path,fd))
    | .err .EEXIST => return .inl ()
    | .err e => return .inr (.error (writeErr "could not create file" path e))
    | .wouldBlock _ => return .inr (.error (writeErr "could not create file" path .EAGAIN))⟩

private def commitTemp (tmp : String) (fd : Fd) (dst : String) (w : Ret Unit) : Sys (Except String Unit) := do
  let closed ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  let r := FsLib.afterClose w closed
  let result ← match r with
    | .ok _ => do
      let mv ← FreeSys.call (PolyOp.mutate (.graph (.rename none (bytes tmp) none (bytes dst) false false))).toSys hFs
      match mv with
      | .ok _ => pure (.ok ())
      | .err e => pure (.error (writeErr "could not rename file" dst e))
      | .wouldBlock _ => pure (.error (writeErr "could not rename file" dst .EAGAIN))
    | .err e => pure (.error (writeErr "could not write to file" tmp e))
    | .wouldBlock _ => pure (.error (writeErr "could not write to file" tmp .EAGAIN))
  if let .error _ := result then
    let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none (bytes tmp) false))).toSys hFs
  return result

def saveDb (dir : String) (db : Db) :=
  let dst := appendPath dir "db.zo"
  let data := Zox.Database.encode db
  (acquireTemp dir).bind fun f => PosixMachine.doneOr (A := Except String Unit) <|
    match f with
    | .error msg => .inl (.error msg)
    | .ok (tmp,fd) => .inr <|
      (writeAll hIo {fd, remaining := data}).bind fun (written,_) =>
        PosixMachine.ofFree (commitTemp tmp fd dst written)

def emit (reply : Reply) :=
  (writeAll hIo {fd := 1, remaining := bytes reply.out}).bind fun _ =>
    (writeAll hIo {fd := 2, remaining := bytes reply.err}).map fun _ => reply.code

end Zox.Storage
