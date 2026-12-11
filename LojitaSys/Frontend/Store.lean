import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaSys.Chassis.JsonRpc
import LojitaSys.Scope.ScopedPath
import LojitaSys.Frontend.Protocol
namespace LojitaSys.Frontend.Store

open LojitaCtx.Posix LojitaSys.Chassis.JsonRpc LojitaSys.Scope.ScopedPath
open LojitaSys.Frontend.Protocol

abbrev Act := FreeSys CoreCaps
abbrev Fault := Nat × String
abbrev X := ExceptT Fault Act

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hNet : .netCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

def ioFail (label : String) (e : Errno) : Fault :=
  (match e with
   | .ENOENT => 404 | .ELOOP | .ENOTDIR | .EACCES | .EPERM => 403
   | .EEXIST => 409 | _ => 500, label ++ ": " ++ reprStr e)

def need {α : Type} (label : String) (p : Act (Ret α)) : X α := do
  match ← liftM p with
  | .ok a => return a
  | .err e => throw (ioFail label e)
  | .wouldBlock _ => throw (503,label ++ ": busy")

def close (fd : Fd) : Act Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return ()

def withFd {α : Type} (acq : X Fd) (use : Fd → X α) : X α := do
  let fd ← acq
  let result ← liftM (use fd).run
  liftM (close fd)
  ExceptT.mk (pure result)

def opened (parent : DirFd) (p : Bytes) (flags : OpenFlags) (mode := 0) : X Fd :=
  need "open" (FreeSys.call (PolyOp.acquire (.openFile parent p flags mode)).toSys hFs)

def dirAt (parent : DirFd) (p : Bytes) : X Fd :=
  opened parent p { directory := true, nofollow := true, nonblock := true, cloexec := true }

def mkDir (fd : Fd) (name : Bytes) : X Unit :=
  need "mkdir" (FreeSys.call (PolyOp.mutate (.graph (.mkdir (some fd) name 0o700))).toSys hFs)

def unlink (fd : Fd) (name : Bytes) (dir := false) : Act Unit := do
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink (some fd) name dir))).toSys hFs
  return ()

-- Starts at the trusted filesystem root. Every subsequent component is pinned.
def rootFd (absPath : String) : X Fd := do
  if !absPath.startsWith "/" then throw (400,"absolute nodes root required")
  let parts := (absPath.splitOn "/").filter (fun s => !s.isEmpty && s != ".")
  if parts.isEmpty || parts.contains ".." then throw (400,"invalid nodes root")
  let rec descend (fd : Fd) : List String → X Fd
    | [] => pure fd
    | s :: rest => do
      let name := utf8Bytes s
      let next ← liftM ((do
        match ← liftM (dirAt (some fd) name).run with
        | .ok child => return child
        | .error (404,_) =>
          let r ← liftM (mkDir fd name).run
          if let .error e := r then
            if e.1 != 409 then throw e
          dirAt (some fd) name
        | .error e => throw e : X Fd).run)
      liftM (close fd)
      match next with
      | .error e => throw e
      | .ok child => descend child rest
  descend (← dirAt none (utf8Bytes "/")) parts

def withDirs {α : Type} (fd : Fd) (names : List Bytes) (use : Fd → X α) : X α :=
  match names with
  | [] => use fd
  | n :: ns => withFd (dirAt (some fd) n) (fun child => withDirs child ns use)

def nowNs : Act Nat := do
  let .ok n ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock | return 0
  return n

def pathJoin (a b : String) := if a.endsWith "/" then a ++ b else a ++ "/" ++ b

inductive Portion | whole | first | last

private def readLoop (fd off left : Nat) (acc : ByteArray) : Nat → X Bytes
  | 0 => throw (503,"read retry limit")
  | k+1 => do
    if left == 0 then return acc.data.toList
    let res ← liftM (FreeSys.call (PolyOp.observe (.stream fd (min left 32768) (some off))).toSys hIo : Act _)
    match res with
    | .ok bs =>
      if bs.size == 0 then return acc.data.toList
      readLoop fd (off+bs.size) (left-bs.size) ⟨acc.data ++ bs.data⟩ k
    | .err .EINTR => readLoop fd off left acc k
    | .err e => throw (ioFail "read" e)
    | .wouldBlock _ => throw (503,"file is busy")

def readAt (dir : DirFd) (name : Bytes) (limit : Nat) (how := Portion.whole) : X Bytes :=
  withFd (opened dir name { nofollow := true, nonblock := true, cloexec := true }) fun fd => do
    let st ← need "stat" (FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys hIo)
    if st.kind != .regular then throw (403,"not a regular file")
    let off ← match how with
      | .last => pure (st.size - limit)
      | .first => pure 0
      | .whole => if st.size > limit then throw (413,"file exceeds byte limit") else pure 0
    let n := min st.size limit
    readLoop fd off n ByteArray.empty (n+8)

def optionalBytes (p : X Bytes) : X Bytes := do
  match ← liftM p.run with
  | .ok bs => return bs
  | .error (404,_) => return []
  | .error e => throw e

-- Drop an incomplete code point at either edge of a byte-limited text window.
def windowText (bs : Bytes) : String := Id.run do
  let data := bs.dropWhile (fun b => b >= 128 && b < 192)
  if let some s := String.fromUTF8? data.toByteArray then return s
  for n in [1,2,3] do
    if let some s := String.fromUTF8? (data.take (data.length-n)).toByteArray then return s
  return "[Not UTF-8 text]"

private def writeLoop (fd : Fd) (bs : Bytes) : Nat → X Unit
  | 0 => throw (503,"write retry limit")
  | k+1 => do
    if bs.isEmpty then return ()
    let chunk := (bs.take 16384).toByteArray
    let r : Ret Nat ← liftM (FreeSys.call (PolyOp.mutate (.stream fd chunk none)).toSys hIo : Act (Ret Nat))
    match r with
    | .ok n => if n > 0 && n ≤ chunk.size then writeLoop fd (bs.drop n) k else throw (500,"short write")
    | .err .EINTR => writeLoop fd bs k
    | .err e => throw (ioFail "write" e)
    | .wouldBlock _ => throw (503,"write would block")

-- Never truncate an existing inode, including a symlink, FIFO or hardlinked file.
-- The caller owns the returned descriptor for optional child stdout/stderr mapping.
def publishFd (dir : Fd) (name bs : Bytes) : X Fd := do
  let tmp := utf8Bytes (".web-" ++ toString (← liftM nowNs) ++ ".tmp")
  let fd ← opened (some dir) tmp { access := .writeOnly, create := true, excl := true, nofollow := true, cloexec := true } 0o600
  let result ← liftM ((do
    writeLoop fd bs (bs.length+8)
    need "publish" (FreeSys.call
      (PolyOp.mutate (.graph (.rename (some dir) tmp (some dir) name false false))).toSys hFs) : X Unit).run)
  if let .error e := result then
    liftM (close fd)
    liftM (unlink dir tmp)
    throw e
  return fd

def publish (dir : Fd) (name bs : Bytes) : X Unit :=
  withFd (publishFd dir name bs) (fun _ => pure ())

private def readEntries (fd : Fd) (acc : List DirEntry) (room : Nat) : Nat → X (List DirEntry)
  | 0 => throw (413,"directory scan limit")
  | k+1 => do
    let batch ← need "readdir" (FreeSys.call (PolyOp.observe (.dirEntries fd 4096)).toSys hFs)
    if batch.isEmpty then return acc.reverse
    if batch.length > room then throw (413,"directory entry limit")
    readEntries fd (batch.reverse ++ acc) (room-batch.length) k

-- A new open file description per listing: successive polls never share a directory cursor.
def entries (fd : Fd) : X (List DirEntry) :=
  withFd (dirAt (some fd) [46]) (fun d => readEntries d [] 16384 16385)

def createThread (root : Fd) (n : Slug) : X Unit := do
  let name := n.val.head.bytes
  mkDir root name
  let r ← liftM ((withFd (dirAt (some root) name) fun d => do
    let mut made : List Bytes := []
    for sub in ["src","spec",".node"] do
      let nm := utf8Bytes sub
      match ← liftM (mkDir d nm).run with
      | .ok _ => made := nm :: made
      | .error e =>
        for child in made do liftM (unlink d child true)
        throw e).run)
  if let .error e := r then
    liftM (unlink root name true)
    throw e

def fileBytes (root : Fd) (n : Slug) (p : SourcePath) : X Bytes :=
  let (ds, leaf) := p.val.parentAndLeaf
  withDirs root ([n.val.head.bytes,utf8Bytes "src"] ++ ds.map PathSeg.bytes)
    (fun parent => readAt (some parent) leaf.bytes 1048576)

private def scan (src : Fd) (todo : List (List Bytes)) (files : List String) (room : Nat) :
    Nat → X (List String)
  | 0 => throw (413,"source tree limit")
  | k+1 => do
    let d :: rest := todo | return files.mergeSort
    let es ← withDirs src d entries
    let mut paths := rest
    let mut found := files
    let mut remaining := room
    for e in es do
      if nameBytesOk e.name then
        if remaining == 0 then throw (413,"source tree limit")
        remaining := remaining-1
        let path := d ++ [e.name]
        if e.kind == .directory then paths := path :: paths
        if e.kind == .regular then found := bytesToString (joinSlashBytes path) :: found
    scan src paths found remaining k

def sourceFiles (node : Fd) : X (List String) :=
  withDirs node [utf8Bytes "src"] fun src => scan src [[]] [] 8192 8194

end LojitaSys.Frontend.Store
