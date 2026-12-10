import Sd.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
import LojitaCtx.Io.FsLib
namespace Sd.Files

open LojitaCtx.Posix
open LojitaCtx.Io

private def ioCap : .fdIoCap ∈ CoreCaps := .head _
private def fsCap : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def chunkSize : Nat := 65536

private def osMessage (e : Errno) : String :=
  let msg := match e with
    | .EPERM => "Operation not permitted"
    | .ENOENT => "No such file or directory"
    | .EINTR => "Interrupted system call"
    | .EIO => "Input/output error"
    | .ENXIO => "No such device or address"
    | .EBADF => "Bad file descriptor"
    | .EAGAIN => "Resource temporarily unavailable"
    | .EACCES => "Permission denied"
    | .EEXIST => "File exists"
    | .EXDEV => "Invalid cross-device link"
    | .ENOTDIR => "Not a directory"
    | .EISDIR => "Is a directory"
    | .EINVAL => "Invalid argument"
    | .EMFILE => "Too many open files"
    | .ENOTTY => "Inappropriate ioctl for device"
    | .ENOSPC => "No space left on device"
    | .ESPIPE => "Illegal seek"
    | .EROFS => "Read-only file system"
    | .EPIPE => "Broken pipe"
    | .ENAMETOOLONG => "File name too long"
    | .ELOOP => "Too many levels of symbolic links"
    | .EOPNOTSUPP => "Operation not supported"
    | .other 19 => "No such device"
    | .other 23 => "Too many open files in system"
    | .other 26 => "Text file busy"
    | .other 27 => "File too large"
    | .other 75 => "Value too large for defined data type"
    | .other 116 => "Stale file handle"
    | _ => "OS error"
  msg ++ " (os error " ++ toString e.code ++ ")"

private def pathMessage (p : String) : Errno → String
  | .ENOENT | .ENOTDIR | .ELOOP => "invalid path: " ++ p
  | e => osMessage e

structure Opened where
  name : String
  fd : Fd
  emptyView : Bool

private def regular (st : StatObs) : Bool :=
  let kindBits := st.mode &&& 0o170000
  decide (st.kind = .regular) && st.rdev == 0 && (kindBits == 0 || kindBits == 0o100000)

-- Linux's zero device admits an empty file view, not a finite read-to-EOF
-- stream. It may be previewed but is not a target for regular-file edits.
private def zeroDevice (s : StatObs) : Bool :=
  s.rdev == 0x105 && decide (s.kind = .tty)

private def virtualMapError (name : String) : Option Errno :=
  match (name.splitOn "/").filter (fun s => !s.isEmpty && s != ".") with
  | "proc" :: area :: _ =>
    if area == "self" || area == "thread-self" || area == "sys" || area.toNat?.isSome then some (.other 19)
    else some .EIO
  | "sys" :: _ => some (.other 19)
  | _ => none

private def closeFd (fd : Fd) : FreeSys CoreCaps (Ret Unit) :=
  FreeSys.call (PolyOp.release (.fd fd)).toSys ioCap

private def statFd (fd : Fd) : FreeSys CoreCaps (Ret StatObs) :=
  FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys ioCap

-- Refuse known non-regular files *before* opening (in particular, don't
-- block opening a FIFO). Neither preview nor edit opens with O_CREAT/O_TRUNC.
-- Check the actual descriptor too, then use this fd, not the pathname.
private def openChecked (preview : Bool) (name : String) : FreeSys CoreCaps (Ret Opened) :=
  let path := name.toUTF8.data.toList
  if path.isEmpty || path.contains 0 then pure (.err .ENOENT)
  else FsLib.andThen (FreeSys.call (PolyOp.getAttr (.stat (.atPath none path true))).toSys fsCap)
    fun before =>
      if !regular before && !(preview && zeroDevice before) then pure (.err (.other 19))
      else
        let flags : OpenFlags := { access := if preview then .readOnly else .readWrite,
                                   nonblock := true, cloexec := true }
        FsLib.andThen (FreeSys.call (PolyOp.acquire (.openFile none path flags 0)).toSys fsCap)
          fun fd => do
            let checked := (← statFd fd)
            match checked with
            | .ok after =>
              if !regular after && !(preview && zeroDevice after) then
                let _ ← closeFd fd
                return .err (.other 19)
              if before.dev != after.dev || before.ino != after.ino then
                let _ ← closeFd fd
                return .err (.other 116)
              if let some e := virtualMapError name then
                -- A /proc/PID/fd link to a real file has the backing file's
                -- filesystem, and remains usable regardless of path spelling.
                let fs ← FreeSys.call (PolyOp.getAttr (.fsStat (.fd fd))).toSys fsCap
                if let .ok st := fs then
                  if st.blocks == 0 then
                    let _ ← closeFd fd
                    return .err e
              return .ok ⟨name, fd, zeroDevice after⟩
            | other =>
              let _ ← closeFd fd
              return other.map (fun _ => ⟨name, fd, false⟩)

inductive Input where
  | stdin
  | file (here : Opened) (later : List Opened)

private def Input.fd : Input → Fd
  | .stdin => 0
  | .file here _ => here.fd

private def Input.held : Input → List Opened
  | .stdin => []
  | .file here later => here :: later

-- No bind continuation re-runs 'transform' on each write round. Both run
-- and emit use this same state type so callers can branch between them.
inductive State where
  | validate (todo allFiles : List String)
  | prepare (todo : List String) (heldRev : List Opened)
  | read (src : Input) (chunksRev : List ByteArray)
  | write (fd : Fd) (base : Option Nat) (data : ByteArray) (pos : Nat)
          (next : State) (failed : Errno → Nat → State)
  | checkSize (fd : Fd) (size : Nat) (next : State) (failed : Errno → State)
  | resize (fd : Fd) (size : Nat) (next : State) (failed : Errno → State)
  | waitFor (req : PollReq) (retry : State) (failed : Errno → State)
  | closeFile (here : Opened) (later : List Opened)
  | cleanup (held : List Opened) (message : String)
  | done (code : UInt32)

private def startFiles : List Opened → State
  | [] => .done 0
  | f :: fs => .read (.file f fs) []

private def send (fd : Fd) (data : ByteArray) (next : State) (failed : Errno → State) : State :=
  if data.size == 0 then next else .write fd none data 0 next (fun e _ => failed e)

private def failWith (held : List Opened) (e : Errno) : State := .cleanup held (osMessage e)

-- On an ordinary write error after partial progress, best-effort restore
-- just the overwritten prefix and undo any extension. No pathname reopen.
private def rollback (fd : Fd) (rev : List ByteArray) (oldSize written : Nat) (report : State) : State :=
  if written == 0 then report else
    let tail := if written > oldSize then State.resize fd oldSize report (fun _ => report) else report
    (rev.foldl (fun (acc : Nat × State) (bs : ByteArray) =>
      let start := acc.1 - bs.size
      let n := min bs.size (written - start)
      let next := if n == 0 then acc.2 else
        let part := if n == bs.size then bs else bs.extract 0 n
        .write fd (some start) part 0 acc.2 (fun _ _ => report)
      (start, next)) (oldSize, tail)).2

private def changeFile (f : Opened) (fs : List Opened) (origRev : List ByteArray)
    (data : ByteArray) : State :=
  let size := origRev.foldl (fun n bs => n + bs.size) 0
  let fail := failWith (f :: fs)
  let undo := fun e written => rollback f.fd origRev size written (fail e)
  let done_ := State.closeFile f fs
  let finish := if data.size < size then
    State.resize f.fd data.size done_ (fun e => undo e data.size)
    else done_
  .checkSize f.fd size (.write f.fd (some 0) data 0 finish undo) fail

private def received (preview banners : Bool) (transform : ByteArray → ByteArray)
    (src : Input) (rev : List ByteArray) : State :=
  let old := match rev with
    | [one] => one
    | _ => rev.reverse.foldl (fun (buf : ByteArray) bs => bs.copySlice 0 buf buf.size bs.size false) ByteArray.empty
  let fresh := transform old
  let fail := failWith src.held
  match src with
  | .stdin => send 1 fresh (.done 0) fail
  | .file f fs =>
    if preview then
      let body := send 1 fresh (.closeFile f fs) fail
      if banners then send 1 ("----- FILE " ++ f.name ++ " -----\n").toUTF8 body fail else body
    else if old == fresh then .closeFile f fs
    else changeFile f fs rev fresh

private def writeChunk (fd : Fd) (part : ByteArray) (pos : Nat) : Option Nat → FreeSys CoreCaps (Ret Nat)
  | none => FreeSys.call (PolyOp.mutate (.stream fd part none)).toSys ioCap
  | some base => FreeSys.call (PolyOp.mutate (.stream fd part (some (base + pos)))).toSys ioCap

private def resume {α : Type} (r : Ret α) (again : State) (wait : Option PollReq)
    (ok : α → State) (bad : Errno → State) : State :=
  match r with
  | .ok a => ok a
  | .err .EINTR => again
  | .err .EAGAIN | .wouldBlock _ =>
    match wait with
    | none => bad .EAGAIN
    | some req => .waitFor req again bad
  | .err e => bad e

private def step (preview banners : Bool) (transform : ByteArray → ByteArray) (s : State) :
    FreeSys CoreCaps (State ⊕ UInt32) := do
  match s with
  | .validate [] allFiles => return .inl (.prepare allFiles [])
  | .validate (p :: ps) allFiles =>
    let path := p.toUTF8.data.toList
    let ok ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none path true))).toSys fsCap
    return .inl (resume ok s none (fun _ => .validate ps allFiles)
      (fun _ => .cleanup [] ("invalid path: " ++ p)))
  | .prepare [] rev => return .inl (startFiles rev.reverse)
  | .prepare (p :: ps) rev =>
    return .inl (resume (← openChecked preview p) s none
      (fun f => .prepare ps (f :: rev)) (fun e => .cleanup rev (pathMessage p e)))
  | .read src rev =>
    if let .file f _ := src then
      if f.emptyView then return .inl (received preview banners transform src [])
    let r ← FreeSys.call (PolyOp.observe (.stream src.fd chunkSize none)).toSys ioCap
    return .inl (resume r s (some ⟨src.fd, 1⟩) (fun bs =>
      if bs.size == 0 then received preview banners transform src rev
      else .read src (bs :: rev)) (failWith src.held))
  | .write fd base data pos next bad =>
    if pos ≥ data.size then return .inl next
    let part := if pos == 0 && data.size ≤ chunkSize then data else data.extract pos (pos + chunkSize)
    let r ← writeChunk fd part pos base
    return .inl (resume r s (some ⟨fd, 4⟩) (fun n =>
      if n == 0 || n > part.size then bad .EIO pos
      else if pos + n == data.size then next
      else .write fd base data (pos + n) next bad) (fun e => bad e pos))
  | .checkSize fd sz next bad =>
    return .inl (resume (← statFd fd) s none (fun st =>
      if !regular st then bad (.other 19) else if st.size != sz then bad (.other 116) else next) bad)
  | .resize fd sz next bad =>
    let r ← FreeSys.call (PolyOp.setAttr (.truncate fd sz)).toSys fsCap
    return .inl (resume r s none (fun _ => next) bad)
  | .waitFor req retry bad =>
    match ← FreeSys.call (PolyOp.await (.poll [req] none false)).toSys ioCap with
    | .ok masks => return .inl (if masks.any (· != 0) then retry else s)
    | .err .EINTR | .wouldBlock _ => return .inl s
    | .err e => return .inl (bad e)
  | .closeFile f fs =>
    match ← closeFd f.fd with
    | .ok () => return .inl (startFiles fs)
    | .err e => return .inl (failWith fs e)
    | .wouldBlock _ => return .inl (failWith fs .EAGAIN)
  | .cleanup (f :: fs) msg =>
    let _ ← closeFd f.fd
    return .inl (.cleanup fs msg)
  | .cleanup [] msg =>
    return .inl (send 2 ("error: " ++ msg ++ "\n").toUTF8 (.done 1) (fun _ => .done 1))
  | .done code => return .inr code

def emit (code : UInt32) (stdout stderr : String) : PosixMachine CoreCaps State UInt32 :=
  let failure := if code == 0 then 1 else code
  let err := fun c => send 2 stderr.toUTF8 (.done c) (fun _ => .done failure)
  ⟨send 1 stdout.toUTF8 (err code) (fun _ => err failure), step false false id⟩

def run (opts : Sd.Types.Options) (transform : ByteArray → ByteArray) : PosixMachine CoreCaps State UInt32 :=
  let banners := match opts.files with | _ :: _ :: _ => true | _ => false
  let init := if opts.files.isEmpty then State.read .stdin [] else .validate opts.files opts.files
  ⟨init, step opts.preview banners transform⟩

end Sd.Files
