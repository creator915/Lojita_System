import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.FsLib
namespace Srgn.FileReads
open LojitaCtx.Posix LojitaCtx.Io

private def fdCap : .fdIoCap ∈ CoreCaps := .head _
private def fsCap : .fsPathCap ∈ CoreCaps := .tail _ (.head _)

def bytes (s : String) : Bytes := s.toUTF8.data.toList
def toText (bs : Bytes) : Option String := String.fromUTF8? bs.toByteArray

private def openRead (path : String) (dir follow : Bool) :=
  FreeSys.call (PolyOp.acquire (.openFile none (bytes path)
    {directory := dir, nofollow := !follow, nonblock := true, cloexec := true} 0)).toSys fsCap

def statAt (path : String) (follow : Bool) :=
  FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes path) follow))).toSys fsCap

private def statFd (fd : Fd) := FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys fdCap

-- Only retry EINTR here if acquisition, not release, was interrupted.
private def retryOpen {S A : Type} (m : PosixMachine CoreCaps (Option (Fd × S)) (Ret A)) :
    PosixMachine CoreCaps (Option (Fd × S)) (Ret A) :=
  ⟨m.init, fun st => do
    match ← m.step st with
    | .inr (.err .EINTR) => if st.isNone then return .inl none else return .inr (.err .EINTR)
    | step => return step⟩

abbrev DirId := Nat × Nat
abbrev Listing := Option (DirId × List DirEntry)

inductive DirRead where
  | inspect
  | entries (id : DirId) (rev : List DirEntry)

abbrev DirState := Option (Fd × DirRead)

private def listFd (ancestor : List DirId) (fd : Fd) : PosixMachine CoreCaps DirRead (Ret Listing) :=
  ⟨.inspect, fun
    | .inspect => do
      match ← statFd fd with
      | .ok st =>
        let id := (st.dev, st.ino)
        if st.kind != .directory then return .inr (.err .ENOTDIR)
        if ancestor.contains id then return .inr (.ok none)
        return .inl (.entries id [])
      | .err .EINTR => return .inl .inspect
      | .err e => return .inr (.err e)
      | .wouldBlock w => return .inr (.wouldBlock w)
    | .entries id rev => do
      match ← FreeSys.call (PolyOp.observe (.dirEntries fd 256)).toSys fsCap with
      | .ok [] => return .inr (.ok (some (id, rev.reverse)))
      | .ok es =>
        let add (xs : List DirEntry) (e : DirEntry) :=
          if e.name == [46] || e.name == [46,46] then xs else e :: xs
        return .inl (.entries id (es.foldl add rev))
      | .err .EINTR => return .inl (.entries id rev)
      | .err e => return .inr (.err e)
      | .wouldBlock w => return .inr (.wouldBlock w)⟩

def readDir (path : String) (follow : Bool) (ancestor : List DirId) :
    PosixMachine CoreCaps DirState (Ret Listing) :=
  retryOpen (FsLib.withFd fdCap (openRead path true follow) (listFd ancestor))

inductive Purpose where | ignoreRules | firstLine

inductive FileRead where
  | inspect
  | chunks (size : Nat) (rev : List Bytes)

abbrev FileState := Option (Fd × FileRead)

private def readFd (why : Purpose) (fd : Fd) : PosixMachine CoreCaps FileRead (Ret Bytes) :=
  ⟨.inspect, fun
    | .inspect => do
      match ← statFd fd with
      | .ok st =>
        if st.kind != .regular then return .inr (.err .EINVAL)
        return .inl (.chunks 0 [])
      | .err .EINTR => return .inl .inspect
      | .err e => return .inr (.err e)
      | .wouldBlock w => return .inr (.wouldBlock w)
    | .chunks sz rev => do
      let n := match why with
        | .ignoreRules => 65536
        | .firstLine => min 256 (4097 - sz)
      match ← FreeSys.call (PolyOp.observe (.stream fd n none)).toSys fdCap with
      | .err .EINTR => return .inl (.chunks sz rev)
      | .err e => return .inr (.err e)
      | .wouldBlock w => return .inr (.wouldBlock w)
      | .ok buf =>
        if buf.size == 0 then return .inr (.ok rev.reverse.flatten)
        let bs := buf.data.toList
        match why with
        | .ignoreRules => return .inl (.chunks (sz + buf.size) (bs :: rev))
        | .firstLine =>
          if sz < 2 then
            let front := (rev.reverse.flatten ++ bs).take 2
            if !front.isPrefixOf ([35,33] : Bytes) then return .inr (.ok [])
          let part := bs.takeWhile (· != 10)
          let size := sz + part.length
          if size > 4096 then return .inr (.ok [])
          if part.length < buf.size then return .inr (.ok (part :: rev).reverse.flatten)
          return .inl (.chunks size (part :: rev))⟩

/-- A shebang probe stops at the first LF, EOF, a non-#! prefix or a line
    longer than 4096 bytes. Ignore files are read to EOF. Both borrow at most
    one nonblocking read-only fd and close it on every terminal read result. -/
def readBytes (why : Purpose) (path : String) (follow : Bool) :
    PosixMachine CoreCaps FileState (Ret Bytes) :=
  retryOpen (FsLib.withFd fdCap (openRead path false follow) (readFd why))

end Srgn.FileReads
