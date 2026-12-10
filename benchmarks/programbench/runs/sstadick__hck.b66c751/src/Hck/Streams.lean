import Hck.Types
import Hck.Cut
import Hck.Blocks
import Hck.Runtime
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
namespace Hck.Streams

open LojitaCtx.Posix LojitaCtx.Io Hck.Runtime Hck.Cut

structure Pending where
  rev : List Bytes := []
  size : Nat := 0
  deriving Inhabited

def Pending.contents (p : Pending) : Bytes := p.rev.reverse.flatten

private def add (p : Pending) (bs : Bytes) : Pending := ⟨bs :: p.rev, p.size + bs.length⟩

private def stage (p : Pending) (ready : List Bytes) (bs : Bytes) : Pending × List Bytes :=
  if p.size + bs.length <= 8192 then (add p bs, ready)
  else
    let before := p.rev ++ ready
    if bs.length >= 8192 then ({}, bs :: before) else (add {} bs, before)

private def packed (cfg : Hck.Types.Opts) (p : Pending) (rowsRev : List Bytes) : Pending × List Bytes :=
  let q : Pending := ⟨rowsRev ++ p.rev, rowsRev.foldl (fun n row => n + row.length) p.size⟩
  if q.size < Hck.Blocks.blockSize * Hck.Blocks.width cfg.threads then (q, [])
  else
    let (bs, tail) := Hck.Blocks.full cfg.level cfg.threads q.contents q.size
    (⟨[tail], tail.length⟩, [bs])

def emit (cfg : Hck.Types.Opts) (fd : Fd) (p : Pending) (rowsRev : List Bytes) :
    M WriteProgress (Except String Pending) :=
  let (pending, ready) := if cfg.compress then packed cfg p rowsRev
    else rowsRev.reverse.foldl (fun (q, output) bs => stage q output bs) (p, [])
  (writeAll hFd {fd, remaining := ready.reverse.flatten}).map fun (r, _) =>
    (convert r).map (fun _ => pending)

def ingest (c : Cutter) (onStdin : Bool) (outFd : Fd) (s : Cursor) (p : Pending)
    (bs : Bytes) (eof : Bool) :=
  let batch := feed c onStdin eof s bs
  follow (emit c.cfg outFd p batch.rowsRev) fun r =>
    choice (A := Except String (Cursor × Pending)) <| match r with
    | .error e => .inl (now (.error e))
    | .ok buf =>
      match batch.err with
      | none => .inl (now (.ok (batch.cursor, buf)))
      | some msg =>
        if !c.cfg.compress && msg.startsWith "\nthread 'main' panicked" then
          .inr ((writeAll hFd {fd := outFd, remaining := buf.contents}).map fun _ => .error msg)
        else .inl (now (.error msg))

def pump (c : Cutter) (onStdin : Bool) (fd outFd : Fd) (p : Pending) :=
  iterate (c.start, p) (A := Except String Pending) fun (s, q) =>
    let get : FreeSys CoreCaps (Ret ByteArray) := FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys hFd
    follow (PosixMachine.ofFree get) fun r =>
      choice <| match r with
      | .err .EINTR => .inl (now (.inl (s,q)))
      | .ok ba =>
        let eof := ba.size == 0
        .inr <| (ingest c onStdin outFd s q ba.data.toList eof).map fun
          | .error e => .inr (.error e)
          | .ok (s', q') => if eof || s'.skip then .inr (.ok q') else .inl (s',q')
      | .err e => .inl (now (.inr (.error (errnoText e))))
      | .wouldBlock _ => .inl (now (.inr (.error (errnoText .EAGAIN))))

def regular (c : Cutter) (outFd : Fd) (path : String) (p : Pending) :=
  follow (PosixMachine.ofFree (openInput path)) fun r =>
    choice <| match r with
    | .error e => .inl (now (.error e))
    | .ok fd => .inr <| follow (pump c (path == "-") fd outFd p) fun result =>
        PosixMachine.ofFree do
          if path != "-" then closeFd fd
          return result

end Hck.Streams
