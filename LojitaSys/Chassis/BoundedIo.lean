import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.WireFunctor
import LojitaCtx.Oracle.PosixFunctor
import Ownership.Spec
import Ownership.PosixFunctor
import LojitaSys.Chassis.ProtocolSpec

namespace LojitaSys.Chassis.BoundedIo
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Ownership.Spec Ownership.PosixFunctor
open LojitaSys.Chassis.ProtocolSpec

private def hIoB    : .fdIoCap   ∈ CoreCaps := .head _
private def hFsB    : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hTtyB   : .ttyCap    ∈ CoreCaps := .tail _ (.tail _ (.head _))
private def hNetB   : .netCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
private def hClockB : .clockCap  ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
private def hProcB  : .procCap   ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

private def bStr (s : String) : Bytes := s.toUTF8.data.toList

def clockMsFree : FreeSys CoreCaps Nat := do
  let r : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClockB
  match r with
  | .ok ns => return ns / 1000000
  | _      => return 0

def isWouldBlockErr {α : Type} : Ret α → Bool
  | .wouldBlock _        => true
  | .err .EAGAIN         => true
  | .err (.other 11)     => true
  | .err (.other 115)    => true -- EINPROGRESS
  | _                    => false

def setFdNonblockFree (fd : Fd) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.setAttr (.nonblock fd true)).toSys hIoB
  return ()

/- ## 1. Deadline-Bounded Non-Blocking Stream & Wire-Frame Primitives -/

/-- Wait via `ppoll` for a single `fd` matching `events` (`1` = POLLIN, `4` = POLLOUT)
    without ever resetting remaining budget on `EINTR`. -/
def pollSingleUntilMachine (fd : Fd) (events : Nat) (deadlineMs : Nat) :=
  PosixMachine.loop () fun () =>
    PosixMachine.ofFree (A := Unit ⊕ Ret Bool) do
      let now ← clockMsFree
      if now >= deadlineMs then
        return .inr (.err .ETIMEDOUT)
      else
        let slice := max 1 (min 500 (deadlineMs - now))
        let pRes : Ret (List Nat) ←
          FreeSys.call (PolyOp.await (.poll [{ fd := fd, events := events }] (some slice) false)).toSys hIoB
        match pRes with
        | .err .EINTR => return .inl ()
        | .err e      => return .inr (.err e)
        | .wouldBlock _ => return .inl ()
        | .ok (m :: _) =>
          if m != 0 then return .inr (.ok true) else return .inl ()
        | .ok [] => return .inl ()

/-- Non-blocking `writeAll` strictly bounded by monotonic `deadlineMs`. -/
def writeAllUntilMachine (fd : Fd) (data : Bytes) (deadlineMs : Nat) :=
  (PosixMachine.ofFree (setFdNonblockFree fd)).bind fun () =>
    PosixMachine.loop data fun rem =>
      PosixMachine.ofFree (A := Bytes ⊕ Ret Unit) do
        if rem.isEmpty then
          return .inr (.ok ())
        else
          let now ← clockMsFree
          if now >= deadlineMs then
            return .inr (.err .ETIMEDOUT)
          else
            let chunk := rem.take 16384
            let wRes : Ret Nat ←
              FreeSys.call (PolyOp.mutate (.stream fd chunk.toByteArray none)).toSys hIoB
            match wRes with
            | .ok n =>
              if n == 0 then return .inr (.err .EIO)
              else return .inl (rem.drop n)
            | .err .EINTR => return .inl rem
            | other =>
              if isWouldBlockErr other then
                let now2 ← clockMsFree
                if now2 >= deadlineMs then
                  return .inr (.err .ETIMEDOUT)
                else
                  let slice := max 1 (min 250 (deadlineMs - now2))
                  let _ ← FreeSys.call
                    (PolyOp.await (.poll [{ fd := fd, events := 4 }] (some slice) false)).toSys hIoB
                  return .inl rem
              else
                match other with
                | .err e => return .inr (.err e)
                | _      => return .inr (.err .EIO)

/-- Non-blocking `readExact` strictly bounded by monotonic `deadlineMs`. -/
def readExactUntilMachine (fd : Fd) (need : Nat) (deadlineMs : Nat) :=
  (PosixMachine.ofFree (setFdNonblockFree fd)).bind fun () =>
    PosixMachine.loop (([] : Bytes), need) fun (accRev, left) =>
      PosixMachine.ofFree (A := (Bytes × Nat) ⊕ Ret Bytes) do
        if left == 0 then
          return .inr (.ok accRev.reverse)
        else
          let now ← clockMsFree
          if now >= deadlineMs then
            return .inr (.err .ETIMEDOUT)
          else
            let rRes : Ret ByteArray ←
              FreeSys.call (PolyOp.observe (.stream fd (min left 16384) none)).toSys hIoB
            match rRes with
            | .ok ba =>
              let ch := ba.data.toList
              if ch.isEmpty then
                return .inr (.err .EIO)
              else
                return .inl (ch.reverse ++ accRev, left - ch.length)
            | .err .EINTR => return .inl (accRev, left)
            | other =>
              if isWouldBlockErr other then
                let now2 ← clockMsFree
                if now2 >= deadlineMs then
                  return .inr (.err .ETIMEDOUT)
                else
                  let slice := max 1 (min 250 (deadlineMs - now2))
                  let _ ← FreeSys.call
                    (PolyOp.await (.poll [{ fd := fd, events := 1 }] (some slice) false)).toSys hIoB
                  return .inl (accRev, left)
              else
                match other with
                | .err e => return .inr (.err e)
                | _      => return .inr (.err .EIO)

/-- Wire-compatible framed send `[len_be32][payload]` bounded by `deadlineMs`. -/
def sendWireFrameUntilMachine (fd : Fd) (payload : Bytes) (deadlineMs : Nat) :=
  PosixMachine.doneOr (A := Bool) <|
    if payload.length > maxWireFrameBytes then
      .inl false
    else
      .inr <|
        (writeAllUntilMachine fd (packChunk payload) deadlineMs).map fun
          | .ok () => true
          | _      => false

/-- Wire-compatible framed receive `[len_be32][payload]` bounded by `deadlineMs`. -/
def recvWireFrameUntilMachine (fd : Fd) (deadlineMs : Nat) :=
  (readExactUntilMachine fd 4 deadlineMs).bind fun hdrRes =>
    PosixMachine.doneOr (A := Option Bytes) <|
      match hdrRes with
      | .ok hdrBytes =>
        match readU32be hdrBytes with
        | none => .inl none
        | some (len, _) =>
          if len > maxWireFrameBytes then .inl none
          else
            .inr <|
              (readExactUntilMachine fd len deadlineMs).map fun
                | .ok body => some body
                | _        => none
      | _ => .inl none

/- ## 2. Bounded `AF_UNIX` Client RPC & Non-Blocking `CheckpointServer` Accept Loop -/

/-- Bounded non-blocking `AF_UNIX` client RPC (wire-identical to `callUnixSharedEndpoint`,
    guaranteed to return within `timeoutMs` even if the server crashes or stalls mid-frame). -/
def callUnixSharedBoundedMachine (sockPath : Bytes) (sig : WireSig)
    (reqVal : sig.req.Denote) (timeoutMs : Nat := 15000) :=
  let payload := encodeVal sig.req reqVal
  let effTimeout := if timeoutMs == 0 then 15000 else timeoutMs
  PosixMachine.doneOr (A := Except Bytes sig.rep.Denote) <|
    if payload.length > maxWireFrameBytes then
      .inl (.error (bStr "FRAME_TOO_LARGE"))
    else
      .inr <|
        (PosixMachine.ofFree (A := Except Bytes (Fd × Bool × Nat)) do
          let t0 ← clockMsFree
          let dl := t0 + effTimeout
          let sRes ← FreeSys.call (PolyOp.acquire (.socket .unix .stream true true)).toSys hNetB
          match sRes with
          | .ok fd =>
            let cRes ← FreeSys.call (PolyOp.setAttr (.sockConnect fd (.addr (.unix sockPath)))).toSys hNetB
            match cRes with
            | .ok () => return .ok (fd, true, dl)
            | other =>
              if isWouldBlockErr other then
                return .ok (fd, false, dl)
              else
                let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIoB
                return .error (bStr "SOCK_CONNECT_ERR")
          | _ => return .error (bStr "SOCK_OPEN_ERR")
        ).bind fun connRes =>
          PosixMachine.doneOr (A := Except Bytes sig.rep.Denote) <|
            match connRes with
            | .error e => .inl (.error e)
            | .ok (fd, alreadyConn, dl) =>
              .inr <|
                (PosixMachine.doneOr (A := Except Bytes Unit) <|
                  if alreadyConn then .inl (.ok ())
                  else
                    .inr <|
                      (pollSingleUntilMachine fd 4 dl).bind fun pRes =>
                        PosixMachine.ofFree (A := Except Bytes Unit) do
                          match pRes with
                          | .ok true =>
                            let se : Ret Nat ← FreeSys.call (PolyOp.observe (.sockError fd)).toSys hNetB
                            match se with
                            | .ok 0 => return .ok ()
                            | _     => return .error (bStr "SOCK_CONNECT_ASYNC_ERR")
                          | .err .ETIMEDOUT => return .error (bStr "SOCK_CONNECT_TIMEOUT")
                          | _               => return .error (bStr "SOCK_CONNECT_POLL_ERR")
                ).bind fun readyRes =>
                  (PosixMachine.doneOr (A := Except Bytes sig.rep.Denote) <|
                    match readyRes with
                    | .error e => .inl (.error e)
                    | .ok () =>
                      .inr <|
                        (sendWireFrameUntilMachine fd payload dl).bind fun okW =>
                          PosixMachine.doneOr (A := Except Bytes sig.rep.Denote) <|
                            if !okW then .inl (.error (bStr "IPC_WRITE_TIMEOUT_OR_ERR"))
                            else
                              .inr <|
                                (recvWireFrameUntilMachine fd dl).map fun
                                  | none => .error (bStr "IPC_READ_TIMEOUT_OR_ERR")
                                  | some bodyBytes =>
                                    match decodeVal sig.rep bodyBytes with
                                    | some rep => .ok rep
                                    | none     => .error (bStr "IPC_BAD_BODY")
                  ).bind fun repRes =>
                    PosixMachine.ofFree (A := Except Bytes sig.rep.Denote) do
                      let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIoB
                      return repRes

/-- Non-blocking, timeout-bounded single-request accept step for local `LoopServer`s
    (replaces blocking `accept(..., false, true)` + unbounded `recvWireFrameMachine` from B1a,
    and optionally monitors `parentPipeFd?` so `alwaysOn` servers exit immediately on parent `SIGKILL`). -/
def serveOneBoundedMachine (listenFd : Fd) (parentPipeFd? : Option Fd)
    (idleTimeoutMs : Option Nat) (ioTimeoutMs : Nat := 3000)
    (sig : WireSig) {S : Type} (st : S) (handler : S → sig.req.Denote → sig.rep.Denote × S) :=
  let effIoMs := if ioTimeoutMs == 0 then 3000 else ioTimeoutMs
  (PosixMachine.ofFree (A := Option Nat) do
    match idleTimeoutMs with
    | none    => return none
    | some ms => return some ((← clockMsFree) + ms)
  ).bind fun idleDl? =>
    (PosixMachine.loop () fun () =>
      PosixMachine.ofFree (A := Unit ⊕ Ret (Option Bool)) do
        -- Returns `.ok (some true)` = listenFd ready, `.ok (some false)` = parent died, `.ok none` = idle timeout
        let remMs? ←
          match idleDl? with
          | none => pure (some 1000) -- periodic 1s wakeup for responsiveness even in `alwaysOn`
          | some dl =>
            let now ← clockMsFree
            if now >= dl then pure none
            else pure (some (max 1 (min 1000 (dl - now))))
        match idleDl?, remMs? with
        | some _, none => return .inr (.ok none)
        | _, slice? =>
          let reqs : List PollReq :=
            match parentPipeFd? with
            | some pfd => [{ fd := pfd, events := 1 }, { fd := listenFd, events := 1 }]
            | none     => [{ fd := listenFd, events := 1 }]
          let pRes : Ret (List Nat) ←
            FreeSys.call (PolyOp.await (.poll reqs slice? false)).toSys hIoB
          match pRes with
          | .err .EINTR => return .inl ()
          | .err e      => return .inr (.err e)
          | .wouldBlock _ => return .inl ()
          | .ok masks =>
            match parentPipeFd?, masks with
            | some _, mParent :: mListen :: _ =>
              if mParent != 0 then return .inr (.ok (some false))
              else if mListen != 0 then return .inr (.ok (some true))
              else return .inl ()
            | none, mListen :: _ =>
              if mListen != 0 then return .inr (.ok (some true))
              else return .inl ()
            | _, _ => return .inl ()
    ).bind fun waitRes =>
      PosixMachine.doneOr (A := Except Errno (Option S)) <|
        match waitRes with
        | .err e            => .inl (.error e)
        | .wouldBlock _     => .inl (.error .EAGAIN)
        | .ok none          => .inl (.ok none)       -- idle timeout -> sleep!
        | .ok (some false)  => .inl (.ok none)       -- parent died -> flush & exit (0 orphans)!
        | .ok (some true)   =>
          .inr <|
            (PosixMachine.ofFree (A := Ret (Fd × Nat)) do
              let accRes ← FreeSys.call (PolyOp.acquire (.accept listenFd true true)).toSys hNetB
              match accRes with
              | .ok cfd => return .ok (cfd, (← clockMsFree) + effIoMs)
              | .err e  => return .err e
              | .wouldBlock w => return .wouldBlock w
            ).bind fun accRes =>
              PosixMachine.doneOr (A := Except Errno (Option S)) <|
                match accRes with
                | .ok (cfd, ioDl) =>
                  .inr <|
                    (recvWireFrameUntilMachine cfd ioDl).bind fun frame? =>
                      let replyAndNext? : Option (Bytes × S) :=
                        match frame? with
                        | some reqBytes =>
                          match decodeVal sig.req reqBytes with
                          | some reqVal =>
                            let (repVal, nextSt) := handler st reqVal
                            some (encodeVal sig.rep repVal, nextSt)
                          | none => none
                        | none => none
                      (PosixMachine.doneOr (A := S) <|
                        match replyAndNext? with
                        | none => .inl st
                        | some (repPayload, nextSt) =>
                          .inr <| (sendWireFrameUntilMachine cfd repPayload ioDl).map (fun _ => nextSt)
                      ).bind fun finalSt =>
                        PosixMachine.ofFree (A := Except Errno (Option S)) do
                          let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIoB
                          return .ok (some finalSt)
                | other =>
                  -- Client disconnected before `accept4` (EAGAIN/ECONNABORTED/EINTR): stay alive!
                  if isWouldBlockErr other || other == .err .EINTR || other == .err .ECONNREFUSED then
                    .inl (.ok (some st))
                  else
                    match other with
                    | .err e => .inl (.error e)
                    | _      => .inl (.ok (some st))

/- ## 3. Shared Formally-Verified Duplex Pipe + Child Runner (Fixes BOTH B2 `McpLoop` & B3 `TaskOps`!) -/

private structure DuplexRunState where
  dup        : DuplexState
  stdinBytes : Bytes
  inWriteFd? : Option Fd
  outAcc     : Bytes
  exitCode   : Nat
  deriving Inhabited

/-- Spawn an external executable (`execve`, zero shell, isolated process group) with simultaneous
    non-blocking stdin write + stdout/stderr read driven directly by `ProtocolSpec.stepDuplexPlan`.
    Parent-side pipe/socket fds are `O_NONBLOCK` while child fds 0/1/2 remain normal blocking.
    Returns `.ok (exitCode, combinedOutput, wasTimeout)`. -/
def runChildDuplexBoundedMachine (program : Bytes) (argv : List Bytes) (cwd : Option Bytes)
    (envOverride : Option (List (Bytes × Bytes))) (stdin? : Option Bytes)
    (timeoutMs : Nat) (maxOutBytes : Nat := 1048576) :=
  let spawnAct : FreeSys CoreCaps (Except Bytes (Fd × Fd × Option Fd)) := do
    let spRes ← FreeSys.call (PolyOp.acquire (.socketPair false false true)).toSys hNetB
    match spRes with
    | .err _ | .wouldBlock _ => return .error (bStr "DUPLEX_SOCKETPAIR_FAILED")
    | .ok (parentOutFd, childOutFd) =>
      setFdNonblockFree parentOutFd
      match stdin? with
      | some _ =>
        let pRes ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIoB
        match pRes with
        | .err _ | .wouldBlock _ =>
          let _ ← FreeSys.call (PolyOp.release (.fd parentOutFd)).toSys hIoB
          let _ ← FreeSys.call (PolyOp.release (.fd childOutFd)).toSys hIoB
          return .error (bStr "DUPLEX_PIPE_FAILED")
        | .ok (inReadFd, inWriteFd) =>
          setFdNonblockFree inWriteFd
          let spec : SpawnSpec := {
            program         := program
            argv            := argv
            envOverride     := envOverride
            cwd             := cwd
            fdMap           := [(inReadFd, 0), (childOutFd, 1), (childOutFd, 2)]
            newProcessGroup := true
          }
          let chRes ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProcB
          let _ ← FreeSys.call (PolyOp.release (.fd inReadFd)).toSys hIoB
          let _ ← FreeSys.call (PolyOp.release (.fd childOutFd)).toSys hIoB
          match chRes with
          | .ok cfd => return .ok (cfd, parentOutFd, some inWriteFd)
          | _ =>
            let _ ← FreeSys.call (PolyOp.release (.fd parentOutFd)).toSys hIoB
            let _ ← FreeSys.call (PolyOp.release (.fd inWriteFd)).toSys hIoB
            return .error (bStr "DUPLEX_SPAWN_FAILED: " ++ program)
      | none =>
        let nRes ← FreeSys.call
          (PolyOp.acquire (.openFile none (bStr "/dev/null") { access := .readOnly, cloexec := true } 0)).toSys hFsB
        match nRes with
        | .err _ | .wouldBlock _ =>
          let _ ← FreeSys.call (PolyOp.release (.fd parentOutFd)).toSys hIoB
          let _ ← FreeSys.call (PolyOp.release (.fd childOutFd)).toSys hIoB
          return .error (bStr "DUPLEX_OPEN_NULL_FAILED")
        | .ok nullFd =>
          let spec : SpawnSpec := {
            program         := program
            argv            := argv
            envOverride     := envOverride
            cwd             := cwd
            fdMap           := [(nullFd, 0), (childOutFd, 1), (childOutFd, 2)]
            newProcessGroup := true
          }
          let chRes ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProcB
          let _ ← FreeSys.call (PolyOp.release (.fd nullFd)).toSys hIoB
          let _ ← FreeSys.call (PolyOp.release (.fd childOutFd)).toSys hIoB
          match chRes with
          | .ok cfd => return .ok (cfd, parentOutFd, none)
          | _ =>
            let _ ← FreeSys.call (PolyOp.release (.fd parentOutFd)).toSys hIoB
            return .error (bStr "DUPLEX_SPAWN_FAILED: " ++ program)
  (PosixMachine.ofFree spawnAct).bind fun spRes =>
    PosixMachine.doneOr (A := Except Bytes (Nat × Bytes × Bool)) <|
      match spRes with
      | .error e => .inl (.error e)
      | .ok (cfd, pfd, inWriteOpt) =>
        .inr <|
          (PosixMachine.ofFree (A := DuplexRunState) do
            let t0 ← clockMsFree
            let dl := if timeoutMs == 0 then 0 else t0 + timeoutMs
            let inBs := stdin?.getD []
            -- If stdin is empty, immediately close write-end so child sees EOF!
            let (effInFd?, effInOpen) ←
              match inWriteOpt with
              | some wfd =>
                if inBs.isEmpty then
                  let _ ← FreeSys.call (PolyOp.release (.fd wfd)).toSys hIoB
                  pure (none, false)
                else
                  pure (some wfd, true)
              | none => pure (none, false)
            return {
              dup := {
                stdinRem    := inBs.length
                stdinOpen   := effInOpen
                stdoutOpen  := true
                childExited := false
                deadlineMs  := dl
              }
              stdinBytes := inBs
              inWriteFd? := effInFd?
              outAcc     := []
              exitCode   := 1
            }
          ).bind fun st0 =>
            PosixMachine.loop st0 fun st =>
              PosixMachine.ofFree (A := DuplexRunState ⊕ Except Bytes (Nat × Bytes × Bool)) do
                let now ← clockMsFree
                match stepDuplexPlan st.dup now 1000 with
                | .killTimeout =>
                  if let some wfd := st.inWriteFd? then
                    let _ ← FreeSys.call (PolyOp.release (.fd wfd)).toSys hIoB
                  if !st.dup.childExited then
                    let _ ← FreeSys.call (PolyOp.mutate (.signalChild cfd 9 true)).toSys hProcB
                    let _ ← FreeSys.call (PolyOp.observe (.childReap cfd false)).toSys hProcB
                  else
                    -- Child already exited, kill any lingering grandchild pgrp holding stdout!
                    let _ ← FreeSys.call (PolyOp.mutate (.signalChild cfd 9 true)).toSys hProcB
                  let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIoB
                  let _ ← FreeSys.call (PolyOp.release (.fd pfd)).toSys hIoB
                  if st.dup.childExited then
                    -- Grandchild drain grace elapsed after normal exit: return real exit code!
                    return .inr (.ok (st.exitCode, st.outAcc, false))
                  else
                    return .inr (.ok (124, st.outAcc ++ bStr "\n[CMD_TIMEOUT_KILLED]\n", true))
                | .finishReaped =>
                  if let some wfd := st.inWriteFd? then
                    let _ ← FreeSys.call (PolyOp.release (.fd wfd)).toSys hIoB
                  let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIoB
                  let _ ← FreeSys.call (PolyOp.release (.fd pfd)).toSys hIoB
                  return .inr (.ok (st.exitCode, st.outAcc, false))
                | .pollNow wIn wOut wChild sliceMs =>
                  let reqs : List PollReq :=
                    (if wIn then match st.inWriteFd? with | some wfd => [{ fd := wfd, events := 4 }] | none => [] else []) ++
                    (if wOut then [{ fd := pfd, events := 1 }] else []) ++
                    (if wChild then [{ fd := cfd, events := 1 }] else [])
                  let pRes : Ret (List Nat) ←
                    if reqs.isEmpty then pure (.ok [])
                    else FreeSys.call (PolyOp.await (.poll reqs (some sliceMs) false)).toSys hIoB
                  let masks := match pRes with | .ok ms => ms | _ => []
                  let hasInSlot := wIn && st.inWriteFd?.isSome
                  let mIn := if hasInSlot then masks.getD 0 0 else 0
                  let offOut := if hasInSlot then 1 else 0
                  let mOut := if wOut then masks.getD offOut 0 else 0
                  let offCh := offOut + (if wOut then 1 else 0)
                  let mCh := if wChild then masks.getD offCh 0 else 0
                  -- 1. Non-blocking stdin write chunk
                  let (nextInBs, nextInFd?, nextInOpen) ←
                    if mIn != 0 then
                      match st.inWriteFd? with
                      | none => pure (st.stdinBytes, none, false)
                      | some wfd =>
                        let chunk := st.stdinBytes.take 16384
                        if chunk.isEmpty then
                          let _ ← FreeSys.call (PolyOp.release (.fd wfd)).toSys hIoB
                          pure ([], none, false)
                        else
                          let wr : Ret Nat ← FreeSys.call (PolyOp.mutate (.stream wfd chunk.toByteArray none)).toSys hIoB
                          match wr with
                          | .ok n =>
                            let rem := st.stdinBytes.drop n
                            if rem.isEmpty then
                              let _ ← FreeSys.call (PolyOp.release (.fd wfd)).toSys hIoB
                              pure ([], none, false)
                            else
                              pure (rem, some wfd, true)
                          | other =>
                            if isWouldBlockErr other || other == .err .EINTR then
                              pure (st.stdinBytes, some wfd, true)
                            else
                              -- Broken pipe / child closed stdin early: close write-end cleanly!
                              let _ ← FreeSys.call (PolyOp.release (.fd wfd)).toSys hIoB
                              pure ([], none, false)
                    else
                      pure (st.stdinBytes, st.inWriteFd?, st.dup.stdinOpen)
                  -- 2. Non-blocking stdout/stderr read chunk
                  let (nextAcc, nextOutOpen) ←
                    if mOut != 0 then
                      let rd : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream pfd 16384 none)).toSys hIoB
                      match rd with
                      | .ok ba =>
                        let ch := ba.data.toList
                        if ch.isEmpty then
                          pure (st.outAcc, false)
                        else
                          let combined :=
                            if st.outAcc.length < maxOutBytes then
                              st.outAcc ++ ch.take (maxOutBytes - st.outAcc.length)
                            else st.outAcc
                          pure (combined, true)
                      | other =>
                        if isWouldBlockErr other || other == .err .EINTR then
                          pure (st.outAcc, true)
                        else
                          pure (st.outAcc, false)
                    else
                      pure (st.outAcc, st.dup.stdoutOpen)
                  -- 3. Non-blocking child reap when `pidfd` is ready (NEVER blocking `childReap(..., false)`!)
                  let (nextExited, nextCode, nextDl) ←
                    if mCh != 0 && !st.dup.childExited then
                      let rr : Ret (Option ChildReap) ← FreeSys.call (PolyOp.observe (.childReap cfd true)).toSys hProcB
                      match rr with
                      | .ok (some cr) =>
                        let code := match cr.status with | .exited c => c | .signaled s => 128 + s
                        -- Cap remaining post-exit stdout drain at 500ms so grandchildren can NEVER hang us!
                        let nowAfter ← clockMsFree
                        let drainCap := nowAfter + 500
                        let effDl := if st.dup.deadlineMs == 0 then drainCap else min st.dup.deadlineMs drainCap
                        pure (true, code, effDl)
                      | _ => pure (false, st.exitCode, st.dup.deadlineMs)
                    else
                      pure (st.dup.childExited, st.exitCode, st.dup.deadlineMs)
                  -- If child exited, also close any leftover stdin write-end immediately
                  let (finInBs, finInFd?, finInOpen) ←
                    if nextExited then
                      match nextInFd? with
                      | some wfd =>
                        let _ ← FreeSys.call (PolyOp.release (.fd wfd)).toSys hIoB
                        pure ([], none, false)
                      | none => pure ([], none, false)
                    else
                      pure (nextInBs, nextInFd?, nextInOpen)
                  return .inl {
                    dup := {
                      stdinRem    := finInBs.length
                      stdinOpen   := finInOpen
                      stdoutOpen  := nextOutOpen
                      childExited := nextExited
                      deadlineMs  := nextDl
                    }
                    stdinBytes := finInBs
                    inWriteFd? := finInFd?
                    outAcc     := nextAcc
                    exitCode   := nextCode
                  }

/- ## 4. Bounded Non-Blocking IPC Drain + Child Reap (Fixes Partial-Write Hang in `OrchEngine`/`AsyncJobs`) -/

/-- Drain remaining bytes from `ipcFd` non-blockingly and reap `childFd` within `graceMs`.
    If the child fails to exit within `graceMs`, sends process-group `-SIGKILL` before final reap,
    guaranteeing zero blocking hangs and zero zombie/orphan children. -/
def reapIpcChildBoundedMachine (childFd ipcFd : Fd) (initialBuf : Bytes)
    (ipcAlreadyEof : Bool) (graceMs : Nat := 3000) :=
  (PosixMachine.ofFree (A := Nat) do
    setFdNonblockFree ipcFd
    return (← clockMsFree) + (if graceMs == 0 then 3000 else graceMs)
  ).bind fun dl =>
    PosixMachine.loop (initialBuf, ipcAlreadyEof, false) fun (acc, eof, reaped) =>
      PosixMachine.ofFree (A := (Bytes × Bool × Bool) ⊕ Bytes) do
        let now ← clockMsFree
        -- Try immediate non-blocking drain of ipcFd if not yet EOF
        let (acc1, eof1) ←
          if eof then pure (acc, true)
          else
            let rd : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream ipcFd 16384 none)).toSys hIoB
            match rd with
            | .ok ba =>
              let ch := ba.data.toList
              if ch.isEmpty then pure (acc, true)
              else pure (if acc.length < 1048576 then acc ++ ch else acc, false)
            | other =>
              if isWouldBlockErr other || other == .err .EINTR then pure (acc, false)
              else pure (acc, true)
        -- Try immediate non-blocking reap if not yet reaped
        let reaped1 ←
          if reaped then pure true
          else
            let rr : Ret (Option ChildReap) ← FreeSys.call (PolyOp.observe (.childReap childFd true)).toSys hProcB
            match rr with
            | .ok (some _) => pure true
            | .err .ECHILD => pure true
            | _            => pure false
        if eof1 && reaped1 then
          let _ ← FreeSys.call (PolyOp.release (.fd childFd)).toSys hIoB
          let _ ← FreeSys.call (PolyOp.release (.fd ipcFd)).toSys hIoB
          return .inr acc1
        else if now >= dl then
          if !reaped1 then
            let _ ← FreeSys.call (PolyOp.mutate (.signalChild childFd 9 true)).toSys hProcB
            let _ ← FreeSys.call (PolyOp.observe (.childReap childFd false)).toSys hProcB
          else
            let _ ← FreeSys.call (PolyOp.mutate (.signalChild childFd 9 true)).toSys hProcB
          let _ ← FreeSys.call (PolyOp.release (.fd childFd)).toSys hIoB
          let _ ← FreeSys.call (PolyOp.release (.fd ipcFd)).toSys hIoB
          return .inr acc1
        else
          let slice := max 1 (min 150 (dl - now))
          let reqs : List PollReq :=
            (if !eof1 then [{ fd := ipcFd, events := 1 }] else []) ++
            (if !reaped1 then [{ fd := childFd, events := 1 }] else [])
          let _ ← FreeSys.call (PolyOp.await (.poll reqs (some slice) false)).toSys hIoB
          return .inl (acc1, eof1, reaped1)

/- ## 5. Bounded Child Deadline Wait, Docker Container Teardown, and Formal PTY Engine -/

/-- Wait for a spawned child `cfd` until `deadlineMs` (monotonic, never reset on `EINTR`).
    On timeout, sends `SIGTERM` with a brief 250ms grace followed by process-group `-SIGKILL`
    and reaps `cfd`, closing it cleanly. Returns `(finishedBeforeTimeout, exitCode)`. -/
def waitChildDeadlineMachine (cfd : Fd) (deadlineMs : Nat) :=
  PosixMachine.loop false fun termSent =>
    PosixMachine.ofFree (A := Bool ⊕ (Bool × Nat)) do
      let rr : Ret (Option ChildReap) ← FreeSys.call (PolyOp.observe (.childReap cfd true)).toSys hProcB
      match rr with
      | .ok (some cr) =>
        let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIoB
        let code := match cr.status with | .exited c => c | .signaled s => 128 + s
        return .inr (!termSent, code)
      | .err .ECHILD =>
        let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIoB
        return .inr (!termSent, 1)
      | _ =>
        let now ← clockMsFree
        if now >= deadlineMs then
          if !termSent then
            let _ ← FreeSys.call (PolyOp.mutate (.signalChild cfd 15 true)).toSys hProcB
            let _ ← FreeSys.call (PolyOp.await (.poll [{ fd := cfd, events := 1 }] (some 250) false)).toSys hIoB
            return .inl true
          else
            let _ ← FreeSys.call (PolyOp.mutate (.signalChild cfd 9 true)).toSys hProcB
            let rFin : Ret (Option ChildReap) ← FreeSys.call (PolyOp.observe (.childReap cfd false)).toSys hProcB
            let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIoB
            let code := match rFin with
              | .ok (some cr) => match cr.status with | .exited c => c | .signaled s => 128 + s
              | _ => 124
            return .inr (false, code)
        else
          let slice := max 1 (min 500 (deadlineMs - now))
          let _ ← FreeSys.call (PolyOp.await (.poll [{ fd := cfd, events := 1 }] (some slice) false)).toSys hIoB
          return .inl termSent

/-- Best-effort bounded `docker rm -f <cname>` (5s ceiling) so timed-out container runs NEVER leak. -/
def cleanupDockerContainerMachine (cname : Bytes) :=
  PosixMachine.doneOr (A := Unit) <|
    if cname.isEmpty then .inl ()
    else
      .inr <|
        (runChildDuplexBoundedMachine (bStr "/usr/bin/docker")
          [bStr "/usr/bin/docker", bStr "rm", bStr "-f", cname]
          none none none 5000 4096).map fun _ => ()

/-- A single scheduled interactive PTY action (cumulative `delayMs` after previous step / spawn). -/
structure PtyScheduleStep where
  delayMs    : Nat   := 200
  sendBytes  : Bytes := []
  resizeRows : Nat   := 0
  resizeCols : Nat   := 0
  sigNum     : Nat   := 0
  deriving Repr, DecidableEq, Inhabited

private structure ScheduledPtyEvent where
  atMs       : Nat
  sendBytes  : Bytes
  resizeRows : Nat
  resizeCols : Nat
  sigNum     : Nat
  deriving Repr, DecidableEq, Inhabited

private def compilePtySchedule (t0Ms : Nat) (steps : List PtyScheduleStep) : List ScheduledPtyEvent :=
  let rec go (cursor : Nat) : List PtyScheduleStep → List ScheduledPtyEvent
    | [] => []
    | s :: rest =>
      let fireAt := cursor + s.delayMs
      { atMs := fireAt, sendBytes := s.sendBytes, resizeRows := s.resizeRows,
        resizeCols := s.resizeCols, sigNum := s.sigNum } :: go fireAt rest
  go t0Ms steps

private structure PtyRunState where
  plan         : PtyLoopState
  events       : List ScheduledPtyEvent
  pendingWrite : Bytes
  outAcc       : Bytes
  exitCode     : Nat
  deriving Repr, Inhabited

/-- Formally bounded interactive PTY execution driven by `ProtocolSpec.stepPtyPlan` (zero `fuel`).
    Uses frozen `PolyOp.acquire (.ptyPair false true)`, sets `O_NONBLOCK` on master fd only,
    configures initial `rows × cols` via `ttyWinsize`, spawns child with `controllingPty := some sfd`,
    delivers timed keystrokes / live resizes (`TIOCSWINSZ` + `SIGWINCH`) / signals, captures output
    up to `maxOutBytes`, and enforces unbypassable `timeoutMs` + optional `docker rm -f <dockerName?>`. -/
def runChildPtyBoundedMachine (prog : Bytes) (argv : List Bytes) (cwd : Option Bytes)
    (envOverride : Option (List (Bytes × Bytes)))
    (rows cols : Nat) (initialInput : Bytes) (steps : List PtyScheduleStep)
    (timeoutMs : Nat) (maxOutBytes : Nat := 1048576) (dockerName? : Option Bytes := none) :=
  let effRows := if rows == 0 then 24 else min rows 200
  let effCols := if cols == 0 then 80 else min cols 400
  (PosixMachine.ofFree (A := Except Bytes (Fd × Fd × Nat × Nat)) do
    let pRes : Ret (Fd × Fd) ← FreeSys.call (PolyOp.acquire (.ptyPair false true)).toSys hTtyB
    match pRes with
    | .err _ | .wouldBlock _ => return .error (bStr "PTY_PAIR_FAILED")
    | .ok (mfd, sfd) =>
      setFdNonblockFree mfd
      let _ ← FreeSys.call (PolyOp.setAttr (.ttyWinsize sfd { rows := effRows, cols := effCols })).toSys hTtyB
      let t0 ← clockMsFree
      let spec : SpawnSpec := {
        program         := prog
        argv            := argv
        envOverride     := envOverride
        cwd             := cwd
        fdMap           := [(sfd, 0), (sfd, 1), (sfd, 2)]
        controllingPty  := some sfd
        newProcessGroup := true
      }
      let chRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProcB
      let _ ← FreeSys.call (PolyOp.release (.fd sfd)).toSys hIoB
      match chRes with
      | .ok cfd =>
        let cap := if timeoutMs == 0 then 30000 else min timeoutMs 120000
        return .ok (mfd, cfd, t0, t0 + cap)
      | _ =>
        let _ ← FreeSys.call (PolyOp.release (.fd mfd)).toSys hIoB
        return .error (bStr "PTY_SPAWN_FAILED")
  ).bind fun initRes =>
    PosixMachine.doneOr (A := Except Bytes (Nat × Bytes × Bool)) <|
      match initRes with
      | .error e => .inl (.error e)
      | .ok (mfd, cfd, t0, dl0) =>
        let sched := compilePtySchedule t0 steps
        let st0 : PtyRunState := {
          plan := {
            childExited  := false
            masterOpen   := true
            nextActionMs := sched.head?.map (·.atMs)
            deadlineMs   := dl0
          }
          events       := sched
          pendingWrite := initialInput
          outAcc       := []
          exitCode     := 0
        }
        .inr <|
          (PosixMachine.loop st0 fun st =>
            PosixMachine.ofFree (A := PtyRunState ⊕ (Nat × Bytes × Bool)) do
              let now ← clockMsFree
              match stepPtyPlan st.plan now 100 with
              | .killTimeout =>
                if !st.plan.childExited then
                  let _ ← FreeSys.call (PolyOp.mutate (.signalChild cfd 15 true)).toSys hProcB
                  let _ ← FreeSys.call (PolyOp.await (.poll [{ fd := cfd, events := 1 }] (some 250) false)).toSys hIoB
                  let _ ← FreeSys.call (PolyOp.mutate (.signalChild cfd 9 true)).toSys hProcB
                  let _ ← FreeSys.call (PolyOp.observe (.childReap cfd false)).toSys hProcB
                else
                  let _ ← FreeSys.call (PolyOp.mutate (.signalChild cfd 9 true)).toSys hProcB
                let _ ← FreeSys.call (PolyOp.release (.fd mfd)).toSys hIoB
                let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIoB
                if st.plan.childExited then
                  return .inr (st.exitCode, st.outAcc, false)
                else
                  return .inr (124, st.outAcc, true)
              | .finishReaped =>
                let _ ← FreeSys.call (PolyOp.release (.fd mfd)).toSys hIoB
                let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIoB
                return .inr (st.exitCode, st.outAcc, false)
              | .fireAction =>
                match st.events with
                | [] =>
                  return .inl { st with plan := { st.plan with nextActionMs := none } }
                | ev :: rest =>
                  if ev.resizeRows > 0 && ev.resizeCols > 0 then
                    let _ ← FreeSys.call (PolyOp.setAttr (.ttyWinsize mfd
                      { rows := min ev.resizeRows 200, cols := min ev.resizeCols 400 })).toSys hTtyB
                    let _ ← FreeSys.call (PolyOp.mutate (.signalChild cfd 28 true)).toSys hProcB
                    pure ()
                  if ev.sigNum > 0 then
                    let _ ← FreeSys.call (PolyOp.mutate (.signalChild cfd ev.sigNum true)).toSys hProcB
                    pure ()
                  let nextPend := if ev.sendBytes.isEmpty then st.pendingWrite else st.pendingWrite ++ ev.sendBytes
                  return .inl {
                    st with
                    events       := rest
                    pendingWrite := nextPend
                    plan         := { st.plan with nextActionMs := rest.head?.map (·.atMs) }
                  }
              | .pollWait wMaster wChild sliceMs =>
                let wantWr := wMaster && !st.pendingWrite.isEmpty
                let mEvents := (if wMaster then 1 else 0) + (if wantWr then 4 else 0)
                let reqs : List PollReq :=
                  (if mEvents != 0 then [{ fd := mfd, events := mEvents }] else []) ++
                  (if wChild then [{ fd := cfd, events := 1 }] else [])
                let pRes : Ret (List Nat) ←
                  if reqs.isEmpty then pure (.ok [])
                  else FreeSys.call (PolyOp.await (.poll reqs (some sliceMs) false)).toSys hIoB
                let masks := match pRes with | .ok ms => ms | _ => []
                let mMaster := if mEvents != 0 then masks.getD 0 0 else 0
                let mCh := if wChild then masks.getD (if mEvents != 0 then 1 else 0) 0 else 0
                -- 1. Non-blocking write queued keystrokes/input to PTY master
                let nextPend ←
                  if wantWr && (mMaster &&& 4 != 0) then
                    let chunk := st.pendingWrite.take 4096
                    let wr : Ret Nat ← FreeSys.call (PolyOp.mutate (.stream mfd chunk.toByteArray none)).toSys hIoB
                    match wr with
                    | .ok n => pure (st.pendingWrite.drop n)
                    | other =>
                      if isWouldBlockErr other || other == .err .EINTR then pure st.pendingWrite
                      else pure []
                  else pure st.pendingWrite
                -- 2. Non-blocking read PTY output (note: Linux PTY master returns EIO when slave closes!)
                let (nextAcc, nextMasterOpen) ←
                  if wMaster && (mMaster &&& 25 != 0) then
                    let rd : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream mfd 16384 none)).toSys hIoB
                    match rd with
                    | .ok ba =>
                      let ch := ba.data.toList
                      if ch.isEmpty then pure (st.outAcc, false)
                      else
                        let comb :=
                          if st.outAcc.length < maxOutBytes then
                            st.outAcc ++ ch.take (maxOutBytes - st.outAcc.length)
                          else st.outAcc
                        pure (comb, true)
                    | other =>
                      if isWouldBlockErr other || other == .err .EINTR then pure (st.outAcc, true)
                      else pure (st.outAcc, false)
                  else pure (st.outAcc, st.plan.masterOpen)
                -- 3. Non-blocking child reap
                let (nextExited, nextCode, nextDl) ←
                  if wChild && (mCh != 0) && !st.plan.childExited then
                    let rr : Ret (Option ChildReap) ← FreeSys.call (PolyOp.observe (.childReap cfd true)).toSys hProcB
                    match rr with
                    | .ok (some cr) =>
                      let code := match cr.status with | .exited c => c | .signaled s => 128 + s
                      let nowA ← clockMsFree
                      let drainCap := nowA + 300
                      let effDl := if st.plan.deadlineMs == 0 then drainCap else min st.plan.deadlineMs drainCap
                      pure (true, code, effDl)
                    | _ => pure (false, st.exitCode, st.plan.deadlineMs)
                  else pure (st.plan.childExited, st.exitCode, st.plan.deadlineMs)
                return .inl {
                  plan := {
                    childExited  := nextExited
                    masterOpen   := nextMasterOpen
                    nextActionMs := if nextExited then none else st.plan.nextActionMs
                    deadlineMs   := nextDl
                  }
                  events       := if nextExited then [] else st.events
                  pendingWrite := if nextExited then [] else nextPend
                  outAcc       := nextAcc
                  exitCode     := nextCode
                }
          ).bind fun (code, outBs, timedOut) =>
            let cname := if timedOut then dockerName?.getD [] else []
            (cleanupDockerContainerMachine cname).map fun () => Except.ok (code, outBs, timedOut)

end LojitaSys.Chassis.BoundedIo
