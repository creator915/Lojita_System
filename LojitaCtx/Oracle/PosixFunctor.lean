import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.ModelFunctor
import LojitaCtx.Oracle.WireFunctor

namespace LojitaCtx.Oracle
open LojitaCtx.Posix LojitaCtx.Io

/-!
# Functor 3: Zero-`fuel` POSIX `AF_UNIX` Client PolyFunctor (`LojitaCtx.Oracle.PosixFunctor`)

Maps every multi-port circuit of `OraclePolyCat` into the capability-indexed state-machine
polycategory `PosixMachinePolyCat Δ` (`ColoredPolycat.{1, 1}`):

- **Zero `fuel`**: Uses `LojitaCtx.Io.Buf.writeAll` and `LojitaCtx.Io.Buf.readExact`
  coalgebras directly, handling arbitrary `SOCK_STREAM` fragmentation and `EINTR` signals
  productively without artificial recursion counters.
- **Session Lifecycle**: `runOverUnixOracle` connects to the resident `AF_UNIX` `Driver Server`
  via `.netCap`, executes the mapped `OraclePolyCat` circuit via `.fdIoCap`, and closes only
  its own client `Fd` (`EOF`) upon completion—leaving the root `Driver Server` untouched.
-/

private def asciiErr (s : String) : Bytes :=
  s.toUTF8.data.toList

/-- Combine an immediate value `A` or an active `PosixMachine Δ S A` into a uniform
    state space `A ⊕ S` with zero silent `τ`-loops and zero `Inhabited` assumptions. -/
def PosixMachine.doneOr {Δ : List Cap} {S A : Type} :
    A ⊕ PosixMachine Δ S A → PosixMachine Δ (A ⊕ S) A
  | .inl a =>
    { init := .inl a
      step := fun
        | .inl x => .pure (.inr x)
        | .inr _ => .pure (.inr a) }
  | .inr m =>
    { init := .inr m.init
      step := fun
        | .inl x => .pure (.inr x)
        | .inr s => (m.step s).bind fun
            | .inl s' => .pure (.inl (.inr s'))
            | .inr x  => .pure (.inr x) }

/-- Parameterized zero-`fuel` `PosixMachine` morphism `A ⟶ B` in `Type 1`. -/
structure MachineHom (Δ : List Cap) (A B : Type) : Type 1 where
  State : Type
  build : A → PosixMachine Δ State B

def MachineHom.pure {Δ : List Cap} {A B : Type} (f : A → B) : MachineHom Δ A B where
  State := Unit
  build a := PosixMachine.ofFree (.pure (f a))

/-- Colored Polycategory of capability-checked, zero-`fuel` POSIX state machines. -/
abbrev PosixMachinePolyCat (Δ : List Cap) : ColoredPolycat.{1, 1} where
  Color := Type
  Hom xs ys := MachineHom Δ (PortTuple id xs) (PortTuple id ys)
  idHom _ := MachineHom.pure (fun v => v)
  cut {xs _ _ zs ys₁ ys₂ us₁ us₂ _ _ a} p q hOut hIn hSrc hTgt := {
    State := _
    build := fun vSrc =>
      let vInAll := castTuple hSrc vSrc
      let (vUs1Xs, vUs2) := splitTuple (us₁ ++ xs) us₂ vInAll
      let (vUs1, vXs)    := splitTuple us₁ xs vUs1Xs
      (p.build vXs).bind fun pRaw =>
        let vYs := castTuple hOut pRaw
        let (vYs1, vA, vYs2) := splitAtPort ys₁ a ys₂ vYs
        let vUs := castTuple hIn.symm (plugAtPort us₁ a us₂ vUs1 vA vUs2)
        (q.build vUs).map fun vZs =>
          castTuple hTgt.symm (spliceAtPort ys₁ zs ys₂ vYs1 vZs vYs2)
  }

/-- Live `AF_UNIX` client endpoint threaded along the `.srv` port:
    retains `(fd, BufReader)` across sequential `cut`s so buffered stream bytes are never lost. -/
abbrev UnixOracleConn : Type :=
  Except Bytes (Fd × BufReader)

/-- Port color map into `PosixMachinePolyCat Δ`. -/
def PosixPortType : OraclePort → Type
  | .srv   => UnixOracleConn
  | .val s => s.Denote

/-- Zero-`fuel` 1-step framed IPC machine over `(fd, BufReader)` using `Buf.writeAll` & `Buf.readExact`. -/
def ipcCallOnFd {Δ : List Cap} (hIo : .fdIoCap ∈ Δ)
    (fd : Fd) (rdr0 : BufReader) (op : KernelOp) :=
  let Out := UnixOracleConn × KernelSig.Ret op
  let payload := encodeKernelOp op
  PosixMachine.doneOr (Δ := Δ) (A := Out) <|
    if payload.length > maxWireFrameBytes then
      let e := asciiErr "IPC_REQUEST_FRAME_TOO_LARGE"
      .inl (.ok (fd, rdr0), .error e)
    else
      .inr <|
        (writeAll hIo { fd := fd, remaining := packChunk payload }).bind fun (wRes, _) =>
          PosixMachine.doneOr <|
            match wRes with
            | .err _ | .wouldBlock _ =>
              let e := asciiErr "IPC_SOCKET_WRITE_FAILED"
              .inl (.error e, .error e)
            | .ok () =>
              .inr <|
                (readExact hIo rdr0 4).bind fun (hdrRes, rdr1) =>
                  PosixMachine.doneOr <|
                    match hdrRes with
                    | .err _ | .wouldBlock _ =>
                      let e := asciiErr "IPC_HEADER_READ_FAILED"
                      .inl (.error e, .error e)
                    | .ok hdrBytes =>
                      match readU32be hdrBytes with
                      | none =>
                        let e := asciiErr "IPC_MALFORMED_HEADER"
                        .inl (.error e, .error e)
                      | some (len, _) =>
                        if len > maxWireFrameBytes then
                          let e := asciiErr "IPC_REPLY_FRAME_TOO_LARGE"
                          .inl (.error e, .error e)
                        else
                          .inr <|
                            (readExact hIo rdr1 len).map fun (bodyRes, rdr2) =>
                              match bodyRes with
                              | .err _ | .wouldBlock _ =>
                                let e := asciiErr "IPC_BODY_READ_FAILED"
                                (.error e, .error e)
                              | .ok bodyBytes =>
                                match decodeKernelReply op.retKind bodyBytes with
                                | some reply => (.ok (fd, rdr2), reply)
                                | none =>
                                  let e := asciiErr "IPC_MALFORMED_REPLY"
                                  (.error e, .error e)

abbrev IpcCallInnerState (k : KernelRetKind) : Type :=
  UnixOracleConn × KernelReply k ⊕
    WriteProgress ⊕
      WriteResult ×
        (UnixOracleConn × KernelReply k ⊕
          ReadProgress ⊕ BytesResult × (UnixOracleConn × KernelReply k ⊕ ReadProgress))

abbrev IpcCallState (k : KernelRetKind) : Type :=
  UnixOracleConn × KernelReply k ⊕ IpcCallInnerState k

/-- Zero-`fuel` IPC machine handling both healthy and faulted `UnixOracleConn` endpoints. -/
def ipcCallMachine {Δ : List Cap} (hIo : .fdIoCap ∈ Δ)
    (conn : UnixOracleConn) (op : KernelOp) :
    PosixMachine Δ (IpcCallState op.retKind) (UnixOracleConn × KernelReply op.retKind) :=
  PosixMachine.doneOr (Δ := Δ) (S := IpcCallInnerState op.retKind)
    (A := UnixOracleConn × KernelReply op.retKind) <|
    match conn with
    | .error e => .inl (.error e, .error e)
    | .ok (fd, rdr) => .inr (ipcCallOnFd hIo fd rdr op)

/-- Action of the POSIX client polyfunctor on each atomic `OraclePrim` generator. -/
def posixEvalPrim {Δ : List Cap} (hIo : .fdIoCap ∈ Δ)
    {xs ys : List OraclePort} (g : OraclePrim xs ys) :
    (PosixMachinePolyCat Δ).Hom (xs.map PosixPortType) (ys.map PosixPortType) :=
  match g with
  | .checkClosed => {
      State := IpcCallState .closed
      build := fun (conn, deps, mod, PUnit.unit) =>
        (ipcCallMachine hIo conn (.checkClosed deps mod)).map fun (c', r) => (c', r, PUnit.unit) }
  | .checkGlue spec => {
      State := IpcCallState .openGlue
      build := fun (conn, deps, stubs, mod, PUnit.unit) =>
        (ipcCallMachine hIo conn (.checkGlue deps stubs mod spec)).map fun (c', r) => (c', r, PUnit.unit) }
  | .satisfies sub => {
      State := IpcCallState .sat
      build := fun (conn, deps, stubs, spec, impl, PUnit.unit) =>
        (ipcCallMachine hIo conn (.satisfies deps stubs spec impl sub)).map fun (c', r) => (c', r, PUnit.unit) }
  | .checkRefute => {
      State := IpcCallState .refute
      build := fun (conn, deps, spec, wit, PUnit.unit) =>
        (ipcCallMachine hIo conn (.checkRefute deps spec wit)).map fun (c', r) => (c', r, PUnit.unit) }
  | .buildExe => {
      State := IpcCallState .exe
      build := fun (conn, deps, entry, PUnit.unit) =>
        (ipcCallMachine hIo conn (.buildExe deps entry)).map fun (c', r) => (c', r, PUnit.unit) }
  | .verifyExeSeal => {
      State := IpcCallState .sealValid
      build := fun (conn, cand, PUnit.unit) =>
        (ipcCallMachine hIo conn (.verifyExeSeal cand)).map fun (c', r) => (c', r, PUnit.unit) }
  | .constVal v => MachineHom.pure fun _ => (v, PUnit.unit)
  | .mapVal f   => MachineHom.pure fun (x, PUnit.unit) => (f x, PUnit.unit)
  | .zipVal f   => MachineHom.pure fun (x, y, PUnit.unit) => (f x y, PUnit.unit)
  | .forkVal _  => MachineHom.pure fun (x, PUnit.unit) => (x, x, PUnit.unit)
  | .dropVal _  => MachineHom.pure fun (_, PUnit.unit) => PUnit.unit

/-- **Functor 3 (`posixClientPolyFunctor`)**:
    Strict structure-preserving polyfunctor `OraclePolyCat ⥤ PosixMachinePolyCat Δ` (`map_id`, `map_cut`). -/
abbrev posixClientPolyFunctor {Δ : List Cap} (hIo : .fdIoCap ∈ Δ) :
    PolyFunctor OraclePolyCat (PosixMachinePolyCat Δ) :=
  liftOraclePolyFunctor PosixPortType (posixEvalPrim hIo)

/-- Connect to the root `AF_UNIX` `Driver Server` at `sockPath` (using `.netCap`),
    feed runtime input tuple `inVals` into ANY static multi-port `OraclePolyCat` circuit
    `w : (.srv :: ins) ⟶ (.srv :: outs)` (using `.fdIoCap`), and close only the client
    socket `Fd` (`EOF`) — leaving `Driver Server` alive!
    Note that the state type depends ONLY on the static circuit `w`, never on `inVals`. -/
def runOverUnixOracleIO {Δ : List Cap} (hIo : .fdIoCap ∈ Δ) (hNet : .netCap ∈ Δ)
    (sockPath : Bytes) {ins outs : List OraclePort}
    (w : OraclePolyHom (.srv :: ins) (.srv :: outs))
    (inVals : PortTuple id (ins.map PosixPortType)) :=
  let RetTy := Except Bytes (PortTuple id (outs.map PosixPortType))
  let mHom := (posixClientPolyFunctor hIo).mapHom w
  let openAndConnect : FreeSys Δ (Except Bytes Fd) := do
    match ← FreeSys.call (.socketEx true false false true) hNet with
    | .ok (fd : Fd) =>
      match ← FreeSys.call (.connectSock fd (.unix sockPath)) hNet with
      | .ok () => return .ok fd
      | _ =>
        let _ ← FreeSys.call (.close fd) hIo
        return .error (asciiErr "UNIX_ORACLE_CONNECT_FAILED")
    | _ => return .error (asciiErr "UNIX_ORACLE_SOCKET_FAILED")
  (PosixMachine.ofFree openAndConnect).bind fun connRes =>
    PosixMachine.doneOr (Δ := Δ) (S := mHom.State ⊕ PortTuple id ((.srv :: outs).map PosixPortType) × Unit) (A := RetTy) <|
      match connRes with
      | .error e => .inl (.error e)
      | .ok fd =>
        .inr <|
          let initConn : UnixOracleConn := .ok (fd, { fd := fd })
          (mHom.build (initConn, inVals)).bind fun (finalConn, outTuple) =>
            PosixMachine.ofFree (A := RetTy) do
              let _ ← FreeSys.call (.close fd) hIo
              match finalConn with
              | .error transportErr => return .error transportErr
              | .ok _               => return .ok outTuple

/-- Specialization of `runOverUnixOracleIO` for closed-input multi-output circuits `[.srv] ⟶ (.srv :: outs)`. -/
def runOverUnixOraclePorts {Δ : List Cap} (hIo : .fdIoCap ∈ Δ) (hNet : .netCap ∈ Δ)
    (sockPath : Bytes) {outs : List OraclePort}
    (w : OraclePolyHom [.srv] (.srv :: outs)) :=
  runOverUnixOracleIO hIo hNet sockPath w PUnit.unit

/-- Convenience specialization of `runOverUnixOraclePorts` for a single output `.val s`. -/
def runOverUnixOracle {Δ : List Cap} (hIo : .fdIoCap ∈ Δ) (hNet : .netCap ∈ Δ)
    (sockPath : Bytes) {s : DataSort}
    (w : OraclePolyHom [.srv] [.srv, .val s]) :=
  (runOverUnixOraclePorts hIo hNet sockPath w).map fun
    | .error e => (Except.error e : Except Bytes s.Denote)
    | .ok (v, PUnit.unit) => Except.ok v

end LojitaCtx.Oracle
