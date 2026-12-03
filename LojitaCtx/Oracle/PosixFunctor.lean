import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.WireFunctor

/-!
# 冻结 IO 层 `AF_UNIX` 帧机与 POSIX 执行升维范畴（`LojitaCtx.Oracle.PosixFunctor`）

## 本文件用到的范畴式编程核心原语（来自 `ColoredPolycategory`、`Base`、`WireFunctor` 与冻结 IO 层）
- **核心层（`Core`）**：`Boundary`、`Hyperedge`、`ColorTree.mono`、`PolyArrow`、`PolyProfunctor`、
  `ColoredPolycategory`、`LiftSpec` / `ColoredPolycategory.lift` / `baseProjection`。
- **函子层与虚装备层（`Functor` / `Equipment`）**：`ColorMap`、`Proarrow`、`VirtualCell`。
- **冻结 IO 窄腰（`Posix.Program` / `Io.Buf`）**：零 `fuel` 终余代数 `PosixMachine`、`FreeSys`、
  `LojitaCtx.Io.readExact`、`LojitaCtx.Io.writeAll`。

## 结构总览（100% 依托冻结 IO 层，零 `PortTuple`、零 `KernelHom`、零空壳函子）
1. **通用冻结 IO 帧收发状态机**（`recvWireFrameMachine` / `sendWireFrameMachine`）：
   - 直接复用 `LojitaCtx.Io.readExact` 与 `LojitaCtx.Io.writeAll`，供客体层客户端与元层 `ServerDaemon`
     共同驱动，彻底消灭手写 `readExactFd`/`writeAllFd` 循环。
2. **`AF_UNIX` 客户端端点与单次 framed RPC 状态机**：
   - `openUnixConnFree`（`.socketEx` + `.connectSock`）、`closeUnixConnFree`（仅关客户端自身 `fd`）；
   - `ipcCallMachine`（零 `fuel` 发送 `encodeKernelOp` 帧、接收应答帧并经 `decodeKernelReply` 解码）；
   - `runOverUnixOracle`（完整会话：建连 → 单次 RPC → 关闭自身 `fd`，绝不动根常驻 `lojita-kerneld`）。
3. **POSIX 执行升维有色复范畴 `posixClientCat`（直接基于 `ServiceBase.lift`）**：
   - `.ctrl` 保持系统外不透明单点，`.srv ↦ FreeSys Δ UnixOracleConn`、`.req ↦ KernelOp`、
     `.resp ↦ Sigma (fun q => PosixMachine Δ (IpcCallState q.retKind) (UnixOracleConn × KernelReply q.retKind))`；
   - `.step` / `.forkSrv` / `.dropSrv` 均携带真实冻结 IO 语义超边族，自动继承 `T0` 不可关停 `NoCtrl` 门禁；
   - 证明故障连接零系统调用快速失败定理（`ipcCallMachine_error_observe`）与线协议编码衔接 `VirtualCell`
     （`posixReqToWireCell`）。
-/

namespace LojitaCtx.Oracle
open LojitaCtx.ColoredPolycategory LojitaCtx.Posix LojitaCtx.Io

private def asciiErr (s : String) : Bytes :=
  s.toUTF8.data.toList

/-- 将立即值 `A` 或活跃 `PosixMachine Δ S A` 统一到状态空间 `A ⊕ S`（零静默 `τ` 循环）。 -/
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

/-! ## 1. 通用冻结 IO 帧收发状态机（客户端与 `ServerDaemon` 共用，零自造 IO） -/

abbrev RecvFrameState : Type :=
  ReadProgress ⊕ BytesResult × ((Option Bytes × BufReader) ⊕ ReadProgress)

/-- 零 `fuel` 接收单帧 `[len_be32][payload]`（依托冻结 `LojitaCtx.Io.readExact`，保留 `BufReader` 缓冲）。 -/
def recvWireFrameMachine {Δ : List Cap} (hIo : .fdIoCap ∈ Δ) (rdr0 : BufReader) :
    PosixMachine Δ RecvFrameState (Option Bytes × BufReader) :=
  (readExact hIo rdr0 4).bind fun (hdrRes, rdr1) =>
    PosixMachine.doneOr <|
      match hdrRes with
      | .err _ | .wouldBlock _ => .inl (none, rdr1)
      | .ok hdrBytes =>
        match readU32be hdrBytes with
        | none => .inl (none, rdr1)
        | some (len, _) =>
          if len > maxWireFrameBytes then .inl (none, rdr1)
          else
            .inr <|
              (readExact hIo rdr1 len).map fun (bodyRes, rdr2) =>
                match bodyRes with
                | .ok bodyBytes => (some bodyBytes, rdr2)
                | .err _ | .wouldBlock _ => (none, rdr2)

/-- 零 `fuel` 发送单帧 `[len_be32][payload]`（依托冻结 `LojitaCtx.Io.writeAll`）。 -/
def sendWireFrameMachine {Δ : List Cap} (hIo : .fdIoCap ∈ Δ) (fd : Fd) (payload : Bytes) :
    PosixMachine Δ WriteProgress Bool :=
  (writeAll hIo { fd := fd, remaining := packChunk payload }).map fun (wRes, _) =>
    match wRes with
    | .ok () => true
    | _      => false

/-! ## 2. 活跃 `AF_UNIX` 客户端端点与单次 framed RPC 状态机 -/

/-- 沿 `.srv` 端口传递的客户端连接端点：保留 `sockPath`（供 `forkSrv` 建新连接）与 `(fd, BufReader)`。 -/
abbrev UnixOracleConn : Type :=
  Bytes × Except Bytes (Fd × BufReader)

/-- 建立一条新的 `AF_UNIX` 客户端连接（依托冻结 `FreeSys` `.socketEx` + `.connectSock`）。 -/
def openUnixConnFree {Δ : List Cap} (hIo : .fdIoCap ∈ Δ) (hNet : .netCap ∈ Δ)
    (sockPath : Bytes) : FreeSys Δ UnixOracleConn := do
  match ← FreeSys.call (.socketEx true false false true) hNet with
  | .ok (fd : Fd) =>
    match ← FreeSys.call (.connectSock fd (.unix sockPath)) hNet with
    | .ok () => return (sockPath, .ok (fd, { fd := fd }))
    | _ =>
      let _ ← FreeSys.call (.close fd) hIo
      return (sockPath, .error (asciiErr "UNIX_ORACLE_CONNECT_FAILED"))
  | _ => return (sockPath, .error (asciiErr "UNIX_ORACLE_SOCKET_FAILED"))

/-- 关闭单条客户端连接（仅关自身 `fd`，绝不影响根常驻 `lojita-kerneld`）。 -/
def closeUnixConnFree {Δ : List Cap} (hIo : .fdIoCap ∈ Δ) (conn : UnixOracleConn) :
    FreeSys Δ Unit := do
  match conn.2 with
  | .ok (fd, _) =>
    let _ ← FreeSys.call (.close fd) hIo
    return ()
  | .error _ => return ()

abbrev IpcCallInnerState (k : KernelRetKind) : Type :=
  UnixOracleConn × KernelReply k ⊕
    WriteProgress ⊕
      Bool × ((UnixOracleConn × KernelReply k) ⊕ RecvFrameState)

abbrev IpcCallState (k : KernelRetKind) : Type :=
  UnixOracleConn × KernelReply k ⊕ IpcCallInnerState k

/-- 零 `fuel` 单步 framed IPC 状态机（组合 `sendWireFrameMachine` 与 `recvWireFrameMachine`）。 -/
def ipcCallOnFd {Δ : List Cap} (hIo : .fdIoCap ∈ Δ)
    (sockPath : Bytes) (fd : Fd) (rdr0 : BufReader) (op : KernelOp) :
    PosixMachine Δ (IpcCallInnerState op.retKind) (UnixOracleConn × KernelReply op.retKind) :=
  let Out := UnixOracleConn × KernelReply op.retKind
  let payload := encodeKernelOp op
  PosixMachine.doneOr (Δ := Δ) (A := Out) <|
    if payload.length > maxWireFrameBytes then
      let e := asciiErr "IPC_REQUEST_FRAME_TOO_LARGE"
      .inl ((sockPath, .ok (fd, rdr0)), .error e)
    else
      .inr <|
        (sendWireFrameMachine hIo fd payload).bind fun okWrite =>
          PosixMachine.doneOr <|
            if !okWrite then
              let e := asciiErr "IPC_SOCKET_WRITE_FAILED"
              .inl ((sockPath, .error e), .error e)
            else
              .inr <|
                (recvWireFrameMachine hIo rdr0).map fun (frame?, rdr1) =>
                  match frame? with
                  | none =>
                    let e := asciiErr "IPC_FRAME_READ_FAILED"
                    ((sockPath, .error e), .error e)
                  | some bodyBytes =>
                    match decodeKernelReply op.retKind bodyBytes with
                    | some reply => ((sockPath, .ok (fd, rdr1)), reply)
                    | none =>
                      let e := asciiErr "IPC_MALFORMED_REPLY"
                      ((sockPath, .error e), .error e)

/-- 处理健康与故障两种连接状态的零 `fuel` IPC 状态机。 -/
def ipcCallMachine {Δ : List Cap} (hIo : .fdIoCap ∈ Δ)
    (conn : UnixOracleConn) (op : KernelOp) :
    PosixMachine Δ (IpcCallState op.retKind) (UnixOracleConn × KernelReply op.retKind) :=
  PosixMachine.doneOr (Δ := Δ) (S := IpcCallInnerState op.retKind)
    (A := UnixOracleConn × KernelReply op.retKind) <|
    match conn with
    | (sp, .error e) => .inl ((sp, .error e), .error e)
    | (sp, .ok (fd, rdr)) => .inr (ipcCallOnFd hIo sp fd rdr op)

/-- 故障连接零系统调用快速失败定理：在 `budget = 0` 下立即 `.done` 返回原错误，不触发任何 `SysOp`。 -/
theorem ipcCallMachine_error_observe {Δ : List Cap} (hIo : .fdIoCap ∈ Δ)
    (sp err : Bytes) (op : KernelOp) :
    (ipcCallMachine hIo (sp, .error err) op).observeFrom 0
      (ipcCallMachine hIo (sp, .error err) op).init =
    .done ((sp, .error err), .error err) :=
  rfl

/-- 单次客户端会话封装：建连 → 发送单条 4 指令 RPC → 仅关闭客户端自身 `fd`（`lojita-kerneld` 常驻不受影响）。 -/
def runOverUnixOracle {Δ : List Cap} (hIo : .fdIoCap ∈ Δ) (hNet : .netCap ∈ Δ)
    (sockPath : Bytes) (op : KernelOp) :=
  let RetTy := Except Bytes (KernelReply op.retKind)
  (PosixMachine.ofFree (openUnixConnFree hIo hNet sockPath)).bind fun initConn =>
    PosixMachine.doneOr (Δ := Δ)
      (S := IpcCallState op.retKind ⊕ (UnixOracleConn × KernelReply op.retKind) × Unit) (A := RetTy) <|
      match initConn.2 with
      | .error e => .inl (.error e)
      | .ok _ =>
        .inr <|
          (ipcCallMachine hIo initConn op).bind fun (finalConn, reply) =>
            PosixMachine.ofFree (A := RetTy) do
              closeUnixConnFree hIo finalConn
              match finalConn.2 with
              | .error transportErr => return .error transportErr
              | .ok _               => return .ok reply

/-! ## 3. POSIX 执行升维有色复范畴 `posixClientCat`（直接基于 `ServiceBase.lift`） -/

/-- 单次 POSIX RPC 执行状态机打包类型（带请求索引 `q`）。 -/
abbrev PosixRpcMach (Δ : List Cap) : Type :=
  (q : KernelOp) × PosixMachine Δ (IpcCallState q.retKind) (UnixOracleConn × KernelReply q.retKind)

/-- 将 `ServiceBase` 4 类端口升维为冻结 IO 执行纤维（零 `PortTuple`、零 `KernelHom`）。 -/
def posixSubColor (Δ : List Cap) : ServicePort → ColorTree.{0, 0}
  | .ctrl => .point ServicePort.ctrl
  | .srv  => ColorTree.mono (FreeSys Δ UnixOracleConn) _root_.id
  | .req  => ColorTree.mono KernelOp _root_.id
  | .resp => ColorTree.mono (PosixRpcMach Δ) _root_.id

abbrev PosixLiftedTree (Δ : List Cap) : ColorTree.{0, 0} :=
  .color ServicePort (posixSubColor Δ)

def posixStepIn (Δ : List Cap) (c : FreeSys Δ UnixOracleConn) (q : KernelOp) :
    Boundary.{0, 0} (FiberObj (posixSubColor Δ) (Boundary.pair .srv .req)) :=
  ⟨ULift.{0} Bool, fun
    | ⟨false⟩ => ⟨⟨false⟩, c⟩
    | ⟨true⟩  => ⟨⟨true⟩, q⟩⟩

def posixStepOut (Δ : List Cap) (m : PosixRpcMach Δ) (c' : FreeSys Δ UnixOracleConn) :
    Boundary.{0, 0} (FiberObj (posixSubColor Δ) (Boundary.pair .resp .srv)) :=
  ⟨ULift.{0} Bool, fun
    | ⟨false⟩ => ⟨⟨false⟩, m⟩
    | ⟨true⟩  => ⟨⟨true⟩, c'⟩⟩

/-- POSIX 客户端执行的标准 `LiftSpec ServiceBase`：
    - `.step` 携带真实 `ipcCallMachine` 状态机；
    - `.forkSrv` 携带真实 `openUnixConnFree` 建新连接；
    - `.dropSrv` 携带客户端自身断连释放。 -/
def posixLiftSpec {Δ : List Cap} (hIo : .fdIoCap ∈ Δ) (hNet : .netCap ∈ Δ) :
    LiftSpec.{0, 0} ServiceBase where
  subColor := posixSubColor Δ
  objCat := fun
    | .ctrl => .point ServicePort.ctrl
    | .srv  => ColoredPolycategory.ofType (FreeSys Δ UnixOracleConn) PEmpty PEmpty.elim
    | .req  => ColoredPolycategory.ofType KernelOp PEmpty PEmpty.elim
    | .resp => ColoredPolycategory.ofType (PosixRpcMach Δ) PEmpty PEmpty.elim
  L := fun _ => PUnit
  arrowProf := fun
    | .step, _ =>
        .mk (UnixOracleConn × KernelOp) fun ⟨conn, q⟩ =>
          .base (posixStepIn Δ (.pure conn) q,
                 posixStepOut Δ ⟨q, ipcCallMachine hIo conn q⟩ (.pure conn))
    | .forkSrv, _ =>
        .mk UnixOracleConn fun conn =>
          .base (Boundary.unit ⟨PUnit.unit, .pure conn⟩,
                 ⟨ULift.{0} Bool, fun
                   | ⟨false⟩ => ⟨⟨false⟩, .pure conn⟩
                   | ⟨true⟩  => ⟨⟨true⟩, openUnixConnFree hIo hNet conn.1⟩⟩)
    | .dropSrv, _ =>
        .mk UnixOracleConn fun conn =>
          .base (Boundary.unit ⟨PUnit.unit, .pure conn⟩, Boundary.empty)

/-- **POSIX 客户端执行有色复范畴 `posixClientCat`**（直接由 `ServiceBase.lift` 生成）。 -/
def posixClientCat {Δ : List Cap} (hIo : .fdIoCap ∈ Δ) (hNet : .netCap ∈ Δ) :
    ColoredPolycategory.{0, 0} (PosixLiftedTree Δ) :=
  ServiceBase.lift (posixLiftSpec hIo hNet)

/-- 自动继承 `T0` 不可关停门禁：POSIX 执行范畴的任何多箭头均不触碰 `.ctrl`。 -/
theorem posixClientCat_arrow_noCtrl {Δ : List Cap} (hIo : .fdIoCap ∈ Δ) (hNet : .netCap ∈ Δ)
    (a : (posixClientCat hIo hNet).ArrowIdx) :
    NoCtrl ((posixClientCat hIo hNet).arrowEdge a).1 ∧
    NoCtrl ((posixClientCat hIo hNet).arrowEdge a).2 :=
  ServiceBase.lift_arrow_noCtrl (posixLiftSpec hIo hNet) a

/-- 经 `baseProjection` 投回底空间仍满足 `NoCtrl`。 -/
theorem posixClientCat_baseProjection_noCtrl {Δ : List Cap} (hIo : .fdIoCap ∈ Δ) (hNet : .netCap ∈ Δ)
    (a : (posixClientCat hIo hNet).baseProjection.ArrowIdx) :
    NoCtrl ((posixClientCat hIo hNet).baseProjection.arrowEdge a).1 ∧
    NoCtrl ((posixClientCat hIo hNet).baseProjection.arrowEdge a).2 :=
  ServiceBase.lift_baseProjection_noCtrl (posixLiftSpec hIo hNet) a

/-- **POSIX 请求向字节线层帧编码的虚装备 2-胞腔（`VirtualCell`）**：
    每条合法 4 指令在 POSIX 端发起 RPC 前打包的字节载荷，与 `WireFunctor.encodeKernelOp` 精确对齐。 -/
def posixOpToWireMap : ColorMap.{0, 0} (ColorTree.mono ValidKernelOp _root_.id) (ColorTree.mono Bytes _root_.id) :=
  .color (fun q : ValidKernelOp => encodeKernelOp q.1)
         (fun q => .point q (encodeKernelOp q.1))

def posixReqToWireCell :
    VirtualCell posixOpToWireMap (ColorMap.id (ColorTree.mono Bytes _root_.id))
      (.single (companion posixOpToWireMap))
      (companion (ColorMap.id (ColorTree.mono Bytes _root_.id))) :=
  .mk (fun q => encodeKernelOp q.1) (fun _ => .baseOfEq _ _ rfl)

end LojitaCtx.Oracle
