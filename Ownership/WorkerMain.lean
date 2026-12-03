import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.WireFunctor
import Ownership.Base
import Ownership.Spec
import Ownership.Prog
import Ownership.ModelFunctor
import Ownership.PosixLaws
import Ownership.PosixFunctor

namespace Ownership.WorkerMain
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Ownership.Spec Ownership.PosixFunctor

/-
# 已验证多角色子进程静态 ELF（`Ownership.WorkerMain`）

全部经本工作区常驻 `lojita-kerneld build-exe` 编译为独立静态 Linux ELF，100% 纯冻结 IO、零 `fuel`、零 `partial`：
- Mode `[1]`（快 Worker）：在独占 `cwd` 写类型化文件 `"done"` (`42`)，向继承 IPC `fd = 3` 发帧 `some 42`，退出 `0`；
- Mode `[2]`（慢 Worker）：`AwaitOp.sleep` 挂起，供父进程 `posixPollAny` 竞速与 `posixAbortMany` 批抢占回收；
- Mode `[3]`（**惰性激活局部 `credDb` 自循环服务 $s \longrightarrow s$**）：
  从独占 `cwd` 读取 `"cnt"`，在继承自宿主的 `AF_UNIX` 监听口 `fd = 3` 上以 `PosixMachine.loop` +
  `serveOneWithIdleTimeoutMachine` 受理请求；一旦在外部配置传入的 `idleTimeoutMs` 内无新请求到达，
  自动把最新状态落盘回 `"cnt"` 并正常退出 `0` 进入休眠（RAM 归零）；
- Mode `[4]`（独立 `AF_UNIX` 客户端子进程）：向 `argv[2]` 指定的局部服务 `sockPath` 发送 `(secret, delta)`，
  将应答帧经继承 IPC `fd = 3` 传回父进程并退出 `0`。
-/

def hIo    : .fdIoCap   ∈ CoreCaps := .head _
def hFs    : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hNet   : .netCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
def hClock : .clockCap  ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv   : .envCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def credSecret : Bytes := [75, 69, 89] -- "KEY"
def cntFile    : Bytes := [99, 110, 116] -- "cnt"
def doneFile   : Bytes := [100, 111, 110, 101] -- "done"

/-- Mode `[1]`：快 Worker。 -/
def runFastWorker :=
  (createTypedFileMachine hIo hFs [] doneFile .uint32 42).bind fun fRes =>
    (sendWireFrameMachine hIo 3 (encodeVal (.opt .uint32) (some (42 : UInt32)))).bind fun wOk =>
      PosixMachine.ofFree do
        let _ ← FreeSys.call (PolyOp.release (.fd 3)).toSys hIo
        match fRes, wOk with
        | .ok _, true => return (0 : UInt32)
        | _,     _    => return (11 : UInt32)

/-- Mode `[3]`：惰性激活局部 `credDb` 自循环服务（从 `"cnt"` 恢复状态 → `PosixMachine.loop` 受理请求 →
    闲置超时自动落盘 `"cnt"` 并正常退出 `0` 休眠）。 -/
def runLocalCredDbServer (idleTimeoutMs : Option Nat) :=
  (readTypedFileMachine hIo hFs cntFile .uint32).bind fun (rRes, initVal) =>
    let startCount : UInt32 :=
      match rRes with
      | .ok _ => initVal
      | .error _ => 0
    (PosixMachine.loop startCount fun cur =>
      (serveOneWithIdleTimeoutMachine hIo hNet 3 idleTimeoutMs credDbSig (cur, PUnit.unit)
        (credDbCoalg credSecret).onCall).map fun stepRes =>
        match stepRes with
        | .ok (some nextSt) => Sum.inl nextSt.1
        | .ok none          => Sum.inr cur
        | .error _          => Sum.inr cur
    ).bind fun finalCount =>
      (writeTypedFileMachine hIo hFs cntFile .uint32 finalCount).bind fun wRes =>
        PosixMachine.ofFree do
          let _ ← FreeSys.call (PolyOp.release (.fd 3)).toSys hIo
          match wRes with
          | .ok ()   => return (0 : UInt32)
          | .error _ => return (13 : UInt32)

/-- Mode `[4]`：独立 `AF_UNIX` 客户端子进程，向 `sockPath` 发送 `(credSecret, delta)` 并把应答写回 `fd = 3`。 -/
def runClientCall (sockPath : Bytes) (delta : UInt32) :=
  (callUnixSharedEndpoint hIo hNet sockPath credDbSig (credSecret, delta)).bind fun repRes =>
    let encoded : Bytes :=
      match repRes with
      | .ok rep  => encodeVal credDbSig.rep rep
      | .error e => encodeVal credDbSig.rep (.inl e)
    (sendWireFrameMachine hIo 3 encoded).bind fun wOk =>
      PosixMachine.ofFree do
        let _ ← FreeSys.call (PolyOp.release (.fd 3)).toSys hIo
        if wOk then return (0 : UInt32) else return (14 : UInt32)

/-- 解析子进程模式参数。 -/
inductive WorkerMode where
  | fast
  | hung
  | localSrv (idleTimeoutMs : Option Nat)
  | client   (sockPath : Bytes) (delta : UInt32)

def parseWorkerMode : List Bytes → WorkerMode
  | [2] :: _ => .hung
  | [3] :: rest =>
    match rest with
    | msBytes :: _ =>
      match parseNatBytes msBytes with
      | some 0  => .localSrv none
      | some ms => .localSrv (some ms)
      | none    => .localSrv (some 150)
    | [] => .localSrv (some 150)
  | [4] :: sp :: deltaBytes :: _ =>
    let d : UInt32 :=
      match parseNatBytes deltaBytes with
      | some n => UInt32.ofNat n
      | none   => 0
    .client sp d
  | _ => .fast

/-- 在两台不同状态空间的 `PosixMachine` 之间按条件路由（零 `fuel`）。 -/
def eitherMachine {Δ : List Cap} {S₁ S₂ A : Type} :
    PosixMachine Δ S₁ A ⊕ PosixMachine Δ S₂ A → PosixMachine Δ (S₁ ⊕ S₂) A
  | .inl m =>
    { init := .inl m.init
      step := fun
        | .inl s => (m.step s).bind fun
          | .inl s' => .pure (.inl (.inl s'))
          | .inr a  => .pure (.inr a)
        | .inr _ => .pure (.inl (.inl m.init)) }
  | .inr m =>
    { init := .inr m.init
      step := fun
        | .inr s => (m.step s).bind fun
          | .inl s' => .pure (.inl (.inr s'))
          | .inr a  => .pure (.inr a)
        | .inl _ => .pure (.inl (.inr m.init)) }

def app :=
  (PosixMachine.ofFree do
    let argsRes ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
    let mode : WorkerMode :=
      match argsRes with
      | .ok args => parseWorkerMode args
      | _        => .fast
    match mode with
    | .hung =>
      let _ ← FreeSys.call (PolyOp.await (.sleep 5000000000)).toSys hClock
      return Sum.inl (0 : UInt32)
    | other => return Sum.inr other
  ).bind fun res =>
    PosixMachine.doneOr <|
      match res with
      | .inl code => .inl code
      | .inr mode =>
        .inr <|
          eitherMachine <|
            match mode with
            | .fast => .inl runFastWorker
            | .hung => .inl runFastWorker
            | .localSrv idleMs => .inr (eitherMachine (.inl (runLocalCredDbServer idleMs)))
            | .client sp d     => .inr (eitherMachine (.inr (runClientCall sp d)))

end Ownership.WorkerMain
