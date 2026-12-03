import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.PosixFunctor
import Ownership.Base
import Ownership.Spec
import Ownership.Prog
import Ownership.ModelFunctor
import Ownership.PosixLaws
import Ownership.PosixFunctor

namespace Ownership.ShowcaseMain
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Ownership.Base Ownership.Spec Ownership.Prog
open Ownership.ModelFunctor Ownership.PosixLaws Ownership.PosixFunctor

/-
# 端到端全链路实跑验收静态 ELF（`Ownership.ShowcaseMain`）

全部经本工作区常驻 `lojita-kerneld build-exe` 编译并真机实跑，验证 3 大环节（返回退出码 `0`）：
1. **根常驻编译器交互**：连接 `.lojita/kerneld.sock` 执行 `verifyExeSeal`（核验 `WorkerMain` 真印章）与 `checkModule`；
2. **外置配置 + POSIX Socket Activation 惰性激活全闭环**：
   - 从外置配置文件 `.lojita/own-sandbox/activation.conf`（`db=lazy:150`）纯冻结 IO 加载策略表；
   - `mountLocalServerFree` 逻辑挂载 `"db"`，验证 `childFd? == none`（**0 子进程、0 业务内存**）；
   - 第 1 次客户端请求经内核监听队列缓冲（零报错），`lazyActivateOnIncomingMachine`（`ppoll`）按需拉起服务子进程 #1，
     返回 `.inr 22`；150ms 闲置超时后自动落盘退出休眠（`waitServerSleepFree` 验证 `exited 0` 且归零为 `childFd? == none`）；
   - 第 2 次客户端请求再次经 `ppoll` 二次唤醒服务子进程 #2，从磁盘恢复 `22` 累加返回 `.inr 42`，
     闲置落盘后 `unmountLocalServerFree` 收回目录并直接读回 `"db/cnt" == 42`；
3. **多 Worker 并发竞速与批量抢占回收**：
   - 派生 1 快（`w0`）+ 2 慢（`w1`, `w2`）Worker，`posixPollAny` 检出 `w0`，`awaitWorkerMachine` 得 `some 42`，
     `posixAbortMany` 批 `SIGKILL` + `childReap` 验证 `[w1, w2]` 均为 `.signaled 9`，全目录 `rmdir` 清理归零。
-/

def hIo   : .fdIoCap   ∈ CoreCaps := .head _
def hFs   : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hNet  : .netCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
def hProc : .procCap   ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

def b (s : String) : Bytes := s.toUTF8.data.toList

def sockPath     : Bytes := b ".lojita/kerneld.sock"
def workerBin    : Bytes :=
  b "/root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next/.lojita/own-worker-bin"
def sandboxDir   : Bytes := b ".lojita/own-sandbox"
def cfgFile      : Bytes := b ".lojita/own-sandbox/activation.conf"
def dirDb        : Bytes := b ".lojita/own-sandbox/db"
def fileDbCnt    : Bytes := b ".lojita/own-sandbox/db/cnt"
def fileDbSock   : Bytes := b ".lojita/own-sandbox/db/srv.sock"
def dirW0        : Bytes := b ".lojita/own-sandbox/w0"
def dirW1        : Bytes := b ".lojita/own-sandbox/w1"
def dirW2        : Bytes := b ".lojita/own-sandbox/w2"
def fileW0Done   : Bytes := b ".lojita/own-sandbox/w0/done"

def externalConfigContent : Bytes :=
  b "# external activation policy table\nkernel=alwaysOn\ndb=lazy:150\n"

def workerSeal : ExeSeal := {
  binBlobHash := b "08e26f37fdff837939946166a0eac6307668972b7647fab85cc79549c6e3ccde"
  entry       := b "Ownership.WorkerMain.app"
}

def probeModSrc : Bytes :=
  b "namespace Gen.OwnStage3Probe\ntheorem ok : 2 + 2 = 4 := rfl\nend Gen.OwnStage3Probe\n"

def natToAsciiBytes (n : Nat) : Bytes :=
  (toString n).toUTF8.data.toList

def mkShowcaseCfg (policyTbl : ActivationPolicyTable) : PosixIslandConfig where
  mkWorkerSpec id dirP peerFd :=
    { program := workerBin
      argv    := [workerBin, id]
      cwd     := some dirP
      fdMap   := [(peerFd, 3)] }
  mkServerSpec _ dirP listenFd idleMs? :=
    let msArg : Bytes :=
      match idleMs? with
      | none    => b "0"
      | some ms => natToAsciiBytes ms
    { program := workerBin
      argv    := [workerBin, [3], msArg]
      cwd     := some dirP
      fdMap   := [(listenFd, 3)] }
  sharedSockPath _ dirP := dirP ++ b "/srv.sock"
  policyTable   := policyTbl
  defaultPolicy := .alwaysOn

/-- 派生独立 Mode `[4]` 客户端子进程向局部服务 `sockP` 发送 `(secret, delta)`。 -/
def spawnClientCallFree (sockP : Bytes) (delta : Nat) :
    FreeSys CoreCaps (Except Errno LiveChildHandle) := do
  let spRes ← FreeSys.call (PolyOp.acquire (.socketPair false false true)).toSys hNet
  match spRes with
  | .err e        => return .error e
  | .wouldBlock _ => return .error .EAGAIN
  | .ok (parentFd, childPeerFd) =>
    let spec : SpawnSpec :=
      { program := workerBin
        argv    := [workerBin, [4], sockP, natToAsciiBytes delta]
        fdMap   := [(childPeerFd, 3)] }
    let chRes ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
    let _ ← FreeSys.call (PolyOp.release (.fd childPeerFd)).toSys hIo
    match chRes with
    | .ok cfd =>
      return .ok { childFd := cfd, ipcFd := parentFd, rdr := { fd := parentFd }, dirPath := [] }
    | .err e =>
      let _ ← FreeSys.call (PolyOp.release (.fd parentFd)).toSys hIo
      return .error e
    | .wouldBlock _ =>
      let _ ← FreeSys.call (PolyOp.release (.fd parentFd)).toSys hIo
      return .error .EAGAIN

/-- 接收 Mode `[4]` 客户端子进程回传的 `credDbSig.rep` 帧并回收子进程。 -/
def collectClientReplyMachine (cli : LiveChildHandle) :=
  (recvWireFrameMachine hIo cli.rdr).bind fun (frame?, _) =>
    PosixMachine.ofFree do
      let _ ← FreeSys.call (PolyOp.observe (.childReap cli.childFd false)).toSys hProc
      let _ ← FreeSys.call (PolyOp.release (.fd cli.childFd)).toSys hIo
      let _ ← FreeSys.call (PolyOp.release (.fd cli.ipcFd)).toSys hIo
      match frame? with
      | some bs => return decodeVal credDbSig.rep bs
      | none    => return none

/-- 单轮完整的惰性激活闭环：
    1. 在服务休眠（`childFd? == none`）状态下派生并发客户端发起 `sockConnect`；
    2. 宿主经 `lazyActivateOnIncomingMachine`（`ppoll`）按需拉起服务子进程；
    3. 回收客户端并取得应答；
    4. 等待服务子进程闲置落盘休眠退出（`waitServerSleepFree`），回归 `childFd? == none`！ -/
def runOneLazyRoundMachine (cfg : PosixIslandConfig) (srvH : LiveServerHandle) (delta : Nat) :=
  (PosixMachine.ofFree (spawnClientCallFree srvH.sockPath delta)).bind fun cliRes =>
    PosixMachine.doneOr (A := Except UInt32 (LiveServerHandle × Option (Bytes ⊕ UInt32) × Bool × Bool)) <|
      match cliRes with
      | .error _ => .inl (.error 31)
      | .ok cli  =>
        .inr <|
          (lazyActivateOnIncomingMachine hIo hProc cfg srvH (some 3000)).bind fun wakeRes =>
            PosixMachine.doneOr <|
              match wakeRes with
              | .error _ => .inl (.error 32)
              | .ok (srvAwake, wokeNow) =>
                .inr <|
                  (collectClientReplyMachine cli).bind fun repOpt =>
                    PosixMachine.ofFree do
                      let (srvDormant, reapOpt) ← waitServerSleepFree hIo hProc srvAwake
                      let sleptCleanly : Bool :=
                        match reapOpt with
                        | some r => (r.status == .exited 0) && srvDormant.childFd?.isNone
                        | none   => false
                      return .ok (srvDormant, repOpt, wokeNow, sleptCleanly)

def emptyEnd : EndFam := EndFam.singleton (.dir [])

def setupDirsFree : FreeSys CoreCaps Bool := do
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none cfgFile false))).toSys hFs
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none fileDbCnt false))).toSys hFs
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none fileDbSock false))).toSys hFs
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none fileW0Done false))).toSys hFs
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none dirDb true))).toSys hFs
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none dirW0 true))).toSys hFs
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none dirW1 true))).toSys hFs
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none dirW2 true))).toSys hFs
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none sandboxDir true))).toSys hFs
  let rRoot ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none sandboxDir 0o755))).toSys hFs
  let rDb   ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none dirDb 0o755))).toSys hFs
  let r0    ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none dirW0 0o755))).toSys hFs
  let r1    ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none dirW1 0o755))).toSys hFs
  let r2    ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none dirW2 0o755))).toSys hFs
  match rRoot, rDb, r0, r1, r2 with
  | .ok (), .ok (), .ok (), .ok (), .ok () => return true
  | _, _, _, _, _                          => return false

def cleanupDirsFree : FreeSys CoreCaps Bool := do
  let uCfg  ← FreeSys.call (PolyOp.mutate (.graph (.unlink none cfgFile false))).toSys hFs
  let uCnt  ← FreeSys.call (PolyOp.mutate (.graph (.unlink none fileDbCnt false))).toSys hFs
  let uDb   ← FreeSys.call (PolyOp.mutate (.graph (.unlink none dirDb true))).toSys hFs
  let uDone ← FreeSys.call (PolyOp.mutate (.graph (.unlink none fileW0Done false))).toSys hFs
  let u0    ← FreeSys.call (PolyOp.mutate (.graph (.unlink none dirW0 true))).toSys hFs
  let u1    ← FreeSys.call (PolyOp.mutate (.graph (.unlink none dirW1 true))).toSys hFs
  let u2    ← FreeSys.call (PolyOp.mutate (.graph (.unlink none dirW2 true))).toSys hFs
  let uRoot ← FreeSys.call (PolyOp.mutate (.graph (.unlink none sandboxDir true))).toSys hFs
  match uCfg, uCnt, uDb, uDone, u0, u1, u2, uRoot with
  | .ok (), .ok (), .ok (), .ok (), .ok (), .ok (), .ok (), .ok () => return true
  | _, _, _, _, _, _, _, _                                         => return false

/-- 写入外置激活策略配置文件（纯冻结 IO）。 -/
def writeRawFileMachine (path content : Bytes) :=
  let flags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
  (PosixMachine.ofFree (FreeSys.call (PolyOp.acquire (.openFile none path flags 0o644)).toSys hFs)).bind
    fun oRes =>
      PosixMachine.doneOr (A := Bool) <|
        match oRes with
        | .ok fd =>
          .inr <|
            (writeAll hIo { fd := fd, remaining := content }).bind fun (wRes, _) =>
              PosixMachine.ofFree do
                let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
                match wRes with
                | .ok () => return true
                | _      => return false
        | _ => .inl false

/-- 环节 3：多 Worker 并发竞速（`ppoll`）与批量抢占回收（`posixAbortMany`）。 -/
def runWorkersPhaseMachine (cfg : PosixIslandConfig) :=
  (PosixMachine.ofFree do
    let w0 ← spawnIslandFree hIo hNet hProc cfg [1] dirW0
    let w1 ← spawnIslandFree hIo hNet hProc cfg [2] dirW1
    let w2 ← spawnIslandFree hIo hNet hProc cfg [2] dirW2
    match w0, w1, w2 with
    | .ok h0, .ok h1, .ok h2 => return Except.ok (h0, h1, h2)
    | _, _, _                => return Except.error (41 : UInt32)
  ).bind fun spRes =>
    PosixMachine.doneOr (A := UInt32) <|
      match spRes with
      | .error code => .inl code
      | .ok (h0, h1, h2) =>
        .inr <|
          (posixPollAny hIo [h0, h1, h2] (some 3000)).bind fun pollRes =>
            (awaitWorkerMachine hIo hProc .uint32 emptyEnd h0).bind fun (rec0, optVal0) =>
              (readTypedFileMachine hIo hFs fileW0Done .uint32).bind fun (rfRes, diskVal) =>
                (posixAbortMany hIo hProc [h1, h2]).bind fun aborts =>
                  PosixMachine.ofFree do
                    let cleanOk ← cleanupDirsFree
                    let pollOk := pollRes == .ok (some 0)
                    let awaitOk :=
                      match rec0, optVal0, rfRes with
                      | .ok (_, p0), some 42, .ok _ => (p0 == dirW0) && (diskVal == 42)
                      | _, _, _                     => false
                    let abortOk :=
                      match aborts with
                      | [(Ret.ok (some r1), p1), (Ret.ok (some r2), p2)] =>
                        (r1.status == .signaled 9) && (r2.status == .signaled 9) &&
                        (p1 == dirW1) && (p2 == dirW2)
                      | _ => false
                    if !pollOk then return (42 : UInt32)
                    else if !awaitOk then return (43 : UInt32)
                    else if !abortOk then return (44 : UInt32)
                    else if !cleanOk then return (45 : UInt32)
                    else return (0 : UInt32)

/-- 环节 2：外置配置文件加载 + 惰性 Socket Activation 两轮冷启唤醒与休眠闭环。 -/
def runLazyServerPhaseMachine :=
  (PosixMachine.ofFree setupDirsFree).bind fun okDirs =>
    PosixMachine.doneOr (A := UInt32) <|
      if !okDirs then .inl (22 : UInt32)
      else
        .inr <|
          (writeRawFileMachine cfgFile externalConfigContent).bind fun okWriteCfg =>
            (loadActivationConfigMachine hIo hFs cfgFile).bind fun cfgRes =>
              (createTypedFileMachine hIo hFs dirDb (b "cnt") .uint32 10).bind fun okInitCnt =>
                PosixMachine.doneOr (A := UInt32) <|
                  match okWriteCfg, cfgRes, okInitCnt with
                  | true, .ok policyTbl, .ok _ =>
                    let polOk :=
                      lookupActivationPolicy policyTbl .alwaysOn (b "db") == .lazySocket (some 150) &&
                      lookupActivationPolicy policyTbl (.lazySocket none) (b "kernel") == .alwaysOn
                    if !polOk then .inl (23 : UInt32)
                    else
                      let cfg := mkShowcaseCfg policyTbl
                      .inr <|
                        (PosixMachine.ofFree (mountLocalServerFree hIo hFs hNet hProc cfg (b "db") dirDb)).bind
                          fun mountRes =>
                            PosixMachine.doneOr (A := UInt32) <|
                              match mountRes with
                              | .error _ => .inl (24 : UInt32)
                              | .ok srv0 =>
                                -- 断言逻辑挂载后 0 子进程（childFd? == none）！
                                if srv0.childFd?.isSome then .inl (25 : UInt32)
                                else
                                  .inr <|
                                    -- 第 1 轮冷启唤醒（10 + 12 = 22）→ 150ms 闲置落盘休眠
                                    (runOneLazyRoundMachine cfg srv0 12).bind fun r1Res =>
                                      PosixMachine.doneOr (A := UInt32) <|
                                        match r1Res with
                                        | .error code => .inl code
                                        | .ok (srvAfter1, rep1, woke1, slept1) =>
                                          if !(woke1 && slept1 && rep1 == some (.inr 22)) then
                                            .inl (26 : UInt32)
                                          else
                                            .inr <|
                                              -- 第 2 轮二次唤醒（22 + 20 = 42）→ 150ms 闲置落盘休眠
                                              (runOneLazyRoundMachine cfg srvAfter1 20).bind fun r2Res =>
                                                PosixMachine.doneOr (A := UInt32) <|
                                                  match r2Res with
                                                  | .error code => .inl code
                                                  | .ok (srvAfter2, rep2, woke2, slept2) =>
                                                    if !(woke2 && slept2 && rep2 == some (.inr 42)) then
                                                      .inl (27 : UInt32)
                                                    else
                                                      .inr <|
                                                        -- 卸载局部服务收回静态目录对象并直接验证落盘终值 42
                                                        (PosixMachine.ofFree (unmountLocalServerFree hIo hFs hProc srvAfter2)).bind
                                                          fun unmRes =>
                                                            (readTypedFileMachine hIo hFs fileDbCnt .uint32).bind
                                                              fun (cntRes, finalCnt) =>
                                                                PosixMachine.doneOr (A := UInt32) <|
                                                                  match unmRes, cntRes with
                                                                  | .ok pDb, .ok _ =>
                                                                    if pDb == dirDb && finalCnt == 42 then
                                                                      .inr (runWorkersPhaseMachine cfg)
                                                                    else .inl (28 : UInt32)
                                                                  | _, _ => .inl (29 : UInt32)
                  | _, _, _ => .inl (23 : UInt32)

def app :=
  -- 环节 1：连接根常驻 lojita-kerneld 验章（verifyExeSeal）与验题（checkModule）
  (runOverUnixOracle hIo hNet sockPath (.verifyExeSeal workerSeal)).bind fun vSealRes =>
    (runOverUnixOracle hIo hNet sockPath (.checkModule [] (.inline probeModSrc))).bind fun vModRes =>
      let oracleOk : Bool :=
        match vSealRes, vModRes with
        | .ok (.ok true), .ok (.ok modSeal) => modSeal.snapHash.length == 64
        | _, _                              => false
      PosixMachine.doneOr (A := UInt32) <|
        if !oracleOk then .inl (21 : UInt32)
        else .inr runLazyServerPhaseMachine

end Ownership.ShowcaseMain
