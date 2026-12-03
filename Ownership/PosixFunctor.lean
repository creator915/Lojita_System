import LojitaCtx.ColoredPolycategory
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.PosixFunctor
import Ownership.Base
import Ownership.Spec
import Ownership.Prog
import Ownership.ModelFunctor
import Ownership.PosixLaws

namespace Ownership.PosixFunctor
open LojitaCtx.ColoredPolycategory LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Ownership.Base Ownership.Spec Ownership.Prog Ownership.ModelFunctor Ownership.PosixLaws

/-
# 冻结 IO 惰性激活机制与标准 `OwnBase.lift` POSIX 执行范畴（`Ownership.PosixFunctor`）

## 工程红线
- 100% 依托冻结 IO 窄腰（`LojitaCtx.Posix.PolyOp`、`PosixMachine`、`FreeSys`、`LojitaCtx.Io.Buf`、
  `LojitaCtx.Oracle.PosixFunctor`），**零 Lean 4 封闭世界外代码**、零 C 改动、零 `fuel`、零 `partial`；
- 激活策略（`alwaysOn` / `lazySocket`）**完全由外置磁盘配置文件加载**，不写死在程序或契约中；
- 顶层范畴严格复用阶段 1 规范 `OwnBase.lift`（`ColoredPolycategory.lift`），自动继承 `T0` 两重守恒律。

## 结构总览
1. **外置激活策略配置文件解析与冻结 IO 加载**：
   - 支持纯文本配置格式（`#` 注释行、`<id>=alwaysOn`、`<id>=lazy`、`<id>=lazy:<idleTimeoutMs>`）；
   - `parseActivationConfig` 全函数总解析 + `loadActivationConfigMachine` 纯冻结 IO 读盘加载。
2. **复用冻结 IO 帧机与类型化文件读写**：
   - 直接复用 `sendWireFrameMachine` / `recvWireFrameMachine`，支持 `callUnixSharedEndpoint` 与文件覆盖落盘。
3. **POSIX Socket Activation（逻辑挂载 vs 物理按需拉起与闲置休眠）**：
   - `mountLocalServerFree`：查外置配置表——`alwaysOn` 建监听口并立即 `spawnChild`；
     `lazySocket` 仅 `socket` + `sockBind` + `sockListen` 预建监听口（**0 子进程、0 业务内存**）；
   - `pollListenReadyMachine`（`ppoll` 监听入站连接）+ `wakeServerFree`（经 `SpawnSpec.fdMap := [(listenFd, 3)]`
     把监听 fd 传给服务子进程接管 `accept`）+ `reapIfExitedFree` / `waitServerSleepFree`（子进程闲置落盘退出后
     回收内存归零、保留 `listenFd` 待二次唤醒）；
   - `unmountLocalServerFree`：结构性终结收回独占目录路径；
   - `serveIdleAwareAcceptMachine`：供局部服务子进程复用的带闲置超时 `ppoll + accept` 冻结 IO 状态机。
4. **多 Worker 并发原语（`Keep`）**：`spawnIslandFree`、`posixPollAny`、`posixAbortMany`。
5. **标准 `OwnBase.lift` POSIX 执行有色复范畴 `posixOwnCat`** 及底守恒律自动继承定理。
-/

/- ## 1. 外置激活策略配置文件（纯函数解析 + 冻结 IO 读盘） -/

abbrev ActivationPolicyTable := List (IslandId × ActivationPolicy)

private def isSpaceByte (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 13

private def trimLeft : Bytes → Bytes
  | []      => []
  | b :: bs => if isSpaceByte b then trimLeft bs else b :: bs

private def trimBytes (bs : Bytes) : Bytes :=
  (trimLeft (trimLeft bs).reverse).reverse

private def splitOnByte (sep : UInt8) : Bytes → List Bytes
  | [] => [[]]
  | b :: bs =>
    let rest := splitOnByte sep bs
    if b == sep then
      [] :: rest
    else
      match rest with
      | []      => [[b]]
      | r :: rs => (b :: r) :: rs

private def splitFirstByte (sep : UInt8) : Bytes → Option (Bytes × Bytes)
  | [] => none
  | b :: bs =>
    if b == sep then
      some ([], bs)
    else
      match splitFirstByte sep bs with
      | none          => none
      | some (l, r)   => some (b :: l, r)

private def parseNatAux (acc : Nat) : Bytes → Option Nat
  | [] => some acc
  | b :: bs =>
    if b >= 48 && b <= 57 then
      parseNatAux (acc * 10 + (b.toNat - 48)) bs
    else
      none

def parseNatBytes : Bytes → Option Nat
  | []      => none
  | b :: bs => parseNatAux 0 (b :: bs)

private def alwaysOnBytes : Bytes := [97, 108, 119, 97, 121, 115, 79, 110] -- "alwaysOn"
private def lazyBytes     : Bytes := [108, 97, 122, 121]                 -- "lazy"

/-- 解析单条策略值：`alwaysOn` | `lazy` | `lazy:<idleTimeoutMs>`。 -/
def parsePolicyValue (raw : Bytes) : Option ActivationPolicy :=
  let v := trimBytes raw
  if v == alwaysOnBytes then
    some .alwaysOn
  else if v == lazyBytes then
    some (.lazySocket none)
  else
    match splitFirstByte 58 v with -- ':'
    | some (tag, msBytes) =>
      if tag == lazyBytes then
        (parseNatBytes (trimBytes msBytes)).map (fun ms => .lazySocket (some ms))
      else
        none
    | none => none

/-- 解析外置激活策略配置文件（忽略空行与 `#` 注释行）。 -/
def parseActivationConfig (raw : Bytes) : ActivationPolicyTable :=
  let lines := splitOnByte 10 raw -- '\n'
  lines.filterMap fun line =>
    let t := trimBytes line
    match t with
    | []       => none
    | 35 :: _  => none -- '#'
    | _        =>
      match splitFirstByte 61 t with -- '='
      | none => none
      | some (kRaw, vRaw) =>
        let k := trimBytes kRaw
        if k.isEmpty then none
        else (parsePolicyValue vRaw).map (fun pol => (k, pol))

/-- 按服务标识 `id` 查询外置激活策略表（未配置项使用 `defaultPol`）。 -/
def lookupActivationPolicy (tbl : ActivationPolicyTable)
    (defaultPol : ActivationPolicy) (id : IslandId) : ActivationPolicy :=
  match lookupKey id tbl with
  | some pol => pol
  | none     => defaultPol

/-- 外置配置文件解析自测定理（`rfl`）：验证 `alwaysOn`、`lazy` 与 `lazy:<ms>` 三种语法。 -/
theorem parsePolicyValue_laws :
    parsePolicyValue alwaysOnBytes = some .alwaysOn ∧
    parsePolicyValue lazyBytes = some (.lazySocket none) ∧
    parsePolicyValue (lazyBytes ++ [58, 50, 53, 48]) = some (.lazySocket (some 250)) :=
  ⟨rfl, rfl, rfl⟩

theorem parseActivationConfig_two_lines :
    parseActivationConfig
      ([35, 10] ++ [107, 61] ++ alwaysOnBytes ++ [10, 100, 61] ++ lazyBytes ++ [58, 53, 48]) =
    [([107], .alwaysOn), ([100], .lazySocket (some 50))] := rfl

/- ## 2. 冻结 IO 帧收发与类型化文件读写（复用 `LojitaCtx.Io.Buf` 与 `Oracle.PosixFunctor`） -/

private def subPath (base seg : Bytes) : Bytes :=
  if base.isEmpty then seg else base ++ [47] ++ seg

private def errMsg (tag : String) : Bytes :=
  tag.toUTF8.data.toList

private def retToExceptErrno {α : Type} : Ret α → Except Errno α
  | .ok a         => .ok a
  | .err e        => .error e
  | .wouldBlock _ => .error .EAGAIN

/-- 纯冻结 IO 读取并解析外置激活策略配置文件。 -/
def loadActivationConfigMachine {Δ : List Cap} (hIo : .fdIoCap ∈ Δ) (hFs : .fsPathCap ∈ Δ)
    (cfgPath : Bytes) :=
  let flags : OpenFlags := { access := .readOnly, cloexec := true }
  let openAct : FreeSys Δ (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none cfgPath flags 0)).toSys hFs
  (PosixMachine.ofFree openAct).bind fun oRes =>
    PosixMachine.doneOr (A := Except Errno ActivationPolicyTable) <|
      match oRes with
      | .err e        => .inl (.error e)
      | .wouldBlock _ => .inl (.error .EAGAIN)
      | .ok fd        =>
        .inr <|
          (readAll hIo { fd := fd }).bind fun (rRes, _) =>
            PosixMachine.ofFree do
              let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
              match rRes with
              | .ok raw       => return .ok (parseActivationConfig raw)
              | .err e        => return .error e
              | .wouldBlock _ => return .error .EAGAIN

/-- 零 `fuel` 帧请求-应答交互（直接复用 `sendWireFrameMachine` 与 `recvWireFrameMachine`）。 -/
def framedCallOnFd {Δ : List Cap} (hIo : .fdIoCap ∈ Δ)
    (fd : Fd) (rdr0 : BufReader) (sig : WireSig) (reqVal : sig.req.Denote) :=
  let payload := encodeVal sig.req reqVal
  let Out := Except Errno BufReader × Except Bytes sig.rep.Denote
  PosixMachine.doneOr (Δ := Δ) (A := Out) <|
    if payload.length > maxWireFrameBytes then
      .inl (.ok rdr0, .error (errMsg "FRAME_TOO_LARGE"))
    else
      .inr <|
        (sendWireFrameMachine hIo fd payload).bind fun okWrite =>
          PosixMachine.doneOr <|
            if !okWrite then
              .inl (.error .EIO, .error (errMsg "IPC_WRITE_ERR"))
            else
              .inr <|
                (recvWireFrameMachine hIo rdr0).map fun (frame?, rdr1) =>
                  match frame? with
                  | none => (.error .EIO, .error (errMsg "IPC_READ_ERR"))
                  | some bodyBytes =>
                    match decodeVal sig.rep bodyBytes with
                    | some reply => (.ok rdr1, .ok reply)
                    | none       => (.error .EIO, .error (errMsg "IPC_BAD_BODY"))

/-- 零 `fuel` 单次 `AF_UNIX` 客户端调用：建连（惰性服务由内核监听队列缓冲、零连接报错）→
    framed RPC → 仅关闭客户端自身 `fd`。 -/
def callUnixSharedEndpoint {Δ : List Cap} (hIo : .fdIoCap ∈ Δ) (hNet : .netCap ∈ Δ)
    (sockPath : Bytes) (sig : WireSig) (reqVal : sig.req.Denote) :=
  let acqConn : FreeSys Δ (Except Bytes Fd) := do
    let sRes ← FreeSys.call (PolyOp.acquire (.socket .unix .stream false true)).toSys hNet
    match sRes with
    | .err _ | .wouldBlock _ => return .error (errMsg "SOCK_OPEN_ERR")
    | .ok fd =>
      let cRes ← FreeSys.call (PolyOp.setAttr (.sockConnect fd (.addr (.unix sockPath)))).toSys hNet
      match cRes with
      | .ok () => return .ok fd
      | _ =>
        let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
        return .error (errMsg "SOCK_CONNECT_ERR")
  (PosixMachine.ofFree acqConn).bind fun connRes =>
    PosixMachine.doneOr <|
      match connRes with
      | .error e => .inl (Except.error e : Except Bytes sig.rep.Denote)
      | .ok fd   =>
        .inr <|
          (framedCallOnFd hIo fd { fd := fd } sig reqVal).bind fun (_, rep) =>
            PosixMachine.ofFree do
              let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
              return rep

/-- 在受限目录内新建类型化文件（`O_CREAT | O_EXCL`）。 -/
def createTypedFileMachine {Δ : List Cap} (hIo : .fdIoCap ∈ Δ) (hFs : .fsPathCap ∈ Δ)
    (dirPath name : Bytes) (t : ValTy) (val : t.Denote) :=
  let target := subPath dirPath name
  let flags : OpenFlags := { access := .writeOnly, create := true, excl := true, cloexec := true }
  let openAct : FreeSys Δ (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none target flags 0o644)).toSys hFs
  (PosixMachine.ofFree openAct).bind fun oRes =>
    PosixMachine.doneOr (A := Except Errno Bytes) <|
      match oRes with
      | .err e        => .inl (.error e)
      | .wouldBlock _ => .inl (.error .EAGAIN)
      | .ok fd        =>
        .inr <|
          (writeAll hIo { fd := fd, remaining := encodeVal t val }).bind fun (wRes, _) =>
            PosixMachine.ofFree do
              let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
              match wRes with
              | .ok ()        => return .ok dirPath
              | .err e        => return .error e
              | .wouldBlock _ => return .error .EAGAIN

/-- 覆盖写入类型化文件（供局部服务落盘持久化状态：`O_CREAT | O_TRUNC`）。 -/
def writeTypedFileMachine {Δ : List Cap} (hIo : .fdIoCap ∈ Δ) (hFs : .fsPathCap ∈ Δ)
    (filePath : Bytes) (t : ValTy) (val : t.Denote) :=
  let flags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
  let openAct : FreeSys Δ (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none filePath flags 0o644)).toSys hFs
  (PosixMachine.ofFree openAct).bind fun oRes =>
    PosixMachine.doneOr (A := Except Errno Unit) <|
      match oRes with
      | .err e        => .inl (.error e)
      | .wouldBlock _ => .inl (.error .EAGAIN)
      | .ok fd        =>
        .inr <|
          (writeAll hIo { fd := fd, remaining := encodeVal t val }).bind fun (wRes, _) =>
            PosixMachine.ofFree do
              let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
              match wRes with
              | .ok ()        => return .ok ()
              | .err e        => return .error e
              | .wouldBlock _ => return .error .EAGAIN

/-- 读取并解码类型化文件。 -/
def readTypedFileMachine {Δ : List Cap} (hIo : .fdIoCap ∈ Δ) (hFs : .fsPathCap ∈ Δ)
    (filePath : Bytes) (t : ValTy) :=
  let flags : OpenFlags := { access := .readOnly, cloexec := true }
  let openAct : FreeSys Δ (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none filePath flags 0)).toSys hFs
  (PosixMachine.ofFree openAct).bind fun oRes =>
    PosixMachine.doneOr <|
      match oRes with
      | .err e        => .inl ((Except.error e : Except Errno Bytes), t.defaultVal)
      | .wouldBlock _ => .inl (.error .EAGAIN, t.defaultVal)
      | .ok fd        =>
        .inr <|
          (readAll hIo { fd := fd }).bind fun (rRes, _) =>
            PosixMachine.ofFree do
              let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
              match rRes with
              | .ok raw =>
                match decodeVal t raw with
                | some v => return (.ok filePath, v)
                | none   => return (.error .EIO, t.defaultVal)
              | .err e        => return (.error e, t.defaultVal)
              | .wouldBlock _ => return (.error .EAGAIN, t.defaultVal)

/- ## 3. POSIX Socket Activation（逻辑挂载 vs 物理按需拉起与闲置休眠） -/

/-- 有限并发 Worker 的活跃内核句柄。 -/
structure LiveChildHandle where
  childFd : Fd
  ipcFd   : Fd
  rdr     : BufReader
  dirPath : Bytes

/-- 局部自循环 `Server` 的宿主句柄：
    - `listenFd` 在整个作用域期间保持 `bind + listen` 就位（逻辑挂载）；
    - `childFd? = none` 表示物理休眠（0 子进程、0 业务内存）；`some cfd` 表示物理活跃。 -/
structure LiveServerHandle where
  id       : IslandId
  policy   : ActivationPolicy
  listenFd : Fd
  sockPath : Bytes
  dirPath  : Bytes
  childFd? : Option Fd

/-- 宿主调度配置：包含子进程启动模板与**外置激活策略配置表**（与上层程序/契约零耦合）。 -/
structure PosixIslandConfig where
  mkWorkerSpec   : IslandId → Bytes → Fd → SpawnSpec
  mkServerSpec   : IslandId → Bytes → Fd → Option Nat → SpawnSpec
  sharedSockPath : IslandId → Bytes → Bytes
  policyTable    : ActivationPolicyTable := []
  defaultPolicy  : ActivationPolicy := .lazySocket (some 300)

/-- 预建并监听 `AF_UNIX` `SOCK_STREAM` 套接字（逻辑挂载基元，0 子进程）。 -/
def bindListenUnixFree {Δ : List Cap} (hIo : .fdIoCap ∈ Δ) (hFs : .fsPathCap ∈ Δ) (hNet : .netCap ∈ Δ)
    (sockPath : Bytes) (backlog : Nat := 16) : FreeSys Δ (Except Errno Fd) := do
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none sockPath false))).toSys hFs
  let sRes ← FreeSys.call (PolyOp.acquire (.socket .unix .stream false true)).toSys hNet
  match sRes with
  | .err e        => return .error e
  | .wouldBlock _ => return .error .EAGAIN
  | .ok lfd =>
    let bRes ← FreeSys.call (PolyOp.setAttr (.sockBind lfd (.unix sockPath))).toSys hNet
    match bRes with
    | .err e =>
      let _ ← FreeSys.call (PolyOp.release (.fd lfd)).toSys hIo
      return .error e
    | .wouldBlock _ =>
      let _ ← FreeSys.call (PolyOp.release (.fd lfd)).toSys hIo
      return .error .EAGAIN
    | .ok () =>
      let lRes ← FreeSys.call (PolyOp.setAttr (.sockListen lfd backlog)).toSys hNet
      match lRes with
      | .ok () => return .ok lfd
      | .err e =>
        let _ ← FreeSys.call (PolyOp.release (.fd lfd)).toSys hIo
        return .error e
      | .wouldBlock _ =>
        let _ ← FreeSys.call (PolyOp.release (.fd lfd)).toSys hIo
        return .error .EAGAIN

/-- **逻辑挂载局部自循环服务（按外置策略表分支）**：
    - `alwaysOn`：建监听口并立即 `spawnChild` 传入 `listenFd`；
    - `lazySocket idleMs`：**仅建监听口，不派生任何子进程（`childFd? := none`，0 子进程、0 业务内存）**。 -/
def mountLocalServerFree {Δ : List Cap}
    (hIo : .fdIoCap ∈ Δ) (hFs : .fsPathCap ∈ Δ) (hNet : .netCap ∈ Δ) (hProc : .procCap ∈ Δ)
    (cfg : PosixIslandConfig) (id : IslandId) (dirPath : Bytes) :
    FreeSys Δ (Except Errno LiveServerHandle) := do
  let pol := lookupActivationPolicy cfg.policyTable cfg.defaultPolicy id
  let spath := cfg.sharedSockPath id dirPath
  match ← bindListenUnixFree hIo hFs hNet spath 16 with
  | .error e => return .error e
  | .ok lfd =>
    match pol with
    | .lazySocket _ =>
      return .ok {
        id := id, policy := pol, listenFd := lfd,
        sockPath := spath, dirPath := dirPath, childFd? := none
      }
    | .alwaysOn =>
      let spec := cfg.mkServerSpec id dirPath lfd none
      match ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc with
      | .ok cfd =>
        return .ok {
          id := id, policy := pol, listenFd := lfd,
          sockPath := spath, dirPath := dirPath, childFd? := some cfd
        }
      | .err e =>
        let _ ← FreeSys.call (PolyOp.release (.fd lfd)).toSys hIo
        let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none spath false))).toSys hFs
        return .error e
      | .wouldBlock _ =>
        let _ ← FreeSys.call (PolyOp.release (.fd lfd)).toSys hIo
        let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none spath false))).toSys hFs
        return .error .EAGAIN

/-- 非阻塞探测并回收已因闲置超时落盘退出的子进程（回收后 `childFd? := none`，`listenFd` 继续监听）。 -/
def reapIfExitedFree {Δ : List Cap} (hIo : .fdIoCap ∈ Δ) (hProc : .procCap ∈ Δ)
    (h : LiveServerHandle) : FreeSys Δ (LiveServerHandle × Bool) := do
  match h.childFd? with
  | none => return (h, false)
  | some cfd =>
    match ← FreeSys.call (PolyOp.observe (.childReap cfd true)).toSys hProc with
    | .ok (some _) =>
      let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIo
      return ({ h with childFd? := none }, true)
    | _ => return (h, false)

/-- 阻塞等待活跃子进程闲置落盘休眠退出并回收 `childFd`（RAM 归零，`listenFd` 保持在线待下次唤醒）。 -/
def waitServerSleepFree {Δ : List Cap} (hIo : .fdIoCap ∈ Δ) (hProc : .procCap ∈ Δ)
    (h : LiveServerHandle) : FreeSys Δ (LiveServerHandle × Option ChildReap) := do
  match h.childFd? with
  | none => return (h, none)
  | some cfd =>
    let reapRes ← FreeSys.call (PolyOp.observe (.childReap cfd false)).toSys hProc
    let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIo
    match reapRes with
    | .ok optR => return ({ h with childFd? := none }, optR)
    | _        => return ({ h with childFd? := none }, none)

/-- **按需物理拉起（systemd-style fd-passing）**：
    先非阻塞清理已休眠子进程；若当前为休眠态（`childFd? = none`），立即以 `mkServerSpec` 派生子进程
    并经 `SpawnSpec.fdMap` 继承 `h.listenFd` 接管内核监听队列中的缓冲连接。 -/
def wakeServerFree {Δ : List Cap} (hIo : .fdIoCap ∈ Δ) (hProc : .procCap ∈ Δ)
    (cfg : PosixIslandConfig) (h : LiveServerHandle) :
    FreeSys Δ (Except Errno (LiveServerHandle × Bool)) := do
  let (h', _) ← reapIfExitedFree hIo hProc h
  match h'.childFd? with
  | some _ => return .ok (h', false)
  | none =>
    let idleMs : Option Nat :=
      match h'.policy with
      | .alwaysOn       => none
      | .lazySocket ms  => ms
    let spec := cfg.mkServerSpec h'.id h'.dirPath h'.listenFd idleMs
    match ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc with
    | .ok cfd       => return .ok ({ h' with childFd? := some cfd }, true)
    | .err e        => return .error e
    | .wouldBlock _ => return .error .EAGAIN

/-- 零 `fuel` `ppoll` 监听入站连接就绪（自动重试 `EINTR`）：返回 `true` 表示内核监听队列已有连接待处理。 -/
def pollListenReadyMachine {Δ : List Cap} (hIo : .fdIoCap ∈ Δ)
    (listenFd : Fd) (timeoutMs : Option Nat) :
    PosixMachine Δ (Option (Ret Bool)) (Ret Bool) :=
  let pollOp : SysOp := (PolyOp.await (.poll [{ fd := listenFd, events := 1 }] timeoutMs false)).toSys
  PosixMachine.unfold none fun
    | some doneRes => .done doneRes
    | none =>
      .ask pollOp hIo fun (res : Ret (List Nat)) =>
        match res with
        | .err .EINTR => none
        | .ok (m :: _) => some (.ok (m != 0))
        | .ok [] => some (.ok false)
        | .err e => some (.err e)
        | .wouldBlock w => some (.wouldBlock w)

/-- **单次惰性监听-唤醒状态机**：通过 `ppoll` 等待 `h.listenFd` 上到达首个入站连接，
    就绪后立即调用 `wakeServerFree` 物理拉起服务子进程。 -/
def lazyActivateOnIncomingMachine {Δ : List Cap} (hIo : .fdIoCap ∈ Δ) (hProc : .procCap ∈ Δ)
    (cfg : PosixIslandConfig) (h : LiveServerHandle) (timeoutMs : Option Nat) :=
  (pollListenReadyMachine hIo h.listenFd timeoutMs).bind fun pRes =>
    PosixMachine.ofFree do
      match pRes with
      | .ok true => wakeServerFree hIo hProc cfg h
      | .ok false => return .ok (h, false)
      | .err e => return .error e
      | .wouldBlock _ => return .error .EAGAIN

/-- **结构性终结并收回局部服务**：
    终止并回收可能仍在运行的物理子进程，关闭 `listenFd`，移除 socket 文件，交回原独占目录 `h.dirPath`。 -/
def unmountLocalServerFree {Δ : List Cap}
    (hIo : .fdIoCap ∈ Δ) (hFs : .fsPathCap ∈ Δ) (hProc : .procCap ∈ Δ)
    (h : LiveServerHandle) : FreeSys Δ (Except Errno Bytes) := do
  match h.childFd? with
  | none => pure ()
  | some cfd =>
    let _ ← FreeSys.call (PolyOp.mutate (.signalChild cfd 9 true)).toSys hProc
    let _ ← FreeSys.call (PolyOp.observe (.childReap cfd false)).toSys hProc
    let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIo
  let _ ← FreeSys.call (PolyOp.release (.fd h.listenFd)).toSys hIo
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none h.sockPath false))).toSys hFs
  return .ok h.dirPath

/-- 零 `fuel`、零 `partial` 的余代数循环组合子（终余代数 `νF` 迭代）：
    每轮返回 `.inl nextA` 继续循环，返回 `.inr b` 退出循环。 -/
def PosixMachine.loop {Δ : List Cap} {S A B : Type}
    (init : A) (body : A → PosixMachine Δ S (A ⊕ B)) :
    PosixMachine Δ (A × S) B where
  init := (init, (body init).init)
  step := fun (a, s) => ((body a).step s).bind fun
    | .inl s'        => .pure (.inl (a, s'))
    | .inr (.inl a') => .pure (.inl (a', (body a').init))
    | .inr (.inr b)  => .pure (.inr b)

/-- **供局部服务子进程复用的单次带闲置超时受理状态机（纯冻结 IO、零 `fuel`）**：
    在继承自宿主的监听 fd（通常为 `3`）上 `ppoll(idleTimeoutMs)`：
    - 若超时无请求，返回 `.ok none`（子进程即可落盘退出休眠，释放全部业务内存）；
    - 若有连接，执行 `accept` → `recvWireFrameMachine` → `handler` → `sendWireFrameMachine` → `close connFd` →
      返回 `.ok (some nextState)`。 -/
def serveOneWithIdleTimeoutMachine {Δ : List Cap} (hIo : .fdIoCap ∈ Δ) (hNet : .netCap ∈ Δ)
    (listenFd : Fd) (idleTimeoutMs : Option Nat)
    (sig : WireSig) {S : Type} (st : S) (handler : S → sig.req.Denote → sig.rep.Denote × S) :=
  (pollListenReadyMachine hIo listenFd idleTimeoutMs).bind fun pRes =>
    PosixMachine.doneOr (A := Except Errno (Option S)) <|
      match pRes with
      | .err e        => .inl (.error e)
      | .wouldBlock _ => .inl (.error .EAGAIN)
      | .ok false     => .inl (.ok none) -- 闲置超时：准备落盘休眠！
      | .ok true      =>
        .inr <|
          (PosixMachine.ofFree (FreeSys.call (PolyOp.acquire (.accept listenFd false true)).toSys hNet)).bind
            fun accRes =>
              PosixMachine.doneOr (A := Except Errno (Option S)) <|
                match accRes with
                | .err e        => .inl (.error e)
                | .wouldBlock _ => .inl (.error .EAGAIN)
                | .ok cfd       =>
                  .inr <|
                    (recvWireFrameMachine hIo { fd := cfd }).bind fun (frame?, _) =>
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
                          .inr <| (sendWireFrameMachine hIo cfd repPayload).map (fun _ => nextSt)
                      ).bind fun finalSt =>
                        PosixMachine.ofFree (A := Except Errno (Option S)) do
                          let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIo
                          return .ok (some finalSt)

/- ## 4. 有限 Worker 并发原语（Keep） -/

/-- 派生带独立 `socketPair` IPC 信道的有限并发 Worker。 -/
def spawnIslandFree {Δ : List Cap}
    (hIo : .fdIoCap ∈ Δ) (hNet : .netCap ∈ Δ) (hProc : .procCap ∈ Δ)
    (cfg : PosixIslandConfig) (id : IslandId) (dirPath : Bytes) :
    FreeSys Δ (Except Errno LiveChildHandle) := do
  let spRes ← FreeSys.call (PolyOp.acquire (.socketPair false false true)).toSys hNet
  match spRes with
  | .err e        => return .error e
  | .wouldBlock _ => return .error .EAGAIN
  | .ok (parentFd, childPeerFd) =>
    let spec := cfg.mkWorkerSpec id dirPath childPeerFd
    let chRes ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
    let _ ← FreeSys.call (PolyOp.release (.fd childPeerFd)).toSys hIo
    match chRes with
    | .ok cfd =>
      return .ok { childFd := cfd, ipcFd := parentFd, rdr := { fd := parentFd }, dirPath := dirPath }
    | .err e =>
      let _ ← FreeSys.call (PolyOp.release (.fd parentFd)).toSys hIo
      return .error e
    | .wouldBlock _ =>
      let _ ← FreeSys.call (PolyOp.release (.fd parentFd)).toSys hIo
      return .error .EAGAIN

def signalKillAllFree {Δ : List Cap} (hProc : .procCap ∈ Δ) :
    List LiveChildHandle → FreeSys Δ Unit
  | []      => return ()
  | h :: hs => do
    let _ ← FreeSys.call (PolyOp.mutate (.signalChild h.childFd 9 true)).toSys hProc
    signalKillAllFree hProc hs

def reapAndCloseAllFree {Δ : List Cap} (hIo : .fdIoCap ∈ Δ) (hProc : .procCap ∈ Δ) :
    List LiveChildHandle → FreeSys Δ (List (Ret (Option ChildReap) × Bytes))
  | []      => return []
  | h :: hs => do
    let reapRes ← FreeSys.call (PolyOp.observe (.childReap h.childFd false)).toSys hProc
    let _ ← FreeSys.call (PolyOp.release (.fd h.childFd)).toSys hIo
    let _ ← FreeSys.call (PolyOp.release (.fd h.ipcFd)).toSys hIo
    let tail ← reapAndCloseAllFree hIo hProc hs
    return (reapRes, h.dirPath) :: tail

/-- 原生批量抢占取消 `posixAbortMany`（Phase 1 批量 `SIGKILL` + Phase 2 逐一 `childReap` 与关 fd）。 -/
def posixAbortMany {Δ : List Cap} (hIo : .fdIoCap ∈ Δ) (hProc : .procCap ∈ Δ)
    (victims : List LiveChildHandle) :
    PosixMachine Δ Unit (List (Ret (Option ChildReap) × Bytes)) :=
  PosixMachine.ofFree do
    signalKillAllFree hProc victims
    reapAndCloseAllFree hIo hProc victims

/-- 单 Worker 终止收回。 -/
def terminateAndReclaimOneFree {Δ : List Cap} (hIo : .fdIoCap ∈ Δ) (hProc : .procCap ∈ Δ)
    (endF : EndFam) (h : LiveChildHandle) :
    FreeSys Δ (Except Errno (endF.Idx × Bytes)) := do
  let _ ← FreeSys.call (PolyOp.mutate (.signalChild h.childFd 9 true)).toSys hProc
  let _ ← FreeSys.call (PolyOp.observe (.childReap h.childFd false)).toSys hProc
  let _ ← FreeSys.call (PolyOp.release (.fd h.childFd)).toSys hIo
  let _ ← FreeSys.call (PolyOp.release (.fd h.ipcFd)).toSys hIo
  return .ok (⟨0, Nat.zero_lt_succ endF.tail.length⟩, h.dirPath)

/-- 等待单个 Worker 经 IPC 返回 `Option ret.Denote` 并彻底回收进程。 -/
def awaitWorkerMachine {Δ : List Cap} (hIo : .fdIoCap ∈ Δ) (hProc : .procCap ∈ Δ)
    (ret : ValTy) (endF : EndFam) (live : LiveChildHandle) :=
  (recvWireFrameMachine hIo live.rdr).bind fun (frame?, _) =>
    PosixMachine.ofFree do
      let recRes ← terminateAndReclaimOneFree hIo hProc endF live
      let decoded : Option ret.Denote :=
        match frame? with
        | some bs => (decodeVal (.opt ret) bs).join
        | none    => none
      return (recRes, decoded)

private def firstReadyIdx : List Nat → Nat → Option Nat
  | [],      _   => none
  | m :: ms, idx => if m != 0 then some idx else firstReadyIdx ms (idx + 1)

/-- 多路 `ppoll` 就绪探测 `posixPollAny`（零 `fuel`，自动重试 `EINTR`）。 -/
def posixPollAny {Δ : List Cap} (hIo : .fdIoCap ∈ Δ)
    (workers : List LiveChildHandle) (timeoutMs : Option Nat) :
    PosixMachine Δ (Option (Ret (Option Nat))) (Ret (Option Nat)) :=
  let reqs : List PollReq := workers.map (fun w => { fd := w.ipcFd, events := 1 })
  let pollOp : SysOp := (PolyOp.await (.poll reqs timeoutMs false)).toSys
  PosixMachine.unfold none fun
    | some doneRes => .done doneRes
    | none =>
      .ask pollOp hIo fun (res : Ret (List Nat)) =>
        match res with
        | .err .EINTR   => none
        | .ok masks     => some (.ok (firstReadyIdx masks 0))
        | .err e        => some (.err e)
        | .wouldBlock w => some (.wouldBlock w)

/- ## 5. 标准 `OwnBase.lift` POSIX 执行有色复范畴 `posixOwnCat`（零自造范畴结构） -/

/-- POSIX 执行层的线性控制纤维载体：区分有限 Worker 句柄与支持惰性激活的局部 Server 句柄。 -/
inductive PosixCtrlVal (Δ : List Cap) : Type where
  | worker   (act : FreeSys Δ (Except Errno LiveChildHandle))
  | localSrv (act : FreeSys Δ (Except Errno LiveServerHandle))

/-- POSIX 执行层的共享服务纤维载体：根 `lojita-kerneld` 连接或局部服务 `AF_UNIX` 套接字路径。 -/
inductive PosixSharedVal (Δ : List Cap) : Type where
  | oracle (conn : FreeSys Δ UnixOracleConn)
  | custom (sockPath : Bytes)

/-- POSIX 执行层的静态所有权路径纤维。 -/
abbrev PosixResVal (Δ : List Cap) : Type := FreeSys Δ (Except Errno Bytes)

/-- POSIX 执行层的纯数据纤维（包含异步 `FreeSys` 产生的值）。 -/
abbrev PosixDatVal (Δ : List Cap) : Type := (t : ValTy) × FreeSys Δ t.Denote

def posixOwnSubColor (Δ : List Cap) : QuadColor → ColorTree.{0, 0}
  | .dat       => ColorTree.mono (PosixDatVal Δ) _root_.id
  | .res       => ColorTree.mono (PosixResVal Δ) _root_.id
  | .ctrl      => ColorTree.mono (PosixCtrlVal Δ) _root_.id
  | .sharedSrv => ColorTree.mono (PosixSharedVal Δ) _root_.id

abbrev PosixOwnTree (Δ : List Cap) : ColorTree.{0, 0} :=
  .color QuadColor (posixOwnSubColor Δ)

private abbrev pUnitFib (Δ : List Cap) (c : QuadColor) (x : (posixOwnSubColor Δ c).Obj) :
    Boundary.{0, 0} (FiberObj (posixOwnSubColor Δ) (Boundary.unit c)) :=
  Boundary.unit ⟨PUnit.unit, x⟩

private abbrev pPairFib (Δ : List Cap) (c₁ c₂ : QuadColor)
    (x : (posixOwnSubColor Δ c₁).Obj) (y : (posixOwnSubColor Δ c₂).Obj) :
    Boundary.{0, 0} (FiberObj (posixOwnSubColor Δ) (Boundary.pair c₁ c₂)) :=
  ⟨ULift.{0} Bool, fun
    | ⟨false⟩ => ⟨⟨false⟩, x⟩
    | ⟨true⟩  => ⟨⟨true⟩, y⟩⟩

/-- **标准 `LiftSpec OwnBase`（POSIX 冻结 IO 执行升维）**：
    - `mountServer` 直接走 `mountLocalServerFree`（按外置配置表决定常驻或 0 进程惰性挂载）；
    - `unmountServer` 直接走 `unmountLocalServerFree`；
    - `spawnWorker` / `abortWorker` 走 `spawnIslandFree` / `terminateAndReclaimOneFree`；
    - `forkShared` / `dropShared` 不触碰任何所有权或关停逻辑。 -/
def posixOwnLiftSpec {Δ : List Cap}
    (hIo : .fdIoCap ∈ Δ) (hFs : .fsPathCap ∈ Δ) (hNet : .netCap ∈ Δ) (hProc : .procCap ∈ Δ)
    (cfg : PosixIslandConfig) : LiftSpec.{0, 0} OwnBase where
  subColor := posixOwnSubColor Δ
  objCat := fun
    | .dat       => ColoredPolycategory.ofType (PosixDatVal Δ) PEmpty PEmpty.elim
    | .res       => ColoredPolycategory.ofType (PosixResVal Δ) PEmpty PEmpty.elim
    | .ctrl      => ColoredPolycategory.ofType (PosixCtrlVal Δ) PEmpty PEmpty.elim
    | .sharedSrv => ColoredPolycategory.ofType (PosixSharedVal Δ) PEmpty PEmpty.elim
  L := fun _ => PUnit
  arrowProf := fun
    | .constDat, _ =>
        .mk OwnDatVal fun ⟨t, v⟩ => .base (Boundary.empty, pUnitFib Δ .dat ⟨t, .pure v⟩)
    | .mapDat, _ =>
        .mk ((t₁ : ValTy) × (t₂ : ValTy) × (t₁.Denote → t₂.Denote) × FreeSys Δ t₁.Denote)
          fun ⟨t₁, t₂, f, m⟩ =>
            .base (pUnitFib Δ .dat ⟨t₁, m⟩, pUnitFib Δ .dat ⟨t₂, m.bind (fun x => .pure (f x))⟩)
    | .zipDat, _ =>
        .mk ((t₁ : ValTy) × (t₂ : ValTy) × (t₃ : ValTy) × (t₁.Denote → t₂.Denote → t₃.Denote) ×
             FreeSys Δ t₁.Denote × FreeSys Δ t₂.Denote)
          fun ⟨t₁, t₂, t₃, f, m₁, m₂⟩ =>
            .base (pPairFib Δ .dat .dat ⟨t₁, m₁⟩ ⟨t₂, m₂⟩,
                   pUnitFib Δ .dat ⟨t₃, m₁.bind fun x => m₂.bind fun y => .pure (f x y)⟩)
    | .forkDat, _ =>
        .mk (PosixDatVal Δ) fun v => .base (pUnitFib Δ .dat v, pPairFib Δ .dat .dat v v)
    | .dropDat, _ =>
        .mk (PosixDatVal Δ) fun v => .base (pUnitFib Δ .dat v, Boundary.empty)
    | .readRes, _ =>
        .mk (Bytes × ValTy) fun ⟨p, t⟩ =>
          .base (pUnitFib Δ .res (.pure (.ok p)),
                 pPairFib Δ .res .dat (.pure (.ok p)) ⟨t, .pure t.defaultVal⟩)
    | .allocLeaf, _ =>
        .mk (Bytes × Bytes × OwnDatVal) fun ⟨dirP, name, ⟨t, v⟩⟩ =>
          let mkAct : FreeSys Δ (Except Errno Bytes) := do
            let r ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none (subPath dirP name) 0o755))).toSys hFs
            return (retToExceptErrno r).map (fun _ => dirP)
          .base (pPairFib Δ .res .dat (.pure (.ok dirP)) ⟨t, .pure v⟩, pUnitFib Δ .res mkAct)
    | .freeLeaf, _ =>
        .mk (Bytes × Bytes × Bool) fun ⟨dirP, name, isDir⟩ =>
          let ulAct : FreeSys Δ (Except Errno Bytes) := do
            let r ← FreeSys.call (PolyOp.mutate (.graph (.unlink none (subPath dirP name) isDir))).toSys hFs
            return (retToExceptErrno r).map (fun _ => dirP)
          .base (pUnitFib Δ .res (.pure (.ok dirP)), pUnitFib Δ .res ulAct)
    | .splitRes, _ =>
        .mk (PosixResVal Δ) fun r => .base (pUnitFib Δ .res r, pPairFib Δ .res .res r r)
    | .joinRes, _ =>
        .mk (PosixResVal Δ × PosixResVal Δ) fun ⟨r₁, r₂⟩ =>
          let merged : PosixResVal Δ := r₁.bind fun e₁ => r₂.bind fun e₂ =>
            match e₁, e₂ with
            | .ok p₁, .ok _ => .pure (.ok p₁)
            | .error e, _   => .pure (.error e)
            | _, .error e   => .pure (.error e)
          .base (pPairFib Δ .res .res r₁ r₂, pUnitFib Δ .res merged)
    | .spawnWorker, _ =>
        .mk (IslandId × Bytes) fun ⟨id, dirP⟩ =>
          .base (pUnitFib Δ .res (.pure (.ok dirP)),
                 pUnitFib Δ .ctrl (.worker (spawnIslandFree hIo hNet hProc cfg id dirP)))
    | .awaitWorker, _ =>
        .mk (LiveChildHandle × ValTy × EndFam) fun ⟨live, ret, endF⟩ =>
          let recAct : PosixResVal Δ :=
            (terminateAndReclaimOneFree hIo hProc endF live).bind fun r =>
              .pure (r.map Prod.snd)
          .base (pUnitFib Δ .ctrl (.worker (.pure (.ok live))),
                 pPairFib Δ .res .dat recAct ⟨.opt ret, .pure none⟩)
    | .abortWorker, _ =>
        .mk (LiveChildHandle × EndFam) fun ⟨live, endF⟩ =>
          let recAct : PosixResVal Δ :=
            (terminateAndReclaimOneFree hIo hProc endF live).bind fun r =>
              .pure (r.map Prod.snd)
          .base (pUnitFib Δ .ctrl (.worker (.pure (.ok live))), pUnitFib Δ .res recAct)
    | .mountServer, _ =>
        .mk (IslandId × Bytes) fun ⟨id, dirP⟩ =>
          let mountAct := mountLocalServerFree hIo hFs hNet hProc cfg id dirP
          .base (pUnitFib Δ .res (.pure (.ok dirP)),
                 pPairFib Δ .ctrl .sharedSrv
                   (.localSrv mountAct)
                   (.custom (cfg.sharedSockPath id dirP)))
    | .serverStep, _ =>
        .mk (LiveServerHandle × OwnDatVal) fun ⟨h, ⟨t, v⟩⟩ =>
          let wakeAct : FreeSys Δ (Except Errno LiveServerHandle) :=
            (wakeServerFree hIo hProc cfg h).bind fun r => .pure (r.map Prod.fst)
          .base (pPairFib Δ .ctrl .dat (.localSrv (.pure (.ok h))) ⟨t, .pure v⟩,
                 pPairFib Δ .ctrl .dat (.localSrv wakeAct) ⟨t, .pure v⟩)
    | .unmountServer, _ =>
        .mk LiveServerHandle fun h =>
          .base (pUnitFib Δ .ctrl (.localSrv (.pure (.ok h))),
                 pUnitFib Δ .res (unmountLocalServerFree hIo hFs hProc h))
    | .callShared, _ =>
        .mk (Bytes × ((sig : WireSig) × sig.req.Denote)) fun ⟨sp, ⟨sig, q⟩⟩ =>
          .base (pPairFib Δ .sharedSrv .dat (.custom sp) ⟨sig.req, .pure q⟩,
                 pPairFib Δ .sharedSrv .dat (.custom sp) ⟨sig.rep, .pure sig.rep.defaultVal⟩)
    | .forkShared, _ =>
        .mk (PosixSharedVal Δ) fun s =>
          .base (pUnitFib Δ .sharedSrv s, pPairFib Δ .sharedSrv .sharedSrv s s)
    | .dropShared, _ =>
        .mk (PosixSharedVal Δ) fun s =>
          .base (pUnitFib Δ .sharedSrv s, Boundary.empty)

/-- **POSIX 冻结 IO 执行有色复范畴 `posixOwnCat`**（直接由规范 `OwnBase.lift` 生成）。 -/
def posixOwnCat {Δ : List Cap}
    (hIo : .fdIoCap ∈ Δ) (hFs : .fsPathCap ∈ Δ) (hNet : .netCap ∈ Δ) (hProc : .procCap ∈ Δ)
    (cfg : PosixIslandConfig) :
    ColoredPolycategory.{0, 0} (PosixOwnTree Δ) :=
  OwnBase.lift (posixOwnLiftSpec hIo hFs hNet hProc cfg)

/-- 自动继承 `T0` 底守恒律：POSIX 执行范畴的任何多箭头均守恒线性所有权且不可凭空铸造权限。 -/
theorem posixOwnCat_arrow_laws {Δ : List Cap}
    (hIo : .fdIoCap ∈ Δ) (hFs : .fsPathCap ∈ Δ) (hNet : .netCap ∈ Δ) (hProc : .procCap ∈ Δ)
    (cfg : PosixIslandConfig) (a : (posixOwnCat hIo hFs hNet hProc cfg).ArrowIdx) :
    (Nonempty (LinPorts ((posixOwnCat hIo hFs hNet hProc cfg).arrowEdge a).1) ↔
     Nonempty (LinPorts ((posixOwnCat hIo hFs hNet hProc cfg).arrowEdge a).2)) ∧
    (Nonempty (AuthPorts ((posixOwnCat hIo hFs hNet hProc cfg).arrowEdge a).2) →
     Nonempty (AuthPorts ((posixOwnCat hIo hFs hNet hProc cfg).arrowEdge a).1)) :=
  OwnBase.lift_arrow_laws (posixOwnLiftSpec hIo hFs hNet hProc cfg) a

theorem posixOwnCat_baseProjection_laws {Δ : List Cap}
    (hIo : .fdIoCap ∈ Δ) (hFs : .fsPathCap ∈ Δ) (hNet : .netCap ∈ Δ) (hProc : .procCap ∈ Δ)
    (cfg : PosixIslandConfig) (a : (posixOwnCat hIo hFs hNet hProc cfg).baseProjection.ArrowIdx) :
    (Nonempty (LinPorts ((posixOwnCat hIo hFs hNet hProc cfg).baseProjection.arrowEdge a).1) ↔
     Nonempty (LinPorts ((posixOwnCat hIo hFs hNet hProc cfg).baseProjection.arrowEdge a).2)) ∧
    (Nonempty (AuthPorts ((posixOwnCat hIo hFs hNet hProc cfg).baseProjection.arrowEdge a).2) →
     Nonempty (AuthPorts ((posixOwnCat hIo hFs hNet hProc cfg).baseProjection.arrowEdge a).1)) :=
  OwnBase.lift_baseProjection_laws (posixOwnLiftSpec hIo hFs hNet hProc cfg) a

end Ownership.PosixFunctor
