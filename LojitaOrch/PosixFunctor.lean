import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.PosixFunctor
import Ownership.PosixFunctor
import LojitaOrch.Spec

namespace LojitaOrch.PosixFunctor
open LojitaCtx.ColoredPolycategory LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Ownership.Base Ownership.Spec Ownership.PosixFunctor LojitaOrch.Spec

/-
# 分形持久节点编排 POSIX 执行层（`LojitaOrch.PosixFunctor`）

100% 依托冻结 IO（`LojitaCtx.Posix` + `LojitaCtx.Io.Buf` + `LojitaCtx.Oracle.PosixFunctor`
+ `Ownership.PosixFunctor`），零 `IO.*`、零新 C 代码、零 `sorry` / `partial` / `fuel`：
1. 路径规范化与原子落盘、零 `fuel` 显式栈递归删目录机 `rmTreeMachine`；
2. 根常驻编译器 `lojita-kerneld` 直连验章（`verifyModuleMachine`、强类型反驳门禁
   `verifyRefuteMachine`、静态 ELF 编译与 `verifyExeSeal` + CAS 拷贝 `buildExeAndSealMachine`）；
3. 彻底解耦的外部 Agent 适配器派生（`PosixIslandConfig` 风格 `spawnAdapterFree`：
   合并父环境 + 注入 `LOJITA_*` + 接管 `0/1/2` fd + `fd=3` `socketPair` + `newProcessGroup := true`）；
4. 闭合式多路竞速引擎 `raceBranchesMachine`：
   先过 `nodeCoalg.checkGate` 反驳短路 → 并发派生 → 单调时钟限时 `posixPollAny` →
   核心壳亲自 `lojita-kerneld` 验章入账 → `posixAbortMany` 整组 `-SIGKILL` 抢占回收 →
   `rmTreeMachine` 彻底清理临时空节点目录。
-/

def hIo    : .fdIoCap   ∈ CoreCaps := .head _
def hFs    : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hNet   : .netCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
def hClock : .clockCap  ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv   : .envCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hProc  : .procCap   ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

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

/- ## 1. 基础字节/路径辅助与纯冻结 IO 文件原语 -/

def joinPath (dir name : Bytes) : Bytes :=
  if dir.isEmpty then name
  else if name.head? == some 47 then name
  else if dir.getLast? == some 47 then dir ++ name
  else dir ++ [47] ++ name

def resolveAbs (cwd p : Bytes) : Bytes :=
  if p.isEmpty then cwd
  else if p.head? == some 47 then p
  else joinPath cwd p

def natBytes (n : Nat) : Bytes :=
  (toString n).toUTF8.data.toList

def joinLines (xs : List Bytes) : Bytes :=
  xs.foldl (fun acc x => if acc.isEmpty then x else acc ++ [10] ++ x) []

def joinComma (xs : List Bytes) : Bytes :=
  xs.foldl (fun acc x => if acc.isEmpty then x else acc ++ [44] ++ x) []

def hasPrefix (pre xs : Bytes) : Bool :=
  xs.take pre.length == pre

def writeFdMachine (fd : Fd) (bs : Bytes) :=
  (writeAll hIo { fd := fd, remaining := bs }).map fun _ => ()

def writeStdoutMachine (bs : Bytes) := writeFdMachine 1 bs
def writeStderrMachine (bs : Bytes) := writeFdMachine 2 bs

def readFileBytesMachine (path : Bytes) :=
  let flags : OpenFlags := { access := .readOnly, cloexec := true }
  let openAct : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none path flags 0)).toSys hFs
  (PosixMachine.ofFree openAct).bind fun oRes =>
    PosixMachine.doneOr (A := Except Errno Bytes) <|
      match oRes with
      | .err e        => .inl (.error e)
      | .wouldBlock _ => .inl (.error .EAGAIN)
      | .ok fd        =>
        .inr <|
          (readAll hIo { fd := fd }).bind fun (rRes, _) =>
            PosixMachine.ofFree do
              let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
              match rRes with
              | .ok bs        => return .ok bs
              | .err e        => return .error e
              | .wouldBlock _ => return .error .EAGAIN

def writeFileBytesMachine (path content : Bytes) (mode : FileMode := 0o644) :=
  let flags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
  let openAct : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none path flags mode)).toSys hFs
  (PosixMachine.ofFree openAct).bind fun oRes =>
    PosixMachine.doneOr (A := Except Errno Unit) <|
      match oRes with
      | .err e        => .inl (.error e)
      | .wouldBlock _ => .inl (.error .EAGAIN)
      | .ok fd        =>
        .inr <|
          (writeAll hIo { fd := fd, remaining := content }).bind fun (wRes, _) =>
            PosixMachine.ofFree do
              let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
              match wRes with
              | .ok ()        => return .ok ()
              | .err e        => return .error e
              | .wouldBlock _ => return .error .EAGAIN

/-- 原子覆写文件：先写 `.tmp` 再 `renameat2`。 -/
def writeFileAtomicMachine (path content : Bytes) :=
  let tmpPath := path ++ asciiBytes ".tmp"
  (writeFileBytesMachine tmpPath content 0o644).bind fun wRes =>
    PosixMachine.ofFree (A := Except Errno Unit) do
      match wRes with
      | .error e => return .error e
      | .ok () =>
        let rRes ← FreeSys.call
          (PolyOp.mutate (.graph (.rename none tmpPath none path false false))).toSys hFs
        match rRes with
        | .ok ()        => return .ok ()
        | .err e        => return .error e
        | .wouldBlock _ => return .error .EAGAIN

def mkdirIfMissingFree (path : Bytes) : FreeSys CoreCaps (Except Errno Unit) := do
  match ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none path 0o755))).toSys hFs with
  | .ok ()        => return .ok ()
  | .err .EEXIST  => return .ok ()
  | .err e        => return .error e
  | .wouldBlock _ => return .error .EAGAIN

def ensureNodeDirsFree (nodeDir : Bytes) : FreeSys CoreCaps (Except Errno Unit) := do
  match ← mkdirIfMissingFree nodeDir with
  | .error e => return .error e
  | .ok () =>
    match ← mkdirIfMissingFree (joinPath nodeDir (asciiBytes "spec")) with
    | .error e => return .error e
    | .ok () =>
      match ← mkdirIfMissingFree (joinPath nodeDir (asciiBytes "src")) with
      | .error e => return .error e
      | .ok () =>
        match ← mkdirIfMissingFree (joinPath nodeDir (asciiBytes ".node")) with
        | .error e => return .error e
        | .ok () => mkdirIfMissingFree (joinPath nodeDir (asciiBytes ".node/tmp"))

/- ## 2. 零 `fuel` 显式栈递归删目录机（`rmTreeMachine`） -/

private def isDotOrDotDot (name : Bytes) : Bool :=
  name == [46] || name == [46, 46]

private def containsParentEscape (p : Bytes) : Bool :=
  (splitByte 47 p).any (fun seg => seg == [46, 46])

private def isSafeTempTarget (path : Bytes) : Bool :=
  !path.isEmpty && path != [47] && path != [46] && !containsParentEscape path

private def unlinkOrPushEntries (dirPath : Bytes) :
    List DirEntry → List Bytes → FreeSys CoreCaps (List Bytes)
  | [], subDirs => return subDirs
  | ent :: rest, subDirs => do
    if isDotOrDotDot ent.name then
      unlinkOrPushEntries dirPath rest subDirs
    else
      let child := joinPath dirPath ent.name
      if ent.kind == .directory then
        unlinkOrPushEntries dirPath rest (child :: subDirs)
      else
        let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none child false))).toSys hFs
        unlinkOrPushEntries dirPath rest subDirs

private def drainDirEntriesMachine (dirPath : Bytes) (dirFd : Fd) :=
  PosixMachine.loop ([] : List Bytes) fun subDirs =>
    PosixMachine.ofFree (A := List Bytes ⊕ List Bytes) do
      let dRes : Ret (List DirEntry) ←
        FreeSys.call (PolyOp.observe (.dirEntries dirFd 128)).toSys hFs
      match dRes with
      | .ok [] => return .inr subDirs
      | .ok entries =>
        let nextSub ← unlinkOrPushEntries dirPath entries subDirs
        return .inl nextSub
      | _ => return .inr subDirs

/-- 零 `fuel` 纯冻结 IO 显式栈后序清理目录树（仅接受安全路径，绝不越界删除）。 -/
def rmTreeMachine (rootPath : Bytes) :=
  let StepOut := List (Bytes × Bool) ⊕ Unit
  PosixMachine.doneOr (A := Unit) <|
    if !isSafeTempTarget rootPath then
      .inl ()
    else
      .inr <|
        PosixMachine.loop ([(rootPath, false)] : List (Bytes × Bool)) fun stack =>
          PosixMachine.doneOr (A := StepOut) <|
            match stack with
            | [] => .inl (.inr ())
            | (cur, true) :: rest =>
              .inr <|
                eitherMachine <|
                  .inl <|
                    PosixMachine.ofFree (A := StepOut) do
                      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none cur true))).toSys hFs
                      return .inl rest
            | (cur, false) :: rest =>
              .inr <|
                eitherMachine <|
                  .inr <|
                    let dFlags : OpenFlags :=
                      { access := .readOnly, directory := true, nofollow := true, cloexec := true }
                    let openDirAct : FreeSys CoreCaps (Ret Fd) :=
                      FreeSys.call (PolyOp.acquire (.openFile none cur dFlags 0)).toSys hFs
                    (PosixMachine.ofFree openDirAct).bind fun oRes =>
                      eitherMachine <|
                        match oRes with
                        | .ok dfd =>
                          .inl <|
                            (drainDirEntriesMachine cur dfd).bind fun subDirs =>
                              PosixMachine.ofFree (A := StepOut) do
                                let _ ← FreeSys.call (PolyOp.release (.fd dfd)).toSys hIo
                                let pushed := subDirs.map (fun d => (d, false))
                                return .inl (pushed ++ (cur, true) :: rest)
                        | _ =>
                          .inr <|
                            PosixMachine.ofFree (A := StepOut) do
                              let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none cur false))).toSys hFs
                              return .inl rest

/- ## 3. 配置与节点状态读写 -/

private def lookupEnvKey (env : List (Bytes × Bytes)) (k : String) : Bytes :=
  let kb := asciiBytes k
  match env.find? (fun p => p.1 == kb) with
  | some (_, v) => v
  | none        => []

def loadEffectiveConfigMachine (cwd nodeDir : Bytes) :=
  (PosixMachine.ofFree (A := List (Bytes × Bytes)) do
    let envRes : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
    match envRes with | .ok xs => return xs | _ => return []
  ).bind fun env =>
    let envWs   := lookupEnvKey env "LOJITA_WORKSPACE"
    let baseDir := if envWs.isEmpty then cwd else envWs
    let envSock := lookupEnvKey env "LOJITA_KERNEL_SOCK"
    let envCas  := lookupEnvKey env "LOJITA_CAS_DIR"
    let globalCfg := resolveAbs baseDir (asciiBytes ".lojita/orch.conf")
    let localCfg  := joinPath nodeDir (asciiBytes ".node/node.conf")
    (readFileBytesMachine globalCfg).bind fun gRes =>
      let cfg1 := match gRes with | .ok bs => parseNodeConfig {} bs | .error _ => {}
      (readFileBytesMachine localCfg).map fun lRes =>
        let cfg2 := match lRes with | .ok bs => parseNodeConfig cfg1 bs | .error _ => cfg1
        { cfg2 with
          adapterDir := resolveAbs baseDir cfg2.adapterDir
          kernelSock := if envSock.isEmpty then resolveAbs baseDir cfg2.kernelSock else resolveAbs baseDir envSock
          casDir     := if envCas.isEmpty  then resolveAbs baseDir cfg2.casDir     else resolveAbs baseDir envCas }

def loadNodeStateMachine (nodeDir : Bytes) :=
  let ledgerPath  := joinPath nodeDir (asciiBytes ".node/ledger")
  let sessionPath := joinPath nodeDir (asciiBytes ".node/session")
  (readFileBytesMachine ledgerPath).bind fun lRes =>
    (readFileBytesMachine sessionPath).map fun sRes =>
      let led := match lRes with | .ok bs => parseLedger bs | .error _ => {}
      let (bk, ref) := match sRes with | .ok bs => parseSession bs | .error _ => ([], [])
      ({ ledger := led, backend := bk, sessionRef := ref } : NodeState)

def saveNodeStateMachine (nodeDir : Bytes) (st : NodeState) :=
  let ledgerPath  := joinPath nodeDir (asciiBytes ".node/ledger")
  let sessionPath := joinPath nodeDir (asciiBytes ".node/session")
  (writeFileAtomicMachine ledgerPath (formatLedger st.ledger)).bind fun r1 =>
    (writeFileAtomicMachine sessionPath (formatSession st.backend st.sessionRef)).map fun r2 =>
      match r1, r2 with
      | .ok (), .ok () => Except.ok ()
      | .error e, _    => .error e
      | _, .error e    => .error e

/- ## 4. 常驻 `lojita-kerneld` 直连验章、强类型反驳门禁与静态 ELF 编译 -/

def loadModRefMachine (path : Bytes) :=
  let casPre := asciiBytes "cas:"
  PosixMachine.doneOr (A := Except Bytes ModRef) <|
    if hasPrefix casPre path then
      .inl (.ok (.casBlob (path.drop 4)))
    else
      .inr <|
        (readFileBytesMachine path).map fun
          | .ok bs   => .ok (.inline bs)
          | .error _ => .error (asciiBytes "READ_FILE_FAILED: " ++ path)

def loadModRefsMachine (paths : List Bytes) :=
  let StepOut := (List Bytes × List ModRef) ⊕ Except Bytes (List ModRef)
  PosixMachine.loop (paths, ([] : List ModRef)) fun (rem, acc) =>
    PosixMachine.doneOr (A := StepOut) <|
      match rem with
      | [] => .inl (.inr (.ok acc.reverse))
      | p :: ps =>
        .inr <|
          (loadModRefMachine p).map fun (r : Except Bytes ModRef) =>
            match r with
            | .ok m    => (Sum.inl (ps, m :: acc) : StepOut)
            | .error e => (Sum.inr (.error e) : StepOut)

private abbrev OracleRunState (k : KernelRetKind) : Type :=
  Unit ⊕ UnixOracleConn ×
    (Except Bytes (KernelReply k) ⊕ IpcCallState k ⊕ (UnixOracleConn × KernelReply k) × Unit)

private def oracleCheckMod (sockPath : Bytes) (deps : List ModRef) (mod : ModRef) :
    PosixMachine CoreCaps (OracleRunState .modSeal) (Except Bytes ModSeal) :=
  (runOverUnixOracle hIo hNet sockPath (.checkModule deps mod)).map fun r =>
    match r with
    | .ok (.ok mSeal) => Except.ok mSeal
    | .ok (.error e)  => Except.error e
    | .error e        => Except.error e

private def oracleBuildExe (sockPath : Bytes) (mods : List ModRef) (entry : Bytes) :
    PosixMachine CoreCaps (OracleRunState .exeSeal) (Except Bytes ExeSeal) :=
  (runOverUnixOracle hIo hNet sockPath (.buildExe mods entry)).map fun r =>
    match r with
    | .ok (.ok eSeal) => Except.ok eSeal
    | .ok (.error e)  => Except.error e
    | .error e        => Except.error e

private def oracleVerifyExe (sockPath : Bytes) (eSeal : ExeSeal) :
    PosixMachine CoreCaps (OracleRunState .sealValid) (Except Bytes Bool) :=
  (runOverUnixOracle hIo hNet sockPath (.verifyExeSeal eSeal)).map fun r =>
    match r with
    | .ok (.ok b)    => Except.ok b
    | .ok (.error e) => Except.error e
    | .error e       => Except.error e

private def oracleEvalFast (sockPath : Bytes) (deps : List ModRef) (mod : ModRef) (declName : Bytes) :
    PosixMachine CoreCaps (OracleRunState .fastEval) (Except Bytes FastEvalResult) :=
  (runOverUnixOracle hIo hNet sockPath (.evalFast deps mod declName)).map fun r =>
    match r with
    | .ok (.ok fe)   => Except.ok fe
    | .ok (.error e) => Except.error e
    | .error e       => Except.error e

/-- 直连 `.lojita/kerneld.sock` 核验已签发 `ExeSeal`。 -/
def verifySealMachine (sockPath binBlob entry : Bytes) :=
  oracleVerifyExe sockPath { binBlobHash := binBlob, entry := entry }

/-- 直连 `.lojita/kerneld.sock` 执行高速闭项求值 `evalFast`。 -/
def evalFastMachine (sockPath : Bytes) (depPaths : List Bytes) (mainPath declName : Bytes) :=
  (loadModRefsMachine depPaths).bind fun depsRes =>
    PosixMachine.doneOr (A := Except Bytes FastEvalResult) <|
      match depsRes with
      | .error e => .inl (.error e)
      | .ok deps =>
        .inr <|
          (loadModRefMachine mainPath).bind fun mainRes =>
            PosixMachine.doneOr <|
              match mainRes with
              | .error e => .inl (.error e)
              | .ok mod => .inr (oracleEvalFast sockPath deps mod declName)

/-- 直连 `.lojita/kerneld.sock` 验题并签发 `ModSeal`。 -/
def verifyModuleMachine (sockPath : Bytes) (depPaths : List Bytes) (mainPath : Bytes) :=
  (loadModRefsMachine depPaths).bind fun depsRes =>
    PosixMachine.doneOr (A := Except Bytes ModSeal) <|
      match depsRes with
      | .error e => .inl (.error e)
      | .ok deps =>
        .inr <|
          (loadModRefMachine mainPath).bind fun mainRes =>
            PosixMachine.doneOr <|
              match mainRes with
              | .error e => .inl (.error e)
              | .ok mod => .inr (oracleCheckMod sockPath deps mod)

/-- 构造 4 行强类型反驳校验尾模块，由 `lojita-kerneld` 内核硬验证 `<witnessDecl> : ... → False`。 -/
def mkRefuteGateSrc (modName witnessDecl specType : Bytes) : Bytes :=
  let hdr := asciiBytes "import " ++ modName ++ [10] ++
             asciiBytes "namespace LojitaOrch.RefuteGate\n"
  let body :=
    if specType.isEmpty then
      asciiBytes "def expectRefute {α : Sort _} (_ : α → False) : Unit := ()\n" ++
      asciiBytes "def _gate : Unit := expectRefute " ++ witnessDecl ++ [10]
    else
      asciiBytes "def _gate : (" ++ specType ++ asciiBytes ") → False := " ++ witnessDecl ++ [10]
  hdr ++ body ++ asciiBytes "end LojitaOrch.RefuteGate\n"

/-- **强类型反驳门禁**：先过 `checkModule` 签发 `refSeal`，再由内核验证 `<witnessDecl>` 确为 `→ False`。 -/
def verifyRefuteMachine (sockPath : Bytes) (depPaths : List Bytes)
    (refutePath witnessDecl specType : Bytes) :=
  PosixMachine.doneOr (A := Except Bytes ModSeal) <|
    if witnessDecl.isEmpty then
      .inl (.error (asciiBytes "REFUTE_MISSING_WITNESS_DECL"))
    else
      .inr <|
        (loadModRefsMachine depPaths).bind fun depsRes =>
          PosixMachine.doneOr <|
            match depsRes with
            | .error e => .inl (.error e)
            | .ok deps =>
              .inr <|
                (loadModRefMachine refutePath).bind fun mainRes =>
                  PosixMachine.doneOr <|
                    match mainRes with
                    | .error e => .inl (.error e)
                    | .ok mod =>
                      .inr <|
                        (oracleCheckMod sockPath deps mod).bind fun r1 =>
                          PosixMachine.doneOr <|
                            match r1 with
                            | .error e   => .inl (.error e)
                            | .ok rSeal  =>
                              let gateSrc := mkRefuteGateSrc rSeal.modName witnessDecl specType
                              .inr <|
                                (oracleCheckMod sockPath (deps ++ [mod]) (.inline gateSrc)).map fun r2 =>
                                  match r2 with
                                  | .ok _    => Except.ok rSeal
                                  | .error e => Except.error (asciiBytes "REFUTE_GATE_REJECTED: " ++ e)

/-- 纯冻结 IO `ByteArray` 分块流式写完整个缓冲区（零 `List UInt8` 分配，处理短写与 `EINTR`）。 -/
private def writeChunkAllMachine (fd : Fd) (chunk : ByteArray) :=
  PosixMachine.loop (0 : Nat) fun off =>
    PosixMachine.doneOr (A := Nat ⊕ Except Errno Unit) <|
      if off >= chunk.size then .inl (.inr (.ok ()))
      else
        let slice := if off == 0 then chunk else chunk.extract off chunk.size
        let act : FreeSys CoreCaps (Ret Nat) :=
          FreeSys.call (PolyOp.mutate (.stream fd slice none)).toSys hIo
        .inr <|
          (PosixMachine.ofFree act).map fun r =>
            match r with
            | .ok n =>
              if n == 0 then .inr (.error .EIO)
              else .inl (off + n)
            | .err .EINTR => .inl off
            | .err e      => .inr (.error e)
            | .wouldBlock _ => .inr (.error .EAGAIN)

/-- 纯冻结 IO `ByteArray` 64KiB 流式文件拷贝（拷贝 124MB 静态 ELF 仅占 64KiB 内存、零 `fuel`）。 -/
def copyFileStreamMachine (srcPath dstPath : Bytes) (mode : FileMode := 0o755) :=
  let rFlags : OpenFlags := { access := .readOnly, cloexec := true }
  let wFlags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
  let openSrc : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none srcPath rFlags 0)).toSys hFs
  let openDst : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none dstPath wFlags mode)).toSys hFs
  (PosixMachine.ofFree openSrc).bind fun sRes =>
    PosixMachine.doneOr (A := Except Errno Unit) <|
      match sRes with
      | .err e        => .inl (.error e)
      | .wouldBlock _ => .inl (.error .EAGAIN)
      | .ok sfd       =>
        .inr <|
          (PosixMachine.ofFree openDst).bind fun dRes =>
            eitherMachine <|
              match dRes with
              | .err e =>
                .inl <| PosixMachine.ofFree (A := Except Errno Unit) do
                  let _ ← FreeSys.call (PolyOp.release (.fd sfd)).toSys hIo
                  return .error e
              | .wouldBlock _ =>
                .inl <| PosixMachine.ofFree (A := Except Errno Unit) do
                  let _ ← FreeSys.call (PolyOp.release (.fd sfd)).toSys hIo
                  return .error .EAGAIN
              | .ok dfd =>
                .inr <|
                  (PosixMachine.loop () fun () =>
                    let readAct : FreeSys CoreCaps (Ret ByteArray) :=
                      FreeSys.call (PolyOp.observe (.stream sfd 65536 none)).toSys hIo
                    (PosixMachine.ofFree readAct).bind fun rRes =>
                      PosixMachine.doneOr (A := Unit ⊕ Except Errno Unit) <|
                        match rRes with
                        | .err .EINTR   => .inl (.inl ())
                        | .err e        => .inl (.inr (.error e))
                        | .wouldBlock _ => .inl (.inr (.error .EAGAIN))
                        | .ok chunk     =>
                          if chunk.size == 0 then .inl (.inr (.ok ()))
                          else
                            .inr <|
                              (writeChunkAllMachine dfd chunk).map fun wRes =>
                                match wRes with
                                | .ok ()   => .inl ()
                                | .error e => .inr (.error e)
                  ).bind fun copyRes =>
                    PosixMachine.ofFree (A := Except Errno Unit) do
                      let _ ← FreeSys.call (PolyOp.release (.fd sfd)).toSys hIo
                      let _ ← FreeSys.call (PolyOp.release (.fd dfd)).toSys hIo
                      return copyRes

/-- 静态 ELF 编译 + `verifyExeSeal` + 纯冻结 IO `ByteArray` 流式从 `TreeCAS` 落盘并 `chmod 0755`。 -/
def buildExeAndSealMachine (sockPath casDir : Bytes) (depPaths : List Bytes)
    (mainPath entry outBin : Bytes) :=
  (loadModRefsMachine (depPaths ++ [mainPath])).bind fun modsRes =>
    PosixMachine.doneOr (A := Except Bytes ExeSeal) <|
      match modsRes with
      | .error e => .inl (.error e)
      | .ok mods =>
        .inr <|
          (oracleBuildExe sockPath mods entry).bind fun bRes =>
            PosixMachine.doneOr <|
              match bRes with
              | .error e  => .inl (.error e)
              | .ok eSeal =>
                .inr <|
                  (oracleVerifyExe sockPath eSeal).bind fun vRes =>
                    PosixMachine.doneOr <|
                      match vRes with
                      | .ok true =>
                        if outBin.isEmpty then .inl (.ok eSeal)
                        else
                          let blobPath := joinPath (joinPath casDir (asciiBytes "blob")) eSeal.binBlobHash
                          .inr <|
                            (copyFileStreamMachine blobPath outBin 0o755).bind fun cRes =>
                              PosixMachine.ofFree (A := Except Bytes ExeSeal) do
                                match cRes with
                                | .error _ => return .error (asciiBytes "CAS_BLOB_COPY_FAILED")
                                | .ok () =>
                                  let _ ← FreeSys.call
                                    (PolyOp.setAttr (.chmod (.atPath none outBin) 0o755)).toSys hFs
                                  return .ok eSeal
                      | _ => .inl (.error (asciiBytes "EXE_SEAL_VERIFY_FAILED"))

/-- 原子编译落盘静态 ELF（先写临时路径再 `rename`，避免覆写运行中 ELF 触发 `ETXTBSY`）。 -/
def buildExeAtomicMachine (sockPath casDir : Bytes) (depPaths : List Bytes)
    (mainPath entry outBin : Bytes) :=
  (PosixMachine.ofFree (A := Bytes) do
    let r : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock
    match r with | .ok n => return natBytes n | _ => return asciiBytes "0"
  ).bind fun stamp =>
    let tmpBin := outBin ++ asciiBytes ".tmp." ++ stamp
    (buildExeAndSealMachine sockPath casDir depPaths mainPath entry tmpBin).bind fun r =>
      PosixMachine.ofFree (A := Except Bytes ExeSeal) do
        match r with
        | .error e =>
          let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none tmpBin false))).toSys hFs
          return .error e
        | .ok es =>
          let rnRes ← FreeSys.call
            (PolyOp.mutate (.graph (.rename none tmpBin none outBin false false))).toSys hFs
          match rnRes with
          | .ok () => return .ok es
          | _ =>
            let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none tmpBin false))).toSys hFs
            return .error (asciiBytes "ATOMIC_RENAME_FAILED: " ++ outBin)

/- ## 5. 解耦的外部 Agent 适配器派生（`PosixIslandConfig` + 独立进程组 + `0/1/2/3` 接管） -/

def upsertEnv (env : List (Bytes × Bytes)) (k v : Bytes) : List (Bytes × Bytes) :=
  (k, v) :: env.filter (fun p => p.1 != k)

def mergeEnv (base overrides : List (Bytes × Bytes)) : List (Bytes × Bytes) :=
  overrides.foldl (fun acc (k, v) => upsertEnv acc k v) base

structure LiveBranchHandle where
  spec        : BranchSpec
  workDir     : Bytes
  isTempEmpty : Bool
  backend     : Bytes
  live        : LiveChildHandle

/-- 以统一契约派生外部后端适配器：
    - 独立进程组（`newProcessGroup := true`）；
    - `cwd := some workDir`；
    - 接管 `fd 0`（`/dev/null`）、`fd 1/2`（`<workDir>/.node/last.log`）、`fd 3`（`socketPair` 回执信道）；
    - 合并父环境并精准注入 `LOJITA_*` 环境变量。 -/
def spawnAdapterFree (cwd orchBin : Bytes) (cfg : NodeConfig)
    (taskKey : Bytes) (globalDeps : List Bytes)
    (bSpec : BranchSpec) (workDir : Bytes) (isTempEmpty : Bool)
    (sessionRef : Bytes) : FreeSys CoreCaps (Except Bytes LiveBranchHandle) := do
  match ← ensureNodeDirsFree workDir with
  | .error _ => return .error (asciiBytes "ENSURE_NODE_DIR_FAILED")
  | .ok () =>
    let bk := if bSpec.backend.isEmpty then cfg.defaultBackend else bSpec.backend
    let md := if bSpec.model.isEmpty then cfg.model else bSpec.model
    let adapterExe := joinPath cfg.adapterDir bk
    let promptAbs := resolveAbs cwd bSpec.promptFile
    let allDeps := (globalDeps ++ bSpec.deps).map (resolveAbs cwd)
    let envRes : Ret (List (Bytes × Bytes)) ←
      FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
    let parentEnv : List (Bytes × Bytes) :=
      match envRes with
      | .ok xs => xs
      | _      => []
    let overrides : List (Bytes × Bytes) := [
      (asciiBytes "LOJITA_WORKSPACE",   cwd),
      (asciiBytes "LOJITA_NODE_DIR",    workDir),
      (asciiBytes "LOJITA_KERNEL_SOCK", cfg.kernelSock),
      (asciiBytes "LOJITA_CAS_DIR",     cfg.casDir),
      (asciiBytes "LOJITA_ORCH_BIN",    orchBin),
      (asciiBytes "LOJITA_MODE",        bSpec.mode),
      (asciiBytes "LOJITA_ROLE",        bSpec.role),
      (asciiBytes "LOJITA_BACKEND",     bk),
      (asciiBytes "LOJITA_MODEL",       md),
      (asciiBytes "LOJITA_SESSION_REF", sessionRef),
      (asciiBytes "LOJITA_TASK_KEY",    taskKey),
      (asciiBytes "LOJITA_PROMPT_FILE", promptAbs),
      (asciiBytes "LOJITA_WITNESS",     bSpec.witness),
      (asciiBytes "LOJITA_SPEC_TYPE",   bSpec.specType),
      (asciiBytes "LOJITA_DEPS",        joinComma allDeps)
    ]
    let fullEnv := mergeEnv parentEnv overrides
    let spRes ← FreeSys.call (PolyOp.acquire (.socketPair false false true)).toSys hNet
    match spRes with
    | .err _ | .wouldBlock _ => return .error (asciiBytes "SOCKETPAIR_FAILED")
    | .ok (parentFd, childPeerFd) =>
      let nullFlags : OpenFlags := { access := .readOnly, cloexec := true }
      let logFlags  : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
      let logPath := joinPath workDir (asciiBytes ".node/last.log")
      let nullRes ← FreeSys.call (PolyOp.acquire (.openFile none (asciiBytes "/dev/null") nullFlags 0)).toSys hFs
      let logRes  ← FreeSys.call (PolyOp.acquire (.openFile none logPath logFlags 0o644)).toSys hFs
      match nullRes, logRes with
      | .ok nullFd, .ok logFd =>
        let spec : SpawnSpec := {
          program         := adapterExe
          argv            := [adapterExe]
          envOverride     := some fullEnv
          cwd             := some workDir
          fdMap           := [(nullFd, 0), (logFd, 1), (logFd, 2), (childPeerFd, 3)]
          newProcessGroup := true
        }
        let chRes ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
        let _ ← FreeSys.call (PolyOp.release (.fd childPeerFd)).toSys hIo
        let _ ← FreeSys.call (PolyOp.release (.fd nullFd)).toSys hIo
        let _ ← FreeSys.call (PolyOp.release (.fd logFd)).toSys hIo
        match chRes with
        | .ok cfd =>
          return .ok {
            spec        := bSpec
            workDir     := workDir
            isTempEmpty := isTempEmpty
            backend     := bk
            live        := { childFd := cfd, ipcFd := parentFd, rdr := { fd := parentFd }, dirPath := workDir }
          }
        | _ =>
          let _ ← FreeSys.call (PolyOp.release (.fd parentFd)).toSys hIo
          return .error (asciiBytes "SPAWN_ADAPTER_FAILED: " ++ adapterExe)
      | rN, rL =>
        let _ ← FreeSys.call (PolyOp.release (.fd parentFd)).toSys hIo
        let _ ← FreeSys.call (PolyOp.release (.fd childPeerFd)).toSys hIo
        match rN with
        | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure ()
        | _      => pure ()
        match rL with
        | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure ()
        | _      => pure ()
        return .error (asciiBytes "OPEN_STDIO_FD_FAILED")

/- ## 6. 闭合式多路竞速与反驳短路引擎（`raceBranchesMachine`） -/

inductive RaceOutcome where
  | blocked    (refutedKey : Bytes) (mSeal : ModSeal)
  | wonSolved  (branchName : Bytes) (mSeal : ModSeal) (sessionRef : Bytes)
  | wonRefuted (branchName : Bytes) (mSeal : ModSeal) (sessionRef : Bytes)
  | timeout    (detail : Bytes)
  | failed     (detail : Bytes)

private def removeAt {α : Type} : Nat → List α → Option (α × List α)
  | _, []      => none
  | 0, x :: xs => some (x, xs)
  | n + 1, x :: xs => (removeAt n xs).map fun (y, rest) => (y, x :: rest)

private def hasDuplicates : List Bytes → Bool
  | []      => false
  | x :: xs => xs.contains x || hasDuplicates xs

private def dedupBytesAux (seen : List Bytes) : List Bytes → List Bytes
  | []      => []
  | x :: xs => if seen.contains x then dedupBytesAux seen xs else x :: dedupBytesAux (x :: seen) xs

private def dedupBytes (xs : List Bytes) : List Bytes :=
  dedupBytesAux [] xs

private def cleanupTempsMachine (tempDirs : List Bytes) :=
  PosixMachine.loop tempDirs fun dirs =>
    PosixMachine.doneOr (A := List Bytes ⊕ Unit) <|
      match dirs with
      | []      => .inl (.inr ())
      | d :: ds => .inr ((rmTreeMachine d).map fun () => .inl ds)

private def spawnAllBranchesMachine (cwd orchBin hostNodeDir : Bytes) (cfg : NodeConfig)
    (taskKey : Bytes) (globalDeps : List Bytes)
    (items : List (Nat × BranchSpec)) :=
  PosixMachine.loop (items, ([] : List LiveBranchHandle), ([] : List Bytes)) fun (rem, liveAcc, tmpAcc) =>
    PosixMachine.doneOr (A := (List (Nat × BranchSpec) × List LiveBranchHandle × List Bytes) ⊕
                              Except Bytes (List LiveBranchHandle × List Bytes)) <|
      match rem with
      | [] => .inl (.inr (.ok (liveAcc.reverse, tmpAcc.reverse)))
      | (idx, bSpec) :: rest =>
        let isEmpty := bSpec.kind != asciiBytes "persist"
        let workDir :=
          if isEmpty then
            joinPath hostNodeDir (asciiBytes ".node/tmp/b_" ++ natBytes idx ++ asciiBytes "_" ++ bSpec.name)
          else
            resolveAbs cwd (if bSpec.dir.isEmpty then hostNodeDir else bSpec.dir)
        .inr <|
          (PosixMachine.doneOr (A := Bytes) <|
            if isEmpty || bSpec.mode != asciiBytes "resume" then .inl []
            else .inr ((loadNodeStateMachine workDir).map (fun st => st.sessionRef))
          ).bind fun sesRef =>
            (PosixMachine.ofFree
              (spawnAdapterFree cwd orchBin cfg taskKey globalDeps bSpec workDir isEmpty sesRef)).bind fun spOne =>
                PosixMachine.doneOr <|
                  match spOne with
                  | .ok h =>
                    let nextTmp := if isEmpty then workDir :: tmpAcc else tmpAcc
                    .inl (.inl (rest, h :: liveAcc, nextTmp))
                  | .error e =>
                    -- 派生中途失败：立即整组强杀已启动分支并清零临时目录！
                    .inr <|
                      (posixAbortMany hIo hProc (liveAcc.map (·.live))).bind fun _ =>
                        (cleanupTempsMachine tmpAcc).map fun () => .inr (.error e)

private def indexBranchesAux (idx : Nat) : List BranchSpec → List (Nat × BranchSpec)
  | []      => []
  | b :: bs => (idx, b) :: indexBranchesAux (idx + 1) bs

private def readClockMsFree : FreeSys CoreCaps Nat := do
  let cRes : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock
  match cRes with
  | .ok ns => return ns / 1000000
  | _      => return 0

private def reapBranchDoneMachine (br : LiveBranchHandle) :=
  (readAll hIo { fd := br.live.ipcFd }).bind fun (rRes, _) =>
    PosixMachine.ofFree do
      let _ ← FreeSys.call (PolyOp.observe (.childReap br.live.childFd false)).toSys hProc
      let _ ← FreeSys.call (PolyOp.release (.fd br.live.childFd)).toSys hIo
      let _ ← FreeSys.call (PolyOp.release (.fd br.live.ipcFd)).toSys hIo
      match rRes with
      | .ok bs => return parseAdapterReceipt bs
      | _      => return { ok := false, message := asciiBytes "IPC_READ_FAILED" }

private def persistBranchSessionMachine (br : LiveBranchHandle) (newRef : Bytes) :=
  PosixMachine.doneOr (A := Unit) <|
    if br.isTempEmpty || newRef.isEmpty then
      .inl ()
    else
      .inr <|
        (loadNodeStateMachine br.workDir).bind fun st =>
          let st' := (nodeCoalg.step st (.setSession br.backend newRef)).2
          (saveNodeStateMachine br.workDir st').map fun _ => ()

private def handleBranchReceiptMachine (cwd hostNodeDir : Bytes) (cfg : NodeConfig)
    (taskKey : Bytes) (globalDeps : List Bytes)
    (br : LiveBranchHandle) (restActive : List LiveBranchHandle) (curSt : NodeState)
    (rec : AdapterReceipt) :=
  PosixMachine.doneOr (A := (List LiveBranchHandle × NodeState × Bytes) ⊕
                            (List LiveBranchHandle × RaceOutcome)) <|
    if !rec.ok then
      let err := if rec.message.isEmpty then asciiBytes "ADAPTER_FAILED" else rec.message
      .inl (.inl (restActive, curSt, err))
    else if rec.file.isEmpty then
      .inl (.inl (restActive, curSt, asciiBytes "ADAPTER_NO_FILE"))
    else
      let effRole := if rec.role.isEmpty then br.spec.role else rec.role
      let fileAbs := resolveAbs br.workDir rec.file
      let rawDeps :=
        (globalDeps ++ br.spec.deps).map (resolveAbs cwd) ++
        rec.deps.map (resolveAbs br.workDir)
      let effDeps := (dedupBytes rawDeps).filter (fun d => d != fileAbs)
      let effWit := if rec.witness.isEmpty then br.spec.witness else rec.witness
      .inr <|
        eitherMachine <|
          if effRole == asciiBytes "refute" then
            .inl <|
              (verifyRefuteMachine cfg.kernelSock effDeps fileAbs effWit br.spec.specType).bind fun vRes =>
                PosixMachine.doneOr <|
                  match vRes with
                  | .error e => .inl (.inl (restActive, curSt, e))
                  | .ok rSeal =>
                    let st1 := (nodeCoalg.step curSt (.recordRefuted taskKey rSeal)).2
                    let st2 :=
                      if !br.isTempEmpty && br.workDir == hostNodeDir && !rec.sessionRef.isEmpty then
                        (nodeCoalg.step st1 (.setSession br.backend rec.sessionRef)).2
                      else st1
                    .inr <|
                      (saveNodeStateMachine hostNodeDir st2).map fun _ =>
                        .inr (restActive, .wonRefuted br.spec.name rSeal rec.sessionRef)
          else
            .inr <|
              (verifyModuleMachine cfg.kernelSock effDeps fileAbs).bind fun vRes =>
                PosixMachine.doneOr <|
                  match vRes with
                  | .error e => .inl (.inl (restActive, curSt, e))
                  | .ok mSeal =>
                    let stepRes := nodeCoalg.step curSt (.recordSolved taskKey mSeal)
                    let okRec : Bool := stepRes.1
                    let st1 : NodeState := stepRes.2
                    let st2 :=
                      if !br.isTempEmpty && br.workDir == hostNodeDir && !rec.sessionRef.isEmpty then
                        (nodeCoalg.step st1 (.setSession br.backend rec.sessionRef)).2
                      else st1
                    .inr <|
                      (saveNodeStateMachine hostNodeDir st2).map fun _ =>
                        if okRec then
                          .inr (restActive, .wonSolved br.spec.name mSeal rec.sessionRef)
                        else
                          .inr (restActive, .failed (asciiBytes "REFUTED_CONFLICT"))

/-- **闭合式正反并发竞速主状态机**：
    1. 先查 `nodeCoalg.checkGate`（已证伪直接 0 进程短路返回）；
    2. 检查并发上限与目录无交；
    3. 派生各分支适配器（独立进程组）；
    4. 单调时钟限时 `posixPollAny` 竞速，首个回报由核心壳亲自向 `lojita-kerneld` 验章；
    5. 验章通过即写入单调账本并立即 `posixAbortMany` 整组 `-SIGKILL` 其余分支 + `rmTreeMachine` 清零临时目录。 -/
def raceBranchesMachine (cwd orchBin hostNodeDir : Bytes) (cfg : NodeConfig)
    (taskKey : Bytes) (premises globalDeps : List Bytes)
    (timeoutOverride? : Option Nat) (branches : List BranchSpec) :=
  (PosixMachine.ofFree (ensureNodeDirsFree hostNodeDir)).bind fun dirRes =>
    PosixMachine.doneOr (A := RaceOutcome) <|
      match dirRes with
      | .error _ => .inl (.failed (asciiBytes "HOST_NODE_DIR_FAILED"))
      | .ok () =>
        .inr <|
          (loadNodeStateMachine hostNodeDir).bind fun hostSt =>
            PosixMachine.doneOr <|
              -- 硬门禁 1：反驳短路（由 `Spec.refuted_gate_permanent` 保证永久有效）
              match (nodeCoalg.step hostSt (.checkGate taskKey premises)).1 with
              | some (rKey, rSeal) => .inl (RaceOutcome.blocked rKey rSeal)
              | none =>
                if branches.isEmpty then
                  .inl (.failed (asciiBytes "NO_BRANCHES"))
                else if branches.length > cfg.maxConcurrency then
                  .inl (.failed (asciiBytes "EXCEEDS_MAX_CONCURRENCY"))
                else
                  let persistDirs := branches.filterMap fun b =>
                    if b.kind == asciiBytes "persist" then
                      some (resolveAbs cwd (if b.dir.isEmpty then hostNodeDir else b.dir))
                    else none
                  if hasDuplicates persistDirs then
                    .inl (.failed (asciiBytes "OVERLAPPING_PERSIST_DIRS"))
                  else
                    .inr <|
                      let indexed := indexBranchesAux 0 branches
                      (spawnAllBranchesMachine cwd orchBin hostNodeDir cfg taskKey globalDeps indexed).bind fun spRes =>
                        PosixMachine.doneOr <|
                          match spRes with
                          | .error e => .inl (.failed e)
                          | .ok (active0, tempDirs) =>
                            .inr <|
                              (PosixMachine.ofFree readClockMsFree).bind fun startMs =>
                                let limitMs := timeoutOverride?.getD cfg.timeoutMs
                                let deadlineMs := startMs + limitMs
                                (PosixMachine.loop (active0, hostSt, ([] : Bytes)) fun (active, curSt, lastErr) =>
                                  PosixMachine.doneOr (A := (List LiveBranchHandle × NodeState × Bytes) ⊕
                                                            (List LiveBranchHandle × RaceOutcome)) <|
                                    match active with
                                    | [] =>
                                      let msg := if lastErr.isEmpty then asciiBytes "ALL_BRANCHES_FAILED" else lastErr
                                      .inl (.inr ([], .failed msg))
                                    | _ =>
                                      .inr <|
                                        (PosixMachine.ofFree readClockMsFree).bind fun nowMs =>
                                          PosixMachine.doneOr <|
                                            if nowMs >= deadlineMs then
                                              .inl (.inr (active, .timeout (asciiBytes "RACE_TIMEOUT")))
                                            else
                                              let remMs := deadlineMs - nowMs
                                              .inr <|
                                                (posixPollAny hIo (active.map (·.live)) (some remMs)).bind fun pRes =>
                                                  PosixMachine.doneOr <|
                                                    match pRes with
                                                    | .ok none =>
                                                      .inl (.inr (active, .timeout (asciiBytes "RACE_TIMEOUT")))
                                                    | .err _ | .wouldBlock _ =>
                                                      .inl (.inr (active, .failed (asciiBytes "POLL_ERROR")))
                                                    | .ok (some idx) =>
                                                      match removeAt idx active with
                                                      | none => .inl (.inr (active, .failed (asciiBytes "BAD_POLL_IDX")))
                                                      | some (br, restActive) =>
                                                        .inr <|
                                                          (reapBranchDoneMachine br).bind fun rec =>
                                                            (persistBranchSessionMachine br rec.sessionRef).bind fun () =>
                                                              handleBranchReceiptMachine cwd hostNodeDir cfg
                                                                taskKey globalDeps br restActive curSt rec
                                ).bind fun (survivors, outcome) =>
                                  -- 强制终结清场：整组 SIGKILL 所有未完成分支 + 递归清理临时空节点目录！
                                  (posixAbortMany hIo hProc (survivors.map (·.live))).bind fun _ =>
                                    (cleanupTempsMachine tempDirs).map fun () => outcome

end LojitaOrch.PosixFunctor
