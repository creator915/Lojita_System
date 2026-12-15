import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.Spec
import LojitaCtx.Oracle.PosixFunctor
import LojitaSys.Component.Spec
import LojitaSys.Chassis.JsonRpc
import LojitaSys.Chassis.BoundedIo

namespace LojitaSys.Chassis.McpLoop
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open LojitaSys.Component.Spec LojitaSys.Chassis.JsonRpc LojitaSys.Chassis.BoundedIo

private def hIoM    : .fdIoCap   ∈ CoreCaps := .head _
private def hFsM    : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hNetM   : .netCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
private def hClockM : .clockCap  ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
private def hEnvM   : .envCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
private def hProcM  : .procCap   ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

private def joinPathM (dir seg : Bytes) : Bytes :=
  if dir.isEmpty then seg
  else if seg.head? == some 47 then seg
  else if dir.getLast? == some 47 then dir ++ seg
  else dir ++ [47] ++ seg

private def envGetM (env : List (Bytes × Bytes)) (k : String) : Bytes :=
  let kb := utf8Bytes k
  match env.find? (fun p => p.1 == kb) with
  | some (_, v) => v
  | none        => []

private def loopMachineM {Δ : List Cap} {S A B : Type}
    (init : A) (body : A → PosixMachine Δ S (A ⊕ B)) :
    PosixMachine Δ (A × S) B where
  init := (init, (body init).init)
  step := fun (a, s) => ((body a).step s).bind fun
    | .inl s'        => .pure (.inl (a, s'))
    | .inr (.inl a') => .pure (.inl (a', (body a').init))
    | .inr (.inr b)  => .pure (.inr b)

/- ## 1. Balanced Binary `PosixMachine` Routing Combinators ($O(\log N)$ State Depth) -/

/-- Route conditionally between two `PosixMachine`s with distinct state spaces `S₁` and `S₂`. -/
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

/-- Composable binary-tree node for assembling an arbitrary number of typed MCP tools
    with $O(\log N)$ state-space nesting depth and zero giant `match` arms. -/
structure ToolDispatchNode (S : Type) where
  handles : Bytes → Bool
  run     : NodeRuntimeCtx → Bytes → JVal → PosixMachine CoreCaps S ToolOutcome

/-- Empty fallback node matching no tools. -/
def dispatchEmpty : ToolDispatchNode Unit where
  handles := fun _ => false
  run     := fun _ name _ =>
    PosixMachine.ofFree (.pure (ToolOutcome.err (utf8Bytes "UNKNOWN_TOOL: " ++ name)))

/-- Lift a single `NativeToolDef` and its `JsonRpc`-based decoder into a `ToolDispatchNode`. -/
def dispatchNative {Args S : Type} (tool : NativeToolDef Args S)
    (decodeArgs : JVal → Except String Args) : ToolDispatchNode (ToolOutcome ⊕ S) where
  handles := fun name => name == utf8Bytes tool.toolName
  run     := fun ctx _ argsJson =>
    PosixMachine.doneOr <|
      match decodeArgs argsJson with
      | .error e => .inl (ToolOutcome.err (utf8Bytes ("INVALID_ARGS (" ++ tool.toolName ++ "): " ++ e)))
      | .ok a    => .inr (tool.run ctx a)

private def clockNsFreeM : FreeSys CoreCaps Nat := do
  match ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClockM with
  | .ok ns => return ns
  | _      => return 0

private def mkdirIfMissingFreeM (path : Bytes) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none path 0o755))).toSys hFsM
  return ()

private def writeChunkAllMachineM (fd : Fd) (chunk : ByteArray) :=
  loopMachineM (0 : Nat) fun off =>
    PosixMachine.doneOr (A := Nat ⊕ Except Errno Unit) <|
      if off >= chunk.size then .inl (.inr (.ok ()))
      else
        let slice := if off == 0 then chunk else chunk.extract off chunk.size
        let act : FreeSys CoreCaps (Ret Nat) :=
          FreeSys.call (PolyOp.mutate (.stream fd slice none)).toSys hIoM
        .inr <|
          (PosixMachine.ofFree act).map fun r =>
            match r with
            | .ok n =>
              if n == 0 then .inr (.error .EIO)
              else .inl (off + n)
            | .err .EINTR   => .inl off
            | .err e        => .inr (.error e)
            | .wouldBlock _ => .inr (.error .EAGAIN)

private def copyFileExecMachineM (srcPath dstPath : Bytes) :=
  let rFlags : OpenFlags := { access := .readOnly, cloexec := true }
  let wFlags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
  let openSrc : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none srcPath rFlags 0)).toSys hFsM
  let openDst : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none dstPath wFlags 0o755)).toSys hFsM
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
                  let _ ← FreeSys.call (PolyOp.release (.fd sfd)).toSys hIoM
                  return .error e
              | .wouldBlock _ =>
                .inl <| PosixMachine.ofFree (A := Except Errno Unit) do
                  let _ ← FreeSys.call (PolyOp.release (.fd sfd)).toSys hIoM
                  return .error .EAGAIN
              | .ok dfd =>
                .inr <|
                  (loopMachineM () fun () =>
                    let readAct : FreeSys CoreCaps (Ret ByteArray) :=
                      FreeSys.call (PolyOp.observe (.stream sfd 65536 none)).toSys hIoM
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
                              (writeChunkAllMachineM dfd chunk).map fun wRes =>
                                match wRes with
                                | .ok ()   => .inl ()
                                | .error e => .inr (.error e)
                  ).bind fun copyRes =>
                    PosixMachine.ofFree (A := Except Errno Unit) do
                      let _ ← FreeSys.call (PolyOp.release (.fd sfd)).toSys hIoM
                      let _ ← FreeSys.call (PolyOp.release (.fd dfd)).toSys hIoM
                      return copyRes

private def runExternalCliExecMachine (ctx : NodeRuntimeCtx) (prog : Bytes)
    (argv : List Bytes) (stdin? : Option Bytes) (fmt : UInt32 → Bytes → ToolOutcome) :=
  (runChildDuplexBoundedMachine prog argv (some ctx.nodeDir) none stdin? 120000 2097152).map fun
    | .error e => ToolOutcome.err e
    | .ok (rc, outBytes, wasTimeout) =>
      if wasTimeout then ToolOutcome.err (utf8Bytes "EXT_CLI_TIMEOUT_KILLED (120s)\n" ++ outBytes)
      else fmt (UInt32.ofNat rc) outBytes

private abbrev VerifySealStateM : Type :=
  (Unit ⊕ UnixOracleConn ×
    (Except Bytes (KernelReply .sealValid) ⊕ IpcCallState .sealValid ⊕
      (UnixOracleConn × KernelReply .sealValid) × Unit)) ⊕
  (Except Bytes (KernelReply .sealValid) × Unit)

private def checkExeSealM (sock casDir : Bytes) (es : ExeSeal) :
    PosixMachine CoreCaps VerifySealStateM (Except Bytes Unit) :=
  (runOverUnixOracle hIoM hNetM sock (.verifyExeSeal es)).bind fun vRes =>
    PosixMachine.ofFree (A := Except Bytes Unit) do
      match vRes with
      | .ok (.ok true) => return Except.ok ()
      | _ =>
        if es.binBlobHash.isEmpty then
          return Except.error (utf8Bytes "EXTERNAL_CLI_SEAL_UNVERIFIED")
        else
          let blobPath := joinPathM (joinPathM casDir (utf8Bytes "blob")) es.binBlobHash
          let acc : Ret Unit ← FreeSys.call (PolyOp.getAttr (.access none blobPath 4 false)).toSys hFsM
          match acc with
          | .ok () => return Except.ok ()
          | _      => return Except.error (utf8Bytes "EXTERNAL_CLI_SEAL_UNVERIFIED")

private def runExternalCliToolMachine {Args : Type} (tool : ExternalCliToolDef Args)
    (decodeArgs : JVal → Except String Args) (ctx : NodeRuntimeCtx) (argsJson : JVal) :=
  PosixMachine.doneOr (A := ToolOutcome) <|
    match decodeArgs argsJson with
    | .error e => .inl (ToolOutcome.err (utf8Bytes ("INVALID_ARGS (" ++ tool.toolName ++ "): " ++ e)))
    | .ok a =>
      match tool.buildArgv ctx a with
      | .error e => .inl (ToolOutcome.err e)
      | .ok (argv, stdin?) =>
        .inr <|
          (PosixMachine.doneOr (A := Except Bytes Unit) <|
            match tool.expectedSeal with
            | none => .inl (Except.ok ())
            | some es => .inr (checkExeSealM ctx.kernelSock ctx.casDir es)
          ).bind fun sealCheck =>
            PosixMachine.doneOr (A := ToolOutcome) <|
              match sealCheck with
              | .error e => .inl (ToolOutcome.err e)
              | .ok () =>
                if hasPrefixBytes (utf8Bytes "cas:") tool.pinnedBin then
                  let hash := tool.pinnedBin.drop 4
                  let blobPath := joinPathM (joinPathM ctx.casDir (utf8Bytes "blob")) hash
                  let nodeHidden := joinPathM ctx.nodeDir (utf8Bytes ".node")
                  let tmpDir := joinPathM nodeHidden (utf8Bytes "tmp")
                  .inr <|
                    eitherMachine <| .inl <|
                      (PosixMachine.ofFree do
                        mkdirIfMissingFreeM nodeHidden
                        mkdirIfMissingFreeM tmpDir
                        clockNsFreeM).bind fun stampNs =>
                        let tmpExe := joinPathM tmpDir (utf8Bytes "ext_cas_" ++ natToBytes stampNs)
                        let effArgv := if argv.isEmpty then [tmpExe] else argv
                        (copyFileExecMachineM blobPath tmpExe).bind fun cRes =>
                          PosixMachine.doneOr (A := ToolOutcome) <|
                            match cRes with
                            | .error _ =>
                              .inl (ToolOutcome.err (utf8Bytes "CAS_BLOB_STAGE_FAILED: " ++ hash))
                            | .ok () =>
                              .inr <|
                                (runExternalCliExecMachine ctx tmpExe effArgv stdin? tool.formatOutput).bind fun out =>
                                  PosixMachine.ofFree (A := ToolOutcome) do
                                    let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none tmpExe false))).toSys hFsM
                                    return out
                else
                  let prog := tool.pinnedBin
                  let effArgv := if argv.isEmpty then [prog] else argv
                  .inr <|
                    eitherMachine <| .inr <|
                      runExternalCliExecMachine ctx prog effArgv stdin? tool.formatOutput

/-- Lift an `ExternalCliToolDef` and its decoder into a `ToolDispatchNode` with optional `verifyExeSeal` check. -/
def dispatchExternalCli {Args : Type} (tool : ExternalCliToolDef Args)
    (decodeArgs : JVal → Except String Args) :=
  ToolDispatchNode.mk
    (fun name => name == utf8Bytes tool.toolName)
    (fun ctx _ argsJson => runExternalCliToolMachine tool decodeArgs ctx argsJson)

/-- Join two `ToolDispatchNode`s into a balanced binary branch (`S₁ ⊕ S₂`). -/
def dispatchPair {S₁ S₂ : Type}
    (left : ToolDispatchNode S₁) (right : ToolDispatchNode S₂) :
    ToolDispatchNode (S₁ ⊕ S₂) where
  handles := fun name => left.handles name || right.handles name
  run     := fun ctx name args =>
    eitherMachine <|
      if left.handles name then .inl (left.run ctx name args)
      else .inr (right.run ctx name args)

/-- Join three `ToolDispatchNode`s into a height-2 balanced tree. -/
def dispatchTriple {S₁ S₂ S₃ : Type}
    (a : ToolDispatchNode S₁) (b : ToolDispatchNode S₂) (c : ToolDispatchNode S₃) :
    ToolDispatchNode ((S₁ ⊕ S₂) ⊕ S₃) :=
  dispatchPair (dispatchPair a b) c

/-- Join four `ToolDispatchNode`s into a height-2 balanced tree. -/
def dispatchQuad {S₁ S₂ S₃ S₄ : Type}
    (a : ToolDispatchNode S₁) (b : ToolDispatchNode S₂)
    (c : ToolDispatchNode S₃) (d : ToolDispatchNode S₄) :
    ToolDispatchNode ((S₁ ⊕ S₂) ⊕ (S₃ ⊕ S₄)) :=
  dispatchPair (dispatchPair a b) (dispatchPair c d)

/- ## 2. Startup `NodeRuntimeCtx` Loading from `LOJITA_*` Environment -/

/-- Read `NodeRuntimeCtx` once at MCP server startup from `cwd` and `LOJITA_*` environment variables. -/
def loadNodeRuntimeCtxFree : FreeSys CoreCaps NodeRuntimeCtx := do
  let cwdRes : Ret Bytes ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFsM
  let cwd : Bytes := match cwdRes with | .ok p => p | _ => utf8Bytes "."
  let envRes : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnvM
  let env : List (Bytes × Bytes) := match envRes with | .ok xs => xs | _ => []
  let nodeDir := let d := envGetM env "LOJITA_NODE_DIR"; if d.isEmpty then cwd else d
  let ws := let w := envGetM env "LOJITA_WORKSPACE"; if w.isEmpty then cwd else w
  let sock :=
    let s := envGetM env "LOJITA_KERNEL_SOCK"
    if s.isEmpty then joinPathM ws (utf8Bytes ".lojita/kerneld.sock") else s
  let cas :=
    let c := envGetM env "LOJITA_CAS_DIR"
    if c.isEmpty then joinPathM ws (utf8Bytes ".lojita/cas") else c
  let closureHash := envGetM env "LOJITA_CLOSURE_HASH"
  let currentRole := envGetM env "LOJITA_ROLE"
  let orchBin :=
    let o := envGetM env "LOJITA_ORCH_BIN"
    if !o.isEmpty then o
    else if !closureHash.isEmpty then
      joinPathM (joinPathM (joinPathM ws (utf8Bytes ".lojita/active-closures")) closureHash)
        (utf8Bytes "bin/lojita-sys-orch")
    else
      joinPathM ws (utf8Bytes ".lojita/lojita-sys-orch")
  let asmBin :=
    let a := envGetM env "LOJITA_ASSEMBLER_BIN"
    if a.isEmpty then joinPathM ws (utf8Bytes ".lojita/lojita-assembler") else a
  return {
    nodeDir             := nodeDir
    workspaceDir        := ws
    kernelSock          := sock
    casDir              := cas
    closureTreeHash     := closureHash
    currentRole         := currentRole
    orchBinPath         := orchBin
    assemblerBinPath    := asmBin
    sessionRegistryDir  := envGetM env "LOJITA_SESSION_REGISTRY_DIR"
    taskKey             := envGetM env "LOJITA_TASK_KEY"
    checkpointSock      := envGetM env "LOJITA_CHECKPOINT_SOCK"
    checkpointReportKey := envGetM env "LOJITA_CHECKPOINT_REPORT_KEY"
    taskImage           := envGetM env "LOJITA_TASK_IMAGE"
    refOracleBin        := envGetM env "LOJITA_REF_ORACLE_BIN"
  }

/- ## 3. Per-Session `NodeRuntimeCtx` Resolution & Compact `ByteArray` Stdio MCP Loop -/

private def isSafeSessionIdChar (b : UInt8) : Bool :=
  (b >= 48 && b <= 57) || (b >= 65 && b <= 90) || (b >= 97 && b <= 122) || b == 45 || b == 95

private def isSafeSessionId (s : String) : Bool :=
  let ba := s.toUTF8
  if ba.size == 0 || ba.size > 128 then false
  else
    let rec go (i : Nat) : Bool :=
      if h : i < ba.size then
        if isSafeSessionIdChar ba[i] then go (i + 1) else false
      else true
    termination_by ba.size - i
    go 0

private def trimAsciiStrM (s : String) : String :=
  let ba := s.toUTF8
  let (l, r) := trimBoundsBA ba 0 ba.size
  baToString (ba.extract l r)

private def parseSessionKvOverlay (base : NodeRuntimeCtx) (raw : ByteArray) :
    Except String NodeRuntimeCtx :=
  let text := baToString raw
  let lines := text.splitOn "\n"
  let kv : List (String × String) :=
    lines.filterMap fun line =>
      let t := trimAsciiStrM line
      if t.isEmpty then none
      else
        match t.splitOn "=" with
        | [] => none
        | k :: rest => some (trimAsciiStrM k, String.intercalate "=" rest)
  let lookup (k : String) : Option String :=
    (kv.find? (fun p => p.1 == k)).map Prod.snd
  match lookup "NODE_DIR" with
  | none => .error "SESSION_KV_MISSING_NODE_DIR"
  | some nd =>
    if nd.isEmpty then .error "SESSION_KV_EMPTY_NODE_DIR"
    else
      .ok { base with
        nodeDir             := utf8Bytes nd
        taskKey             := match lookup "TASK_KEY" with | some v => utf8Bytes v | none => base.taskKey
        checkpointSock      := match lookup "CHECKPOINT_SOCK" with | some v => utf8Bytes v | none => base.checkpointSock
        checkpointReportKey := match lookup "CHECKPOINT_REPORT_KEY" with | some v => utf8Bytes v | none => base.checkpointReportKey
        taskImage           := match lookup "TASK_IMAGE" with | some v => utf8Bytes v | none => base.taskImage
        refOracleBin        := match lookup "REF_ORACLE_BIN" with | some v => utf8Bytes v | none => base.refOracleBin
      }

private def resolveSessionCtxMachine (baseCtx : NodeRuntimeCtx) (params : JVal) :=
  PosixMachine.doneOr (A := Except String NodeRuntimeCtx) <|
    if baseCtx.sessionRegistryDir.isEmpty then
      .inl (.ok baseCtx)
    else
      let tid? : Option String :=
        match jGet params "_meta" >>= (fun m => jGet m "threadId") with
        | some (.str s) => some s
        | _             => none
      match tid? with
      | none =>
        .inl (.error "MISSING_CODEX_SESSION_THREAD_ID: shared MCP server requires host-injected params._meta.threadId")
      | some tid =>
        if !isSafeSessionId tid then
          .inl (.error ("INVALID_CODEX_SESSION_THREAD_ID: " ++ tid))
        else
          let kvPath := joinPathM baseCtx.sessionRegistryDir (utf8Bytes (tid ++ ".kv"))
          let flags : OpenFlags := { access := .readOnly, nofollow := true, cloexec := true }
          let openAct : FreeSys CoreCaps (Ret Fd) :=
            FreeSys.call (PolyOp.acquire (.openFile none kvPath flags 0)).toSys hFsM
          .inr <|
            (PosixMachine.ofFree openAct).bind fun oRes =>
              PosixMachine.doneOr (A := Except String NodeRuntimeCtx) <|
                match oRes with
                | .ok fd =>
                  .inr <|
                    (readAllFdMachineBA hIoM fd).bind fun ba? =>
                      PosixMachine.ofFree (A := Except String NodeRuntimeCtx) do
                        let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIoM
                        match ba? with
                        | none    => return .error ("SESSION_KV_READ_FAILED: " ++ tid)
                        | some ba => return parseSessionKvOverlay baseCtx ba
                | _ =>
                  .inl (.error ("UNREGISTERED_CODEX_SESSION: " ++ tid))

private def normalizeToolsListJsonBA (toolsSchemaJson : Bytes) : ByteArray :=
  let raw := toolsSchemaJson.toByteArray
  let (l, r) := trimBoundsBA raw 0 raw.size
  if h : l < r ∧ r ≤ raw.size then
    let slice := raw.extract l r
    let b0 := raw[l]'(Nat.lt_of_lt_of_le h.1 h.2)
    if b0 == 123 then slice
    else if b0 == 91 then ("{\"tools\":".toUTF8 ++ slice).push 125
    else "{\"tools\":[]}".toUTF8
  else "{\"tools\":[]}".toUTF8

private def handleMcpRequestMachine {S : Type} (serverName : String)
    (toolsListResultJsonBA : ByteArray) (ctx : NodeRuntimeCtx)
    (dispatchFn : NodeRuntimeCtx → Bytes → JVal → PosixMachine CoreCaps S ToolOutcome)
    (payload : ByteArray) :=
  let (tl, tr) := trimBoundsBA payload 0 payload.size
  PosixMachine.doneOr (A := Option ByteArray) <|
    if tl >= tr then .inl none
    else
      match parseJsonBA (if tl == 0 && tr == payload.size then payload else payload.extract tl tr) with
      | none =>
        .inl (some (mkErrorReplyBodyBA "null".toUTF8 (-32700) "Parse error".toUTF8))
      | some j =>
        match jGet j "id" with
        | none => .inl none -- JSON-RPC notification: no reply
        | some idVal =>
          let idRaw := jIdRawBA idVal
          let method : String :=
            match jGet j "method" with
            | some (.str s) => s
            | _             => ""
          if method == "initialize" then
            let clientVer : String :=
              match jGet j "params" >>= (fun p => jGet p "protocolVersion") with
              | some (.str v) => if v.isEmpty then "2024-11-05" else v
              | _             => "2024-11-05"
            let res :=
              "{\"protocolVersion\":".toUTF8 ++ jsonQuoteStr clientVer ++
              ",\"capabilities\":{\"tools\":{}},\"serverInfo\":{\"name\":".toUTF8 ++
              jsonQuoteStr serverName ++ ",\"version\":\"1.0.0\"}}".toUTF8
            .inl (some (mkResultReplyBodyBA idRaw res))
          else if method == "ping" then
            .inl (some (mkResultReplyBodyBA idRaw "{}".toUTF8))
          else if method == "tools/list" then
            .inl (some (mkResultReplyBodyBA idRaw toolsListResultJsonBA))
          else if method == "resources/list" then
            .inl (some (mkResultReplyBodyBA idRaw "{\"resources\":[]}".toUTF8))
          else if method == "resources/templates/list" then
            .inl (some (mkResultReplyBodyBA idRaw "{\"resourceTemplates\":[]}".toUTF8))
          else if method == "prompts/list" then
            .inl (some (mkResultReplyBodyBA idRaw "{\"prompts\":[]}".toUTF8))
          else if method == "tools/call" then
            let params := (jGet j "params").getD .null
            let toolNameStr : String :=
              match jGet params "name" with
              | some (.str s) => s
              | _             => ""
            let toolName := utf8Bytes toolNameStr
            let toolArgs := (jGet params "arguments").getD (.obj [])
            .inr <|
              (resolveSessionCtxMachine ctx params).bind fun ctxRes =>
                PosixMachine.doneOr (A := Option ByteArray) <|
                  match ctxRes with
                  | .error e =>
                    .inl (some (mkToolReplyBodyBA idRaw true e.toUTF8))
                  | .ok effCtx =>
                    .inr <|
                      (dispatchFn effCtx toolName toolArgs).map fun out =>
                        some (mkToolReplyBodyBA idRaw out.isError out.toByteArray)
          else
            .inl (some (mkErrorReplyBodyBA idRaw (-32601) (("Method not found: " ++ method).toUTF8)))

/-- Run an assembled stdio MCP server parameterized by a raw tool dispatch function.
    Auto-detects and mirrors both line-delimited JSON-RPC 2.0 and `Content-Length` framing
    over contiguous `ByteArray` buffers (zero `List UInt8` wire allocations). -/
def runAssembledMcpServerFn {S : Type} (serverName : String) (toolsSchemaJson : Bytes)
    (dispatchFn : NodeRuntimeCtx → Bytes → JVal → PosixMachine CoreCaps S ToolOutcome) :=
  let listJsonBA := normalizeToolsListJsonBA toolsSchemaJson
  (PosixMachine.ofFree loadNodeRuntimeCtxFree).bind fun ctx =>
    loopMachineM RpcReadBuf.empty fun buf =>
      (readRpcFrameMachineBA hIoM 0 buf).bind fun (frame?, rest) =>
        PosixMachine.doneOr (A := RpcReadBuf ⊕ UInt32) <|
          match frame? with
          | none => .inl (.inr (0 : UInt32))
          | some (framing, payload) =>
            .inr <|
              (handleMcpRequestMachine serverName listJsonBA ctx dispatchFn payload).bind fun reply? =>
                PosixMachine.doneOr (A := RpcReadBuf ⊕ UInt32) <|
                  match reply? with
                  | none => .inl (.inl rest)
                  | some replyBody =>
                    .inr <|
                      (writeRpcFrameMachineBA hIoM 1 framing replyBody).map fun okW =>
                        if okW then Sum.inl rest else Sum.inr (0 : UInt32)

/-- Run an assembled stdio MCP server driven by a balanced binary `ToolDispatchNode` tree.
    Intended 1-line `app` entry point for every `LojitaAssembler`-generated `<Role>McpMain.lean`. -/
def runAssembledMcpServer {S : Type} (serverName : String) (toolsSchemaJson : Bytes)
    (dispatcher : ToolDispatchNode S) :=
  let fullDispatch (ctx : NodeRuntimeCtx) (name : Bytes) (args : JVal) :
      PosixMachine CoreCaps (ToolOutcome ⊕ S) ToolOutcome :=
    PosixMachine.doneOr <|
      if dispatcher.handles name then .inr (dispatcher.run ctx name args)
      else .inl (ToolOutcome.err (utf8Bytes "UNKNOWN_TOOL: " ++ name))
  runAssembledMcpServerFn serverName toolsSchemaJson fullDispatch

end LojitaSys.Chassis.McpLoop
