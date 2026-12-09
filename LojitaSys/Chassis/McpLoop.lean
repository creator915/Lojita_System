import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.Spec
import LojitaCtx.Oracle.PosixFunctor
import LojitaSys.Component.Spec
import LojitaSys.Chassis.JsonRpc

namespace LojitaSys.Chassis.McpLoop
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open LojitaSys.Component.Spec LojitaSys.Chassis.JsonRpc

private def hIoM   : .fdIoCap   ∈ CoreCaps := .head _
private def hFsM   : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hNetM  : .netCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
private def hEnvM  : .envCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
private def hProcM : .procCap   ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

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

private def resolvePinnedBin (casDir pinned : Bytes) : Bytes :=
  if hasPrefixBytes (utf8Bytes "cas:") pinned then
    joinPathM (joinPathM casDir (utf8Bytes "blob")) (pinned.drop 4)
  else
    pinned

private def spawnExternalCliFree (ctx : NodeRuntimeCtx) (prog : Bytes)
    (argv : List Bytes) (hasStdin : Bool) :
    FreeSys CoreCaps (Except Bytes (Fd × Fd × Option Fd)) := do
  let spRes ← FreeSys.call (PolyOp.acquire (.socketPair false false true)).toSys hNetM
  match spRes with
  | .err _ | .wouldBlock _ => return .error (utf8Bytes "EXT_CLI_SOCKETPAIR_FAILED")
  | .ok (parentFd, childOutFd) =>
    if hasStdin then
      let pRes ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIoM
      match pRes with
      | .err _ | .wouldBlock _ =>
        let _ ← FreeSys.call (PolyOp.release (.fd parentFd)).toSys hIoM
        let _ ← FreeSys.call (PolyOp.release (.fd childOutFd)).toSys hIoM
        return .error (utf8Bytes "EXT_CLI_PIPE_FAILED")
      | .ok (inReadFd, inWriteFd) =>
        let spec : SpawnSpec := {
          program         := prog
          argv            := argv
          envOverride     := none
          cwd             := some ctx.nodeDir
          fdMap           := [(inReadFd, 0), (childOutFd, 1), (childOutFd, 2)]
          newProcessGroup := true
        }
        let chRes ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProcM
        let _ ← FreeSys.call (PolyOp.release (.fd inReadFd)).toSys hIoM
        let _ ← FreeSys.call (PolyOp.release (.fd childOutFd)).toSys hIoM
        match chRes with
        | .ok cfd => return .ok (cfd, parentFd, some inWriteFd)
        | _ =>
          let _ ← FreeSys.call (PolyOp.release (.fd parentFd)).toSys hIoM
          let _ ← FreeSys.call (PolyOp.release (.fd inWriteFd)).toSys hIoM
          return .error (utf8Bytes "EXT_CLI_SPAWN_FAILED: " ++ prog)
    else
      let nRes ← FreeSys.call
        (PolyOp.acquire (.openFile none (utf8Bytes "/dev/null") { access := .readOnly, cloexec := true } 0)).toSys hFsM
      match nRes with
      | .err _ | .wouldBlock _ =>
        let _ ← FreeSys.call (PolyOp.release (.fd parentFd)).toSys hIoM
        let _ ← FreeSys.call (PolyOp.release (.fd childOutFd)).toSys hIoM
        return .error (utf8Bytes "EXT_CLI_OPEN_NULL_FAILED")
      | .ok nullFd =>
        let spec : SpawnSpec := {
          program         := prog
          argv            := argv
          envOverride     := none
          cwd             := some ctx.nodeDir
          fdMap           := [(nullFd, 0), (childOutFd, 1), (childOutFd, 2)]
          newProcessGroup := true
        }
        let chRes ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProcM
        let _ ← FreeSys.call (PolyOp.release (.fd nullFd)).toSys hIoM
        let _ ← FreeSys.call (PolyOp.release (.fd childOutFd)).toSys hIoM
        match chRes with
        | .ok cfd => return .ok (cfd, parentFd, none)
        | _ =>
          let _ ← FreeSys.call (PolyOp.release (.fd parentFd)).toSys hIoM
          return .error (utf8Bytes "EXT_CLI_SPAWN_FAILED: " ++ prog)

private def runExternalCliExecMachine (ctx : NodeRuntimeCtx) (prog : Bytes)
    (argv : List Bytes) (stdin? : Option Bytes) (fmt : UInt32 → Bytes → ToolOutcome) :=
  (PosixMachine.ofFree (spawnExternalCliFree ctx prog argv stdin?.isSome)).bind fun spRes =>
    PosixMachine.doneOr (A := ToolOutcome) <|
      match spRes with
      | .error e => .inl (ToolOutcome.err e)
      | .ok (cfd, parentFd, inWriteOpt) =>
        .inr <|
          (PosixMachine.doneOr (A := Unit) <|
            match inWriteOpt with
            | none => .inl ()
            | some wFd =>
              .inr <|
                (writeAll hIoM { fd := wFd, remaining := stdin?.getD [] }).bind fun _ =>
                  PosixMachine.ofFree (A := Unit) do
                    let _ ← FreeSys.call (PolyOp.release (.fd wFd)).toSys hIoM
                    return ()
          ).bind fun () =>
            (readAll hIoM { fd := parentFd }).bind fun (rRes, _) =>
              let outBytes := match rRes with | .ok bs => bs | _ => []
              PosixMachine.ofFree (A := ToolOutcome) do
                let reapRes ← FreeSys.call (PolyOp.observe (.childReap cfd false)).toSys hProcM
                let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIoM
                let _ ← FreeSys.call (PolyOp.release (.fd parentFd)).toSys hIoM
                let rc : UInt32 :=
                  match reapRes with
                  | .ok (some cr) =>
                    match cr.status with
                    | .exited c   => UInt32.ofNat c
                    | .signaled s => UInt32.ofNat (128 + s)
                  | _ => 1
                return fmt rc outBytes

private abbrev VerifySealStateM : Type :=
  Unit ⊕ UnixOracleConn ×
    (Except Bytes (KernelReply .sealValid) ⊕ IpcCallState .sealValid ⊕
      (UnixOracleConn × KernelReply .sealValid) × Unit)

private def checkExeSealM (sock : Bytes) (es : ExeSeal) :
    PosixMachine CoreCaps VerifySealStateM (Except Bytes Unit) :=
  (runOverUnixOracle hIoM hNetM sock (.verifyExeSeal es)).map fun vRes =>
    match vRes with
    | .ok (.ok true)  => Except.ok ()
    | .ok (.ok false) => Except.error (utf8Bytes "EXTERNAL_CLI_SEAL_UNVERIFIED")
    | .ok (.error e)  => Except.error (utf8Bytes "EXTERNAL_CLI_SEAL_ERR: " ++ e)
    | .error e        => Except.error (utf8Bytes "EXTERNAL_CLI_ORACLE_ERR: " ++ e)

private def runExternalCliToolMachine {Args : Type} (tool : ExternalCliToolDef Args)
    (decodeArgs : JVal → Except String Args) (ctx : NodeRuntimeCtx) (argsJson : JVal) :=
  PosixMachine.doneOr (A := ToolOutcome) <|
    match decodeArgs argsJson with
    | .error e => .inl (ToolOutcome.err (utf8Bytes ("INVALID_ARGS (" ++ tool.toolName ++ "): " ++ e)))
    | .ok a =>
      match tool.buildArgv ctx a with
      | .error e => .inl (ToolOutcome.err e)
      | .ok (argv, stdin?) =>
        let prog := resolvePinnedBin ctx.casDir tool.pinnedBin
        let effArgv := if argv.isEmpty then [prog] else argv
        .inr <|
          (PosixMachine.doneOr (A := Except Bytes Unit) <|
            match tool.expectedSeal with
            | none => .inl (Except.ok ())
            | some es => .inr (checkExeSealM ctx.kernelSock es)
          ).bind fun sealCheck =>
            PosixMachine.doneOr (A := ToolOutcome) <|
              match sealCheck with
              | .error e => .inl (ToolOutcome.err e)
              | .ok () => .inr (runExternalCliExecMachine ctx prog effArgv stdin? tool.formatOutput)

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
    nodeDir          := nodeDir
    workspaceDir     := ws
    kernelSock       := sock
    casDir           := cas
    closureTreeHash  := closureHash
    currentRole      := currentRole
    orchBinPath      := orchBin
    assemblerBinPath := asmBin
  }

/- ## 3. Generic Pluggable Stdio MCP Server Loop -/

private def normalizeToolsListJson (toolsSchemaJson : Bytes) : Bytes :=
  let t := trimBytes toolsSchemaJson
  match t.head? with
  | some 123 => t -- already `{"tools":[...]}`
  | some 91  => utf8Bytes "{\"tools\":" ++ t ++ utf8Bytes "}"
  | _        => utf8Bytes "{\"tools\":[]}"

private def handleMcpRequestMachine {S : Type} (serverName : String)
    (toolsListResultJson : Bytes) (ctx : NodeRuntimeCtx)
    (dispatchFn : NodeRuntimeCtx → Bytes → JVal → PosixMachine CoreCaps S ToolOutcome)
    (payload : Bytes) :=
  let t := trimBytes payload
  PosixMachine.doneOr (A := Option Bytes) <|
    if t.isEmpty then .inl none
    else
      match parseJson t with
      | none => .inl (some (mkErrorReplyBody (utf8Bytes "null") (-32700) (utf8Bytes "Parse error")))
      | some j =>
        match jGet j "id" with
        | none => .inl none -- JSON-RPC notification: no reply
        | some idVal =>
          let idRaw := jIdRaw idVal
          let method := match jGet j "method" with
            | some (.str s) => s
            | _             => []
          if method == utf8Bytes "initialize" then
            let clientVer :=
              match jGet j "params" >>= (fun p => jGet p "protocolVersion") with
              | some (.str v) => if v.isEmpty then utf8Bytes "2024-11-05" else v
              | _             => utf8Bytes "2024-11-05"
            let res :=
              utf8Bytes "{\"protocolVersion\":" ++ jsonStr clientVer ++
              utf8Bytes ",\"capabilities\":{\"tools\":{}},\"serverInfo\":{\"name\":" ++
              jsonStrOfString serverName ++ utf8Bytes ",\"version\":\"1.0.0\"}}"
            .inl (some (mkResultReplyBody idRaw res))
          else if method == utf8Bytes "ping" then
            .inl (some (mkResultReplyBody idRaw (utf8Bytes "{}")))
          else if method == utf8Bytes "tools/list" then
            .inl (some (mkResultReplyBody idRaw toolsListResultJson))
          else if method == utf8Bytes "resources/list" then
            .inl (some (mkResultReplyBody idRaw (utf8Bytes "{\"resources\":[]}")))
          else if method == utf8Bytes "resources/templates/list" then
            .inl (some (mkResultReplyBody idRaw (utf8Bytes "{\"resourceTemplates\":[]}")))
          else if method == utf8Bytes "prompts/list" then
            .inl (some (mkResultReplyBody idRaw (utf8Bytes "{\"prompts\":[]}")))
          else if method == utf8Bytes "tools/call" then
            let params := (jGet j "params").getD .null
            let toolName := match jGet params "name" with
              | some (.str s) => s
              | _             => []
            let toolArgs := (jGet params "arguments").getD (.obj [])
            .inr <|
              (dispatchFn ctx toolName toolArgs).map fun out =>
                some (mkToolReplyBody idRaw out.isError out.text)
          else
            .inl (some (mkErrorReplyBody idRaw (-32601) (utf8Bytes "Method not found: " ++ method)))

/-- Run an assembled stdio MCP server parameterized by a raw tool dispatch function.
    Auto-detects and mirrors both line-delimited JSON-RPC 2.0 and `Content-Length` framing. -/
def runAssembledMcpServerFn {S : Type} (serverName : String) (toolsSchemaJson : Bytes)
    (dispatchFn : NodeRuntimeCtx → Bytes → JVal → PosixMachine CoreCaps S ToolOutcome) :=
  let listJson := normalizeToolsListJson toolsSchemaJson
  (PosixMachine.ofFree loadNodeRuntimeCtxFree).bind fun ctx =>
    loopMachineM ([] : Bytes) fun buf =>
      (readRpcFrameMachine hIoM 0 buf).bind fun (frame?, rest) =>
        PosixMachine.doneOr (A := Bytes ⊕ UInt32) <|
          match frame? with
          | none => .inl (.inr (0 : UInt32))
          | some (framing, payload) =>
            .inr <|
              (handleMcpRequestMachine serverName listJson ctx dispatchFn payload).bind fun reply? =>
                PosixMachine.doneOr (A := Bytes ⊕ UInt32) <|
                  match reply? with
                  | none => .inl (.inl rest)
                  | some replyBody =>
                    .inr <|
                      (writeRpcFrameMachine hIoM 1 framing replyBody).map fun okW =>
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
