import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.Spec
import LojitaCtx.Oracle.PosixFunctor
import Ownership.Spec
import Ownership.PosixFunctor
import LojitaSys.Closure.Spec
import LojitaSys.Closure.CodecImpl
import LojitaSys.Chassis.JsonRpc
import LojitaSys.Chassis.McpLoop
import LojitaSys.Chassis.OrchEngine

namespace LojitaSys.Chassis.AgyAdapterMain
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Ownership.Spec Ownership.PosixFunctor
open LojitaSys.Closure.Spec LojitaSys.Closure.CodecImpl
open LojitaSys.Chassis.JsonRpc LojitaSys.Chassis.McpLoop LojitaSys.Chassis.OrchEngine

/- ## 1. Receipt Block & `agy --output-format stream-json` Extraction -/

private def findSubstrAux (needle : Bytes) : Bytes → Option Bytes
  | [] => if needle.isEmpty then some [] else none
  | xs@(_ :: tl) =>
    if hasPrefixBytes needle xs then some (xs.drop needle.length)
    else findSubstrAux needle tl

private def extractJsonStringField (raw : Bytes) (key : String) : Bytes :=
  let pat1 := utf8Bytes ("\"" ++ key ++ "\":\"")
  let pat2 := utf8Bytes ("\"" ++ key ++ "\": \"")
  let scanLine (acc : Bytes) (line : Bytes) : Bytes :=
    let hit? :=
      match findSubstrAux pat1 line with
      | some r => some r
      | none   => findSubstrAux pat2 line
    match hit? with
    | none => acc
    | some rest =>
      let val := rest.takeWhile (fun b => b != 34 && b != 10 && b != 13)
      if val.isEmpty then acc else val
  (splitByte 10 raw).foldl scanLine []

private def findLastSubstrAux (needle : Bytes) : Bytes → Option Bytes → Option Bytes
  | [], acc => acc
  | xs@(_ :: tl), acc =>
    if hasPrefixBytes needle xs then
      findLastSubstrAux needle tl (some (xs.drop needle.length))
    else
      findLastSubstrAux needle tl acc

private def extractResultBlock (raw : Bytes) : Option (List (Bytes × Bytes)) :=
  match findLastSubstrAux (utf8Bytes "LOJITA_RESULT_BEGIN") raw none with
  | none => none
  | some afterBegin =>
    let lines := splitByte 10 afterBegin
    let endMarker := utf8Bytes "LOJITA_RESULT_END"
    let rec takeUntilEnd : List Bytes → List Bytes
      | [] => []
      | l :: ls =>
        if hasPrefixBytes endMarker (trimBytes l) then []
        else l :: takeUntilEnd ls
    let body := joinLines (takeUntilEnd lines)
    some (parseKvLines body)

private def lookupKvCI (k : String) (kvs : List (Bytes × Bytes)) : Option Bytes :=
  let ku := upperAsciiBytes (utf8Bytes k)
  (kvs.find? (fun p => upperAsciiBytes p.1 == ku)).map Prod.snd

private def lookupAllKvCI (k : String) (kvs : List (Bytes × Bytes)) : List Bytes :=
  let ku := upperAsciiBytes (utf8Bytes k)
  kvs.filterMap fun p => if upperAsciiBytes p.1 == ku && !p.2.isEmpty then some p.2 else none

private def jStr (j : JVal) : Option Bytes :=
  match j with | .str s => some s | _ => none

/-- Extract `(conversationId, finalResponseText)` from `agy --output-format stream-json` NDJSON lines. -/
private def extractAgyResultFromTail (tailBytes : Bytes) : Bytes × Bytes :=
  let lines := (splitByte 10 tailBytes).filter fun l => !(trimBytes l).isEmpty
  -- First pass: search backwards for canonical `{"event":"result","result":{...}}`
  let rec findResult : List Bytes → Option (Bytes × Bytes)
    | [] => none
    | l :: ls =>
      match parseJson (trimBytes l) with
      | some j =>
        match jGet j "event" >>= jStr with
        | some ev =>
          if ev == utf8Bytes "result" then
            match jGet j "result" with
            | some rObj =>
              let cid := (jGet rObj "conversation_id" >>= jStr).getD []
              let resp := (jGet rObj "response" >>= jStr).getD []
              some (cid, resp)
            | none => findResult ls
          else findResult ls
        | none => findResult ls
      | none => findResult ls
  match findResult lines.reverse with
  | some p => p
  | none =>
    -- Fallback: collect text_delta chunks from stream step updates
    let (cid, revChunks) := lines.foldl (fun (cAcc, chunks) l =>
      match parseJson (trimBytes l) with
      | some j =>
        let c1 :=
          if !cAcc.isEmpty then cAcc
          else (jGet j "conversation_id" >>= jStr).getD []
        match jGet j "step_update" with
        | some su =>
          let c2 := if !c1.isEmpty then c1 else (jGet su "conversation_id" >>= jStr).getD []
          match jGet su "text_delta" >>= jStr with
          | some td => (c2, td :: chunks)
          | none    => (c2, chunks)
        | none => (c1, chunks)
      | none => (cAcc, chunks)
    ) ([], [])
    (cid, revChunks.reverse.foldl (· ++ ·) [])

/- ## 2. Antigravity (`agy`) CLI Discovery, Configuration & Node Plugin Staging -/

private def effectiveModel (env : List (Bytes × Bytes)) : Bytes :=
  let raw := trimBytes (envGet env "LOJITA_MODEL")
  if raw.isEmpty then utf8Bytes "gemini-4-neon-xhigh" else raw

private def effectiveEffort (env : List (Bytes × Bytes)) (model : Bytes) : Bytes :=
  let mLow := lowerAsciiBytes model
  let hasSuffix (suf : String) : Bool :=
    let sb := utf8Bytes suf
    mLow.length >= sb.length && mLow.drop (mLow.length - sb.length) == sb
  if hasSuffix "-low" || hasSuffix "-medium" || hasSuffix "-high" || hasSuffix "-xhigh" || hasSuffix "-max" then
    []
  else
    let raw := lowerAsciiBytes (trimBytes (envGet env "LOJITA_REASONING_EFFORT"))
    if raw == utf8Bytes "none" || raw == utf8Bytes "low" || raw == utf8Bytes "medium" ||
       raw == utf8Bytes "high" || raw == utf8Bytes "xhigh" || raw == utf8Bytes "max" then
      raw
    else
      []

private def isExecFree (p : Bytes) : FreeSys CoreCaps Bool := do
  if p.isEmpty then return false
  let r : Ret Unit ← FreeSys.call (PolyOp.getAttr (.access none p 1 false)).toSys hFs
  match r with
  | .ok () => return true
  | _      => return false

private def resolveAgyBinFree (env : List (Bytes × Bytes)) : FreeSys CoreCaps (Option Bytes) := do
  let explicit := trimBytes (envGet env "LOJITA_AGY_BIN")
  if ← isExecFree explicit then
    return some explicit
  let pathVal := envGet env "PATH"
  let pathDirs := (splitByte 58 pathVal).filter fun d => !d.isEmpty
  let homeDir := envGet env "HOME"
  let homeLocalBin :=
    if !homeDir.isEmpty then [joinPath homeDir (utf8Bytes ".local/bin")]
    else [utf8Bytes "/root/.local/bin"]
  let fallbackDirs := homeLocalBin ++ [
    utf8Bytes "/root/.local/bin",
    utf8Bytes "/usr/local/bin",
    utf8Bytes "/usr/bin",
    utf8Bytes "/bin"
  ]
  let cands := (pathDirs ++ fallbackDirs).map fun d => joinPath d (utf8Bytes "agy")
  for p in cands do
    if ← isExecFree p then
      return some p
  return none

private def resolveHookBinFree (closureDir workspace : Bytes) : FreeSys CoreCaps Bytes := do
  let closureHook := joinPath closureDir (utf8Bytes "bin/lojita-agy-node-hook")
  if ← isExecFree closureHook then
    return closureHook
  let wsHook := joinPath workspace (utf8Bytes ".lojita/lojita-agy-node-hook")
  if ← isExecFree wsHook then
    return wsHook
  return closureHook

private def buildNodeMcpConfigJson (nodeDir workspace kernelSock casDir orchBin asmBin
    closureHash roleId roleDir agyBin model effort refOracleBin taskImage ckptSock reportKey : Bytes) : Bytes :=
  let mcpBin := joinPath roleDir (utf8Bytes "mcp-server")
  let effSock := if kernelSock.isEmpty then joinPath workspace (utf8Bytes ".lojita/kerneld.sock") else kernelSock
  let effCas  := if casDir.isEmpty then joinPath workspace (utf8Bytes ".lojita/cas") else casDir
  let effOrch := if orchBin.isEmpty then joinPath workspace (utf8Bytes ".lojita/lojita-sys-orch") else orchBin
  let effAsm  := if asmBin.isEmpty then joinPath workspace (utf8Bytes ".lojita/lojita-assembler") else asmBin
  let envPairs0 : List (String × Bytes) := [
    ("LOJITA_NODE_DIR",         nodeDir),
    ("LOJITA_WORKSPACE",        workspace),
    ("LOJITA_KERNEL_SOCK",      effSock),
    ("LOJITA_CAS_DIR",          effCas),
    ("LOJITA_CLOSURE_HASH",     closureHash),
    ("LOJITA_ROLE",             roleId),
    ("LOJITA_ORCH_BIN",         effOrch),
    ("LOJITA_ASSEMBLER_BIN",    effAsm),
    ("LOJITA_BACKEND",          utf8Bytes "agy"),
    ("LOJITA_MODEL",            model),
    ("LOJITA_AGY_BIN",          agyBin)
  ]
  let optPair (k : String) (v : Bytes) : List (String × Bytes) :=
    if v.isEmpty then [] else [(k, v)]
  let envPairs :=
    envPairs0 ++
    optPair "LOJITA_REASONING_EFFORT" effort ++
    optPair "LOJITA_REF_ORACLE_BIN" refOracleBin ++
    optPair "LOJITA_TASK_IMAGE" taskImage ++
    optPair "LOJITA_CHECKPOINT_SOCK" ckptSock ++
    optPair "LOJITA_CHECKPOINT_REPORT_KEY" reportKey
  let envObj : JVal := .obj (envPairs.map fun (k, v) => (utf8Bytes k, .str v))
  let srvObj : JVal := .obj [
    (utf8Bytes "command", .str mcpBin),
    (utf8Bytes "env", envObj)
  ]
  let rootObj : JVal := .obj [
    (utf8Bytes "mcpServers", .obj [(utf8Bytes "lojita_sys", srvObj)])
  ]
  renderJVal rootObj ++ [10]

private def buildNodeHooksJson (hookBin sysPromptPath : Bytes) : Bytes :=
  let ssCmd := hookBin ++ utf8Bytes " session-start " ++ sysPromptPath
  let ptCmd := hookBin ++ utf8Bytes " pre-tool"
  let ssHandler : JVal := .obj [
    (utf8Bytes "type", .str (utf8Bytes "command")),
    (utf8Bytes "command", .str ssCmd),
    (utf8Bytes "timeout", .num (utf8Bytes "15"))
  ]
  let ptHandler : JVal := .obj [
    (utf8Bytes "type", .str (utf8Bytes "command")),
    (utf8Bytes "command", .str ptCmd),
    (utf8Bytes "timeout", .num (utf8Bytes "10"))
  ]
  let ptGroup : JVal := .obj [
    (utf8Bytes "matcher", .str (utf8Bytes "*")),
    (utf8Bytes "hooks", .arr [ptHandler])
  ]
  let hookEntry : JVal := .obj [
    (utf8Bytes "enabled", .bool true),
    (utf8Bytes "SessionStart", .arr [ssHandler]),
    (utf8Bytes "PreToolUse", .arr [ptGroup])
  ]
  renderJVal (.obj [(utf8Bytes "lojita-node-sandbox", hookEntry)]) ++ [10]

private def stageNodePluginMachine (nodeDir hookBin sysPromptPath mcpJson : Bytes) :=
  let gitDir := joinPath nodeDir (utf8Bytes ".git")
  let agentsDir := joinPath nodeDir (utf8Bytes ".agents")
  let pluginsDir := joinPath agentsDir (utf8Bytes "plugins")
  let plugDir := joinPath pluginsDir (utf8Bytes "lojita-node")
  let pluginJson := utf8Bytes "{\"name\":\"lojita-node\"}\n"
  let hooksJson := buildNodeHooksJson hookBin sysPromptPath
  (PosixMachine.ofFree (A := Unit) do
    let _ ← mkdirIfMissingFree gitDir
    let _ ← mkdirIfMissingFree agentsDir
    let _ ← mkdirIfMissingFree pluginsDir
    let _ ← mkdirIfMissingFree plugDir
    pure ()
  ).bind fun () =>
  (writeFileBytesMachine (joinPath gitDir (utf8Bytes "HEAD")) (utf8Bytes "ref: refs/heads/main\n") 0o644).bind fun _ =>
  (writeFileBytesMachine (joinPath plugDir (utf8Bytes "plugin.json")) pluginJson 0o644).bind fun r1 =>
  (writeFileBytesMachine (joinPath plugDir (utf8Bytes "mcp_config.json")) mcpJson 0o644).bind fun r2 =>
  (writeFileBytesMachine (joinPath plugDir (utf8Bytes "hooks.json")) hooksJson 0o644).map fun r3 =>
    match r1, r2, r3 with
    | .ok (), .ok (), .ok () => Except.ok ()
    | _, _, _ => Except.error (utf8Bytes "STAGE_AGY_NODE_PLUGIN_FAILED")

private def buildCombinedPrompt (skillOpt : Option Bytes) (promptBytes : Bytes)
    (env : List (Bytes × Bytes)) : Bytes :=
  let agyRouting :=
    utf8Bytes "## Antigravity CLI (`agy`) Node Tool Routing\n" ++
    utf8Bytes "- All authorized Lojita tools for this node are mounted on MCP server **`lojita-node_lojita_sys`**.\n" ++
    utf8Bytes "- Invoke mounted tools via `call_mcp_tool(ServerName=\"lojita-node_lojita_sys\", ToolName=\"<tool_name>\", Arguments={...})`.\n" ++
    utf8Bytes "- Built-in shell/file/subagent/web tools and host MCP servers (`lojita-sys_lojita_sys`) are blocked by the node sandbox hook (only `mcp/lojita-node_lojita_sys/` schema reads via `read_file`/`view_file` are allowed).\n" ++
    utf8Bytes "- Any child nodes launched under LojitaSys inherit `backend=agy` and your model automatically.\n\n"
  let pre :=
    match skillOpt with
    | some sk => sk ++ utf8Bytes "\n---\n"
    | none    => []
  let optCtxLine (k : String) : Bytes :=
    let v := envGet env k
    if v.isEmpty then [] else utf8Bytes ("- " ++ k ++ ": ") ++ v ++ [10]
  let ctx :=
    utf8Bytes "## Node Instance Context\n" ++
    utf8Bytes "- LOJITA_WORKSPACE: "    ++ envGet env "LOJITA_WORKSPACE"    ++ [10] ++
    utf8Bytes "- LOJITA_NODE_DIR: "     ++ envGet env "LOJITA_NODE_DIR"     ++ [10] ++
    utf8Bytes "- LOJITA_CLOSURE_HASH: " ++ envGet env "LOJITA_CLOSURE_HASH" ++ [10] ++
    utf8Bytes "- LOJITA_ROLE: "         ++ envGet env "LOJITA_ROLE"         ++ [10] ++
    utf8Bytes "- LOJITA_BRANCH_MODE: "  ++ envGet env "LOJITA_BRANCH_MODE"  ++ [10] ++
    utf8Bytes "- LOJITA_TASK_KEY: "     ++ envGet env "LOJITA_TASK_KEY"     ++ [10] ++
    optCtxLine "LOJITA_SPEC_FILE" ++
    optCtxLine "LOJITA_SPEC_GOAL" ++
    optCtxLine "LOJITA_WITNESS" ++
    optCtxLine "LOJITA_DEPS" ++
    optCtxLine "LOJITA_TASK_IMAGE" ++
    optCtxLine "LOJITA_REF_ORACLE_BIN" ++
    optCtxLine "LOJITA_CHECKPOINT_SOCK" ++
    utf8Bytes "\n## Assigned Sequent Task\n"
  agyRouting ++ pre ++ ctx ++ promptBytes

private def buildAgyArgv (agyBin model effort mode sessionRef promptArg : Bytes) : List Bytes :=
  let effortArgs : List Bytes :=
    if effort.isEmpty then [] else [utf8Bytes "--effort", effort]
  let base : List Bytes :=
    [agyBin, utf8Bytes "--model", model] ++
    effortArgs ++
    [utf8Bytes "--output-format", utf8Bytes "stream-json",
     utf8Bytes "--dangerously-skip-permissions",
     utf8Bytes "--disable-slash-commands",
     utf8Bytes "--print-timeout", utf8Bytes "0"]
  let resumeArgs : List Bytes :=
    if mode == utf8Bytes "resume" && !sessionRef.isEmpty then
      [utf8Bytes "--conversation", sessionRef]
    else []
  base ++ resumeArgs ++ [utf8Bytes "-p", promptArg]

/- ## 3. Process Lifecycle & Tail File Reading -/

private def sendErrReceipt (branchMode sessionRef msg : Bytes) :=
  let body := formatSysAdapterReceipt {
    ok := false, role := branchMode, sessionRef := sessionRef, message := msg
  }
  (writeFdMachine 3 body).bind fun () =>
    PosixMachine.ofFree (A := UInt32) do
      let _ ← FreeSys.call (PolyOp.release (.fd 3)).toSys hIo
      return 0

private def waitAgyOrParentDeathMachine (cfd : Fd) :=
  let pollOp : SysOp := (PolyOp.await (.poll [{ fd := cfd, events := 1 }, { fd := 3, events := 1 }] none false)).toSys
  (PosixMachine.unfold (none : Option Bool) fun
    | some agyExited => .done agyExited
    | none =>
      .ask pollOp hIo fun (res : Ret (List Nat)) =>
        match res with
        | .err .EINTR => none
        | .ok (m0 :: m1 :: _) =>
          if m0 != 0 then some true
          else if m1 != 0 then some false
          else none
        | _ => some true
  ).bind fun agyExited =>
    PosixMachine.ofFree (A := Except Bytes Nat) do
      if !agyExited then
        -- Parent disconnected (`fd 3` HUP): SIGTERM then -SIGKILL whole pgrp so 0 orphans survive!
        let _ ← FreeSys.call (PolyOp.mutate (.signalChild cfd 15 false)).toSys hProc
        let _ ← FreeSys.call (PolyOp.await (.poll [{ fd := cfd, events := 1 }] (some 400) false)).toSys hIo
        let rTry : Ret (Option ChildReap) ← FreeSys.call (PolyOp.observe (.childReap cfd true)).toSys hProc
        match rTry with
        | .ok (some _) => pure ()
        | _ =>
          let _ ← FreeSys.call (PolyOp.mutate (.signalChild cfd 9 true)).toSys hProc
          let _ ← FreeSys.call (PolyOp.observe (.childReap cfd false)).toSys hProc
          pure ()
        let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIo
        return .error (utf8Bytes "PARENT_DISCONNECTED")
      else
        let reapRes : Ret (Option ChildReap) ←
          FreeSys.call (PolyOp.observe (.childReap cfd false)).toSys hProc
        let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIo
        match reapRes with
        | .ok (some cr) =>
          match cr.status with
          | .exited code  => return .ok code
          | .signaled sig => return .ok (128 + sig)
        | _ => return .ok 1

private def runAgyChildMachine (agyBin nodeDir jsonlPath errPath : Bytes) (argv : List Bytes) :=
  let spawnAct : FreeSys CoreCaps (Except Bytes Fd) := do
    let rFlags : OpenFlags := { access := .readOnly, cloexec := true }
    let wFlags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
    let nRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none (utf8Bytes "/dev/null") rFlags 0)).toSys hFs
    let jRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none jsonlPath wFlags 0o644)).toSys hFs
    let eRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none errPath wFlags 0o644)).toSys hFs
    match nRes, jRes, eRes with
    | .ok nfd, .ok jfd, .ok efd =>
      let spec : SpawnSpec := {
        program         := agyBin
        argv            := argv
        envOverride     := none
        cwd             := some nodeDir
        fdMap           := [(nfd, 0), (jfd, 1), (efd, 2)]
        -- Inherit adapter's process group so host -SIGKILL atomically reaps agy + MCP server!
        newProcessGroup := false
      }
      let chRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
      let _ ← FreeSys.call (PolyOp.release (.fd nfd)).toSys hIo
      let _ ← FreeSys.call (PolyOp.release (.fd jfd)).toSys hIo
      let _ ← FreeSys.call (PolyOp.release (.fd efd)).toSys hIo
      match chRes with
      | .ok cfd => return .ok cfd
      | _       => return .error (utf8Bytes "SPAWN_AGY_FAILED")
    | rn, rj, re =>
      match rn with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
      match rj with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
      match re with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
      return .error (utf8Bytes "OPEN_AGY_IO_FAILED")
  (PosixMachine.ofFree spawnAct).bind fun spRes =>
    PosixMachine.doneOr (A := Except Bytes Nat) <|
      match spRes with
      | .error e => .inl (.error e)
      | .ok cfd  => .inr (waitAgyOrParentDeathMachine cfd)

private def readFileHeadFree (path : Bytes) (maxBytes : Nat := 16384) : FreeSys CoreCaps Bytes := do
  let rFlags : OpenFlags := { access := .readOnly, cloexec := true }
  match ← FreeSys.call (PolyOp.acquire (.openFile none path rFlags 0)).toSys hFs with
  | .ok fd =>
    let rd : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream fd maxBytes none)).toSys hIo
    let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
    match rd with
    | .ok ba => return ba.data.toList
    | _      => return []
  | _ => return []

private def readFileTailMachine (path : Bytes) (maxTail : Nat := 524288) :=
  (PosixMachine.ofFree (A := Option (Fd × Nat)) do
    let stRes : Ret StatObs ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none path true))).toSys hFs
    match stRes with
    | .ok st =>
      if st.size == 0 then return none
      else
        let rFlags : OpenFlags := { access := .readOnly, cloexec := true }
        match ← FreeSys.call (PolyOp.acquire (.openFile none path rFlags 0)).toSys hFs with
        | .ok fd =>
          let off := if st.size > maxTail then st.size - maxTail else 0
          return some (fd, off)
        | _ => return none
    | _ => return none
  ).bind fun optFd =>
    eitherMachine <|
      match optFd with
      | none => .inl (PosixMachine.ofFree (.pure ([] : Bytes)))
      | some (fd, startOff) =>
        .inr <|
          (PosixMachine.loop (startOff, ([] : List ByteArray)) fun (off, acc) =>
            PosixMachine.ofFree (A := (Nat × List ByteArray) ⊕ Bytes) do
              let rd : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream fd 65536 (some off))).toSys hIo
              match rd with
              | .ok ba =>
                if ba.size == 0 then
                  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
                  let joined := acc.reverse.foldl (fun xs chunk => xs ++ chunk.data.toList) []
                  return .inr joined
                else
                  return .inl (off + ba.size, ba :: acc)
              | .err .EINTR =>
                return .inl (off, acc)
              | _ =>
                let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
                let joined := acc.reverse.foldl (fun xs chunk => xs ++ chunk.data.toList) []
                return .inr joined
          )

/- ## 4. Main Adapter Entry (`app`) -/

def app :=
  (PosixMachine.ofFree (A := Bytes × List (Bytes × Bytes)) do
    let cwdRes : Ret Bytes ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
    let cwd : Bytes := match cwdRes with | .ok p => p | _ => utf8Bytes "."
    let envRes : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
    let env : List (Bytes × Bytes) := match envRes with | .ok xs => xs | _ => []
    return (cwd, env)
  ).bind fun (cwd, env) =>
    let nodeDir     := let d := envGet env "LOJITA_NODE_DIR"; if d.isEmpty then cwd else d
    let workspace   := let w := envGet env "LOJITA_WORKSPACE"; if w.isEmpty then cwd else w
    let closureHash := envGet env "LOJITA_CLOSURE_HASH"
    let closureDir  :=
      let cd := envGet env "LOJITA_CLOSURE_DIR"
      if !cd.isEmpty then cd else activeClosureDir workspace closureHash
    let roleId      := let r := envGet env "LOJITA_ROLE"; if r.isEmpty then utf8Bytes "leaf_closed" else r
    let branchMode  := let b := envGet env "LOJITA_BRANCH_MODE"; if b.isEmpty then utf8Bytes "solve" else b
    let mode        := let m := envGet env "LOJITA_MODE"; if m.isEmpty then utf8Bytes "fresh" else m
    let promptFile  := envGet env "LOJITA_PROMPT_FILE"
    let prevSes     := envGet env "LOJITA_SESSION_REF"
    let model       := effectiveModel env
    let effort      := effectiveEffort env model
    let defWit      := envGet env "LOJITA_WITNESS"
    let kernelSock  := let s := envGet env "LOJITA_KERNEL_SOCK"; if s.isEmpty then joinPath workspace (utf8Bytes ".lojita/kerneld.sock") else s
    let casDir      := let c := envGet env "LOJITA_CAS_DIR"; if c.isEmpty then joinPath workspace (utf8Bytes ".lojita/cas") else c
    let orchBin     := envGet env "LOJITA_ORCH_BIN"
    let asmBin      := envGet env "LOJITA_ASSEMBLER_BIN"
    let refOracle   := envGet env "LOJITA_REF_ORACLE_BIN"
    let taskImage   := envGet env "LOJITA_TASK_IMAGE"
    let ckptSock    := envGet env "LOJITA_CHECKPOINT_SOCK"
    let reportKey   := envGet env "LOJITA_CHECKPOINT_REPORT_KEY"
    let roleDir     := joinPath (joinPath closureDir (utf8Bytes "roles")) roleId
    let mcpBin      := joinPath roleDir (utf8Bytes "mcp-server")
    let mcpSeal     := joinPath roleDir (utf8Bytes "mcp-server.seal")
    let sysPrompt   := joinPath roleDir (utf8Bytes "SYSTEM_PROMPT.md")
    let skillPath   := joinPath roleDir (utf8Bytes "SKILL.md")
    let tmpPrompt   := joinPath nodeDir (utf8Bytes ".node/adapter_prompt.txt")
    let jsonlPath   := joinPath nodeDir (utf8Bytes ".node/agy_events.jsonl")
    let errPath     := joinPath nodeDir (utf8Bytes ".node/agy_stderr.log")
    let lastMsgPath := joinPath nodeDir (utf8Bytes ".node/agy_last_msg.txt")
    eitherMachine <|
      if promptFile.isEmpty then
        .inl (sendErrReceipt branchMode prevSes (utf8Bytes "MISSING_LOJITA_PROMPT_FILE"))
      else if closureHash.isEmpty && (envGet env "LOJITA_CLOSURE_DIR").isEmpty then
        .inl (sendErrReceipt branchMode prevSes (utf8Bytes "MISSING_LOJITA_CLOSURE_HASH"))
      else
        .inr <|
          (PosixMachine.ofFree (resolveAgyBinFree env)).bind fun agyOpt =>
            eitherMachine <|
              match agyOpt with
              | none => .inl (sendErrReceipt branchMode prevSes (utf8Bytes "AGY_CLI_NOT_FOUND"))
              | some agyBin =>
                .inr <|
                  (verifyClosureBinarySealMachine kernelSock casDir closureDir mcpBin mcpSeal).bind fun sealRes =>
                    eitherMachine <|
                      match sealRes with
                      | .error e => .inl (sendErrReceipt branchMode prevSes e)
                      | .ok _ =>
                        .inr <|
                          (readFileBytesMachine promptFile).bind fun pRes =>
                            eitherMachine <|
                              match pRes with
                              | .error _ => .inl (sendErrReceipt branchMode prevSes (utf8Bytes "READ_PROMPT_FAILED"))
                              | .ok promptBytes =>
                                .inr <|
                                  (readFileBytesMachine skillPath).bind fun skRes =>
                                    let skOpt := match skRes with | .ok bs => some bs | .error _ => none
                                    let combined := buildCombinedPrompt skOpt promptBytes env
                                    (writeFileBytesMachine tmpPrompt combined 0o644).bind fun wRes =>
                                      eitherMachine <|
                                        match wRes with
                                        | .error _ =>
                                          .inl (sendErrReceipt branchMode prevSes (utf8Bytes "WRITE_COMBINED_PROMPT_FAILED"))
                                        | .ok () =>
                                          .inr <|
                                            (PosixMachine.ofFree (resolveHookBinFree closureDir workspace)).bind fun hookBin =>
                                              let mcpJson := buildNodeMcpConfigJson nodeDir workspace kernelSock casDir orchBin asmBin
                                                closureHash roleId roleDir agyBin model effort refOracle taskImage ckptSock reportKey
                                              (stageNodePluginMachine nodeDir hookBin sysPrompt mcpJson).bind fun stgRes =>
                                                eitherMachine <|
                                                  match stgRes with
                                                  | .error e => .inl (sendErrReceipt branchMode prevSes e)
                                                  | .ok () =>
                                                    .inr <|
                                                      -- Guard single-argv MAX_ARG_STRLEN (128 KiB on Linux)
                                                      let promptArg :=
                                                        if combined.length <= 105000 then combined
                                                        else combined.take 105000
                                                      let argv := buildAgyArgv agyBin model effort mode prevSes promptArg
                                                      (runAgyChildMachine agyBin nodeDir jsonlPath errPath argv).bind fun runRes =>
                                                        eitherMachine <|
                                                          match runRes with
                                                          | .error e => .inl (sendErrReceipt branchMode prevSes e)
                                                          | .ok exitCode =>
                                                            .inr <|
                                                              (PosixMachine.ofFree (readFileHeadFree jsonlPath 16384)).bind fun headBytes =>
                                                                (readFileTailMachine jsonlPath 524288).bind fun tailBytes =>
                                                                  let (cidTail, lastBytes) := extractAgyResultFromTail tailBytes
                                                                  let cidHead := extractJsonStringField headBytes "conversation_id"
                                                                  let effSes :=
                                                                    if !cidTail.isEmpty then cidTail
                                                                    else if !cidHead.isEmpty then cidHead
                                                                    else prevSes
                                                                  (writeFileBytesMachine lastMsgPath lastBytes 0o644).bind fun _ =>
                                                                    let recVal : SysAdapterReceipt :=
                                                                      match extractResultBlock lastBytes with
                                                                      | none =>
                                                                        { ok := false
                                                                          role := branchMode
                                                                          sessionRef := effSes
                                                                          witness := defWit
                                                                          message := utf8Bytes "NO_LOJITA_RESULT_BLOCK_EXIT_" ++ natToBytes exitCode }
                                                                      | some kvs =>
                                                                        let fl0 := (lookupKvCI "FILE" kvs).getD []
                                                                        let st0 :=
                                                                          match lookupKvCI "STATUS" kvs with
                                                                          | some s => upperAsciiBytes s
                                                                          | none   =>
                                                                            if exitCode == 0 && !fl0.isEmpty then utf8Bytes "OK"
                                                                            else utf8Bytes "ERR"
                                                                        let isOk :=
                                                                          st0 == utf8Bytes "OK" && !(exitCode != 0 && fl0.isEmpty)
                                                                        let rl0 := (lookupKvCI "ROLE" kvs).getD branchMode
                                                                        let wt0 := (lookupKvCI "WITNESS" kvs).getD defWit
                                                                        let dps0 := lookupAllKvCI "DEP" kvs
                                                                        let msg0 :=
                                                                          match lookupKvCI "MSG" kvs with
                                                                          | some m => m
                                                                          | none   =>
                                                                            if isOk then [] else utf8Bytes "AGY_EXIT_" ++ natToBytes exitCode
                                                                        { ok := isOk
                                                                          role := rl0
                                                                          sessionRef := effSes
                                                                          file := fl0
                                                                          witness := wt0
                                                                          deps := dps0
                                                                          message := msg0 }
                                                                    let body := formatSysAdapterReceipt recVal
                                                                    (writeFdMachine 3 body).bind fun () =>
                                                                      PosixMachine.ofFree (A := UInt32) do
                                                                        let _ ← FreeSys.call (PolyOp.release (.fd 3)).toSys hIo
                                                                        return 0

end LojitaSys.Chassis.AgyAdapterMain
