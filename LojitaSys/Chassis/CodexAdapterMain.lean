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

namespace LojitaSys.Chassis.CodexAdapterMain
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Ownership.Spec Ownership.PosixFunctor
open LojitaSys.Closure.Spec LojitaSys.Closure.CodecImpl
open LojitaSys.Chassis.JsonRpc LojitaSys.Chassis.McpLoop LojitaSys.Chassis.OrchEngine

/- ## 1. Receipt Block & Codex Event Extraction -/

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

/- ## 2. Codex CLI Model Catalog Sanitization & Closure-Role Configuration -/

private def endsWithComma (l : Bytes) : Bool :=
  match (trimBytes l).reverse with
  | 44 :: _ => true
  | _ => false

private def withOptComma (s : String) (l : Bytes) : Bytes :=
  utf8Bytes (if endsWithComma l then s ++ "," else s)

private def cleanModelCatalogBytes (raw : Bytes) : Bytes :=
  let lines := splitByte 10 raw
  let rec go (rem : List Bytes) (inExpTools : Bool) (acc : List Bytes) : List Bytes :=
    match rem with
    | [] => acc.reverse
    | l :: ls =>
      if inExpTools then
        if containsSubstr (utf8Bytes "]") l then go ls false acc
        else go ls true acc
      else if containsSubstr (utf8Bytes "\"experimental_supported_tools\": [") l then
        let hasClose := containsSubstr (utf8Bytes "]") l
        go ls (!hasClose) (utf8Bytes "      \"experimental_supported_tools\": []," :: acc)
      else if containsSubstr (utf8Bytes "\"multi_agent_version\":") l then
        go ls false (withOptComma "      \"multi_agent_version\": null" l :: acc)
      else if containsSubstr (utf8Bytes "\"multi_agent_reasoning_effort\":") l then
        go ls false (withOptComma "      \"multi_agent_reasoning_effort\": null" l :: acc)
      else if containsSubstr (utf8Bytes "\"default_reasoning_level\": \"ultra\"") l then
        go ls false (withOptComma "      \"default_reasoning_level\": \"max\"" l :: acc)
      else if containsSubstr (utf8Bytes "\"default\": \"# Collaboration Mode:") l then
        go ls false (withOptComma "          \"default\": null" l :: acc)
      else if containsSubstr (utf8Bytes "\"root\": \"You are `/root`,") l then
        go ls false (withOptComma "            \"root\": null" l :: acc)
      else if containsSubstr (utf8Bytes "\"subagent\": \"You are an agent") l then
        go ls false (withOptComma "            \"subagent\": null" l :: acc)
      else if containsSubstr (utf8Bytes "\"apply_patch_tool_type\":") l then
        go ls false (withOptComma "      \"apply_patch_tool_type\": null" l :: acc)
      else if containsSubstr (utf8Bytes "\"supports_search_tool\": true") l then
        go ls false (withOptComma "      \"supports_search_tool\": false" l :: acc)
      else if containsSubstr (utf8Bytes "\"limit\": 10000") l then
        go ls false (withOptComma "        \"limit\": 200000" l :: acc)
      else
        go ls false (l :: acc)
  joinLines (go lines false [])

private def effectiveModel (env : List (Bytes × Bytes)) : Bytes :=
  let raw := trimBytes (envGet env "LOJITA_MODEL")
  if raw.isEmpty then utf8Bytes "gpt-6.2-astra" else raw

private def effectiveReasoningEffort (env : List (Bytes × Bytes)) : Bytes :=
  let raw := lowerAsciiBytes (trimBytes (envGet env "LOJITA_REASONING_EFFORT"))
  if raw.isEmpty || raw == utf8Bytes "ultra" then utf8Bytes "max" else raw

private def effectiveServiceTier (env : List (Bytes × Bytes)) : Bytes :=
  let raw := lowerAsciiBytes (trimBytes (envGet env "LOJITA_SERVICE_TIER"))
  if raw.isEmpty then utf8Bytes "default" else raw

private def resolveCodexHome (env : List (Bytes × Bytes)) : Bytes :=
  let ch := envGet env "CODEX_HOME"
  if !ch.isEmpty then ch
  else
    let hm := envGet env "HOME"
    if !hm.isEmpty then joinPath hm (utf8Bytes ".codex")
    else utf8Bytes "/root/.codex"

private def disableSystemSkillsArg (codexHome : Bytes) : Bytes :=
  let mk (name : String) : Bytes :=
    utf8Bytes "{path=\"" ++ joinPath codexHome (utf8Bytes ("skills/.system/" ++ name ++ "/SKILL.md")) ++
    utf8Bytes "\",enabled=false}"
  utf8Bytes "skills.config=[" ++
    mk "imagegen" ++ utf8Bytes "," ++
    mk "openai-docs" ++ utf8Bytes "," ++
    mk "skill-creator" ++ utf8Bytes "," ++
    mk "skill-installer" ++ utf8Bytes "]"

private def buildCombinedPrompt (skillOpt : Option Bytes) (promptBytes : Bytes)
    (env : List (Bytes × Bytes)) : Bytes :=
  let pre :=
    match skillOpt with
    | some sk => sk ++ utf8Bytes "\n---\n"
    | none    => []
  let ctx :=
    utf8Bytes "## Runtime Context (Injected by LojitaSys)\n" ++
    utf8Bytes "- LOJITA_WORKSPACE: "    ++ envGet env "LOJITA_WORKSPACE"    ++ [10] ++
    utf8Bytes "- LOJITA_NODE_DIR: "     ++ envGet env "LOJITA_NODE_DIR"     ++ [10] ++
    utf8Bytes "- LOJITA_CLOSURE_HASH: " ++ envGet env "LOJITA_CLOSURE_HASH" ++ [10] ++
    utf8Bytes "- LOJITA_ROLE: "         ++ envGet env "LOJITA_ROLE"         ++ [10] ++
    utf8Bytes "- LOJITA_BRANCH_MODE: "  ++ envGet env "LOJITA_BRANCH_MODE"  ++ [10] ++
    utf8Bytes "- LOJITA_TASK_KEY: "     ++ envGet env "LOJITA_TASK_KEY"     ++ [10] ++
    utf8Bytes "- LOJITA_SPEC_FILE: "    ++ envGet env "LOJITA_SPEC_FILE"    ++ [10] ++
    utf8Bytes "- LOJITA_SPEC_GOAL: "    ++ envGet env "LOJITA_SPEC_GOAL"    ++ [10] ++
    utf8Bytes "- LOJITA_WITNESS: "      ++ envGet env "LOJITA_WITNESS"      ++ [10] ++
    utf8Bytes "- LOJITA_DEPS: "         ++ envGet env "LOJITA_DEPS"         ++ [10] ++
    (let ck := envGet env "LOJITA_CHECKPOINT_SOCK"
     if ck.isEmpty then []
     else utf8Bytes "- LOJITA_CHECKPOINT_SOCK: " ++ ck ++ utf8Bytes " (mounted; push milestones via lojita_report_checkpoint)\n") ++
    utf8Bytes "\n## Task Prompt\n"
  pre ++ ctx ++ promptBytes

private def closureMcpConfigArgs (nodeDir workspace kernelSock casDir orchBin asmBin
    closureHash roleId roleDir codexHome reasoningEffort serviceTier cleanCatPath refOracleBin
    taskImage ckptSock reportKey : Bytes) : List Bytes :=
  let mcpBin := joinPath roleDir (utf8Bytes "mcp-server")
  let sysPromptPath := joinPath roleDir (utf8Bytes "SYSTEM_PROMPT.md")
  let effSock := if kernelSock.isEmpty then joinPath workspace (utf8Bytes ".lojita/kerneld.sock") else kernelSock
  let effCas  := if casDir.isEmpty then joinPath workspace (utf8Bytes ".lojita/cas") else casDir
  let effOrch := if orchBin.isEmpty then joinPath workspace (utf8Bytes ".lojita/lojita-sys-orch") else orchBin
  let effAsm  := if asmBin.isEmpty then joinPath workspace (utf8Bytes ".lojita/lojita-assembler") else asmBin
  let kv (k v : Bytes) : List Bytes :=
    [utf8Bytes "-c", k ++ utf8Bytes "=\"" ++ v ++ [34]]
  let kvRaw (k v : String) : List Bytes :=
    [utf8Bytes "-c", utf8Bytes (k ++ "=" ++ v)]
  let catArgs : List Bytes :=
    if cleanCatPath.isEmpty then [] else kv (utf8Bytes "model_catalog_json") cleanCatPath
  let tierArgs : List Bytes :=
    if serviceTier.isEmpty then [] else kv (utf8Bytes "service_tier") serviceTier
  let oracleArgs : List Bytes :=
    (if refOracleBin.isEmpty then [] else kv (utf8Bytes "mcp_servers.lojita_sys.env.LOJITA_REF_ORACLE_BIN") refOracleBin) ++
    (if taskImage.isEmpty then [] else kv (utf8Bytes "mcp_servers.lojita_sys.env.LOJITA_TASK_IMAGE") taskImage)
  let ckptArgs : List Bytes :=
    (if ckptSock.isEmpty then [] else kv (utf8Bytes "mcp_servers.lojita_sys.env.LOJITA_CHECKPOINT_SOCK") ckptSock) ++
    (if reportKey.isEmpty then [] else kv (utf8Bytes "mcp_servers.lojita_sys.env.LOJITA_CHECKPOINT_REPORT_KEY") reportKey)
  [utf8Bytes "--disable", utf8Bytes "shell_tool",
   utf8Bytes "--disable", utf8Bytes "unified_exec",
   utf8Bytes "--disable", utf8Bytes "multi_agent",
   utf8Bytes "--disable", utf8Bytes "multi_agent_v2",
   utf8Bytes "--disable", utf8Bytes "apps",
   utf8Bytes "--disable", utf8Bytes "plugins",
   utf8Bytes "--disable", utf8Bytes "view_image",
   utf8Bytes "--disable", utf8Bytes "sleep_tool",
   utf8Bytes "--disable", utf8Bytes "skill_search",
   utf8Bytes "--disable", utf8Bytes "browser_use",
   utf8Bytes "--disable", utf8Bytes "computer_use",
   utf8Bytes "--disable", utf8Bytes "image_generation",
   utf8Bytes "--disable", utf8Bytes "goals",
   utf8Bytes "--disable", utf8Bytes "tool_suggest",
   utf8Bytes "--disable", utf8Bytes "hooks",
   utf8Bytes "--enable",  utf8Bytes "skip_host_skill_discovery"] ++
  kv (utf8Bytes "model_reasoning_effort") reasoningEffort ++
  tierArgs ++
  kv (utf8Bytes "approval_policy") (utf8Bytes "never") ++
  kvRaw "include_permissions_instructions" "false" ++
  kvRaw "include_environment_context_time" "false" ++
  kvRaw "project_doc_max_bytes" "0" ++
  [utf8Bytes "-c", disableSystemSkillsArg codexHome] ++
  catArgs ++
  kvRaw "tool_output_token_limit" "200000" ++
  kv (utf8Bytes "model_instructions_file") sysPromptPath ++
  kv (utf8Bytes "mcp_servers.lojita_sys.command") mcpBin ++
  kvRaw "mcp_servers.lojita_sys.startup_timeout_sec" "60" ++
  kvRaw "mcp_servers.lojita_sys.tool_timeout_sec" "7200" ++
  kv (utf8Bytes "mcp_servers.lojita_sys.default_tools_approval_mode") (utf8Bytes "approve") ++
  kv (utf8Bytes "mcp_servers.lojita_sys.env.LOJITA_NODE_DIR") nodeDir ++
  kv (utf8Bytes "mcp_servers.lojita_sys.env.LOJITA_WORKSPACE") workspace ++
  kv (utf8Bytes "mcp_servers.lojita_sys.env.LOJITA_KERNEL_SOCK") effSock ++
  kv (utf8Bytes "mcp_servers.lojita_sys.env.LOJITA_CAS_DIR") effCas ++
  kv (utf8Bytes "mcp_servers.lojita_sys.env.LOJITA_CLOSURE_HASH") closureHash ++
  kv (utf8Bytes "mcp_servers.lojita_sys.env.LOJITA_ROLE") roleId ++
  kv (utf8Bytes "mcp_servers.lojita_sys.env.LOJITA_ORCH_BIN") effOrch ++
  kv (utf8Bytes "mcp_servers.lojita_sys.env.LOJITA_ASSEMBLER_BIN") effAsm ++
  oracleArgs ++
  ckptArgs

private def buildCodexArgv (nodeDir workspace kernelSock casDir orchBin asmBin
    closureHash roleId roleDir codexHome reasoningEffort serviceTier cleanCatPath refOracleBin
    taskImage ckptSock reportKey mode sessionRef model lastMsgPath : Bytes) : List Bytes :=
  let prog := utf8Bytes "codex"
  let modelArgs : List Bytes :=
    if model.isEmpty then [] else [utf8Bytes "-m", model]
  let mcpArgs := closureMcpConfigArgs nodeDir workspace kernelSock casDir orchBin asmBin
    closureHash roleId roleDir codexHome reasoningEffort serviceTier cleanCatPath refOracleBin
    taskImage ckptSock reportKey
  if mode == utf8Bytes "resume" && !sessionRef.isEmpty then
    [prog, utf8Bytes "exec", utf8Bytes "resume",
     utf8Bytes "--ignore-user-config", utf8Bytes "--ignore-rules",
     utf8Bytes "--skip-git-repo-check"] ++
    mcpArgs ++
    [utf8Bytes "--json", utf8Bytes "-o", lastMsgPath] ++
    modelArgs ++
    [sessionRef, utf8Bytes "-"]
  else
    [prog, utf8Bytes "exec",
     utf8Bytes "--ignore-user-config", utf8Bytes "--ignore-rules",
     utf8Bytes "--skip-git-repo-check",
     utf8Bytes "-C", nodeDir,
     utf8Bytes "-s", utf8Bytes "read-only"] ++
    mcpArgs ++
    [utf8Bytes "--json", utf8Bytes "-o", lastMsgPath] ++
    modelArgs ++
    [utf8Bytes "-"]

private def sendErrReceipt (branchMode sessionRef msg : Bytes) :=
  let body := formatSysAdapterReceipt {
    ok := false, role := branchMode, sessionRef := sessionRef, message := msg
  }
  (writeFdMachine 3 body).bind fun () =>
    PosixMachine.ofFree (A := UInt32) do
      let _ ← FreeSys.call (PolyOp.release (.fd 3)).toSys hIo
      return 0

private def waitCodexOrParentDeathMachine (cfd : Fd) :=
  let pollOp : SysOp := (PolyOp.await (.poll [{ fd := cfd, events := 1 }, { fd := 3, events := 1 }] none false)).toSys
  (PosixMachine.unfold (none : Option Bool) fun
    | some codexExited => .done codexExited
    | none =>
      .ask pollOp hIo fun (res : Ret (List Nat)) =>
        match res with
        | .err .EINTR => none
        | .ok (m0 :: m1 :: _) =>
          if m0 != 0 then some true
          else if m1 != 0 then some false
          else none
        | _ => some true
  ).bind fun codexExited =>
    PosixMachine.ofFree (A := Except Bytes Nat) do
      if !codexExited then
        -- Parent disconnected (`fd 3` HUP): send SIGTERM for graceful shutdown, then -SIGKILL whole pgrp (codex + mcp-server) so 0 orphans survive!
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

private def runCodexChildMachine (nodeDir promptPath jsonlPath errPath : Bytes) (argv : List Bytes) :=
  let spawnAct : FreeSys CoreCaps (Except Bytes Fd) := do
    let rFlags : OpenFlags := { access := .readOnly, cloexec := true }
    let wFlags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
    let pRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none promptPath rFlags 0)).toSys hFs
    let jRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none jsonlPath wFlags 0o644)).toSys hFs
    let eRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none errPath wFlags 0o644)).toSys hFs
    match pRes, jRes, eRes with
    | .ok pfd, .ok jfd, .ok efd =>
      let spec : SpawnSpec := {
        program         := utf8Bytes "codex"
        argv            := argv
        envOverride     := none
        cwd             := some nodeDir
        fdMap           := [(pfd, 0), (jfd, 1), (efd, 2)]
        -- Inherit adapter's process group so host -SIGKILL atomically reaps codex + MCP server!
        newProcessGroup := false
      }
      let chRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
      let _ ← FreeSys.call (PolyOp.release (.fd pfd)).toSys hIo
      let _ ← FreeSys.call (PolyOp.release (.fd jfd)).toSys hIo
      let _ ← FreeSys.call (PolyOp.release (.fd efd)).toSys hIo
      match chRes with
      | .ok cfd => return .ok cfd
      | _       => return .error (utf8Bytes "SPAWN_CODEX_FAILED")
    | rp, rj, re =>
      match rp with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
      match rj with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
      match re with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
      return .error (utf8Bytes "OPEN_CODEX_IO_FAILED")
  (PosixMachine.ofFree spawnAct).bind fun spRes =>
    PosixMachine.doneOr (A := Except Bytes Nat) <|
      match spRes with
      | .error e => .inl (.error e)
      | .ok cfd  => .inr (waitCodexOrParentDeathMachine cfd)

private def readFileHeadFree (path : Bytes) (maxBytes : Nat := 8192) : FreeSys CoreCaps Bytes := do
  let rFlags : OpenFlags := { access := .readOnly, cloexec := true }
  match ← FreeSys.call (PolyOp.acquire (.openFile none path rFlags 0)).toSys hFs with
  | .ok fd =>
    let rd : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream fd maxBytes none)).toSys hIo
    let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
    match rd with
    | .ok ba => return ba.data.toList
    | _      => return []
  | _ => return []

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
    let skillPath   := joinPath roleDir (utf8Bytes "SKILL.md")
    let codexHome   := resolveCodexHome env
    let effort      := effectiveReasoningEffort env
    let serviceTier := effectiveServiceTier env
    let rawCatPath  := joinPath codexHome (utf8Bytes "models_cache.json")
    let nodeCatPath := joinPath nodeDir (utf8Bytes ".node/codex_models_clean.json")
    let wsCatPath   := joinPath workspace (utf8Bytes ".lojita/codex_models_clean.json")
    let tmpPrompt   := joinPath nodeDir (utf8Bytes ".node/adapter_prompt.txt")
    let jsonlPath   := joinPath nodeDir (utf8Bytes ".node/codex_events.jsonl")
    let errPath     := joinPath nodeDir (utf8Bytes ".node/codex_stderr.log")
    let lastMsgPath := joinPath nodeDir (utf8Bytes ".node/codex_last_msg.txt")
    eitherMachine <|
      if promptFile.isEmpty then
        .inl (sendErrReceipt branchMode prevSes (utf8Bytes "MISSING_LOJITA_PROMPT_FILE"))
      else if closureHash.isEmpty && (envGet env "LOJITA_CLOSURE_DIR").isEmpty then
        .inl (sendErrReceipt branchMode prevSes (utf8Bytes "MISSING_LOJITA_CLOSURE_HASH"))
      else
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
                                    (readFileBytesMachine rawCatPath).bind fun catRes =>
                                      let prepCat :=
                                        eitherMachine <|
                                          match catRes with
                                          | .ok rawCat =>
                                            .inl <|
                                              (writeFileBytesMachine nodeCatPath (cleanModelCatalogBytes rawCat) 0o644).map fun wCat =>
                                                match wCat with
                                                | .ok () => nodeCatPath
                                                | .error _ => []
                                          | .error _ =>
                                            .inr <|
                                              PosixMachine.ofFree (A := Bytes) do
                                                let st : Ret Unit ←
                                                  FreeSys.call (PolyOp.getAttr (.access none wsCatPath 4 false)).toSys hFs
                                                match st with
                                                | .ok () => return wsCatPath
                                                | _      => return []
                                      prepCat.bind fun effCatPath =>
                                        let argv := buildCodexArgv nodeDir workspace kernelSock casDir orchBin asmBin
                                          closureHash roleId roleDir codexHome effort serviceTier effCatPath refOracle taskImage ckptSock reportKey mode prevSes model lastMsgPath
                                        (runCodexChildMachine nodeDir tmpPrompt jsonlPath errPath argv).bind fun runRes =>
                                          eitherMachine <|
                                            match runRes with
                                            | .error e => .inl (sendErrReceipt branchMode prevSes e)
                                            | .ok exitCode =>
                                              .inr <|
                                                (PosixMachine.ofFree (readFileHeadFree jsonlPath 8192)).bind fun jsonlBytes =>
                                                  (readFileBytesMachine lastMsgPath).bind fun mRes =>
                                                    let lastBytes  := match mRes with | .ok bs => bs | .error _ => []
                                                    let sesFromThread := extractJsonStringField jsonlBytes "thread_id"
                                                    let sesFromSes    := extractJsonStringField jsonlBytes "session_id"
                                                    let effSes :=
                                                      if !sesFromThread.isEmpty then sesFromThread
                                                      else if !sesFromSes.isEmpty then sesFromSes
                                                      else prevSes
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
                                                            if isOk then [] else utf8Bytes "CODEX_EXIT_" ++ natToBytes exitCode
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

end LojitaSys.Chassis.CodexAdapterMain
