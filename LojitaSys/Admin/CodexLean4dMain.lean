import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
import LojitaSys.Chassis.JsonRpc
import LojitaSys.Chassis.McpLoop
import LojitaSys.Chassis.OrchEngine

namespace LojitaSys.Admin.CodexLean4dMain
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Io.FsLib LojitaCtx.Oracle
open LojitaSys.Chassis.JsonRpc LojitaSys.Chassis.McpLoop LojitaSys.Chassis.OrchEngine

/-
# Temporary Outer Meta-Layer Launcher for Codex CLI (`gpt-6.3-astra`, `max`, `default`)

Launches `codex exec` with:
- `--ignore-user-config --ignore-rules` and ALL built-in shell/exec/patch tools disabled;
- `cleanModelCatalogBytes` (stripping original built-in prompts & tools);
- `model_instructions_file` set to our short clean prompt (`.lojita/lean4d-codex-prompt.md`);
- ONLY our minimal POSIX + `LojitaCtx.Oracle` + `WorldRunner` MCP server (`.lojita/lojita-lean4d-meta-mcp`);
- Model `gpt-6.3-astra`, `model_reasoning_effort="max"`, `service_tier="default"`.

Usage:
  lojita-codex-lean4d <workDir> <promptFile> [lastMsgOutFile]
-/

private def hIoC   : .fdIoCap ∈ CoreCaps := .head _
private def hFsC   : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hEnvC  : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
private def hProcC : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

private def b (s : String) : Bytes := utf8Bytes s
private def toStr (bs : Bytes) : String := String.fromUTF8Lossy bs.toByteArray

private def writeOut (s : String) :=
  (writeAll hIoC { fd := 1, remaining := b s }).map fun _ => ()

private def writeErr (s : String) :=
  (writeAll hIoC { fd := 2, remaining := b s }).map fun _ => ()

private def endsWithComma (l : Bytes) : Bool :=
  match (trimBytes l).reverse with
  | 44 :: _ => true
  | _ => false

private def withOptComma (s : String) (l : Bytes) : Bytes :=
  b (if endsWithComma l then s ++ "," else s)

private def cleanModelCatalogBytes (raw : Bytes) : Bytes :=
  let lines := splitByte 10 raw
  let rec go (rem : List Bytes) (inExpTools : Bool) (acc : List Bytes) : List Bytes :=
    match rem with
    | [] => acc.reverse
    | l :: ls =>
      if inExpTools then
        if containsSubstr (b "]") l then go ls false acc
        else go ls true acc
      else if containsSubstr (b "\"experimental_supported_tools\": [") l then
        let hasClose := containsSubstr (b "]") l
        go ls (!hasClose) (b "      \"experimental_supported_tools\": []," :: acc)
      else if containsSubstr (b "\"multi_agent_version\":") l then
        go ls false (withOptComma "      \"multi_agent_version\": null" l :: acc)
      else if containsSubstr (b "\"multi_agent_reasoning_effort\":") l then
        go ls false (withOptComma "      \"multi_agent_reasoning_effort\": null" l :: acc)
      else if containsSubstr (b "\"default_reasoning_level\": \"ultra\"") l then
        go ls false (withOptComma "      \"default_reasoning_level\": \"max\"" l :: acc)
      else if containsSubstr (b "\"default\": \"# Collaboration Mode:") l then
        go ls false (withOptComma "          \"default\": null" l :: acc)
      else if containsSubstr (b "\"root\": \"You are `/root`,") l then
        go ls false (withOptComma "            \"root\": null" l :: acc)
      else if containsSubstr (b "\"subagent\": \"You are an agent") l then
        go ls false (withOptComma "            \"subagent\": null" l :: acc)
      else if containsSubstr (b "\"apply_patch_tool_type\":") l then
        go ls false (withOptComma "      \"apply_patch_tool_type\": null" l :: acc)
      else if containsSubstr (b "\"supports_search_tool\": true") l then
        go ls false (withOptComma "      \"supports_search_tool\": false" l :: acc)
      else if containsSubstr (b "\"limit\": 10000") l then
        go ls false (withOptComma "        \"limit\": 200000" l :: acc)
      else
        go ls false (l :: acc)
  joinLines (go lines false [])

private def resolveCodexHome (env : List (Bytes × Bytes)) : Bytes :=
  let ch := envGet env "CODEX_HOME"
  if !ch.isEmpty then ch
  else
    let hm := envGet env "HOME"
    if !hm.isEmpty then joinPath hm (b ".codex")
    else b "/root/.codex"

private def disableSystemSkillsArg (codexHome : Bytes) : Bytes :=
  let mk (name : String) : Bytes :=
    b "{path=\"" ++ joinPath codexHome (b ("skills/.system/" ++ name ++ "/SKILL.md")) ++
    b "\",enabled=false}"
  b "skills.config=[" ++
    mk "imagegen" ++ b "," ++
    mk "openai-docs" ++ b "," ++
    mk "skill-creator" ++ b "," ++
    mk "skill-installer" ++ b "]"

private def buildCodexArgv (workDir workspace kernelSock casDir mcpBin sysPromptPath
    codexHome cleanCatPath lastMsgPath model effort tier : Bytes) : List Bytes :=
  let kv (k v : Bytes) : List Bytes := [b "-c", k ++ b "=\"" ++ v ++ [34]]
  let kvRaw (k v : String) : List Bytes := [b "-c", b (k ++ "=" ++ v)]
  let catArgs := if cleanCatPath.isEmpty then [] else kv (b "model_catalog_json") cleanCatPath
  [ b "codex", b "exec",
    b "--ignore-user-config", b "--ignore-rules", b "--skip-git-repo-check",
    b "-C", workDir, b "-s", b "read-only",
    b "--disable", b "shell_tool",
    b "--disable", b "unified_exec",
    b "--disable", b "multi_agent",
    b "--disable", b "multi_agent_v2",
    b "--disable", b "apps",
    b "--disable", b "plugins",
    b "--disable", b "view_image",
    b "--disable", b "sleep_tool",
    b "--disable", b "skill_search",
    b "--disable", b "browser_use",
    b "--disable", b "computer_use",
    b "--disable", b "image_generation",
    b "--disable", b "goals",
    b "--disable", b "tool_suggest",
    b "--disable", b "hooks",
    b "--enable",  b "skip_host_skill_discovery" ] ++
  kv (b "model_reasoning_effort") effort ++
  kv (b "service_tier") tier ++
  kv (b "approval_policy") (b "never") ++
  kvRaw "include_permissions_instructions" "false" ++
  kvRaw "include_environment_context_time" "false" ++
  kvRaw "project_doc_max_bytes" "0" ++
  [b "-c", disableSystemSkillsArg codexHome] ++
  catArgs ++
  kvRaw "tool_output_token_limit" "200000" ++
  kv (b "model_instructions_file") sysPromptPath ++
  kv (b "mcp_servers.lojita_lean4d.command") mcpBin ++
  kvRaw "mcp_servers.lojita_lean4d.startup_timeout_sec" "60" ++
  kvRaw "mcp_servers.lojita_lean4d.tool_timeout_sec" "600" ++
  kv (b "mcp_servers.lojita_lean4d.default_tools_approval_mode") (b "approve") ++
  kv (b "mcp_servers.lojita_lean4d.env.LOJITA_NODE_DIR") workDir ++
  kv (b "mcp_servers.lojita_lean4d.env.LOJITA_WORKSPACE") workspace ++
  kv (b "mcp_servers.lojita_lean4d.env.LOJITA_KERNEL_SOCK") kernelSock ++
  kv (b "mcp_servers.lojita_lean4d.env.LOJITA_CAS_DIR") casDir ++
  [ b "--json", b "-o", lastMsgPath, b "-m", model, b "-" ]

private def runCodexSyncFree (workDir promptPath jsonlPath errPath : Bytes) (argv : List Bytes) :
    FreeSys CoreCaps (Except String UInt32) := do
  let rFlags : OpenFlags := { access := .readOnly, cloexec := true }
  let wFlags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
  let pRes ← FreeSys.call (PolyOp.acquire (.openFile none promptPath rFlags 0)).toSys hFsC
  let jRes ← FreeSys.call (PolyOp.acquire (.openFile none jsonlPath wFlags 0o644)).toSys hFsC
  let eRes ← FreeSys.call (PolyOp.acquire (.openFile none errPath wFlags 0o644)).toSys hFsC
  match pRes, jRes, eRes with
  | .ok pfd, .ok jfd, .ok efd =>
    let spec : SpawnSpec := {
      program         := b "codex"
      argv            := argv
      envOverride     := none
      cwd             := some workDir
      fdMap           := [(pfd, 0), (jfd, 1), (efd, 2)]
      newProcessGroup := false
    }
    let chRes ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProcC
    let _ ← FreeSys.call (PolyOp.release (.fd pfd)).toSys hIoC
    let _ ← FreeSys.call (PolyOp.release (.fd jfd)).toSys hIoC
    let _ ← FreeSys.call (PolyOp.release (.fd efd)).toSys hIoC
    match chRes with
    | .ok cfd =>
      let reap ← FreeSys.call (PolyOp.observe (.childReap cfd false)).toSys hProcC
      let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIoC
      match reap with
      | .ok (some cr) =>
        match cr.status with
        | .exited rc   => return .ok (UInt32.ofNat rc)
        | .signaled sg => return .ok (UInt32.ofNat (128 + sg))
      | _ => return .ok 1
    | _ => return .error "SPAWN_CODEX_FAILED"
  | rp, rj, re =>
    match rp with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIoC; pure () | _ => pure ()
    match rj with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIoC; pure () | _ => pure ()
    match re with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIoC; pure () | _ => pure ()
    return .error "OPEN_CODEX_IO_FAILED"

def app :=
  (PosixMachine.ofFree (A := List Bytes × Bytes × List (Bytes × Bytes)) do
    let args : List Bytes := match ← FreeSys.call (PolyOp.getAttr .args).toSys hEnvC with | .ok xs => xs | _ => []
    let cwd : Bytes := match ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFsC with | .ok p => p | _ => b "."
    let env : List (Bytes × Bytes) := match ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnvC with | .ok xs => xs | _ => []
    return (args, cwd, env)
  ).bind fun (args, cwd, env) =>
    eitherMachine <|
      match args with
      | workDir :: promptFile :: rest =>
        let workspace :=
          let w := envGet env "LOJITA_WORKSPACE"
          if w.isEmpty then cwd else w
        let kernelSock :=
          let s := envGet env "LOJITA_KERNEL_SOCK"
          if s.isEmpty then joinPath workspace (b ".lojita/lean4d.sock") else s
        let casDir :=
          let c := envGet env "LOJITA_CAS_DIR"
          if c.isEmpty then joinPath workspace (b ".lojita/cas") else c
        let mcpBin :=
          let m := envGet env "LOJITA_META_MCP_BIN"
          if m.isEmpty then joinPath workspace (b ".lojita/lojita-lean4d-meta-mcp") else m
        let sysPrompt :=
          let sp := envGet env "LOJITA_CODEX_SYS_PROMPT"
          if sp.isEmpty then joinPath workspace (b ".lojita/lean4d-codex-prompt.md") else sp
        let model :=
          let m := envGet env "LOJITA_MODEL"
          if m.isEmpty then b "gpt-6.3-astra" else m
        let effort :=
          let e := envGet env "LOJITA_REASONING_EFFORT"
          if e.isEmpty then b "max" else e
        let tier :=
          let t := envGet env "LOJITA_SERVICE_TIER"
          if t.isEmpty then b "default" else t
        let lastMsgPath := rest[0]?.getD (joinPath workDir (b ".codex_last_msg.txt"))
        let jsonlPath := joinPath workDir (b ".codex_events.jsonl")
        let errPath := joinPath workDir (b ".codex_stderr.log")
        let cleanCatPath := joinPath workspace (b ".lojita/codex_lean4d_models_clean.json")
        let codexHome := resolveCodexHome env
        let rawCatPath := joinPath codexHome (b "models_cache.json")
        .inl <|
          (readFileAll hIoC hFsC rawCatPath).bind fun catRes =>
            let prepCat :=
              PosixMachine.doneOr (A := Bytes) <|
                match catRes with
                | .ok rawCat =>
                  .inr <|
                    (writeFileTrunc hIoC hFsC cleanCatPath (cleanModelCatalogBytes rawCat) 0o644).map fun
                      | .ok () => cleanCatPath
                      | _      => []
                | _ => .inl []
            prepCat.bind fun effCat =>
              let argv := buildCodexArgv workDir workspace kernelSock casDir mcpBin sysPrompt
                codexHome effCat lastMsgPath model effort tier
              (PosixMachine.ofFree (runCodexSyncFree workDir promptFile jsonlPath errPath argv)).bind fun runRes =>
                match runRes with
                | .error e => (writeErr s!"ERR_CODEX_LAUNCH: {e}\n").map fun () => (1 : UInt32)
                | .ok rc =>
                  (writeOut s!"CODEX_DONE exit={rc} last_msg={toStr lastMsgPath} events={toStr jsonlPath} stderr={toStr errPath}\n").map fun () => rc
      | _ =>
        .inr ((writeErr "Usage: lojita-codex-lean4d <workDir> <promptFile> [lastMsgOutFile]\n").map fun () => (2 : UInt32))

end LojitaSys.Admin.CodexLean4dMain
