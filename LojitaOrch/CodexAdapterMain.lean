import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.PosixFunctor
import Ownership.PosixFunctor
import LojitaOrch.Spec
import LojitaOrch.PosixFunctor

namespace LojitaOrch.CodexAdapterMain
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Ownership.PosixFunctor LojitaOrch.Spec LojitaOrch.PosixFunctor

/-
# 纯 Lean 4 冻结 IO Codex 后端适配器静态 ELF（`LojitaOrch.CodexAdapterMain`）

100% Dogfooding：零 Bash、零 Python、零 `IO.*`、零 `sorry`/`partial`/`fuel`：
1. 从 `PolyOp.getAttr .environ` 读取统一 `LOJITA_*` 契约环境变量；
2. 拼接 `SKILL.md` + 运行时上下文 + 任务提示词，写入 `<node_dir>/.node/adapter_prompt.txt`；
3. 以 `newProcessGroup := false` 派生官方 `codex exec` / `codex exec resume`（继承适配器自身进程组，
   保证宿主 `lojita-orch` 发送 `-SIGKILL` 整组强杀时 `codex` 及其所有子进程原子清零）；
4. 纯 Lean 4 扫描 JSONL 事件提取 `thread_id`/`session_id`，解析 `LOJITA_RESULT_BEGIN ... LOJITA_RESULT_END`
   结构化回执并直接写入 `fd = 3` 交给宿主 `lojita-orch` 独立验章。
-/

private def envGet (env : List (Bytes × Bytes)) (k : String) : Bytes :=
  let kb := asciiBytes k
  match env.find? (fun p => p.1 == kb) with
  | some (_, v) => v
  | none        => []

private def findSubstrAux (needle : Bytes) : Bytes → Option Bytes
  | [] => if needle.isEmpty then some [] else none
  | xs@(_ :: tl) =>
    if hasPrefix needle xs then some (xs.drop needle.length)
    else findSubstrAux needle tl

/-- 在字节流中查找所有形如 `"<key>":"<val>"`（或带空格）的字符串字段值，返回最后一个匹配。 -/
private def extractJsonStringField (raw : Bytes) (key : String) : Bytes :=
  let pat1 := asciiBytes ("\"" ++ key ++ "\":\"")
  let pat2 := asciiBytes ("\"" ++ key ++ "\": \"")
  let scanLine (acc : Bytes) (line : Bytes) : Bytes :=
    let hit? :=
      match findSubstrAux pat1 line with
      | some r => some r
      | none   => findSubstrAux pat2 line
    match hit? with
    | none => acc
    | some rest =>
      let val := rest.takeWhile (fun b => b != 34 && b != 10 && b != 13) -- '"'
      if val.isEmpty then acc else val
  (splitByte 10 raw).foldl scanLine []

/-- 查找子串最后一次出现之后剩余的字节。 -/
private def findLastSubstrAux (needle : Bytes) : Bytes → Option Bytes → Option Bytes
  | [], acc => acc
  | xs@(_ :: tl), acc =>
    if hasPrefix needle xs then
      findLastSubstrAux needle tl (some (xs.drop needle.length))
    else
      findLastSubstrAux needle tl acc

/-- 提取最后一个 `LOJITA_RESULT_BEGIN ... LOJITA_RESULT_END` 块内的键值对。 -/
private def extractResultBlock (raw : Bytes) : Option (List (Bytes × Bytes)) :=
  match findLastSubstrAux (asciiBytes "LOJITA_RESULT_BEGIN") raw none with
  | none => none
  | some afterBegin =>
    let lines := splitByte 10 afterBegin
    let endMarker := asciiBytes "LOJITA_RESULT_END"
    let rec takeUntilEnd : List Bytes → List Bytes
      | [] => []
      | l :: ls =>
        if hasPrefix endMarker (trim l) then []
        else l :: takeUntilEnd ls
    let body := joinLines (takeUntilEnd lines)
    some (parseKvLines body)

private def upperAscii (bs : Bytes) : Bytes :=
  bs.map fun b => if b >= 97 && b <= 122 then b - 32 else b

private def lookupKvCI (k : String) (kvs : List (Bytes × Bytes)) : Option Bytes :=
  let ku := upperAscii (asciiBytes k)
  (kvs.find? (fun p => upperAscii p.1 == ku)).map Prod.snd

private def lookupAllKvCI (k : String) (kvs : List (Bytes × Bytes)) : List Bytes :=
  let ku := upperAscii (asciiBytes k)
  kvs.filterMap fun p => if upperAscii p.1 == ku && !p.2.isEmpty then some p.2 else none

private def buildCombinedPrompt (skillOpt : Option Bytes) (promptBytes : Bytes)
    (env : List (Bytes × Bytes)) : Bytes :=
  let pre :=
    match skillOpt with
    | some sk => sk ++ asciiBytes "\n---\n"
    | none    => []
  let ctx :=
    asciiBytes "## Runtime Context (Injected by LojitaOrch)\n" ++
    asciiBytes "- LOJITA_WORKSPACE: "   ++ envGet env "LOJITA_WORKSPACE"   ++ [10] ++
    asciiBytes "- LOJITA_NODE_DIR: "    ++ envGet env "LOJITA_NODE_DIR"    ++ [10] ++
    asciiBytes "- LOJITA_ORCH_BIN: "    ++ envGet env "LOJITA_ORCH_BIN"    ++ [10] ++
    asciiBytes "- LOJITA_KERNEL_SOCK: " ++ envGet env "LOJITA_KERNEL_SOCK" ++ [10] ++
    asciiBytes "- LOJITA_ROLE: "        ++ envGet env "LOJITA_ROLE"        ++ [10] ++
    asciiBytes "- LOJITA_TASK_KEY: "    ++ envGet env "LOJITA_TASK_KEY"    ++ [10] ++
    asciiBytes "- LOJITA_DEPS: "        ++ envGet env "LOJITA_DEPS"        ++ [10] ++
    asciiBytes "- LOJITA_WITNESS: "     ++ envGet env "LOJITA_WITNESS"     ++ [10] ++
    asciiBytes "- LOJITA_SPEC_TYPE: "   ++ envGet env "LOJITA_SPEC_TYPE"   ++ [10] ++
    asciiBytes "\n## Task Prompt\n"
  pre ++ ctx ++ promptBytes

private def lowerAscii (bs : Bytes) : Bytes :=
  bs.map fun b => if b >= 65 && b <= 90 then b + 32 else b

private def containsSub (needle : Bytes) : Bytes → Bool
  | [] => needle.isEmpty
  | xs@(_ :: tl) => if hasPrefix needle xs then true else containsSub needle tl

private def endsWithComma (l : Bytes) : Bool :=
  match (trim l).reverse with
  | 44 :: _ => true
  | _ => false

private def withOptComma (s : String) (l : Bytes) : Bytes :=
  asciiBytes (if endsWithComma l then s ++ "," else s)

/-- 清洗 Codex `models_cache.json`：对所有模型剥离内置多 agent（`multi_agent_version` /
    `multi_agent_reasoning_effort` / `collaboration_modes.default` / `multi_agent.role.*`）、
    `experimental_supported_tools`，并将 `truncation_policy.limit` 从 10000 提升至 200000。 -/
private def cleanModelCatalogBytes (raw : Bytes) : Bytes :=
  let lines := splitByte 10 raw
  let rec go (rem : List Bytes) (inExpTools : Bool) (acc : List Bytes) : List Bytes :=
    match rem with
    | [] => acc.reverse
    | l :: ls =>
      if inExpTools then
        if containsSub (asciiBytes "]") l then
          go ls false acc
        else
          go ls true acc
      else if containsSub (asciiBytes "\"experimental_supported_tools\": [") l then
        let hasClose := containsSub (asciiBytes "]") l
        let lineOut := asciiBytes "      \"experimental_supported_tools\": [],"
        go ls (!hasClose) (lineOut :: acc)
      else if containsSub (asciiBytes "\"multi_agent_version\":") l then
        go ls false (withOptComma "      \"multi_agent_version\": null" l :: acc)
      else if containsSub (asciiBytes "\"multi_agent_reasoning_effort\":") l then
        go ls false (withOptComma "      \"multi_agent_reasoning_effort\": null" l :: acc)
      else if containsSub (asciiBytes "\"default_reasoning_level\": \"ultra\"") l then
        go ls false (withOptComma "      \"default_reasoning_level\": \"xhigh\"" l :: acc)
      else if containsSub (asciiBytes "\"default\": \"# Collaboration Mode:") l then
        go ls false (withOptComma "          \"default\": null" l :: acc)
      else if containsSub (asciiBytes "\"root\": \"You are `/root`,") l then
        go ls false (withOptComma "            \"root\": null" l :: acc)
      else if containsSub (asciiBytes "\"subagent\": \"You are an agent") l then
        go ls false (withOptComma "            \"subagent\": null" l :: acc)
      else if containsSub (asciiBytes "\"limit\": 10000") l then
        go ls false (withOptComma "        \"limit\": 200000" l :: acc)
      else
        go ls false (l :: acc)
  joinLines (go lines false [])

/-- 计算生效的推理强度：无论什么模型，一律禁止 `ultra`（`ultra` 会触发 Codex 内置自动委派）。 -/
private def effectiveReasoningEffort (env : List (Bytes × Bytes)) : Bytes :=
  let raw := lowerAscii (trim (envGet env "LOJITA_REASONING_EFFORT"))
  if raw.isEmpty || raw == asciiBytes "ultra" then asciiBytes "xhigh" else raw

private def resolveCodexHome (env : List (Bytes × Bytes)) : Bytes :=
  let ch := envGet env "CODEX_HOME"
  if !ch.isEmpty then ch
  else
    let hm := envGet env "HOME"
    if !hm.isEmpty then joinPath hm (asciiBytes ".codex")
    else asciiBytes "/root/.codex"

private def disableSystemSkillsArg (codexHome : Bytes) : Bytes :=
  let mk (name : String) : Bytes :=
    asciiBytes "{path=\"" ++ joinPath codexHome (asciiBytes ("skills/.system/" ++ name ++ "/SKILL.md")) ++
    asciiBytes "\",enabled=false}"
  asciiBytes "skills.config=[" ++
    mk "imagegen" ++ asciiBytes "," ++
    mk "openai-docs" ++ asciiBytes "," ++
    mk "skill-creator" ++ asciiBytes "," ++
    mk "skill-installer" ++ asciiBytes "]"

private def psiMcpConfigArgs (nodeDir workspace kernelSock casDir orchBin codexHome
    reasoningEffort cleanCatPath : Bytes) : List Bytes :=
  let mcpBin := joinPath workspace (asciiBytes ".lojita/lojita-mcp-psi")
  let sysPromptPath := joinPath workspace (asciiBytes "SYSTEM_PROMPT.md")
  let effSock := if kernelSock.isEmpty then joinPath workspace (asciiBytes ".lojita/kerneld.sock") else kernelSock
  let effCas  := if casDir.isEmpty then joinPath workspace (asciiBytes ".lojita/cas") else casDir
  let effOrch := if orchBin.isEmpty then joinPath workspace (asciiBytes ".lojita/lojita-orch") else orchBin
  let kv (k v : Bytes) : List Bytes :=
    [asciiBytes "-c", k ++ asciiBytes "=\"" ++ v ++ [34]]
  let kvRaw (k v : String) : List Bytes :=
    [asciiBytes "-c", asciiBytes (k ++ "=" ++ v)]
  let approve (tool : String) : List Bytes :=
    [asciiBytes "-c", asciiBytes ("mcp_servers.lojita_psi.tools." ++ tool ++ ".approval_mode=\"approve\"")]
  let catArgs : List Bytes :=
    if cleanCatPath.isEmpty then [] else kv (asciiBytes "model_catalog_json") cleanCatPath
  [asciiBytes "--disable", asciiBytes "shell_tool",
   asciiBytes "--disable", asciiBytes "unified_exec",
   asciiBytes "--disable", asciiBytes "multi_agent",
   asciiBytes "--disable", asciiBytes "multi_agent_v2",
   asciiBytes "--disable", asciiBytes "apps",
   asciiBytes "--disable", asciiBytes "plugins",
   asciiBytes "--disable", asciiBytes "view_image",
   asciiBytes "--disable", asciiBytes "sleep_tool",
   asciiBytes "--disable", asciiBytes "skill_search",
   asciiBytes "--enable",  asciiBytes "skip_host_skill_discovery"] ++
  -- Explicitly override reasoning effort (NEVER ultra, regardless of model or ~/.codex/config.toml)
  kv (asciiBytes "model_reasoning_effort") reasoningEffort ++
  -- Strip Codex built-in harness prompts: permissions, time, system skills, parent AGENTS.md
  kv (asciiBytes "approval_policy") (asciiBytes "never") ++
  kvRaw "include_permissions_instructions" "false" ++
  kvRaw "include_environment_context_time" "false" ++
  kvRaw "project_doc_max_bytes" "0" ++
  [asciiBytes "-c", disableSystemSkillsArg codexHome] ++
  -- Strip model-catalog multi_agent / collaboration prompts & raise model truncation limit to 200k tokens
  catArgs ++
  -- Raise Codex tool output truncation ceiling from 10,000 tokens to 200,000 tokens
  kvRaw "tool_output_token_limit" "200000" ++
  -- Inject full SYSTEM_PROMPT.md natively as model.base_instructions (0 bytes truncated!)
  kv (asciiBytes "model_instructions_file") sysPromptPath ++
  -- Mount pure Lean 4 Ψ MCP server with generous startup/tool timeouts (overrides 10s/60s defaults)
  kv (asciiBytes "mcp_servers.lojita_psi.command") mcpBin ++
  kvRaw "mcp_servers.lojita_psi.startup_timeout_sec" "60" ++
  kvRaw "mcp_servers.lojita_psi.tool_timeout_sec" "1800" ++
  kv (asciiBytes "mcp_servers.lojita_psi.default_tools_approval_mode") (asciiBytes "approve") ++
  kv (asciiBytes "mcp_servers.lojita_psi.env.LOJITA_NODE_DIR") nodeDir ++
  kv (asciiBytes "mcp_servers.lojita_psi.env.LOJITA_WORKSPACE") workspace ++
  kv (asciiBytes "mcp_servers.lojita_psi.env.LOJITA_KERNEL_SOCK") effSock ++
  kv (asciiBytes "mcp_servers.lojita_psi.env.LOJITA_CAS_DIR") effCas ++
  kv (asciiBytes "mcp_servers.lojita_psi.env.LOJITA_ORCH_BIN") effOrch ++
  approve "psi_ownership_run" ++
  approve "psi_run_exe" ++
  approve "psi_read_file" ++
  approve "psi_list_dir" ++
  approve "psi_search" ++
  approve "psi_write_src" ++
  approve "psi_verify" ++
  approve "psi_verify_refute" ++
  approve "psi_build_exe" ++
  approve "psi_verify_seal" ++
  approve "psi_eval_fast" ++
  approve "psi_ledger_show" ++
  approve "psi_wake" ++
  approve "psi_race"

private def buildCodexArgv (nodeDir workspace kernelSock casDir orchBin codexHome
    reasoningEffort cleanCatPath mode sessionRef model lastMsgPath : Bytes) :
    List Bytes :=
  let prog := asciiBytes "codex"
  let modelArgs : List Bytes :=
    if model.isEmpty then [] else [asciiBytes "-m", model]
  let psiArgs := psiMcpConfigArgs nodeDir workspace kernelSock casDir orchBin codexHome
    reasoningEffort cleanCatPath
  if mode == asciiBytes "resume" && !sessionRef.isEmpty then
    [prog, asciiBytes "exec", asciiBytes "resume", asciiBytes "--skip-git-repo-check"] ++
    psiArgs ++
    [asciiBytes "--json", asciiBytes "-o", lastMsgPath] ++
    modelArgs ++
    [sessionRef, asciiBytes "-"]
  else
    [prog, asciiBytes "exec", asciiBytes "--skip-git-repo-check",
     asciiBytes "-C", nodeDir,
     asciiBytes "-s", asciiBytes "read-only"] ++
    psiArgs ++
    [asciiBytes "--json", asciiBytes "-o", lastMsgPath] ++
    modelArgs ++
    [asciiBytes "-"]

private def formatReceipt (status role sessionRef file witness msg : Bytes) (deps : List Bytes) : Bytes :=
  let base :=
    asciiBytes "STATUS=" ++ status ++ [10] ++
    asciiBytes "ROLE=" ++ role ++ [10] ++
    (if sessionRef.isEmpty then [] else asciiBytes "SESSION=" ++ sessionRef ++ [10]) ++
    (if file.isEmpty then [] else asciiBytes "FILE=" ++ file ++ [10]) ++
    (if witness.isEmpty then [] else asciiBytes "WITNESS=" ++ witness ++ [10])
  let depLines := deps.foldl (fun acc d => acc ++ asciiBytes "DEP=" ++ d ++ [10]) []
  let msgLine := if msg.isEmpty then [] else asciiBytes "MSG=" ++ msg ++ [10]
  base ++ depLines ++ msgLine

private def sendErrReceipt (role sessionRef msg : Bytes) :=
  let body := formatReceipt (asciiBytes "ERR") role sessionRef [] [] msg []
  (writeFdMachine 3 body).bind fun () =>
    PosixMachine.ofFree (A := UInt32) do
      let _ ← FreeSys.call (PolyOp.release (.fd 3)).toSys hIo
      return 0

private def runCodexChildFree (nodeDir promptPath jsonlPath errPath : Bytes) (argv : List Bytes) :
    FreeSys CoreCaps (Except Bytes Nat) := do
  let rFlags : OpenFlags := { access := .readOnly, cloexec := true }
  let wFlags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
  let pRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none promptPath rFlags 0)).toSys hFs
  let jRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none jsonlPath wFlags 0o644)).toSys hFs
  let eRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none errPath wFlags 0o644)).toSys hFs
  match pRes, jRes, eRes with
  | .ok pfd, .ok jfd, .ok efd =>
    let spec : SpawnSpec := {
      program         := asciiBytes "codex"
      argv            := argv
      envOverride     := none
      cwd             := some nodeDir
      fdMap           := [(pfd, 0), (jfd, 1), (efd, 2)]
      -- 关键：不另开新进程组，确保宿主 lojita-orch 的 -SIGKILL 整组强杀原子覆盖 codex 及其子进程！
      newProcessGroup := false
    }
    let chRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
    let _ ← FreeSys.call (PolyOp.release (.fd pfd)).toSys hIo
    let _ ← FreeSys.call (PolyOp.release (.fd jfd)).toSys hIo
    let _ ← FreeSys.call (PolyOp.release (.fd efd)).toSys hIo
    match chRes with
    | .ok cfd =>
      let reapRes : Ret (Option ChildReap) ←
        FreeSys.call (PolyOp.observe (.childReap cfd false)).toSys hProc
      let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIo
      match reapRes with
      | .ok (some cr) =>
        match cr.status with
        | .exited code  => return .ok code
        | .signaled sig => return .ok (128 + sig)
      | _ => return .ok 1
    | _ => return .error (asciiBytes "SPAWN_CODEX_FAILED")
  | rp, rj, re =>
    match rp with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
    match rj with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
    match re with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
    return .error (asciiBytes "OPEN_CODEX_IO_FAILED")

def app :=
  (PosixMachine.ofFree (A := Bytes × List (Bytes × Bytes)) do
    let cwdRes : Ret Bytes ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
    let cwd : Bytes := match cwdRes with | .ok p => p | _ => asciiBytes "."
    let envRes : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
    let env : List (Bytes × Bytes) := match envRes with | .ok xs => xs | _ => []
    return (cwd, env)
  ).bind fun (cwd, env) =>
    let nodeDir    := let d := envGet env "LOJITA_NODE_DIR"; if d.isEmpty then cwd else d
    let workspace  := let w := envGet env "LOJITA_WORKSPACE"; if w.isEmpty then cwd else w
    let promptFile := envGet env "LOJITA_PROMPT_FILE"
    let mode       := let m := envGet env "LOJITA_MODE"; if m.isEmpty then asciiBytes "fresh" else m
    let defRole    := let r := envGet env "LOJITA_ROLE"; if r.isEmpty then asciiBytes "solve" else r
    let prevSes    := envGet env "LOJITA_SESSION_REF"
    let model      := envGet env "LOJITA_MODEL"
    let defWit     := envGet env "LOJITA_WITNESS"
    let kernelSock := envGet env "LOJITA_KERNEL_SOCK"
    let casDir     := envGet env "LOJITA_CAS_DIR"
    let orchBin    := envGet env "LOJITA_ORCH_BIN"
    let codexHome   := resolveCodexHome env
    let effort      := effectiveReasoningEffort env
    let rawCatPath  := joinPath codexHome (asciiBytes "models_cache.json")
    let nodeCatPath := joinPath nodeDir (asciiBytes ".node/codex_models_clean.json")
    let wsCatPath   := joinPath workspace (asciiBytes ".lojita/codex_models_clean.json")
    let skillPath   := joinPath workspace (asciiBytes "SKILL.md")
    let tmpPrompt   := joinPath nodeDir (asciiBytes ".node/adapter_prompt.txt")
    let jsonlPath   := joinPath nodeDir (asciiBytes ".node/codex_events.jsonl")
    let errPath     := joinPath nodeDir (asciiBytes ".node/codex_stderr.log")
    let lastMsgPath := joinPath nodeDir (asciiBytes ".node/codex_last_msg.txt")
    eitherMachine <|
      if promptFile.isEmpty then
        .inl (sendErrReceipt defRole prevSes (asciiBytes "MISSING_LOJITA_PROMPT_FILE"))
      else
        .inr <|
          (readFileBytesMachine promptFile).bind fun pRes =>
            eitherMachine <|
              match pRes with
              | .error _ =>
                .inl (sendErrReceipt defRole prevSes (asciiBytes "READ_PROMPT_FAILED"))
              | .ok promptBytes =>
                .inr <|
                  (readFileBytesMachine skillPath).bind fun skRes =>
                    let skOpt := match skRes with | .ok bs => some bs | .error _ => none
                    let combined := buildCombinedPrompt skOpt promptBytes env
                    (writeFileBytesMachine tmpPrompt combined 0o644).bind fun wRes =>
                      eitherMachine <|
                        match wRes with
                        | .error _ =>
                          .inl (sendErrReceipt defRole prevSes (asciiBytes "WRITE_COMBINED_PROMPT_FAILED"))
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
                                        let st : Ret Unit ← FreeSys.call (PolyOp.getAttr (.access none wsCatPath 4 false)).toSys hFs
                                        match st with
                                        | .ok () => return wsCatPath
                                        | _ => return []
                              prepCat.bind fun effCatPath =>
                                let argv := buildCodexArgv nodeDir workspace kernelSock casDir orchBin codexHome
                                  effort effCatPath mode prevSes model lastMsgPath
                                (PosixMachine.ofFree (runCodexChildFree nodeDir tmpPrompt jsonlPath errPath argv)).bind fun runRes =>
                                  eitherMachine <|
                                    match runRes with
                                    | .error e => .inl (sendErrReceipt defRole prevSes e)
                                    | .ok exitCode =>
                                      .inr <|
                                        (readFileBytesMachine jsonlPath).bind fun jRes =>
                                          (readFileBytesMachine lastMsgPath).bind fun mRes =>
                                            let jsonlBytes := match jRes with | .ok bs => bs | .error _ => []
                                            let lastBytes  := match mRes with | .ok bs => bs | .error _ => []
                                            let sesFromThread := extractJsonStringField jsonlBytes "thread_id"
                                            let sesFromSes    := extractJsonStringField jsonlBytes "session_id"
                                            let effSes :=
                                              if !sesFromThread.isEmpty then sesFromThread
                                              else if !sesFromSes.isEmpty then sesFromSes
                                              else prevSes
                                            let (st, rl, fl, wt, dps, msg) :=
                                              match extractResultBlock lastBytes with
                                              | none =>
                                                let errMsg := asciiBytes "NO_LOJITA_RESULT_BLOCK_EXIT_" ++ natBytes exitCode
                                                (asciiBytes "ERR", defRole, [], defWit, [], errMsg)
                                              | some kvs =>
                                                let fl0 := (lookupKvCI "FILE" kvs).getD []
                                                let st0 :=
                                                  match lookupKvCI "STATUS" kvs with
                                                  | some s => upperAscii s
                                                  | none   =>
                                                    if exitCode == 0 && !fl0.isEmpty then asciiBytes "OK"
                                                    else asciiBytes "ERR"
                                                let st1 :=
                                                  if exitCode != 0 && st0 == asciiBytes "OK" && fl0.isEmpty then
                                                    asciiBytes "ERR"
                                                  else st0
                                                let rl0 := (lookupKvCI "ROLE" kvs).getD defRole
                                                let wt0 := (lookupKvCI "WITNESS" kvs).getD defWit
                                                let dps0 := lookupAllKvCI "DEP" kvs
                                                let msg0 :=
                                                  match lookupKvCI "MSG" kvs with
                                                  | some m => m
                                                  | none   =>
                                                    if st1 == asciiBytes "OK" then []
                                                    else asciiBytes "CODEX_EXIT_" ++ natBytes exitCode
                                                (st1, rl0, fl0, wt0, dps0, msg0)
                                            let body := formatReceipt st rl effSes fl wt msg dps
                                            (writeFdMachine 3 body).bind fun () =>
                                              PosixMachine.ofFree (A := UInt32) do
                                                let _ ← FreeSys.call (PolyOp.release (.fd 3)).toSys hIo
                                                return 0

end LojitaOrch.CodexAdapterMain
