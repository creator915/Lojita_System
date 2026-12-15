import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Oracle.Spec
import LojitaCtx.Oracle.PosixFunctor
import Ownership.Spec
import Ownership.PosixFunctor
import LojitaSys.Closure.Spec
import LojitaSys.Closure.CodecImpl
import LojitaSys.Chassis.JsonRpc
import LojitaSys.Chassis.McpLoop
import LojitaSys.Chassis.OrchEngine
import LojitaSys.Chassis.CodexAppClient

namespace LojitaSys.Chassis.CodexAdapterMain
open LojitaCtx.Posix LojitaCtx.Oracle
open Ownership.Spec Ownership.PosixFunctor
open LojitaSys.Closure.Spec LojitaSys.Closure.CodecImpl
open LojitaSys.Chassis.JsonRpc LojitaSys.Chassis.McpLoop
open LojitaSys.Chassis.OrchEngine LojitaSys.Chassis.CodexAppClient

/- ## 1. Receipt Block Extraction (Compact `String` / `Bytes`) -/

private def extractResultBlockFromText (lastText : String) : Option (List (Bytes × Bytes)) :=
  let parts := lastText.splitOn "LOJITA_RESULT_BEGIN"
  if parts.length < 2 then none
  else
    match parts.getLast? with
    | none => none
    | some afterBegin =>
      let beforeEnd := (afterBegin.splitOn "LOJITA_RESULT_END").headD afterBegin
      some (parseKvLines (utf8Bytes beforeEnd))

private def lookupKvCI (k : String) (kvs : List (Bytes × Bytes)) : Option Bytes :=
  let ku := upperAsciiBytes (utf8Bytes k)
  (kvs.find? (fun p => upperAsciiBytes p.1 == ku)).map Prod.snd

private def lookupAllKvCI (k : String) (kvs : List (Bytes × Bytes)) : List Bytes :=
  let ku := upperAsciiBytes (utf8Bytes k)
  kvs.filterMap fun p => if upperAsciiBytes p.1 == ku && !p.2.isEmpty then some p.2 else none

/- ## 2. Node Context Prompt & Role-Deduplicated MCP Session Configuration -/

private def effectiveModelStr (env : List (Bytes × Bytes)) : String :=
  let raw := trimBytes (envGet env "LOJITA_MODEL")
  if raw.isEmpty then "gpt-6.3-astra" else bytesToString raw

private def effectiveReasoningEffortStr (env : List (Bytes × Bytes)) : String :=
  let raw := lowerAsciiBytes (trimBytes (envGet env "LOJITA_REASONING_EFFORT"))
  if raw.isEmpty || raw == utf8Bytes "ultra" then "max" else bytesToString raw

private def effectiveServiceTierStr (env : List (Bytes × Bytes)) : String :=
  let raw := lowerAsciiBytes (trimBytes (envGet env "LOJITA_SERVICE_TIER"))
  if raw.isEmpty then "default" else bytesToString raw

private def buildCombinedPromptBA (skillOpt : Option ByteArray) (promptBA : ByteArray)
    (env : List (Bytes × Bytes)) : ByteArray :=
  let pre : ByteArray :=
    match skillOpt with
    | some sk => sk ++ "\n---\n".toUTF8
    | none    => ByteArray.empty
  let envStr (k : String) : String := bytesToString (envGet env k)
  let optCtxLine (k : String) : String :=
    let v := envStr k
    if v.isEmpty then "" else "- " ++ k ++ ": " ++ v ++ "\n"
  let ctxStr : String :=
    "## Node Instance Context\n" ++
    "- LOJITA_WORKSPACE: "    ++ envStr "LOJITA_WORKSPACE"    ++ "\n" ++
    "- LOJITA_NODE_DIR: "     ++ envStr "LOJITA_NODE_DIR"     ++ "\n" ++
    "- LOJITA_CLOSURE_HASH: " ++ envStr "LOJITA_CLOSURE_HASH" ++ "\n" ++
    "- LOJITA_ROLE: "         ++ envStr "LOJITA_ROLE"         ++ "\n" ++
    "- LOJITA_BRANCH_MODE: "  ++ envStr "LOJITA_BRANCH_MODE"  ++ "\n" ++
    "- LOJITA_TASK_KEY: "     ++ envStr "LOJITA_TASK_KEY"     ++ "\n" ++
    optCtxLine "LOJITA_SPEC_FILE" ++
    optCtxLine "LOJITA_SPEC_GOAL" ++
    optCtxLine "LOJITA_WITNESS" ++
    optCtxLine "LOJITA_DEPS" ++
    optCtxLine "LOJITA_TASK_IMAGE" ++
    optCtxLine "LOJITA_REF_ORACLE_BIN" ++
    optCtxLine "LOJITA_CHECKPOINT_SOCK" ++
    "\n## Assigned Sequent Task\n"
  (pre ++ ctxStr.toUTF8) ++ promptBA

private def buildRoleSharedMcpEnv (workspace regDir kernelSock casDir orchBin asmBin
    closureHash roleId : Bytes) : List (String × Bytes) :=
  let effSock := if kernelSock.isEmpty then joinPath workspace (utf8Bytes ".lojita/kerneld.sock") else kernelSock
  let effCas  := if casDir.isEmpty then joinPath workspace (utf8Bytes ".lojita/cas") else casDir
  let effOrch := if orchBin.isEmpty then joinPath workspace (utf8Bytes ".lojita/lojita-sys-orch") else orchBin
  let effAsm  := if asmBin.isEmpty then joinPath workspace (utf8Bytes ".lojita/lojita-assembler") else asmBin
  [ ("LOJITA_WORKSPACE",            workspace),
    ("LOJITA_NODE_DIR",             workspace),
    ("LOJITA_SESSION_REGISTRY_DIR", regDir),
    ("LOJITA_KERNEL_SOCK",          effSock),
    ("LOJITA_CAS_DIR",              effCas),
    ("LOJITA_CLOSURE_HASH",         closureHash),
    ("LOJITA_ROLE",                 roleId),
    ("LOJITA_ORCH_BIN",             effOrch),
    ("LOJITA_ASSEMBLER_BIN",        effAsm) ]

private def sendErrReceipt (branchMode sessionRef msg : Bytes) :=
  let body := formatSysAdapterReceipt {
    ok := false, role := branchMode, sessionRef := sessionRef, message := msg
  }
  (writeFdMachine 3 body).bind fun () =>
    PosixMachine.ofFree (A := UInt32) do
      let _ ← FreeSys.call (PolyOp.release (.fd 3)).toSys hIo
      return 0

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
    let taskKey     := envGet env "LOJITA_TASK_KEY"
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
    let sysPrmPath  := joinPath roleDir (utf8Bytes "SYSTEM_PROMPT.md")
    let codexHome   := resolveCodexHome env
    let codexBin    := resolveCodexBin env
    let appSock     := resolveCodexAppSock workspace env
    let regDir      := resolveSessionRegistryDir workspace
    let wsCatPath   := joinPath workspace (utf8Bytes ".lojita/codex_models_clean.json")
    let tmpPrompt   := joinPath nodeDir (utf8Bytes ".node/adapter_prompt.txt")
    let jsonlPath   := joinPath nodeDir (utf8Bytes ".node/codex_events.jsonl")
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
                  (readFileBytesMachineBA promptFile).bind fun pRes =>
                    eitherMachine <|
                      match pRes with
                      | .error _ => .inl (sendErrReceipt branchMode prevSes (utf8Bytes "READ_PROMPT_FAILED"))
                      | .ok promptBA =>
                        .inr <|
                          (readFileBytesMachineBA skillPath).bind fun skRes =>
                            (readFileBytesMachineBA sysPrmPath).bind fun sysRes =>
                              let skOpt := match skRes with | .ok ba => some ba | .error _ => none
                              let sysInstructions : String :=
                                match sysRes with | .ok ba => baToString ba | .error _ => ""
                              let combinedBA := buildCombinedPromptBA skOpt promptBA env
                              (writeFileBytesMachineBA tmpPrompt combinedBA 0o644).bind fun wRes =>
                                eitherMachine <|
                                  match wRes with
                                  | .error _ =>
                                    .inl (sendErrReceipt branchMode prevSes (utf8Bytes "WRITE_COMBINED_PROMPT_FAILED"))
                                  | .ok () =>
                                    let resumeRef : String :=
                                      if mode == utf8Bytes "resume" && !prevSes.isEmpty then
                                        bytesToString prevSes
                                      else ""
                                    let sessionReq : CodexSessionReq := {
                                      workspace           := workspace
                                      nodeDir             := nodeDir
                                      codexHome           := codexHome
                                      codexBin            := codexBin
                                      appSockPath         := appSock
                                      sessionRegistryDir  := regDir
                                      cleanCatPath        := wsCatPath
                                      mcpServerKey        := "lojita_sys"
                                      mcpBin              := mcpBin
                                      mcpBaseEnv          := buildRoleSharedMcpEnv workspace regDir kernelSock casDir orchBin asmBin closureHash roleId
                                      taskKey             := taskKey
                                      checkpointSock      := ckptSock
                                      checkpointReportKey := reportKey
                                      taskImage           := taskImage
                                      refOracleBin        := refOracle
                                      baseInstructions    := sysInstructions
                                      promptText          := baToString combinedBA
                                      model               := effectiveModelStr env
                                      reasoningEffort     := effectiveReasoningEffortStr env
                                      serviceTier         := effectiveServiceTierStr env
                                      resumeSessionRef    := resumeRef
                                      eventsJsonlPath     := jsonlPath
                                      lastMsgPath         := lastMsgPath
                                      monitorParentFd?    := some 3
                                    }
                                    .inr <|
                                      (runCodexSessionTurnMachine sessionReq).bind fun turnRes =>
                                        eitherMachine <|
                                          match turnRes with
                                          | .error e => .inl (sendErrReceipt branchMode prevSes e)
                                          | .ok tr =>
                                            let effSes : Bytes :=
                                              if !tr.threadId.isEmpty then utf8Bytes tr.threadId else prevSes
                                            let recVal : SysAdapterReceipt :=
                                              match extractResultBlockFromText tr.lastAgentText with
                                              | none =>
                                                let errSuf :=
                                                  if tr.errorMsg.isEmpty then "" else ":" ++ tr.errorMsg
                                                { ok         := false
                                                  role       := branchMode
                                                  sessionRef := effSes
                                                  witness    := defWit
                                                  message    := utf8Bytes ("NO_LOJITA_RESULT_BLOCK_EXIT_" ++ toString tr.exitCode ++ errSuf) }
                                              | some kvs =>
                                                let fl0 := (lookupKvCI "FILE" kvs).getD []
                                                let st0 :=
                                                  match lookupKvCI "STATUS" kvs with
                                                  | some s => upperAsciiBytes s
                                                  | none   =>
                                                    if tr.exitCode == 0 && !fl0.isEmpty then utf8Bytes "OK"
                                                    else utf8Bytes "ERR"
                                                let isOk :=
                                                  st0 == utf8Bytes "OK" && !(tr.exitCode != 0 && fl0.isEmpty)
                                                let rl0 := (lookupKvCI "ROLE" kvs).getD branchMode
                                                let wt0 := (lookupKvCI "WITNESS" kvs).getD defWit
                                                let dps0 := lookupAllKvCI "DEP" kvs
                                                let msg0 :=
                                                  match lookupKvCI "MSG" kvs with
                                                  | some m => m
                                                  | none   =>
                                                    if isOk then [] else utf8Bytes ("CODEX_EXIT_" ++ toString tr.exitCode)
                                                { ok         := isOk
                                                  role       := rl0
                                                  sessionRef := effSes
                                                  file       := fl0
                                                  witness    := wt0
                                                  deps       := dps0
                                                  message    := msg0 }
                                            let body := formatSysAdapterReceipt recVal
                                            .inr <|
                                              (writeFdMachine 3 body).bind fun () =>
                                                PosixMachine.ofFree (A := UInt32) do
                                                  let _ ← FreeSys.call (PolyOp.release (.fd 3)).toSys hIo
                                                  return 0

end LojitaSys.Chassis.CodexAdapterMain
