import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Oracle.PosixFunctor
import LojitaSys.Chassis.JsonRpc
import LojitaSys.Chassis.McpLoop
import LojitaSys.Chassis.OrchEngine
import LojitaSys.Chassis.CodexAppClient

namespace LojitaSys.Admin.CodexLean4dMain
open LojitaCtx.Posix LojitaCtx.Oracle
open LojitaSys.Chassis.JsonRpc LojitaSys.Chassis.McpLoop
open LojitaSys.Chassis.OrchEngine LojitaSys.Chassis.CodexAppClient

/-
# Outer Meta-Layer Launcher for Codex CLI over Singleton `codex app-server`

Executes a turn as an isolated `threadId` session on the workspace's single shared
`codex app-server` instance (`resolveCodexAppSock workspace env`), mounting
`.lojita/lojita-lean4d-meta-mcp` with per-session `NodeRuntimeCtx` (`workDir`).

Usage:
  lojita-codex-lean4d <workDir> <promptFile> [lastMsgOutFile]
-/

private def hIoC  : .fdIoCap   ∈ CoreCaps := .head _
private def hFsC  : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hEnvC : .envCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

private def b (s : String) : Bytes := utf8Bytes s
private def toStr (bs : Bytes) : String := bytesToString bs

private def writeOut (s : String) :=
  (writeByteArrayMachine hIoC 1 s.toUTF8).map fun _ => ()

private def writeErr (s : String) :=
  (writeByteArrayMachine hIoC 2 s.toUTF8).map fun _ => ()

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
        let sysPromptPath :=
          let sp := envGet env "LOJITA_CODEX_SYS_PROMPT"
          if sp.isEmpty then joinPath workspace (b ".lojita/lean4d-codex-prompt.md") else sp
        let modelStr :=
          let m := trimBytes (envGet env "LOJITA_MODEL")
          if m.isEmpty then "gpt-6.3-astra" else toStr m
        let effortStr :=
          let e := lowerAsciiBytes (trimBytes (envGet env "LOJITA_REASONING_EFFORT"))
          if e.isEmpty || e == b "ultra" then "max" else toStr e
        let tierStr :=
          let t := lowerAsciiBytes (trimBytes (envGet env "LOJITA_SERVICE_TIER"))
          if t.isEmpty then "default" else toStr t
        let resumeStr := toStr (trimBytes (envGet env "LOJITA_SESSION_REF"))
        let lastMsgPath := rest[0]?.getD (joinPath workDir (b ".codex_last_msg.txt"))
        let jsonlPath := joinPath workDir (b ".codex_events.jsonl")
        let cleanCatPath := joinPath workspace (b ".lojita/codex_models_clean.json")
        let codexHome := resolveCodexHome env
        let codexBin := resolveCodexBin env
        let appSock := resolveCodexAppSock workspace env
        let regDir := resolveSessionRegistryDir workspace
        .inl <|
          (readFileBytesMachineBA promptFile).bind fun pRes =>
            eitherMachine <|
              match pRes with
              | .error _ =>
                .inl ((writeErr s!"ERR_CODEX_READ_PROMPT: {toStr promptFile}\n").map fun () => (1 : UInt32))
              | .ok promptBA =>
                .inr <|
                  (readFileBytesMachineBA sysPromptPath).bind fun spRes =>
                    let sysStr := match spRes with | .ok ba => baToString ba | .error _ => ""
                    let baseEnv : List (String × Bytes) := [
                      ("LOJITA_WORKSPACE",            workspace),
                      ("LOJITA_NODE_DIR",             workspace),
                      ("LOJITA_SESSION_REGISTRY_DIR", regDir),
                      ("LOJITA_KERNEL_SOCK",          kernelSock),
                      ("LOJITA_CAS_DIR",              casDir)
                    ]
                    let req : CodexSessionReq := {
                      workspace          := workspace
                      nodeDir            := workDir
                      codexHome          := codexHome
                      codexBin           := codexBin
                      appSockPath        := appSock
                      sessionRegistryDir := regDir
                      cleanCatPath       := cleanCatPath
                      mcpServerKey       := "lojita_lean4d"
                      mcpBin             := mcpBin
                      mcpBaseEnv         := baseEnv
                      baseInstructions   := sysStr
                      promptText         := baToString promptBA
                      model              := modelStr
                      reasoningEffort    := effortStr
                      serviceTier        := tierStr
                      resumeSessionRef   := resumeStr
                      eventsJsonlPath    := jsonlPath
                      lastMsgPath        := lastMsgPath
                      monitorParentFd?   := none
                    }
                    (runCodexSessionTurnMachine req).bind fun runRes =>
                      eitherMachine <|
                        match runRes with
                        | .error e =>
                          .inl ((writeErr s!"ERR_CODEX_LAUNCH: {toStr e}\n").map fun () => (1 : UInt32))
                        | .ok tr =>
                          let rc := UInt32.ofNat tr.exitCode
                          .inr ((writeOut s!"CODEX_DONE exit={rc} thread={tr.threadId} last_msg={toStr lastMsgPath} events={toStr jsonlPath}\n").map fun () => rc)
      | _ =>
        .inr ((writeErr "Usage: lojita-codex-lean4d <workDir> <promptFile> [lastMsgOutFile]\n").map fun () => (2 : UInt32))

end LojitaSys.Admin.CodexLean4dMain
