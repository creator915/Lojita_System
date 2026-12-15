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
import LojitaSys.Chassis.CheckpointServer
import LojitaSys.Chassis.McpLoop
import LojitaSys.Chassis.OrchEngine

namespace LojitaSys.Chassis.MockAdapterMain
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Ownership.Spec Ownership.PosixFunctor
open LojitaSys.Closure.Spec LojitaSys.Closure.CodecImpl
open LojitaSys.Chassis.JsonRpc LojitaSys.Chassis.CheckpointServer
open LojitaSys.Chassis.McpLoop LojitaSys.Chassis.OrchEngine

/- ## 1. Declarative Scenario Directives & Parser -/

inductive MockDirective where
  | sleepMs           (ms : Nat)
  | checkpoint        (msg : Bytes)
  | mcpToolsList
  | mcpCall           (toolName : Bytes) (argsJson : Bytes)
  | mcpWriteSrc       (relPath : Bytes) (content : Bytes)
  | mcpWorkbenchRun   (code : Bytes)
  | expectTool        (toolName : Bytes)
  | forbidTool        (toolName : Bytes)
  | expectSubstr      (needle : Bytes)
  | forbidSubstr      (needle : Bytes)
  | expectError       (expected : Bool)
  | captureKv         (varName : Bytes) (prefixStr : Bytes)
  | writeFile         (relPath : Bytes) (content : Bytes)
  | setResultStatus   (ok : Bool)
  | setResultRole     (role : Bytes)
  | setResultFile     (file : Bytes)
  | setResultWitness  (witness : Bytes)
  | addResultDep      (dep : Bytes)
  | setResultSession  (ses : Bytes)
  | setResultMsg      (msg : Bytes)
  deriving Inhabited

private def takeHeredocM (endMarker : Bytes) : List Bytes → List Bytes → Option (Bytes × List Bytes)
  | [], _ => none
  | l :: ls', body =>
    if trimBytes l == endMarker then
      let content := joinLines body.reverse ++ (if body.isEmpty then [] else [10])
      some (content, ls')
    else
      takeHeredocM endMarker ls' (l :: body)

private theorem takeHeredocM_snd_lt (endMarker : Bytes) :
    ∀ (ls body : List Bytes) (c : Bytes) (after : List Bytes),
      takeHeredocM endMarker ls body = some (c, after) → after.length < ls.length
  | [], _, _, _, h => by simp [takeHeredocM] at h
  | l :: ls', body, c, after, h => by
    simp only [takeHeredocM] at h
    split at h
    · cases h; simp
    · have hlt := takeHeredocM_snd_lt endMarker ls' (l :: body) c after h
      simp only [List.length_cons]
      omega

private def splitCmdArg (line : Bytes) : Bytes × Bytes :=
  match splitFirstByte 32 line with
  | some (k, rest) => (trimBytes k, trimBytes rest)
  | none =>
    match splitFirstByte 61 line with
    | some (k, rest) => (trimBytes k, trimBytes rest)
    | none => (trimBytes line, [])

private def splitTwoWords (bs : Bytes) : Option (Bytes × Bytes) :=
  match splitFirstByte 32 (trimBytes bs) with
  | some (w1, rest) =>
    let r := trimBytes rest
    if w1.isEmpty || r.isEmpty then none else some (w1, r)
  | none => none

private def parseSimpleDirective (cmd arg : Bytes) : Except Bytes (Option MockDirective) :=
  if cmd == utf8Bytes "SLEEP_MS" then
    match JsonRpc.parseNatBytes arg with
    | some ms => .ok (some (.sleepMs ms))
    | none    => .error (utf8Bytes "BAD_SLEEP_MS: " ++ arg)
  else if cmd == utf8Bytes "CHECKPOINT" then
    .ok (some (.checkpoint arg))
  else if cmd == utf8Bytes "MCP_TOOLS_LIST" then
    .ok (some .mcpToolsList)
  else if cmd == utf8Bytes "MCP_CALL" then
    match splitTwoWords arg with
    | some (tn, js) => .ok (some (.mcpCall tn js))
    | none          => .ok (some (.mcpCall arg (utf8Bytes "{}")))
  else if cmd == utf8Bytes "EXPECT_TOOL" then
    .ok (some (.expectTool arg))
  else if cmd == utf8Bytes "FORBID_TOOL" then
    .ok (some (.forbidTool arg))
  else if cmd == utf8Bytes "EXPECT_SUBSTR" then
    .ok (some (.expectSubstr arg))
  else if cmd == utf8Bytes "FORBID_SUBSTR" then
    .ok (some (.forbidSubstr arg))
  else if cmd == utf8Bytes "EXPECT_ERROR" then
    .ok (some (.expectError (arg == utf8Bytes "true")))
  else if cmd == utf8Bytes "CAPTURE_KV" then
    match splitTwoWords arg with
    | some (vn, pre) => .ok (some (.captureKv vn pre))
    | none => .error (utf8Bytes "SYNTAX_ERROR: CAPTURE_KV <var> <prefix>")
  else if cmd == utf8Bytes "RESULT_STATUS" then
    .ok (some (.setResultStatus (upperAsciiBytes arg == utf8Bytes "OK")))
  else if cmd == utf8Bytes "RESULT_ROLE" then
    .ok (some (.setResultRole arg))
  else if cmd == utf8Bytes "RESULT_FILE" then
    .ok (some (.setResultFile arg))
  else if cmd == utf8Bytes "RESULT_WITNESS" then
    .ok (some (.setResultWitness arg))
  else if cmd == utf8Bytes "RESULT_DEP" then
    .ok (some (.addResultDep arg))
  else if cmd == utf8Bytes "RESULT_SESSION" then
    .ok (some (.setResultSession arg))
  else if cmd == utf8Bytes "RESULT_MSG" then
    .ok (some (.setResultMsg arg))
  else
    .ok none

private def parseScenarioLines (lines : List Bytes) : Except Bytes (List MockDirective) :=
  let rec go (rem : List Bytes) (acc : List MockDirective) : Except Bytes (List MockDirective) :=
    match rem with
    | [] => .ok acc.reverse
    | rawLine :: rest =>
      let t := trimBytes rawLine
      match t with
      | [] => go rest acc
      | 35 :: _ => go rest acc -- '#'
      | _ =>
        let (cmd, arg) := splitCmdArg t
        if cmd == utf8Bytes "MCP_CALL_BLOCK" then
          match splitTwoWords arg with
          | some (tn, endM) =>
            match hHd : takeHeredocM endM rest [] with
            | none => .error (utf8Bytes "UNTERMINATED_MCP_CALL_BLOCK: " ++ tn)
            | some (body, after) => go after (.mcpCall tn body :: acc)
          | none => .error (utf8Bytes "SYNTAX_ERROR: MCP_CALL_BLOCK <tool> <END>")
        else if cmd == utf8Bytes "MCP_WRITE_SRC_BLOCK" then
          match splitTwoWords arg with
          | some (relP, endM) =>
            match hHd : takeHeredocM endM rest [] with
            | none => .error (utf8Bytes "UNTERMINATED_MCP_WRITE_SRC_BLOCK: " ++ relP)
            | some (body, after) => go after (.mcpWriteSrc relP body :: acc)
          | none => .error (utf8Bytes "SYNTAX_ERROR: MCP_WRITE_SRC_BLOCK <relPath> <END>")
        else if cmd == utf8Bytes "MCP_WORKBENCH_BLOCK" then
          if arg.isEmpty then .error (utf8Bytes "SYNTAX_ERROR: MCP_WORKBENCH_BLOCK <END>")
          else
            match hHd : takeHeredocM arg rest [] with
            | none => .error (utf8Bytes "UNTERMINATED_MCP_WORKBENCH_BLOCK")
            | some (body, after) => go after (.mcpWorkbenchRun body :: acc)
        else if cmd == utf8Bytes "WRITE_FILE" then
          match splitTwoWords arg with
          | some (relP, endM) =>
            match hHd : takeHeredocM endM rest [] with
            | none => .error (utf8Bytes "UNTERMINATED_WRITE_FILE: " ++ relP)
            | some (body, after) => go after (.writeFile relP body :: acc)
          | none => .error (utf8Bytes "SYNTAX_ERROR: WRITE_FILE <relPath> <END>")
        else
          match parseSimpleDirective cmd arg with
          | .error e       => .error e
          | .ok none       => go rest acc
          | .ok (some dir) => go rest (dir :: acc)
  termination_by rem.length
  decreasing_by
    all_goals simp_wf
    · have h := takeHeredocM_snd_lt endM rest [] body after hHd; omega
    · have h := takeHeredocM_snd_lt endM rest [] body after hHd; omega
    · have h := takeHeredocM_snd_lt arg rest [] body after hHd; omega
    · have h := takeHeredocM_snd_lt endM rest [] body after hHd; omega
  go lines []

private def expandVarsM (vars : List (Bytes × Bytes)) (bs : Bytes) : Bytes :=
  let rec go (rem : Bytes) (acc : Bytes) : Bytes :=
    match rem with
    | [] => acc.reverse
    | 36 :: 123 :: rest =>
      match hSp : splitFirstByte 125 rest with
      | some (k, after) =>
        let val := match vars.find? (fun p => p.1 == k) with
          | some (_, v) => v
          | none        => []
        go after (val.reverse ++ acc)
      | none =>
        go rest (123 :: 36 :: acc)
    | b :: rest => go rest (b :: acc)
  termination_by rem.length
  decreasing_by
    all_goals simp_wf
    · have h := splitFirstByte_snd_lt 125 rest k after hSp; omega
    · omega
  go bs []

private def upsertVarM (vars : List (Bytes × Bytes)) (k v : Bytes) : List (Bytes × Bytes) :=
  (k, v) :: vars.filter (fun p => p.1 != k)

private def extractAfterPrefix (pre raw : Bytes) : Option Bytes :=
  let rec go : Bytes → Option Bytes
    | [] => none
    | xs@(_ :: tl) =>
      if hasPrefixBytes pre xs then
        let rest := xs.drop pre.length
        let val := rest.takeWhile fun b =>
          b != 32 && b != 9 && b != 10 && b != 13 && b != 34 && b != 44 && b != 125
        some val
      else go tl
  go raw

/- ## 2. Live Child `mcp-server` Client Over Pipes (JSON-RPC 2.0) -/

structure LiveMcpClient where
  childFd : Fd
  inWrite : Fd
  outRead : Fd
  readBuf : Bytes
  nextId  : Nat

private def spawnRoleMcpFree (nodeDir workspace kernelSock casDir closureHash roleId
    orchBin asmBin mcpBin : Bytes) : FreeSys CoreCaps (Except Bytes LiveMcpClient) := do
  let pInRes ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo
  let pOutRes ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo
  let errPath := joinPath nodeDir (utf8Bytes ".node/mcp_stderr.log")
  let errFlags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
  let errRes ← FreeSys.call (PolyOp.acquire (.openFile none errPath errFlags 0o644)).toSys hFs
  match pInRes, pOutRes, errRes with
  | .ok (inR, inW), .ok (outR, outW), .ok errFd =>
    let envRes : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
    let parentEnv : List (Bytes × Bytes) := match envRes with | .ok xs => xs | _ => []
    let overrides : List (Bytes × Bytes) := [
      (utf8Bytes "LOJITA_NODE_DIR",      nodeDir),
      (utf8Bytes "LOJITA_WORKSPACE",     workspace),
      (utf8Bytes "LOJITA_KERNEL_SOCK",   kernelSock),
      (utf8Bytes "LOJITA_CAS_DIR",       casDir),
      (utf8Bytes "LOJITA_CLOSURE_HASH",  closureHash),
      (utf8Bytes "LOJITA_ROLE",          roleId),
      (utf8Bytes "LOJITA_ORCH_BIN",      orchBin),
      (utf8Bytes "LOJITA_ASSEMBLER_BIN", asmBin)
    ]
    let fullEnv := mergeEnv parentEnv overrides
    let spec : SpawnSpec := {
      program         := mcpBin
      argv            := [mcpBin]
      envOverride     := some fullEnv
      cwd             := some nodeDir
      fdMap           := [(inR, 0), (outW, 1), (errFd, 2)]
      -- Inherit adapter's process group for atomic -SIGKILL preemption!
      newProcessGroup := false
    }
    let chRes ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
    let _ ← FreeSys.call (PolyOp.release (.fd inR)).toSys hIo
    let _ ← FreeSys.call (PolyOp.release (.fd outW)).toSys hIo
    let _ ← FreeSys.call (PolyOp.release (.fd errFd)).toSys hIo
    match chRes with
    | .ok cfd =>
      return .ok { childFd := cfd, inWrite := inW, outRead := outR, readBuf := [], nextId := 1 }
    | _ =>
      let _ ← FreeSys.call (PolyOp.release (.fd inW)).toSys hIo
      let _ ← FreeSys.call (PolyOp.release (.fd outR)).toSys hIo
      return .error (utf8Bytes "SPAWN_MCP_SERVER_FAILED: " ++ mcpBin)
  | r1, r2, r3 =>
    match r1 with | .ok (a, b) => let _ ← FreeSys.call (PolyOp.release (.fd a)).toSys hIo; let _ ← FreeSys.call (PolyOp.release (.fd b)).toSys hIo; pure () | _ => pure ()
    match r2 with | .ok (a, b) => let _ ← FreeSys.call (PolyOp.release (.fd a)).toSys hIo; let _ ← FreeSys.call (PolyOp.release (.fd b)).toSys hIo; pure () | _ => pure ()
    match r3 with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
    return .error (utf8Bytes "MCP_PIPE_SETUP_FAILED")

private def closeMcpClientFree (cli : LiveMcpClient) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd cli.inWrite)).toSys hIo
  let _ ← FreeSys.call (PolyOp.release (.fd cli.outRead)).toSys hIo
  -- Bounded graceful wait (1s) before -SIGKILL pgrp so a blocked mcp-server can never hang close!
  let _ ← FreeSys.call (PolyOp.await (.poll [{ fd := cli.childFd, events := 1 }] (some 1000) false)).toSys hIo
  let rTry : Ret (Option ChildReap) ← FreeSys.call (PolyOp.observe (.childReap cli.childFd true)).toSys hProc
  match rTry with
  | .ok (some _) => pure ()
  | _ =>
    let _ ← FreeSys.call (PolyOp.mutate (.signalChild cli.childFd 9 true)).toSys hProc
    let _ ← FreeSys.call (PolyOp.observe (.childReap cli.childFd false)).toSys hProc
    pure ()
  let _ ← FreeSys.call (PolyOp.release (.fd cli.childFd)).toSys hIo
  return ()

private def mcpRpcCallMachine (cli : LiveMcpClient) (method paramsJson : Bytes) :=
  let idNum := cli.nextId
  let reqBody :=
    utf8Bytes "{\"jsonrpc\":\"2.0\",\"id\":" ++ natToBytes idNum ++
    utf8Bytes ",\"method\":" ++ jsonStr method ++
    utf8Bytes ",\"params\":" ++ paramsJson ++ utf8Bytes "}"
  (writeRpcFrameMachine hIo cli.inWrite .lineDelimited reqBody).bind fun okW =>
    PosixMachine.doneOr (A := Except Bytes (Bytes × LiveMcpClient)) <|
      if !okW then .inl (.error (utf8Bytes "MCP_WRITE_FAILED"))
      else
        .inr <|
          (PosixMachine.ofFree (A := Except Bytes Unit) do
            if !cli.readBuf.isEmpty then
              return .ok ()
            else
              let pRes : Ret (List Nat) ← FreeSys.call
                (PolyOp.await (.poll [{ fd := cli.outRead, events := 1 }, { fd := 3, events := 1 }] (some 60000) false)).toSys hIo
              match pRes with
              | .ok (mOut :: mParent :: _) =>
                if mOut != 0 then return .ok ()
                else if mParent != 0 then return .error (utf8Bytes "PARENT_DISCONNECTED_DURING_MCP_RPC")
                else return .error (utf8Bytes "MCP_RPC_TIMEOUT")
              | _ => return .error (utf8Bytes "MCP_RPC_POLL_ERR")
          ).bind fun waitRes =>
            PosixMachine.doneOr (A := Except Bytes (Bytes × LiveMcpClient)) <|
              match waitRes with
              | .error e => .inl (.error e)
              | .ok () =>
                .inr <|
                  (readRpcFrameMachine hIo cli.outRead cli.readBuf).map fun (frame?, restBuf) =>
                    match frame? with
                    | none => Except.error (utf8Bytes "MCP_EOF_BEFORE_REPLY")
                    | some (_, payload) =>
                      Except.ok (payload, { cli with readBuf := restBuf, nextId := idNum + 1 })

private def ensureMcpSessionMachine (nodeDir workspace kernelSock casDir closureDir
    closureHash roleId orchBin asmBin : Bytes) (cli? : Option LiveMcpClient) :=
  PosixMachine.doneOr (A := Except Bytes LiveMcpClient) <|
    match cli? with
    | some cli => .inl (.ok cli)
    | none =>
      let roleDir := joinPath (joinPath closureDir (utf8Bytes "roles")) roleId
      let mcpBin  := joinPath roleDir (utf8Bytes "mcp-server")
      let mcpSeal := joinPath roleDir (utf8Bytes "mcp-server.seal")
      .inr <|
        (verifyClosureBinarySealMachine kernelSock casDir closureDir mcpBin mcpSeal).bind fun sRes =>
          PosixMachine.doneOr <|
            match sRes with
            | .error e => .inl (.error e)
            | .ok _ =>
              .inr <|
                (PosixMachine.ofFree
                  (spawnRoleMcpFree nodeDir workspace kernelSock casDir closureHash roleId
                    orchBin asmBin mcpBin)).bind fun spRes =>
                  PosixMachine.doneOr <|
                    match spRes with
                    | .error e => .inl (.error e)
                    | .ok cli0 =>
                      let initParams :=
                        utf8Bytes "{\"protocolVersion\":\"2024-11-05\",\"capabilities\":{},\"clientInfo\":{\"name\":\"lojita-mock-adapter\",\"version\":\"1.0.0\"}}"
                      .inr <|
                        (mcpRpcCallMachine cli0 (utf8Bytes "initialize") initParams).bind fun iRes =>
                          eitherMachine <|
                            match iRes with
                            | .error e =>
                              .inl <|
                                PosixMachine.ofFree (A := Except Bytes LiveMcpClient) do
                                  closeMcpClientFree cli0
                                  return .error e
                            | .ok (_, cli1) =>
                              let notif := utf8Bytes "{\"jsonrpc\":\"2.0\",\"method\":\"notifications/initialized\"}"
                              .inr <|
                                (writeRpcFrameMachine hIo cli1.inWrite .lineDelimited notif).map fun _ =>
                                  Except.ok cli1

private def extractMcpToolReply (raw : Bytes) : Bytes × Bool :=
  match parseJson raw with
  | none => (raw, true)
  | some j =>
    match jGet j "error" with
    | some errObj =>
      let msg := match jGet errObj "message" with | some (.str s) => utf8Bytes s | _ => raw
      (msg, true)
    | none =>
      match jGet j "result" with
      | none => (raw, false)
      | some res =>
        let isErr : Bool := match jGet res "isError" with | some (.bool b) => b | _ => false
        let txt : Bytes :=
          match jGet res "content" with
          | some (.arr (first :: _)) =>
            match jGet first "text" with
            | some (.str s) => utf8Bytes s
            | _             => raw
          | _ => raw
        (txt, isErr)

/- ## 3. Scenario Interpreter State & Main Execution Machine -/

structure MockExecState where
  vars            : List (Bytes × Bytes)
  cli?            : Option LiveMcpClient
  lastReplyRaw    : Bytes := []
  lastReplyText   : Bytes := []
  lastReplyIsErr  : Bool  := false
  transcript      : List Bytes := []
  receipt         : SysAdapterReceipt
  failed?         : Option Bytes := none

private def sleepChunkedMachine (totalMs : Nat) :=
  PosixMachine.loop totalMs fun remMs =>
    PosixMachine.doneOr (A := Nat ⊕ Bool) <|
      if remMs == 0 then .inl (.inr false)
      else
        let stepMs := if remMs > 250 then 250 else remMs
        .inr <|
          PosixMachine.ofFree (A := Nat ⊕ Bool) do
            let pRes : Ret (List Nat) ←
              FreeSys.call (PolyOp.await (.poll [{ fd := 3, events := 1 }] (some stepMs) false)).toSys hIo
            match pRes with
            | .ok (m :: _) =>
              if m != 0 then return .inr true
              else return .inl (remMs - stepMs)
            | .err .EINTR => return .inl remMs
            | _ => return .inl (remMs - stepMs)

private def execOneDirectiveMachine (nodeDir workspace kernelSock casDir closureDir
    closureHash roleId orchBin asmBin ckptSock reportKey : Bytes)
    (st : MockExecState) (dir : MockDirective) :=
  eitherMachine <|
    match dir with
    | .sleepMs ms =>
      .inl <| eitherMachine <| .inl <|
        (sleepChunkedMachine ms).map fun parentDead =>
          if parentDead then { st with failed? := some (utf8Bytes "PARENT_DISCONNECTED") } else st
    | .checkpoint msg =>
      .inl <| eitherMachine <| .inr <| eitherMachine <| .inl <|
        let expanded := expandVarsM st.vars msg
        PosixMachine.doneOr (A := MockExecState) <|
          if ckptSock.isEmpty || reportKey.isEmpty then .inl st
          else
            .inr <|
              (reportCheckpointMachine ckptSock reportKey expanded).map fun r =>
                match r with
                | .ok (.inr _) => st
                | .ok (.inl e) => { st with failed? := some (utf8Bytes "CHECKPOINT_REJECTED: " ++ e) }
                | .error e     => { st with failed? := some (utf8Bytes "CHECKPOINT_ERR: " ++ e) }
    | .mcpToolsList =>
      .inl <| eitherMachine <| .inr <| eitherMachine <| .inr <|
        (ensureMcpSessionMachine nodeDir workspace kernelSock casDir closureDir
          closureHash roleId orchBin asmBin st.cli?).bind fun sRes =>
          PosixMachine.doneOr (A := MockExecState) <|
            match sRes with
            | .error e => .inl { st with failed? := some e }
            | .ok cli =>
              .inr <|
                (mcpRpcCallMachine cli (utf8Bytes "tools/list") (utf8Bytes "{}")).map fun r =>
                  match r with
                  | .error e => { st with cli? := some cli, failed? := some e }
                  | .ok (payload, cli') =>
                    { st with
                      cli?           := some cli'
                      lastReplyRaw   := payload
                      lastReplyText  := payload
                      lastReplyIsErr := false
                      transcript     := (utf8Bytes "TOOLS_LIST => " ++ payload) :: st.transcript }
    | .mcpCall toolName argsJson =>
      .inr <| eitherMachine <| .inl <| eitherMachine <| .inl <|
        let tExp := expandVarsM st.vars toolName
        let aExp := expandVarsM st.vars argsJson
        (ensureMcpSessionMachine nodeDir workspace kernelSock casDir closureDir
          closureHash roleId orchBin asmBin st.cli?).bind fun sRes =>
          PosixMachine.doneOr (A := MockExecState) <|
            match sRes with
            | .error e => .inl { st with failed? := some e }
            | .ok cli =>
              let params :=
                utf8Bytes "{\"name\":" ++ jsonStr tExp ++
                utf8Bytes ",\"arguments\":" ++ (if aExp.isEmpty then utf8Bytes "{}" else aExp) ++ utf8Bytes "}"
              .inr <|
                (mcpRpcCallMachine cli (utf8Bytes "tools/call") params).map fun r =>
                  match r with
                  | .error e => { st with cli? := some cli, failed? := some e }
                  | .ok (payload, cli') =>
                    let (txt, isErr) := extractMcpToolReply payload
                    { st with
                      cli?           := some cli'
                      lastReplyRaw   := payload
                      lastReplyText  := txt
                      lastReplyIsErr := isErr
                      transcript     := (utf8Bytes "CALL " ++ tExp ++ utf8Bytes " => " ++ payload) :: st.transcript }
    | .mcpWriteSrc relPath content =>
      .inr <| eitherMachine <| .inl <| eitherMachine <| .inr <|
        let pExp := expandVarsM st.vars relPath
        let cExp := expandVarsM st.vars content
        (ensureMcpSessionMachine nodeDir workspace kernelSock casDir closureDir
          closureHash roleId orchBin asmBin st.cli?).bind fun sRes =>
          PosixMachine.doneOr (A := MockExecState) <|
            match sRes with
            | .error e => .inl { st with failed? := some e }
            | .ok cli =>
              let argsJ := utf8Bytes "{\"relPath\":" ++ jsonStr pExp ++ utf8Bytes ",\"content\":" ++ jsonStr cExp ++ utf8Bytes "}"
              let params := utf8Bytes "{\"name\":\"lojita_write_src\",\"arguments\":" ++ argsJ ++ utf8Bytes "}"
              .inr <|
                (mcpRpcCallMachine cli (utf8Bytes "tools/call") params).map fun r =>
                  match r with
                  | .error e => { st with cli? := some cli, failed? := some e }
                  | .ok (payload, cli') =>
                    let (txt, isErr) := extractMcpToolReply payload
                    { st with
                      cli?           := some cli'
                      lastReplyRaw   := payload
                      lastReplyText  := txt
                      lastReplyIsErr := isErr
                      transcript     := (utf8Bytes "WRITE_SRC " ++ pExp ++ utf8Bytes " => " ++ payload) :: st.transcript }
    | .mcpWorkbenchRun code =>
      .inr <| eitherMachine <| .inr <| eitherMachine <| .inl <|
        let cExp := expandVarsM st.vars code
        (ensureMcpSessionMachine nodeDir workspace kernelSock casDir closureDir
          closureHash roleId orchBin asmBin st.cli?).bind fun sRes =>
          PosixMachine.doneOr (A := MockExecState) <|
            match sRes with
            | .error e => .inl { st with failed? := some e }
            | .ok cli =>
              let argsJ := utf8Bytes "{\"code\":" ++ jsonStr cExp ++ utf8Bytes "}"
              let params := utf8Bytes "{\"name\":\"lojita_workbench_run\",\"arguments\":" ++ argsJ ++ utf8Bytes "}"
              .inr <|
                (mcpRpcCallMachine cli (utf8Bytes "tools/call") params).map fun r =>
                  match r with
                  | .error e => { st with cli? := some cli, failed? := some e }
                  | .ok (payload, cli') =>
                    let (txt, isErr) := extractMcpToolReply payload
                    { st with
                      cli?           := some cli'
                      lastReplyRaw   := payload
                      lastReplyText  := txt
                      lastReplyIsErr := isErr
                      transcript     := (utf8Bytes "WORKBENCH => " ++ payload) :: st.transcript }
    | .writeFile relPath content =>
      .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inl <|
        let pExp := expandVarsM st.vars relPath
        let cExp := expandVarsM st.vars content
        let targetAbs := resolveAbs nodeDir pExp
        (PosixMachine.ofFree (mkdirParentsFree (parentDir targetAbs))).bind fun _ =>
          (writeFileBytesMachine targetAbs cExp 0o644).map fun wRes =>
            match wRes with
            | .ok ()   => st
            | .error _ => { st with failed? := some (utf8Bytes "MOCK_WRITE_FILE_FAILED: " ++ pExp) }
    | other =>
      .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <|
        PosixMachine.ofFree (A := MockExecState) do
          match other with
          | .expectTool tn =>
            let pat := utf8Bytes "\"name\":" ++ jsonStr (expandVarsM st.vars tn)
            if containsSubstr pat st.lastReplyRaw then return st
            else return { st with failed? := some (utf8Bytes "ASSERT_EXPECT_TOOL_FAILED: " ++ tn) }
          | .forbidTool tn =>
            let pat := utf8Bytes "\"name\":" ++ jsonStr (expandVarsM st.vars tn)
            if containsSubstr pat st.lastReplyRaw then
              return { st with failed? := some (utf8Bytes "ASSERT_FORBID_TOOL_FAILED: " ++ tn) }
            else return st
          | .expectSubstr needle =>
            let nExp := expandVarsM st.vars needle
            if containsSubstr nExp st.lastReplyText || containsSubstr nExp st.lastReplyRaw then return st
            else return { st with failed? := some (utf8Bytes "ASSERT_EXPECT_SUBSTR_FAILED: " ++ nExp) }
          | .forbidSubstr needle =>
            let nExp := expandVarsM st.vars needle
            if containsSubstr nExp st.lastReplyText || containsSubstr nExp st.lastReplyRaw then
              return { st with failed? := some (utf8Bytes "ASSERT_FORBID_SUBSTR_FAILED: " ++ nExp) }
            else return st
          | .expectError exp =>
            if st.lastReplyIsErr == exp then return st
            else return { st with failed? := some (utf8Bytes "ASSERT_EXPECT_ERROR_MISMATCH") }
          | .captureKv vn pre =>
            let pExp := expandVarsM st.vars pre
            match extractAfterPrefix pExp st.lastReplyText with
            | some v => return { st with vars := upsertVarM st.vars vn v }
            | none =>
              match extractAfterPrefix pExp st.lastReplyRaw with
              | some v => return { st with vars := upsertVarM st.vars vn v }
              | none   => return { st with failed? := some (utf8Bytes "CAPTURE_KV_NOT_FOUND: " ++ pExp) }
          | .setResultStatus b =>
            return { st with receipt := { st.receipt with ok := b } }
          | .setResultRole rl =>
            return { st with receipt := { st.receipt with role := expandVarsM st.vars rl } }
          | .setResultFile fl =>
            return { st with receipt := { st.receipt with file := expandVarsM st.vars fl } }
          | .setResultWitness w =>
            return { st with receipt := { st.receipt with witness := expandVarsM st.vars w } }
          | .addResultDep d =>
            return { st with receipt := { st.receipt with deps := st.receipt.deps ++ [expandVarsM st.vars d] } }
          | .setResultSession ses =>
            return { st with receipt := { st.receipt with sessionRef := expandVarsM st.vars ses } }
          | .setResultMsg msg =>
            return { st with receipt := { st.receipt with message := expandVarsM st.vars msg } }
          | _ => return st

private def loadScenarioBytesMachine (nodeDir scenFile promptFile : Bytes) :=
  let nodeScen := joinPath nodeDir (utf8Bytes "scenario.mock")
  let cands : List Bytes := [scenFile, nodeScen, promptFile].filter (fun p => !p.isEmpty)
  PosixMachine.loop cands fun rem =>
    PosixMachine.doneOr (A := List Bytes ⊕ Option Bytes) <|
      match rem with
      | [] => .inl (.inr none)
      | p :: ps =>
        .inr <|
          (readFileBytesMachine p).map fun r =>
            match r with
            | .ok bs   => Sum.inr (some bs)
            | .error _ => Sum.inl ps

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
    let prevSes     := let s := envGet env "LOJITA_SESSION_REF"; if s.isEmpty then utf8Bytes "mock-ses-1" else s
    let defWit      := envGet env "LOJITA_WITNESS"
    let kernelSock  := let s := envGet env "LOJITA_KERNEL_SOCK"; if s.isEmpty then joinPath workspace (utf8Bytes ".lojita/kerneld.sock") else s
    let casDir      := let c := envGet env "LOJITA_CAS_DIR"; if c.isEmpty then joinPath workspace (utf8Bytes ".lojita/cas") else c
    let orchBin     := envGet env "LOJITA_ORCH_BIN"
    let asmBin      := envGet env "LOJITA_ASSEMBLER_BIN"
    let scenFile    := envGet env "LOJITA_SCENARIO_FILE"
    let promptFile  := envGet env "LOJITA_PROMPT_FILE"
    let ckptSock    := envGet env "LOJITA_CHECKPOINT_SOCK"
    let reportKey   := envGet env "LOJITA_CHECKPOINT_REPORT_KEY"
    let initRec : SysAdapterReceipt := {
      ok         := true
      role       := branchMode
      sessionRef := prevSes
      file       := envGet env "LOJITA_MOCK_FILE"
      witness    := defWit
      deps       := []
      message    := []
    }
    let initVars : List (Bytes × Bytes) := [
      (utf8Bytes "LOJITA_NODE_DIR", nodeDir),
      (utf8Bytes "LOJITA_WORKSPACE", workspace),
      (utf8Bytes "LOJITA_CLOSURE_HASH", closureHash),
      (utf8Bytes "LOJITA_ROLE", roleId)
    ]
    (loadScenarioBytesMachine nodeDir scenFile promptFile).bind fun rawOpt =>
      let dirsRes : Except Bytes (List MockDirective) :=
        match rawOpt with
        | some raw => parseScenarioLines (splitByte 10 raw)
        | none =>
          match JsonRpc.parseNatBytes (envGet env "LOJITA_MOCK_SLEEP_MS") with
          | some ms => .ok [.sleepMs ms]
          | none    => .ok []
      let initSt : MockExecState := {
        vars    := initVars
        cli?    := none
        receipt := initRec
      }
      eitherMachine <|
        match dirsRes with
        | .error parseErr =>
          .inl <|
            let body := formatSysAdapterReceipt { initRec with ok := false, message := parseErr }
            (writeFdMachine 3 body).bind fun () =>
              PosixMachine.ofFree (A := UInt32) do
                let _ ← FreeSys.call (PolyOp.release (.fd 3)).toSys hIo
                return 0
        | .ok dirs =>
          .inr <|
            (PosixMachine.loop (dirs, initSt) fun (rem, curSt) =>
              PosixMachine.doneOr (A := (List MockDirective × MockExecState) ⊕ MockExecState) <|
                match curSt.failed? with
                | some _ => .inl (.inr curSt)
                | none =>
                  match rem with
                  | [] => .inl (.inr curSt)
                  | d :: ds =>
                    .inr <|
                      (execOneDirectiveMachine nodeDir workspace kernelSock casDir closureDir
                        closureHash roleId orchBin asmBin ckptSock reportKey curSt d).map fun nextSt =>
                        Sum.inl (ds, nextSt)
            ).bind fun finalSt =>
              let transcriptPath := joinPath nodeDir (utf8Bytes ".node/mcp_transcript.log")
              let transcriptBody := joinLines finalSt.transcript.reverse ++ [10]
              (writeFileBytesMachine transcriptPath transcriptBody 0o644).bind fun _ =>
                (PosixMachine.ofFree (A := Unit) do
                  match finalSt.cli? with
                  | some cli => closeMcpClientFree cli
                  | none     => return ()
                ).bind fun () =>
                  let finalRec : SysAdapterReceipt :=
                    match finalSt.failed? with
                    | some err => { finalSt.receipt with ok := false, message := err }
                    | none     => finalSt.receipt
                  let body := formatSysAdapterReceipt finalRec
                  (writeFdMachine 3 body).bind fun () =>
                    PosixMachine.ofFree (A := UInt32) do
                      let _ ← FreeSys.call (PolyOp.release (.fd 3)).toSys hIo
                      return 0

end LojitaSys.Chassis.MockAdapterMain
