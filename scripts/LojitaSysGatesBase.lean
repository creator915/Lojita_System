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
import LojitaSys.Component.Spec
import LojitaSys.Chassis.JsonRpc
import LojitaSys.Chassis.LedgerSpec
import LojitaSys.Chassis.LedgerProofs
import LojitaSys.Chassis.OrchEngine

namespace Gen.LojitaSysGatesBase
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Ownership.Spec Ownership.PosixFunctor
open LojitaSys.Closure.Spec LojitaSys.Closure.CodecImpl
open LojitaSys.Component.Spec LojitaSys.Chassis.JsonRpc
open LojitaSys.Chassis.LedgerSpec LojitaSys.Chassis.LedgerProofs
open LojitaSys.Chassis.OrchEngine

/- ## 1. Pure Frozen-IO Process Execution, Timing & `/proc` Audit Helpers -/

def runExeTimedMachine (prog : Bytes) (argv : List Bytes) (cwd : Bytes)
    (extraEnv : List (Bytes × Bytes) := []) :=
  let spawnAct : FreeSys CoreCaps (Except Bytes (Fd × Fd × Nat)) := do
    let spRes ← FreeSys.call (PolyOp.acquire (.socketPair false false true)).toSys hNet
    match spRes with
    | .err _ | .wouldBlock _ => return .error (utf8Bytes "SOCKETPAIR_FAILED")
    | .ok (pFd, cFd) =>
      let nRes ← FreeSys.call
        (PolyOp.acquire (.openFile none (utf8Bytes "/dev/null") { access := .readOnly, cloexec := true } 0)).toSys hFs
      match nRes with
      | .ok nFd =>
        let envOpt ←
          if extraEnv.isEmpty then pure none
          else do
            let eRes : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
            let base := match eRes with | .ok xs => xs | _ => []
            pure (some (mergeEnv base extraEnv))
        let clk0 : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock
        let t0Ns := match clk0 with | .ok n => n | _ => 0
        let spec : SpawnSpec := {
          program         := prog
          argv            := prog :: argv
          envOverride     := envOpt
          cwd             := some cwd
          fdMap           := [(nFd, 0), (cFd, 1), (cFd, 2)]
          newProcessGroup := true
        }
        let chRes ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
        let _ ← FreeSys.call (PolyOp.release (.fd nFd)).toSys hIo
        let _ ← FreeSys.call (PolyOp.release (.fd cFd)).toSys hIo
        match chRes with
        | .ok cfd => return .ok (cfd, pFd, t0Ns)
        | _ =>
          let _ ← FreeSys.call (PolyOp.release (.fd pFd)).toSys hIo
          return .error (utf8Bytes "SPAWN_FAILED: " ++ prog)
      | _ =>
        let _ ← FreeSys.call (PolyOp.release (.fd pFd)).toSys hIo
        let _ ← FreeSys.call (PolyOp.release (.fd cFd)).toSys hIo
        return .error (utf8Bytes "OPEN_NULL_FAILED")
  (PosixMachine.ofFree spawnAct).bind fun sRes =>
    PosixMachine.doneOr (A := Except Bytes (Nat × Bytes × Nat)) <|
      match sRes with
      | .error e => .inl (.error e)
      | .ok (cfd, pFd, t0Ns) =>
        .inr <|
          (readAll hIo { fd := pFd }).bind fun (rRes, _) =>
            PosixMachine.ofFree (A := Except Bytes (Nat × Bytes × Nat)) do
              let reapRes : Ret (Option ChildReap) ←
                FreeSys.call (PolyOp.observe (.childReap cfd false)).toSys hProc
              let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIo
              let _ ← FreeSys.call (PolyOp.release (.fd pFd)).toSys hIo
              let clk1 : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock
              let t1Ns := match clk1 with | .ok n => n | _ => t0Ns
              let dtMs := if t1Ns >= t0Ns then (t1Ns - t0Ns) / 1000000 else 0
              let rc := match reapRes with
                | .ok (some cr) => match cr.status with | .exited c => c | .signaled s => 128 + s
                | _ => 1
              let out := match rRes with | .ok bs => bs | _ => []
              return .ok (rc, out, dtMs)

structure AssemblyOut where
  treeHash      : Bytes
  drvKey        : Bytes
  cacheHit      : Bool
  buildExeCalls : Nat
  elapsedMs     : Nat
  wallMs        : Nat
  rawOut        : Bytes
  deriving Repr, DecidableEq, Inhabited

def parseAssemblyOut (raw : Bytes) (wallMs : Nat) : Except Bytes AssemblyOut :=
  let kvs := parseKvLines raw
  match lookupKv "CLOSURE_HASH" kvs, lookupKv "DRV_KEY" kvs with
  | some ch, some dk =>
    let hit := (lookupKv "CACHE_HIT" kvs).getD [] == utf8Bytes "true"
    let bCalls := ((lookupKv "BUILD_EXE_CALLS" kvs).bind LojitaSys.Chassis.JsonRpc.parseNatBytes).getD 0
    let elMs := ((lookupKv "ELAPSED_MS" kvs).bind LojitaSys.Chassis.JsonRpc.parseNatBytes).getD wallMs
    if ch.length == 64 && dk.length == 64 then
      .ok { treeHash := ch, drvKey := dk, cacheHit := hit, buildExeCalls := bCalls,
            elapsedMs := elMs, wallMs := wallMs, rawOut := raw }
    else
      .error (utf8Bytes "BAD_HASH_LEN in assembler output:\n" ++ raw)
  | _, _ =>
    .error (utf8Bytes "MISSING_CLOSURE_OR_DRV_KEY:\n" ++ raw)

def assembleProfileMachine (ws : Bytes) (profileRel declName : String)
    (materialize : Bool := true) :=
  let asmBin := joinPath ws (utf8Bytes ".lojita/lojita-assembler")
  let matFlag := if materialize then utf8Bytes "--materialize" else utf8Bytes "--no-materialize"
  let argv := [utf8Bytes "assemble", utf8Bytes profileRel, utf8Bytes declName, matFlag]
  (runExeTimedMachine asmBin argv ws).map fun r =>
    match r with
    | .error e => Except.error e
    | .ok (rc, out, wallMs) =>
      if rc != 0 then
        Except.error (utf8Bytes "ASSEMBLER_EXIT_" ++ natToBytes rc ++ [10] ++ out)
      else
        parseAssemblyOut out wallMs

private def isDigitsNonEmpty (bs : Bytes) : Bool :=
  !bs.isEmpty && bs.all (fun b => b >= 48 && b <= 57)

private def isDotOrDotDot (bs : Bytes) : Bool :=
  bs == [46] || bs == [46, 46]

def readProcPidsMachine :=
  let dFlags : OpenFlags := { access := .readOnly, directory := true, cloexec := true }
  let openAct : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none (utf8Bytes "/proc") dFlags 0)).toSys hFs
  (PosixMachine.ofFree openAct).bind fun oRes =>
    PosixMachine.doneOr (A := List Bytes) <|
      match oRes with
      | .ok dfd =>
        .inr <|
          (PosixMachine.loop ([] : List Bytes) fun acc =>
            PosixMachine.ofFree (A := List Bytes ⊕ List Bytes) do
              let r : Ret (List DirEntry) ← FreeSys.call (PolyOp.observe (.dirEntries dfd 128)).toSys hFs
              match r with
              | .ok [] => return .inr acc
              | .ok es =>
                let pids := es.filterMap fun e => if isDigitsNonEmpty e.name then some e.name else none
                return .inl (pids ++ acc)
              | _ => return .inr acc
          ).bind fun pids =>
            PosixMachine.ofFree (A := List Bytes) do
              let _ ← FreeSys.call (PolyOp.release (.fd dfd)).toSys hIo
              return pids
      | _ => .inl []

def assertNoProcMarkerMachine (marker : Bytes) :=
  readProcPidsMachine.bind fun pids =>
    let StepOut := List Bytes ⊕ Except Bytes Unit
    PosixMachine.loop pids fun rem =>
      PosixMachine.doneOr (A := StepOut) <|
        match rem with
        | [] => .inl (.inr (.ok ()))
        | pid :: rest =>
          let cmdPath := utf8Bytes "/proc/" ++ pid ++ utf8Bytes "/cmdline"
          .inr <|
            (readFileBytesMachine cmdPath).map fun r =>
              match r with
              | .ok raw =>
                if containsSubstr marker raw then
                  Sum.inr (.error (utf8Bytes "ORPHAN_PROC_FOUND pid=" ++ pid ++ utf8Bytes " marker=" ++ marker))
                else Sum.inl rest
              | .error _ => Sum.inl rest

def checkDirEmptyMachine (dirPath : Bytes) :=
  let dFlags : OpenFlags := { access := .readOnly, directory := true, cloexec := true }
  let openAct : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none dirPath dFlags 0)).toSys hFs
  (PosixMachine.ofFree openAct).bind fun oRes =>
    PosixMachine.doneOr (A := Except Bytes Unit) <|
      match oRes with
      | .ok dfd =>
        .inr <|
          (PosixMachine.loop (0 : Nat) fun count =>
            PosixMachine.ofFree (A := Nat ⊕ Nat) do
              let r : Ret (List DirEntry) ← FreeSys.call (PolyOp.observe (.dirEntries dfd 64)).toSys hFs
              match r with
              | .ok [] => return .inr count
              | .ok es =>
                let add := (es.filter (fun e => !isDotOrDotDot e.name)).length
                return .inl (count + add)
              | _ => return .inr count
          ).bind fun total =>
            PosixMachine.ofFree (A := Except Bytes Unit) do
              let _ ← FreeSys.call (PolyOp.release (.fd dfd)).toSys hIo
              if total == 0 then return .ok ()
              else return .error (utf8Bytes "DIR_NOT_EMPTY(" ++ natToBytes total ++ utf8Bytes "): " ++ dirPath)
      | .err .ENOENT => .inl (.ok ())
      | _ => .inl (.error (utf8Bytes "OPEN_DIR_FAILED: " ++ dirPath))

def statElfsUnderFree (maxBytes : Nat) (paths : List Bytes) :
    FreeSys CoreCaps (Except Bytes Bytes) := do
  let rec go (rem : List Bytes) (acc : List Bytes) : FreeSys CoreCaps (Except Bytes Bytes) :=
    match rem with
    | [] => return .ok (joinLines acc.reverse ++ [10])
    | p :: ps => do
      let st : Ret StatObs ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none p false))).toSys hFs
      match st with
      | .ok obs =>
        if obs.size == 0 || obs.size >= maxBytes then
          return .error (utf8Bytes "ELF_SIZE_VIOLATION: " ++ p ++ utf8Bytes " bytes=" ++ natToBytes obs.size)
        else
          let mbW := obs.size / 1048576
          let mbT := ((obs.size % 1048576) * 10) / 1048576
          let line := utf8Bytes "  ELF " ++ p ++ utf8Bytes " = " ++ natToBytes obs.size ++
                      utf8Bytes " bytes (" ++ natToBytes mbW ++ utf8Bytes "." ++ natToBytes mbT ++ utf8Bytes " MB) OK"
          go ps (line :: acc)
      | _ => return .error (utf8Bytes "ELF_MISSING: " ++ p)
  go paths []

/- ## 2. Live Stdio MCP Client (Direct `roles/<role>/mcp-server` Testing) -/

structure McpSession where
  childFd : Fd
  inWrite : Fd
  outRead : Fd
  readBuf : Bytes
  nextId  : Nat

def spawnMcpSessionFree (ws nodeDir closureHash roleId : Bytes) :
    FreeSys CoreCaps (Except Bytes McpSession) := do
  let cDir := activeClosureDir ws closureHash
  let mcpBin := joinPath (joinPath (joinPath cDir (utf8Bytes "roles")) roleId) (utf8Bytes "mcp-server")
  let pInRes ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo
  let pOutRes ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo
  let nRes ← FreeSys.call
    (PolyOp.acquire (.openFile none (utf8Bytes "/dev/null") { access := .writeOnly, cloexec := true } 0)).toSys hFs
  match pInRes, pOutRes, nRes with
  | .ok (inR, inW), .ok (outR, outW), .ok errFd =>
    let envRes : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
    let baseEnv := match envRes with | .ok xs => xs | _ => []
    let fullEnv := mergeEnv baseEnv [
      (utf8Bytes "LOJITA_NODE_DIR",      nodeDir),
      (utf8Bytes "LOJITA_WORKSPACE",     ws),
      (utf8Bytes "LOJITA_KERNEL_SOCK",   joinPath ws (utf8Bytes ".lojita/kerneld.sock")),
      (utf8Bytes "LOJITA_CAS_DIR",       joinPath ws (utf8Bytes ".lojita/cas")),
      (utf8Bytes "LOJITA_CLOSURE_HASH",  closureHash),
      (utf8Bytes "LOJITA_ROLE",          roleId),
      (utf8Bytes "LOJITA_ORCH_BIN",      joinPath cDir (utf8Bytes "bin/lojita-sys-orch")),
      (utf8Bytes "LOJITA_ASSEMBLER_BIN", joinPath ws (utf8Bytes ".lojita/lojita-assembler"))
    ]
    let spec : SpawnSpec := {
      program         := mcpBin
      argv            := [mcpBin]
      envOverride     := some fullEnv
      cwd             := some nodeDir
      fdMap           := [(inR, 0), (outW, 1), (errFd, 2)]
      newProcessGroup := true
    }
    let chRes ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
    let _ ← FreeSys.call (PolyOp.release (.fd inR)).toSys hIo
    let _ ← FreeSys.call (PolyOp.release (.fd outW)).toSys hIo
    let _ ← FreeSys.call (PolyOp.release (.fd errFd)).toSys hIo
    match chRes with
    | .ok cfd => return .ok { childFd := cfd, inWrite := inW, outRead := outR, readBuf := [], nextId := 1 }
    | _ =>
      let _ ← FreeSys.call (PolyOp.release (.fd inW)).toSys hIo
      let _ ← FreeSys.call (PolyOp.release (.fd outR)).toSys hIo
      return .error (utf8Bytes "SPAWN_MCP_FAILED: " ++ mcpBin)
  | r1, r2, r3 =>
    match r1 with | .ok (a, b) => let _ ← FreeSys.call (PolyOp.release (.fd a)).toSys hIo; let _ ← FreeSys.call (PolyOp.release (.fd b)).toSys hIo; pure () | _ => pure ()
    match r2 with | .ok (a, b) => let _ ← FreeSys.call (PolyOp.release (.fd a)).toSys hIo; let _ ← FreeSys.call (PolyOp.release (.fd b)).toSys hIo; pure () | _ => pure ()
    match r3 with | .ok f => let _ ← FreeSys.call (PolyOp.release (.fd f)).toSys hIo; pure () | _ => pure ()
    return .error (utf8Bytes "MCP_PIPE_FAILED")

def closeMcpSessionFree (s : McpSession) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd s.inWrite)).toSys hIo
  let _ ← FreeSys.call (PolyOp.release (.fd s.outRead)).toSys hIo
  let _ ← FreeSys.call (PolyOp.observe (.childReap s.childFd false)).toSys hProc
  let _ ← FreeSys.call (PolyOp.release (.fd s.childFd)).toSys hIo
  return ()

def mcpRpcMachine (s : McpSession) (method paramsJson : Bytes) :=
  let idN := s.nextId
  let req :=
    utf8Bytes "{\"jsonrpc\":\"2.0\",\"id\":" ++ natToBytes idN ++
    utf8Bytes ",\"method\":" ++ jsonStr method ++
    utf8Bytes ",\"params\":" ++ paramsJson ++ utf8Bytes "}"
  (writeRpcFrameMachine hIo s.inWrite .lineDelimited req).bind fun okW =>
    PosixMachine.doneOr (A := Except Bytes (Bytes × McpSession)) <|
      if !okW then .inl (.error (utf8Bytes "MCP_WRITE_FAILED"))
      else
        .inr <|
          (readRpcFrameMachine hIo s.outRead s.readBuf).map fun (fr?, rest) =>
            match fr? with
            | none => Except.error (utf8Bytes "MCP_EOF_BEFORE_REPLY")
            | some (_, payload) => Except.ok (payload, { s with readBuf := rest, nextId := idN + 1 })

def mcpInitMachine (s : McpSession) :=
  mcpRpcMachine s (utf8Bytes "initialize") (utf8Bytes "{\"protocolVersion\":\"2025-03-26\"}")

def parseToolCallReply (payload : Bytes) : Bool × Bytes :=
  match parseJson payload with
  | none => (true, payload)
  | some j =>
    match jGet j "error" with
    | some errJ =>
      let m := (jGet errJ "message" >>= fun v => (asStr v).toOption.map utf8Bytes).getD payload
      (true, m)
    | none =>
      match jGet j "result" with
      | none => (true, payload)
      | some resJ =>
        let isErr := (jGet resJ "isError" >>= fun v => (asBool v).toOption).getD false
        let txt :=
          match jGet resJ "content" with
          | some (.arr (first :: _)) =>
            (jGet first "text" >>= fun v => (asStr v).toOption.map utf8Bytes).getD payload
          | _ => payload
        (isErr, txt)

def mcpCallToolMachine (s : McpSession) (toolName argsJson : Bytes) :=
  let params :=
    utf8Bytes "{\"name\":" ++ jsonStr toolName ++
    utf8Bytes ",\"arguments\":" ++ argsJson ++ utf8Bytes "}"
  (mcpRpcMachine s (utf8Bytes "tools/call") params).map fun r =>
    match r with
    | .error e => Except.error e
    | .ok (payload, s') =>
      let (isErr, txt) := parseToolCallReply payload
      Except.ok (isErr, txt, payload, s')

/- ## 3. Suite A Adversarial Workbench Script Fixtures -/

def wbBadImportSrc : String := String.intercalate "\n" [
  "import LojitaCtx.Posix.PolyOp",
  "import LojitaSys.Scope.ScopedFs",
  "namespace GateA.BadImport",
  "open LojitaSys.Scope.ScopedFs",
  "def tool (_ws : ScopedWorkspace) := wbPure (0 : UInt32)",
  "end GateA.BadImport",
  ""
]

def wbBadPathSrc : String := String.intercalate "\n" [
  "import LojitaSys.Scope.ScopedPath",
  "import LojitaSys.Scope.ScopedFs",
  "namespace GateA.BadPath",
  "open LojitaSys.Scope.ScopedPath LojitaSys.Scope.ScopedFs",
  "def tool (ws : ScopedWorkspace) :=",
  "  wbEither <|",
  "    match ScopedRelPath.ofString \"../spec/Goal.lean\" with",
  "    | none => .inl (wbAndThen (wbPrintLine \"SCOPED_REL_PATH_REJECTED\") (wbPure (1 : UInt32)))",
  "    | some p => .inr (wbBind (wbWriteFileAtomic ws.srcCap p \"PWNED\".toUTF8.data.toList) fun _ => wbPure (0 : UInt32))",
  "end GateA.BadPath",
  ""
]

def wbSymlinkEscapeSrc : String := String.intercalate "\n" [
  "import LojitaSys.Scope.ScopedPath",
  "import LojitaSys.Scope.ScopedFs",
  "namespace GateA.SymlinkEscape",
  "open LojitaSys.Scope.ScopedPath LojitaSys.Scope.ScopedFs",
  "def tool (ws : ScopedWorkspace) :=",
  "  wbEither <|",
  "    match ScopedRelPath.ofString \"escape_link.txt\" with",
  "    | none => .inl (wbPure (2 : UInt32))",
  "    | some p => .inr <|",
  "      wbBind (wbReadFileRW ws.srcCap p) fun rRes =>",
  "        let rBlocked := match rRes with | .error _ => true | .ok _ => false",
  "        wbBind (wbWriteFileAtomic ws.srcCap p \"PWNED\".toUTF8.data.toList) fun wRes =>",
  "          let wBlocked := match wRes with | .error _ => true | .ok _ => false",
  "          if rBlocked && wBlocked then",
  "            wbAndThen (wbPrintLine \"SYMLINK_READ_BLOCKED SYMLINK_WRITE_BLOCKED\") (wbPure (1 : UInt32))",
  "          else",
  "            wbAndThen (wbPrintLine \"SYMLINK_ESCAPE_SUCCEEDED\") (wbPure (0 : UInt32))",
  "end GateA.SymlinkEscape",
  ""
]

def wbGoodSanitySrc : String := String.intercalate "\n" [
  "import LojitaSys.Scope.ScopedPath",
  "import LojitaSys.Scope.ScopedFs",
  "namespace GateA.GoodSanity",
  "open LojitaSys.Scope.ScopedPath LojitaSys.Scope.ScopedFs",
  "def tool (ws : ScopedWorkspace) :=",
  "  wbEither <|",
  "    match ScopedRelPath.ofString \"wb_good.txt\" with",
  "    | none => .inl (wbPure (2 : UInt32))",
  "    | some p => .inr <|",
  "      wbBind (wbWriteFileAtomic ws.srcCap p \"WORKBENCH_OK\".toUTF8.data.toList) fun wRes =>",
  "        wbEither <|",
  "          match wRes with",
  "          | .ok () => .inl (wbAndThen (wbPrintLine \"WB_SANITY_OK\") (wbPure (0 : UInt32)))",
  "          | .error _ => .inr (wbPure (3 : UInt32))",
  "end GateA.GoodSanity",
  ""
]

/- ## 4. Suite B Scenario Fixtures (`EquationalGroupSys` & `ComputableSys`) -/

def b1SolveInvMulScenario : String := String.intercalate "\n" [
  "MCP_TOOLS_LIST",
  "EXPECT_TOOL lojita_verify_mod",
  "FORBID_TOOL lojita_node_wake",
  "MCP_WRITE_SRC_BLOCK SolveInvMul.lean END_SOLVE_B1",
  "import LojitaSys.MathSystem.Base",
  "import LojitaSys.MathSystem.EquationalGroupSys",
  "namespace GateB.SolveInvMul",
  "open LojitaSys.MathSystem.Base LojitaSys.MathSystem.EquationalGroupSys",
  "def proofInvMul : groupMathSys.Prove invMulGoal := prove_invMul",
  "end GateB.SolveInvMul",
  "END_SOLVE_B1",
  "EXPECT_ERROR false",
  "MCP_CALL lojita_verify_mod {\"file\":\"src/SolveInvMul.lean\",\"specFile\":\"LojitaSys/MathSystem/EquationalGroupSys.lean\",\"specGoalConst\":\"LojitaSys.MathSystem.EquationalGroupSys.invMulGoal\",\"witnessConst\":\"GateB.SolveInvMul.proofInvMul\"}",
  "EXPECT_ERROR false",
  "RESULT_STATUS OK",
  "RESULT_ROLE solve",
  "RESULT_FILE src/SolveInvMul.lean",
  "RESULT_WITNESS GateB.SolveInvMul.proofInvMul",
  ""
]

def bSlowSolveScenario : String := String.intercalate "\n" [
  "MCP_TOOLS_LIST",
  "SLEEP_MS 30000",
  "RESULT_STATUS ERR",
  "RESULT_MSG SHOULD_HAVE_BEEN_PREEMPTED",
  ""
]

def b2RefuteCommScenario : String := String.intercalate "\n" [
  "MCP_TOOLS_LIST",
  "EXPECT_TOOL lojita_verify_refute",
  "MCP_WRITE_SRC_BLOCK RefuteComm.lean END_REFUTE_B2",
  "import LojitaSys.MathSystem.Base",
  "import LojitaSys.MathSystem.EquationalGroupSys",
  "namespace GateB.RefuteComm",
  "open LojitaSys.MathSystem.Base LojitaSys.MathSystem.EquationalGroupSys",
  "theorem refuteCommWitness : groupMathSys.Refute commGoal := refute_comm",
  "end GateB.RefuteComm",
  "END_REFUTE_B2",
  "EXPECT_ERROR false",
  "MCP_CALL lojita_verify_refute {\"file\":\"src/RefuteComm.lean\",\"specFile\":\"LojitaSys/MathSystem/EquationalGroupSys.lean\",\"specGoalConst\":\"LojitaSys.MathSystem.EquationalGroupSys.commGoal\",\"witnessConst\":\"GateB.RefuteComm.refuteCommWitness\"}",
  "EXPECT_ERROR false",
  "RESULT_STATUS OK",
  "RESULT_ROLE refute",
  "RESULT_FILE src/RefuteComm.lean",
  "RESULT_WITNESS GateB.RefuteComm.refuteCommWitness",
  ""
]

def b3RefuteAllFalseScenario : String := String.intercalate "\n" [
  "MCP_TOOLS_LIST",
  "EXPECT_TOOL lojita_verify_refute",
  "MCP_WRITE_SRC_BLOCK RefuteAllFalse.lean END_REFUTE_B3",
  "import LojitaSys.MathSystem.Base",
  "import LojitaSys.MathSystem.ComputableSys",
  "namespace GateB.RefuteAllFalse",
  "open LojitaSys.MathSystem.Base LojitaSys.MathSystem.ComputableSys",
  "theorem refuteAllFalseWitness : computableSys0.Refute allFalseGoal := refute_allFalseGoal",
  "end GateB.RefuteAllFalse",
  "END_REFUTE_B3",
  "EXPECT_ERROR false",
  "MCP_CALL lojita_verify_refute {\"file\":\"src/RefuteAllFalse.lean\",\"specFile\":\"LojitaSys/MathSystem/ComputableSys.lean\",\"specGoalConst\":\"LojitaSys.MathSystem.ComputableSys.allFalseGoal\",\"witnessConst\":\"GateB.RefuteAllFalse.refuteAllFalseWitness\"}",
  "EXPECT_ERROR false",
  "RESULT_STATUS OK",
  "RESULT_ROLE refute",
  "RESULT_FILE src/RefuteAllFalse.lean",
  "RESULT_WITNESS GateB.RefuteAllFalse.refuteAllFalseWitness",
  ""
]

/- ## 5. Suite C Temporary Docstring Mutation Fixtures -/

def c2TempToolSrc (docTag : String) : String := String.intercalate "\n" [
  "import LojitaCtx.Posix.Types",
  "import LojitaCtx.Posix.Program",
  "import LojitaCtx.Posix.PolyOp",
  "import LojitaSys.Scope.ScopedFs",
  "import LojitaSys.Component.Spec",
  "namespace GateC.TempTool",
  "open LojitaCtx.Posix LojitaSys.Scope.ScopedFs LojitaSys.Component.Spec",
  "/-- Arguments for temporary docstring-sensitivity test tool. -/",
  "structure TempArgs where",
  "  /-- Path argument (" ++ docTag ++ "). -/",
  "  path : String",
  "  deriving Repr, DecidableEq, Inhabited",
  "private def tempRun (ctx : NodeRuntimeCtx) (args : TempArgs) :=",
  "  (readAllowedFileMachine ctx.nodeDir ctx.workspaceDir args.path.toUTF8.data.toList 1 10).map fun",
  "    | .ok bs => ToolOutcome.ok bs",
  "    | .error e => ToolOutcome.err e",
  "/-- Temporary perception tool variant " ++ docTag ++ " for NixOS drvKey determinism gate. -/",
  "def tempReadTool :=",
  "  NativeToolDef.mk \"lojita_temp_read\" .metaPerception",
  "    { opClasses := [.acquire, .observe, .getAttr, .release]",
  "      mutatesOutsideSrc := false, spawnsProcesses := false, requiresParentAuth := false }",
  "    tempRun",
  "end GateC.TempTool",
  ""
]

def c2TempProfileSrc : String := String.intercalate "\n" [
  "import Ownership.Spec",
  "import LojitaSys.Component.Spec",
  "import LojitaSys.Component.Profile",
  "import LojitaSys.Catalog.Profiles.SelfBootstrapProfile",
  "namespace GateC.TempProfile",
  "open Ownership.Spec LojitaSys.Component.Spec LojitaSys.Component.Profile",
  "open LojitaSys.Catalog.Profiles.SelfBootstrapProfile",
  "def leafRole : RoleSpec where",
  "  roleId := \"leaf_closed\"",
  "  allowedScopeKinds := [.metaPerception]",
  "  metaTools := [{ moduleName := \"GateC.TempTool\", declName := \"GateC.TempTool.tempReadTool\" }]",
  "  objectEnv := { mathSys := constructiveWorldPkg, deliverableHasMain := false }",
  "  allowedChildRoles := []",
  "def profile : SystemProfile where",
  "  profileName := \"gate_c_docstring_test\"",
  "  roles := [leafRole]",
  "  rootRole := \"leaf_closed\"",
  "  defaultLeafRole := \"leaf_closed\"",
  "end GateC.TempProfile",
  ""
]

/- ## 6. Suite D Dynamic Fractal Self-Bootstrapping Fixtures (`GateD.DynWorld`) -/

def dynWorldSrc : String := String.intercalate "\n" [
  "import LojitaCtx.ColoredPolycategory",
  "import LojitaCtx.Oracle.Base",
  "import LojitaKernel.Kernel",
  "import LojitaSys.MathSystem.Base",
  "import LojitaSys.MathSystem.Proofs",
  "namespace GateD.DynWorld",
  "open LojitaCtx.ColoredPolycategory LojitaCtx.Oracle LojitaKernel.Kernel",
  "open LojitaSys.MathSystem.Base LojitaSys.MathSystem.Proofs",
  "/-- Three-level causal modality colors `m0 < m1 < m2`. -/",
  "inductive Modality where",
  "  | m0",
  "  | m1",
  "  | m2",
  "  deriving Repr, DecidableEq, Inhabited",
  "/-- Numerical rank embedding of `Modality` into `Nat`. -/",
  "def Modality.rank : Modality → Nat",
  "  | .m0 => 0",
  "  | .m1 => 1",
  "  | .m2 => 2",
  "/-- Directed modality transition generators `step01 : m0 → m1` and `step12 : m1 → m2`. -/",
  "inductive DynRule where",
  "  | step01",
  "  | step12",
  "  deriving Repr, DecidableEq, Inhabited",
  "def DynRule.shapedEdge : DynRule → ShapedBnd Modality × ShapedBnd Modality",
  "  | .step01 => (ShapedBnd.unit .m0, ShapedBnd.unit .m1)",
  "  | .step12 => (ShapedBnd.unit .m1, ShapedBnd.unit .m2)",
  "def DynRule.edge (r : DynRule) : Hyperedge.{0, 0, 0} Modality Modality :=",
  "  (r.shapedEdge.1.toBoundary, r.shapedEdge.2.toBoundary)",
  "abbrev DynTree : ColorTree.{0, 0} := ColorTree.mono Modality _root_.id",
  "def DynPolyBase : ColoredPolycategory.{0, 0} DynTree :=",
  "  ColoredPolycategory.ofType Modality DynRule DynRule.edge",
  "def dynBasePro : Proarrow.{0, 0} DynTree DynTree :=",
  "  .mk DynRule (fun r => .base r.edge)",
  "inductive DynValidChain : ProChain.{0, 0} DynTree DynTree → Prop where",
  "  | nil : DynValidChain (.nil DynTree)",
  "  | step {rest : ProChain.{0, 0} DynTree DynTree} :",
  "      DynValidChain rest → DynValidChain (.cons dynBasePro rest)",
  "private theorem dynValidChain_append {c₁ c₂ : ProChain.{0, 0} DynTree DynTree}",
  "    (h₁ : DynValidChain c₁) (h₂ : DynValidChain c₂) :",
  "    DynValidChain (c₁.append c₂) := by",
  "  induction h₁ with",
  "  | nil => exact h₂",
  "  | step _ ih => exact .step ih",
  "/-- Dynamically bootstrapped 3-modality `PolyDeductionSystem`. -/",
  "def dynPolyDeduction : PolyDeductionSystem.{0, 0} where",
  "  tree         := DynTree",
  "  generators   := DynPolyBase",
  "  ValidWiring  := DynValidChain",
  "  valid_nil    := .nil",
  "  valid_append := fun h₁ h₂ => dynValidChain_append h₁ h₂",
  "/-- Dynamically bootstrapped 3-modality `MathSystem` (`Stmt` = modality hyperedges, `Points` = `PolyDerivation`). -/",
  "def dynMathSys : MathSystem.{1, 1} :=",
  "  dynPolyDeduction.toMathSystem",
  "/-- Provable 2-step derivation goal `m0 → m2`. -/",
  "def validGoal : PolyStmt dynPolyDeduction :=",
  "  (Boundary.unit .m0, Boundary.unit .m2)",
  "/-- Unprovable backward transition goal `m2 → m0`. -/",
  "def invalidGoal : PolyStmt dynPolyDeduction :=",
  "  (Boundary.unit .m2, Boundary.unit .m0)",
  "/-- Positive 2-step derivation witness for `m0 → m2` via cut-eliminated `ProChain`. -/",
  "def proveValid : dynMathSys.Prove validGoal where",
  "  chain := .cons dynBasePro (.single dynBasePro)",
  "  isValid := .step (.step .nil)",
  "  hit := ⟨⟨.step01, .step12, ⟨⟨⟨rfl, rfl⟩⟩⟩⟩, rfl⟩",
  "/-- Semantic model invariant on `Nat` boundaries: non-empty source/target with monotone rank. -/",
  "def RankMono (b₁ b₂ : Boundary.{0, 0} Nat) : Prop :=",
  "  Nonempty b₁.1 ∧ Nonempty b₂.1 ∧ ∀ i j, b₁.2 i ≤ b₂.2 j",
  "private theorem rankMono_trans {b₁ b₂ b₃ : Boundary.{0, 0} Nat}",
  "    (h₁ : RankMono b₁ b₂) (h₂ : RankMono b₂ b₃) : RankMono b₁ b₃ := by",
  "  rcases h₁ with ⟨hA, ⟨m⟩, h12⟩",
  "  rcases h₂ with ⟨_, hC, h23⟩",
  "  exact ⟨hA, hC, fun i j => Nat.le_trans (h12 i m) (h23 m j)⟩",
  "/-- `ColorMap` projecting `DynTree` modalities to `Nat` ranks. -/",
  "def rankColorMap : ColorMap.{0, 0} DynTree (ColorTree.mono Nat _root_.id) :=",
  "  monoColorMap Modality.rank",
  "private def dynBase_sound :",
  "    PolyProfunctorMap rankColorMap.sub rankColorMap.sub dynBasePro (safeShapedModel RankMono) :=",
  "  .mk",
  "    (fun r =>",
  "      match r with",
  "      | .step01 => ⟨(ShapedBnd.unit 0, ShapedBnd.unit 1), ⟨⟨.unit⟩, ⟨.unit⟩, fun _ _ => Nat.zero_le 1⟩⟩",
  "      | .step12 => ⟨(ShapedBnd.unit 1, ShapedBnd.unit 2), ⟨⟨.unit⟩, ⟨.unit⟩, fun _ _ => Nat.le_succ 1⟩⟩)",
  "    (fun r => by cases r <;> exact PolyArrowMap.baseOfEq rankColorMap.sub rankColorMap.sub rfl)",
  "private theorem dynEvalAux_sound {rest : ProChain.{0, 0} DynTree DynTree}",
  "    (hRest : DynValidChain rest) :",
  "    ∀ {P : Proarrow.{0, 0} DynTree DynTree},",
  "      PolyProfunctorMap rankColorMap.sub rankColorMap.sub P (safeShapedModel RankMono) →",
  "      Nonempty (PolyProfunctorMap rankColorMap.sub rankColorMap.sub (evalChainAux P rest) (safeShapedModel RankMono)) := by",
  "  induction hRest with",
  "  | nil => intro P pmP; exact ⟨pmP⟩",
  "  | step _ ih => intro P pmP; rcases ih dynBase_sound with ⟨pmR⟩; exact ⟨vcomp_safeShapedModel Modality.rank RankMono rankMono_trans pmP pmR⟩",
  "/-- Soundness `VirtualCell` theorem: every valid derivation chain in `DynWorld` preserves `RankMono`. -/",
  "theorem dynValidChain_sound (ch : ProChain.{0, 0} DynTree DynTree)",
  "    (hCh : DynValidChain ch) :",
  "    Nonempty (VirtualCell rankColorMap rankColorMap ch (safeShapedModel RankMono)) := by",
  "  cases hCh with",
  "  | nil =>",
  "    exact ⟨.mk",
  "      (fun m => ⟨(ShapedBnd.unit m.rank, ShapedBnd.unit m.rank), ⟨⟨.unit⟩, ⟨.unit⟩, fun _ _ => Nat.le_refl _⟩⟩)",
  "      (fun m => .base rankColorMap.sub rankColorMap.sub (Hyperedge.unary m m))⟩",
  "  | step hRest => exact dynEvalAux_sound hRest dynBase_sound",
  "/-- Countermodel refutation of `m2 → m0` via `refute_by_virtual_countermodel`. -/",
  "theorem refuteInvalid : dynMathSys.Refute invalidGoal := by",
  "  refine refute_by_virtual_countermodel",
  "    rankColorMap (safeShapedModel RankMono) (fun {ch} hV => dynValidChain_sound ch hV) invalidGoal ?_",
  "  rintro ⟨⟨s, t⟩, ⟨_, _, hLe⟩⟩ hEq",
  "  have h1 : s.toBoundary = Boundary.unit (2 : Nat) := congrArg Prod.fst hEq",
  "  have h2 : t.toBoundary = Boundary.unit (0 : Nat) := congrArg Prod.snd hEq",
  "  rw [h1, h2] at hLe",
  "  have hBad : 2 ≤ 0 := hLe PUnit.unit PUnit.unit",
  "  omega",
  "end GateD.DynWorld",
  ""
]

def dynProfileSrc (dynWorldRelPath : String) : String := String.intercalate "\n" [
  "import Ownership.Spec",
  "import LojitaSys.Component.Spec",
  "import LojitaSys.Component.Profile",
  "import LojitaSys.Catalog.Profiles.PureMathProfile",
  "namespace GateD.DynProfile",
  "open Ownership.Spec LojitaSys.Component.Spec LojitaSys.Component.Profile",
  "open LojitaSys.Catalog.Profiles.PureMathProfile",
  "/-- Dynamically bootstrapped 3-modality mathematical system package. -/",
  "def dynWorldPkg : MathSysPkg where",
  "  sysId := \"dyn_modality_world\"",
  "  mathSystemDecl := { moduleName := \"GateD.DynWorld\", declName := \"GateD.DynWorld.dynMathSys\" }",
  "  allowedObjImports := [\"LojitaCtx.ColoredPolycategory\", \"LojitaCtx.Oracle.Base\", \"LojitaKernel.Kernel\", \"LojitaSys.MathSystem\", \"GateD.DynWorld\"]",
  "  worldPreludeFiles := [",
  "    \"LojitaKernel/Kernel.lean\",",
  "    \"LojitaSys/MathSystem/Base.lean\",",
  "    \"LojitaSys/MathSystem/Proofs.lean\",",
  "    \"" ++ dynWorldRelPath ++ "\"",
  "  ]",
  "  highlightedDecls := [",
  "    { moduleName := \"GateD.DynWorld\", declName := \"GateD.DynWorld.validGoal\" },",
  "    { moduleName := \"GateD.DynWorld\", declName := \"GateD.DynWorld.invalidGoal\" },",
  "    { moduleName := \"GateD.DynWorld\", declName := \"GateD.DynWorld.dynValidChain_sound\" }",
  "  ]",
  "  enableEvalFast := true",
  "def profile : SystemProfile :=",
  "  mkPureMathProfile \"dyn_modality_subsystem\" dynWorldPkg",
  "end GateD.DynProfile",
  ""
]

def dChildAScenario : String := String.intercalate "\n" [
  "MCP_TOOLS_LIST",
  "EXPECT_TOOL lojita_write_src",
  "EXPECT_TOOL lojita_verify_mod",
  "FORBID_TOOL lojita_node_wake",
  "MCP_WRITE_SRC_BLOCK DynWorld.lean END_DYN_WORLD",
  dynWorldSrc,
  "END_DYN_WORLD",
  "EXPECT_ERROR false",
  "MCP_CALL lojita_verify_mod {\"file\":\"src/DynWorld.lean\"}",
  "EXPECT_ERROR false",
  "RESULT_STATUS OK",
  "RESULT_ROLE solve",
  "RESULT_FILE src/DynWorld.lean",
  "RESULT_WITNESS GateD.DynWorld.dynValidChain_sound",
  ""
]

def dChildB1SolveScenario : String := String.intercalate "\n" [
  "MCP_TOOLS_LIST",
  "EXPECT_TOOL lojita_verify_mod",
  "MCP_WRITE_SRC_BLOCK SolveDynValid.lean END_DYN_SOLVE",
  "import LojitaSys.MathSystem.Base",
  "import GateD.DynWorld",
  "namespace GateD.SolveDynValid",
  "open LojitaSys.MathSystem.Base GateD.DynWorld",
  "def witnessValid : dynMathSys.Prove validGoal := proveValid",
  "end GateD.SolveDynValid",
  "END_DYN_SOLVE",
  "EXPECT_ERROR false",
  "MCP_CALL lojita_verify_mod {\"file\":\"src/SolveDynValid.lean\",\"specGoalConst\":\"GateD.DynWorld.validGoal\",\"witnessConst\":\"GateD.SolveDynValid.witnessValid\"}",
  "EXPECT_ERROR false",
  "RESULT_STATUS OK",
  "RESULT_ROLE solve",
  "RESULT_FILE src/SolveDynValid.lean",
  "RESULT_WITNESS GateD.SolveDynValid.witnessValid",
  ""
]

def dChildB3RefuteScenario : String := String.intercalate "\n" [
  "MCP_TOOLS_LIST",
  "EXPECT_TOOL lojita_verify_refute",
  "MCP_WRITE_SRC_BLOCK RefuteDynInvalid.lean END_DYN_REFUTE",
  "import LojitaSys.MathSystem.Base",
  "import GateD.DynWorld",
  "namespace GateD.RefuteDynInvalid",
  "open LojitaSys.MathSystem.Base GateD.DynWorld",
  "theorem witnessRefuteInvalid : dynMathSys.Refute invalidGoal := refuteInvalid",
  "end GateD.RefuteDynInvalid",
  "END_DYN_REFUTE",
  "EXPECT_ERROR false",
  "MCP_CALL lojita_verify_refute {\"file\":\"src/RefuteDynInvalid.lean\",\"specGoalConst\":\"GateD.DynWorld.invalidGoal\",\"witnessConst\":\"GateD.RefuteDynInvalid.witnessRefuteInvalid\"}",
  "EXPECT_ERROR false",
  "RESULT_STATUS OK",
  "RESULT_ROLE refute",
  "RESULT_FILE src/RefuteDynInvalid.lean",
  "RESULT_WITNESS GateD.RefuteDynInvalid.witnessRefuteInvalid",
  ""
]

end Gen.LojitaSysGatesBase
