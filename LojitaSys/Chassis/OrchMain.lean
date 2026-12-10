import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.Coalg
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
import LojitaSys.Chassis.CheckpointServer
import LojitaSys.Chassis.McpLoop
import LojitaSys.Chassis.OrchEngine

namespace LojitaSys.Chassis.OrchMain
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Ownership.Spec Ownership.PosixFunctor
open LojitaSys.Closure.Spec LojitaSys.Closure.CodecImpl
open LojitaSys.Chassis.JsonRpc LojitaSys.Chassis.LedgerSpec LojitaSys.Chassis.LedgerProofs
open LojitaSys.Chassis.CheckpointServer LojitaSys.Chassis.McpLoop LojitaSys.Chassis.OrchEngine

/-- CLI flags for `lojita-sys-orch` (v2: polls lazy `CheckpointServer` `pidfd` for deadlock-free multi-wake). -/
structure CliFlags where
  sock?          : Option Bytes := none
  cas?           : Option Bytes := none
  closure?       : Option Bytes := none
  parentClosure? : Option Bytes := none
  parentRole?    : Option Bytes := none
  childRole      : Bytes        := []
  childDir?      : Option Bytes := none
  mode           : Bytes        := utf8Bytes "fresh"
  branchMode     : Bytes        := utf8Bytes "solve"
  backend        : Bytes        := []
  model          : Bytes        := []
  specFile       : Bytes        := []
  specGoal       : Bytes        := []
  witness        : Bytes        := []
  scenario       : Bytes        := []
  ckptSock       : Bytes        := []
  auditKey       : Bytes        := []
  timeout?       : Option Nat   := none
  noCheckpoint   : Bool         := false
  deps           : List Bytes   := []
  premises       : List Bytes   := []
  rest           : List Bytes   := []
  deriving Repr, DecidableEq, Inhabited

private def applyFlagPair (acc : CliFlags) (k v : Bytes) : Option CliFlags :=
  if k == utf8Bytes "--sock" then some { acc with sock? := some v }
  else if k == utf8Bytes "--cas" then some { acc with cas? := some v }
  else if k == utf8Bytes "--closure" then some { acc with closure? := some v }
  else if k == utf8Bytes "--parent-closure" then some { acc with parentClosure? := some v }
  else if k == utf8Bytes "--parent-role" then some { acc with parentRole? := some v }
  else if k == utf8Bytes "--child-role" then some { acc with childRole := v }
  else if k == utf8Bytes "--role" then some { acc with childRole := v }
  else if k == utf8Bytes "--child-dir" then some { acc with childDir? := some v }
  else if k == utf8Bytes "--mode" then some { acc with mode := v }
  else if k == utf8Bytes "--branch-mode" then some { acc with branchMode := v }
  else if k == utf8Bytes "--backend" then some { acc with backend := v }
  else if k == utf8Bytes "--model" then some { acc with model := v }
  else if k == utf8Bytes "--spec-file" then some { acc with specFile := v }
  else if k == utf8Bytes "--spec-goal" then some { acc with specGoal := v }
  else if k == utf8Bytes "--witness" then some { acc with witness := v }
  else if k == utf8Bytes "--scenario" then some { acc with scenario := v }
  else if k == utf8Bytes "--checkpoint-sock" then some { acc with ckptSock := v }
  else if k == utf8Bytes "--audit-key" then some { acc with auditKey := v }
  else if k == utf8Bytes "--timeout" then some { acc with timeout? := JsonRpc.parseNatBytes v }
  else if k == utf8Bytes "--dep" then some { acc with deps := v :: acc.deps }
  else if k == utf8Bytes "--premise" then some { acc with premises := v :: acc.premises }
  else none

private def parseFlagsAux (acc : CliFlags) : (xs : List Bytes) → CliFlags
  | [] =>
    { acc with
      deps     := acc.deps.reverse
      premises := acc.premises.reverse
      rest     := acc.rest.reverse }
  | k :: tl =>
    if k == utf8Bytes "--no-checkpoint" then
      parseFlagsAux { acc with noCheckpoint := true } tl
    else
      match tl with
      | v :: tl2 =>
        match applyFlagPair acc k v with
        | some acc' => parseFlagsAux acc' tl2
        | none      => parseFlagsAux { acc with rest := k :: acc.rest } (v :: tl2)
      | [] => parseFlagsAux { acc with rest := k :: acc.rest } []
termination_by xs => xs.length

private def parseFlags (args : List Bytes) : CliFlags :=
  parseFlagsAux {} args

private def usageText : Bytes := utf8Bytes <| String.intercalate "\n" [
  "Usage: lojita-sys-orch <command> [options] <args...>",
  "Commands:",
  "  init-node          <node_dir>",
  "  ledger-show        <node_dir>",
  "  ledger-put-solved  [--closure H] [--role R] [--spec-file F] [--spec-goal G] [--witness W]",
  "                     [--dep D ...] <node_dir> <key> <main.lean>",
  "  ledger-put-refuted [--closure H] [--role R] [--spec-file F] [--spec-goal G]",
  "                     [--dep D ...] <node_dir> <key> <refute.lean> <witnessDecl>",
  "  wake               [--closure H] [--parent-closure PH] [--parent-role PR] [--child-role CR]",
  "                     [--child-dir CD] [--mode fresh|resume] [--branch-mode solve|refute]",
  "                     [--backend B] [--model M] [--spec-file F] [--spec-goal G]",
  "                     [--witness W] [--scenario S] [--premise K ...] [--dep D ...] [--timeout MS (0/omit=unlimited)]",
  "                     <host_node_dir> <task_key> <prompt_file>",
  "  race               [--closure H] [--parent-closure PH] [--parent-role PR]",
  "                     [--premise K ...] [--dep D ...] [--timeout MS (0/omit=unlimited)]",
  "                     <host_node_dir> <task_key> <branch_conf_file> [...]",
  "  audit              [--checkpoint-sock S] [--audit-key K] <node_dir>",
  ""
]

private def finishOut (isErr : Bool) (msg : Bytes) (code : UInt32) :=
  (writeFdMachine (if isErr then 2 else 1) msg).map fun () => code

private def printRaceOutcomeMachine (out : SysRaceOutcome) :=
  let msg := formatSysRaceOutcome out
  match out with
  | .wonSolved ..           => finishOut false msg 0
  | .alreadySolved ..       => finishOut false msg 0
  | .wonRefuted ..          => finishOut false msg 2
  | .blockedByRefutation .. => finishOut false msg 3
  | .timeout ..             => finishOut true  msg 4
  | .delegationDenied ..    => finishOut true  msg 5
  | .failed ..              => finishOut true  msg 1

private def buildRuntimeCfg (cwd orchBin : Bytes) (env : List (Bytes × Bytes)) (f : CliFlags) :
    OrchRuntimeCfg :=
  let ws := let w := envGet env "LOJITA_WORKSPACE"; if w.isEmpty then cwd else w
  let sock :=
    match f.sock? with
    | some s => resolveAbs cwd s
    | none =>
      let es := envGet env "LOJITA_KERNEL_SOCK"
      if es.isEmpty then joinPath ws (utf8Bytes ".lojita/kerneld.sock") else resolveAbs ws es
  let cas :=
    match f.cas? with
    | some c => resolveAbs cwd c
    | none =>
      let ec := envGet env "LOJITA_CAS_DIR"
      if ec.isEmpty then joinPath ws (utf8Bytes ".lojita/cas") else resolveAbs ws ec
  let closureH :=
    match f.closure? with
    | some h => h
    | none   => envGet env "LOJITA_CLOSURE_HASH"
  let parentClosureH :=
    match f.parentClosure? with
    | some h => h
    | none   => envGet env "LOJITA_CLOSURE_HASH"
  let parentRole :=
    match f.parentRole? with
    | some r => r
    | none   => envGet env "LOJITA_ROLE"
  let asmBin :=
    let a := envGet env "LOJITA_ASSEMBLER_BIN"
    if a.isEmpty then joinPath ws (utf8Bytes ".lojita/lojita-assembler") else resolveAbs ws a
  { workspace         := ws
    kernelSock        := sock
    casDir            := cas
    orchBin           := orchBin
    assemblerBin      := asmBin
    closureHash       := closureH
    parentClosureHash := parentClosureH
    parentRole        := parentRole
    timeoutOverride?  := f.timeout?
    enableCheckpoint  := !f.noCheckpoint }

private def loadBranchSpecsMachine (cwd : Bytes) (paths : List Bytes) :=
  let StepOut := (List Bytes × List SysBranchSpec) ⊕ Except Bytes (List SysBranchSpec)
  PosixMachine.loop (paths, ([] : List SysBranchSpec)) fun (rem, acc) =>
    PosixMachine.doneOr (A := StepOut) <|
      match rem with
      | [] => .inl (.inr (.ok acc.reverse))
      | p :: ps =>
        .inr <|
          (readFileBytesMachine (resolveAbs cwd p)).map fun r =>
            match r with
            | .ok raw  => (Sum.inl (ps, parseSysBranchSpec raw :: acc) : StepOut)
            | .error _ => (Sum.inr (.error (utf8Bytes "READ_BRANCH_SPEC_FAILED: " ++ p)) : StepOut)

private def runInitNodeMachine (cwd nodeDir : Bytes) :=
  let absDir := resolveAbs cwd nodeDir
  (PosixMachine.ofFree (ensureNodeDirsFree absDir)).bind fun r =>
    eitherMachine <|
      match r with
      | .error _ => .inl (finishOut true (utf8Bytes "INIT_NODE_FAILED\n") 1)
      | .ok () =>
        .inr <|
          (loadNodeStateMachine absDir).bind fun st =>
            (saveNodeStateMachine absDir st).bind fun _ =>
              finishOut false (utf8Bytes "OK node=" ++ absDir ++ [10]) 0

private def runLedgerShowMachine (cwd nodeDir : Bytes) :=
  let absDir := resolveAbs cwd nodeDir
  (loadNodeStateMachine absDir).bind fun st =>
    let body :=
      formatLedger st.ledger ++
      utf8Bytes "SESSION\t" ++ st.backend ++ [9] ++ st.sessionRef ++ [9] ++
      st.closureHash ++ [9] ++ st.role ++ [10]
    finishOut false body 0

private def resolveRoleGateMetaMachine (cfg : OrchRuntimeCfg) (roleId : Bytes) :=
  PosixMachine.doneOr (A := Bytes × Bytes × List Bytes) <|
    if cfg.closureHash.isEmpty || roleId.isEmpty then
      .inl ([], [], [])
    else
      let cDir := activeClosureDir cfg.workspace cfg.closureHash
      .inr <|
        (loadRoleManifestMachine cDir roleId).map fun r =>
          match r with
          | .ok rm => (rm.mathSysMod, rm.mathSysDecl, rm.worldPreludeFiles)
          | .error _ => ([], [], [])

private def runLedgerPutMachine (cwd : Bytes) (cfg : OrchRuntimeCfg) (f : CliFlags)
    (nodeDir key targetFile witnessDecl : Bytes) (mode : GateMode) :=
  let absDir := resolveAbs cwd nodeDir
  let roleId := if f.childRole.isEmpty then cfg.parentRole else f.childRole
  (PosixMachine.ofFree (ensureNodeDirsFree absDir)).bind fun _ =>
    (loadNodeStateMachine absDir).bind fun st =>
      eitherMachine <|
        match (nodeCoalg.step st (.checkDispatchGate key [])).1 with
        | .blockedByRefutation rKey rSeal =>
          .inl <| finishOut true
            (utf8Bytes "BLOCKED_BY_REFUTATION premise=" ++ rKey ++
             utf8Bytes " snap=" ++ rSeal.snapHash ++ [10]) 3
        | _ =>
          .inr <|
            (resolveRoleGateMetaMachine cfg roleId).bind fun (msMod, msDecl, preludes) =>
              let gate : TypedWorldGateSpec := {
                mathSysMod        := msMod
                mathSysDecl       := msDecl
                worldPreludeFiles := preludes
                specFile          := if f.specFile.isEmpty then [] else resolveAbs cwd f.specFile
                specGoalConst     := f.specGoal
                candFile          := resolveAbs cwd targetFile
                candWitnessConst  := witnessDecl
                extraDepFiles     := f.deps.map (resolveAbs cwd)
                mode              := mode
              }
              (verifyTypedWorldGate cfg.kernelSock cfg.workspace gate).bind fun vRes =>
                eitherMachine <|
                  match vRes with
                  | .error e => .inl (finishOut true (utf8Bytes "REJECTED: " ++ e ++ [10]) 1)
                  | .ok mSeal =>
                    let stepRes : Bool × NodeState :=
                      match mode with
                      | .prove  => nodeCoalg.step st (.recordSolved key mSeal)
                      | .refute => nodeCoalg.step st (.recordRefuted key mSeal)
                    let okRec : Bool := stepRes.1
                    let st1 : NodeState := stepRes.2
                    .inr <|
                      (saveNodeStateMachine absDir st1).bind fun _ =>
                        if okRec then
                          let tag := match mode with
                            | .prove  => utf8Bytes "OK_SOLVED key="
                            | .refute => utf8Bytes "OK_REFUTED key="
                          let line := tag ++ key ++ utf8Bytes " mod=" ++ mSeal.modName ++
                                      utf8Bytes " snap=" ++ mSeal.snapHash ++ [10]
                          finishOut false line 0
                        else
                          finishOut true (utf8Bytes "REJECTED: LEDGER_MUTUAL_EXCLUSION_CONFLICT\n") 3

private def runWakeMachine (cwd : Bytes) (cfg : OrchRuntimeCfg) (f : CliFlags)
    (hostNodeDir taskKey promptFile : Bytes) :=
  let absHost := resolveAbs cwd hostNodeDir
  let absChild :=
    match f.childDir? with
    | some cd => resolveAbs cwd cd
    | none    => absHost
  let br : SysBranchSpec := {
    name          := utf8Bytes "wake"
    role          := f.branchMode
    childRole     := f.childRole
    closureHash   := cfg.closureHash
    kind          := utf8Bytes "persist"
    dir           := absChild
    mode          := f.mode
    backend       := f.backend
    model         := f.model
    promptFile    := resolveAbs cwd promptFile
    specFile      := if f.specFile.isEmpty then [] else resolveAbs cwd f.specFile
    specGoalConst := f.specGoal
    witness       := f.witness
    deps          := []
    scenarioFile  := if f.scenario.isEmpty then [] else resolveAbs cwd f.scenario
  }
  (wakeChildMachine cfg absHost absChild taskKey f.premises (f.deps.map (resolveAbs cwd)) br).bind
    printRaceOutcomeMachine

private def runRaceMachine (cwd : Bytes) (cfg : OrchRuntimeCfg) (f : CliFlags)
    (hostNodeDir taskKey : Bytes) (branchFiles : List Bytes) :=
  let absHost := resolveAbs cwd hostNodeDir
  (loadBranchSpecsMachine cwd branchFiles).bind fun bRes =>
    eitherMachine <|
      match bRes with
      | .error e => .inl (finishOut true (utf8Bytes "FAILED: " ++ e ++ [10]) 1)
      | .ok specs =>
        .inr <|
          (raceBranchesMachine cfg absHost taskKey f.premises (f.deps.map (resolveAbs cwd)) specs).bind
            printRaceOutcomeMachine

private def runAuditMachine (cwd : Bytes) (f : CliFlags) (nodeDir : Bytes) :=
  let absDir := resolveAbs cwd nodeDir
  (auditNodeMachine absDir f.ckptSock f.auditKey).bind fun report =>
    finishOut false report 0

private def runServeCheckpointMachine (msBytes logPath reportKey auditKey : Bytes)
    (parentFd? : Option Fd) :=
  let idleMs? : Option Nat :=
    match JsonRpc.parseNatBytes msBytes with
    | some 0  => none
    | some ms => some ms
    | none    => some 200
  serveCheckpointLoopMachine 3 idleMs? logPath { reportKey := reportKey, auditKey := auditKey } parentFd?

private inductive ParsedCmd where
  | initNode         (nodeDir : Bytes)
  | ledgerShow       (nodeDir : Bytes)
  | ledgerPutSolved  (flags : CliFlags) (nodeDir key mainFile : Bytes)
  | ledgerPutRefuted (flags : CliFlags) (nodeDir key refuteFile witnessDecl : Bytes)
  | wake             (flags : CliFlags) (hostDir taskKey promptFile : Bytes)
  | race             (flags : CliFlags) (hostDir taskKey : Bytes) (branchFiles : List Bytes)
  | audit            (flags : CliFlags) (nodeDir : Bytes)
  | serveCheckpoint  (msBytes logPath reportKey auditKey : Bytes) (parentFd? : Option Fd)
  | badUsage
  deriving Inhabited

private def parseCommand : List Bytes → ParsedCmd
  | [] => .badUsage
  | cmd :: rawTail =>
    if cmd == utf8Bytes "--serve-checkpoint" then
      match rawTail with
      | [msB, lp, rk, ak] => .serveCheckpoint msB lp rk ak none
      | [msB, lp, rk, ak, flag, fdB] =>
        if flag == utf8Bytes "--parent-fd" then
          .serveCheckpoint msB lp rk ak (JsonRpc.parseNatBytes fdB)
        else .badUsage
      | _ => .badUsage
    else
      let f := parseFlags rawTail
      if cmd == utf8Bytes "init-node" || cmd == utf8Bytes "init" then
        match f.rest with | [d] => .initNode d | _ => .badUsage
      else if cmd == utf8Bytes "ledger-show" then
        match f.rest with | [d] => .ledgerShow d | _ => .badUsage
      else if cmd == utf8Bytes "ledger-put-solved" then
        match f.rest with | [d, k, m] => .ledgerPutSolved f d k m | _ => .badUsage
      else if cmd == utf8Bytes "ledger-put-refuted" then
        match f.rest with | [d, k, rf, w] => .ledgerPutRefuted f d k rf w | _ => .badUsage
      else if cmd == utf8Bytes "wake" then
        match f.rest with | [d, k, p] => .wake f d k p | _ => .badUsage
      else if cmd == utf8Bytes "race" then
        match f.rest with | d :: k :: b1 :: bs => .race f d k (b1 :: bs) | _ => .badUsage
      else if cmd == utf8Bytes "audit" then
        match f.rest with | [d] => .audit f d | _ => .badUsage
      else .badUsage

def app :=
  (PosixMachine.ofFree (A := Bytes × Bytes × List (Bytes × Bytes) × ParsedCmd) do
    let cwdRes : Ret Bytes ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
    let cwd : Bytes := match cwdRes with | .ok p => p | _ => utf8Bytes "."
    let a0Res : Ret Bytes ← FreeSys.call (PolyOp.getAttr .argv0).toSys hEnv
    let orchBin : Bytes := match a0Res with | .ok p => resolveAbs cwd p | _ => utf8Bytes "lojita-sys-orch"
    let envRes : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
    let env : List (Bytes × Bytes) := match envRes with | .ok xs => xs | _ => []
    let argsRes : Ret (List Bytes) ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
    let args : List Bytes := match argsRes with | .ok xs => xs | _ => []
    return (cwd, orchBin, env, parseCommand args)
  ).bind fun (cwd, orchBin, env, cmd) =>
    eitherMachine <|
      match cmd with
      | .initNode d =>
        .inl (eitherMachine (.inl (eitherMachine (.inl (runInitNodeMachine cwd d)))))
      | .ledgerShow d =>
        .inl (eitherMachine (.inl (eitherMachine (.inr (runLedgerShowMachine cwd d)))))
      | .ledgerPutSolved f d k m =>
        .inl (eitherMachine (.inr (eitherMachine (.inl (runLedgerPutMachine cwd (buildRuntimeCfg cwd orchBin env f) f d k m f.witness .prove)))))
      | .ledgerPutRefuted f d k rf w =>
        .inl (eitherMachine (.inr (eitherMachine (.inr (runLedgerPutMachine cwd (buildRuntimeCfg cwd orchBin env f) f d k rf w .refute)))))
      | .wake f d k p =>
        .inr (eitherMachine (.inl (eitherMachine (.inl (runWakeMachine cwd (buildRuntimeCfg cwd orchBin env f) f d k p)))))
      | .race f d k bs =>
        .inr (eitherMachine (.inl (eitherMachine (.inr (runRaceMachine cwd (buildRuntimeCfg cwd orchBin env f) f d k bs)))))
      | .audit f d =>
        .inr (eitherMachine (.inr (eitherMachine (.inl (runAuditMachine cwd f d)))))
      | .serveCheckpoint msB lp rk ak pfd? =>
        .inr (eitherMachine (.inr (eitherMachine (.inr (eitherMachine (.inl (runServeCheckpointMachine msB lp rk ak pfd?)))))))
      | .badUsage =>
        .inr (eitherMachine (.inr (eitherMachine (.inr (eitherMachine (.inr (finishOut true usageText 2)))))))

end LojitaSys.Chassis.OrchMain
