import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.PosixFunctor
import Ownership.PosixFunctor
import LojitaOrch.Spec
import LojitaOrch.PosixFunctor

namespace LojitaOrch.Main
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Ownership.PosixFunctor LojitaOrch.Spec LojitaOrch.PosixFunctor

/-
# 分形持久节点编排静态 ELF 入口（`LojitaOrch.Main`）

由本工作区常驻 `lojita-kerneld build-exe` 静态编译并签发 `ExeSeal`，
100% 依托冻结 IO（`LojitaCtx.Posix`），零 `IO.*`、零外部运行时依赖。

支持子命令：
- `init <node_dir>`
- `verify [--sock S] [--dep D ...] <main.lean>`
- `verify-refute [--sock S] [--dep D ...] [--spec T] <refute.lean> <witnessDecl>`
- `build-exe [--sock S] [--cas C] [--dep D ...] <main.lean> <Entry.QName> [outBin]`
- `ledger-show <node_dir>`
- `ledger-put-solved [--sock S] [--dep D ...] <node_dir> <key> <main.lean>`
- `ledger-put-refuted [--sock S] [--dep D ...] [--spec T] <node_dir> <key> <refute.lean> <witnessDecl>`
- `wake [options] <node_dir> <task_key> <prompt_file>`
- `race [options] <host_node_dir> <task_key> <branch_conf_file> [...]`
-/

structure CliFlags where
  sock?    : Option Bytes := none
  cas?     : Option Bytes := none
  mode     : Bytes        := asciiBytes "resume"
  role     : Bytes        := asciiBytes "solve"
  backend  : Bytes        := []
  model    : Bytes        := []
  witness  : Bytes        := []
  specType : Bytes        := []
  timeout? : Option Nat   := none
  deps     : List Bytes   := []
  premises : List Bytes   := []
  rest     : List Bytes   := []

private def parseFlagsAux (acc : CliFlags) : List Bytes → CliFlags
  | [] => { acc with deps := acc.deps.reverse, premises := acc.premises.reverse, rest := acc.rest.reverse }
  | k :: v :: tl =>
    if k == asciiBytes "--sock" then parseFlagsAux { acc with sock? := some v } tl
    else if k == asciiBytes "--cas" then parseFlagsAux { acc with cas? := some v } tl
    else if k == asciiBytes "--mode" then parseFlagsAux { acc with mode := v } tl
    else if k == asciiBytes "--role" then parseFlagsAux { acc with role := v } tl
    else if k == asciiBytes "--backend" then parseFlagsAux { acc with backend := v } tl
    else if k == asciiBytes "--model" then parseFlagsAux { acc with model := v } tl
    else if k == asciiBytes "--witness" then parseFlagsAux { acc with witness := v } tl
    else if k == asciiBytes "--spec" then parseFlagsAux { acc with specType := v } tl
    else if k == asciiBytes "--timeout" then parseFlagsAux { acc with timeout? := parseNat v } tl
    else if k == asciiBytes "--dep" then parseFlagsAux { acc with deps := v :: acc.deps } tl
    else if k == asciiBytes "--premise" then parseFlagsAux { acc with premises := v :: acc.premises } tl
    else parseFlagsAux { acc with rest := k :: acc.rest } (v :: tl)
  | [x] => parseFlagsAux { acc with rest := x :: acc.rest } []

private def parseFlags (args : List Bytes) : CliFlags :=
  parseFlagsAux {} args

private def usageText : Bytes := asciiBytes <| String.intercalate "\n" [
  "Usage: lojita-orch <command> [options] <args...>",
  "Commands:",
  "  init               <node_dir>",
  "  verify             [--sock S] [--dep D ...] <main.lean>",
  "  verify-refute      [--sock S] [--dep D ...] [--spec T] <refute.lean> <witnessDecl>",
  "  build-exe          [--sock S] [--cas C] [--dep D ...] <main.lean> <Entry.QName> [outBin]",
  "  ledger-show        <node_dir>",
  "  ledger-put-solved  [--sock S] [--dep D ...] <node_dir> <key> <main.lean>",
  "  ledger-put-refuted [--sock S] [--dep D ...] [--spec T] <node_dir> <key> <refute.lean> <witnessDecl>",
  "  wake               [--mode resume|fresh] [--role solve|refute] [--backend B] [--model M]",
  "                     [--premise K ...] [--dep D ...] [--timeout MS] [--witness W] [--spec T]",
  "                     <node_dir> <task_key> <prompt_file>",
  "  race               [--premise K ...] [--dep D ...] [--timeout MS]",
  "                     <host_node_dir> <task_key> <branch_conf_file> [<branch_conf_file> ...]",
  ""
]

private def finishOut (isErr : Bool) (msg : Bytes) (code : UInt32) :=
  (writeFdMachine (if isErr then 2 else 1) msg).map fun () => code

private def printRaceOutcomeMachine (out : RaceOutcome) :=
  match out with
  | .blocked rKey rSeal =>
    let line := asciiBytes "BLOCKED refuted_key=" ++ rKey ++
                asciiBytes " mod=" ++ rSeal.modName ++
                asciiBytes " snap=" ++ rSeal.snapHash ++ [10]
    finishOut false line 3
  | .wonSolved bName mSeal ses =>
    let line := asciiBytes "WON_SOLVED branch=" ++ bName ++
                asciiBytes " mod=" ++ mSeal.modName ++
                asciiBytes " snap=" ++ mSeal.snapHash ++
                asciiBytes " session=" ++ ses ++ [10]
    finishOut false line 0
  | .wonRefuted bName rSeal ses =>
    let line := asciiBytes "WON_REFUTED branch=" ++ bName ++
                asciiBytes " mod=" ++ rSeal.modName ++
                asciiBytes " snap=" ++ rSeal.snapHash ++
                asciiBytes " session=" ++ ses ++ [10]
    finishOut false line 2
  | .timeout detail =>
    finishOut true (asciiBytes "TIMEOUT: " ++ detail ++ [10]) 4
  | .failed detail =>
    finishOut true (asciiBytes "FAILED: " ++ detail ++ [10]) 1

private def loadBranchSpecsMachine (cwd : Bytes) (paths : List Bytes) :=
  let StepOut := (List Bytes × List BranchSpec) ⊕ Except Bytes (List BranchSpec)
  PosixMachine.loop (paths, ([] : List BranchSpec)) fun (rem, acc) =>
    PosixMachine.doneOr (A := StepOut) <|
      match rem with
      | [] => .inl (.inr (.ok acc.reverse))
      | p :: ps =>
        .inr <|
          (readFileBytesMachine (resolveAbs cwd p)).map fun r =>
            match r with
            | .ok raw  => (Sum.inl (ps, parseBranchSpec raw :: acc) : StepOut)
            | .error _ => (Sum.inr (.error (asciiBytes "READ_BRANCH_SPEC_FAILED: " ++ p)) : StepOut)

private def runInitMachine (cwd : Bytes) (nodeDir : Bytes) :=
  let absDir := resolveAbs cwd nodeDir
  (PosixMachine.ofFree (ensureNodeDirsFree absDir)).bind fun r =>
    eitherMachine <|
      match r with
      | .error _ => .inl (finishOut true (asciiBytes "INIT_FAILED\n") 1)
      | .ok () =>
        .inr <|
          (loadNodeStateMachine absDir).bind fun st =>
            (saveNodeStateMachine absDir st).bind fun _ =>
              finishOut false (asciiBytes "OK node=" ++ absDir ++ [10]) 0

private def runVerifyMachine (cwd : Bytes) (flags : CliFlags) (mainFile : Bytes) :=
  (loadEffectiveConfigMachine cwd cwd).bind fun cfg =>
    let sock := (flags.sock?.map (resolveAbs cwd)).getD cfg.kernelSock
    let deps := flags.deps.map (resolveAbs cwd)
    (verifyModuleMachine sock deps (resolveAbs cwd mainFile)).bind fun
      | .ok mSeal =>
        let line := asciiBytes "OK mod=" ++ mSeal.modName ++ asciiBytes " snap=" ++ mSeal.snapHash ++ [10]
        finishOut false line 0
      | .error e =>
        finishOut true (asciiBytes "REJECTED: " ++ e ++ [10]) 1

private def runVerifyRefuteMachine (cwd : Bytes) (flags : CliFlags) (refuteFile witnessDecl : Bytes) :=
  (loadEffectiveConfigMachine cwd cwd).bind fun cfg =>
    let sock := (flags.sock?.map (resolveAbs cwd)).getD cfg.kernelSock
    let deps := flags.deps.map (resolveAbs cwd)
    (verifyRefuteMachine sock deps (resolveAbs cwd refuteFile) witnessDecl flags.specType).bind fun
      | .ok rSeal =>
        let line := asciiBytes "OK_REFUTED mod=" ++ rSeal.modName ++ asciiBytes " snap=" ++ rSeal.snapHash ++ [10]
        finishOut false line 0
      | .error e =>
        finishOut true (asciiBytes "REJECTED: " ++ e ++ [10]) 1

private def runBuildExeMachine (cwd : Bytes) (flags : CliFlags) (mainFile entry outBin : Bytes) :=
  (loadEffectiveConfigMachine cwd cwd).bind fun cfg =>
    let sock := (flags.sock?.map (resolveAbs cwd)).getD cfg.kernelSock
    let cas  := (flags.cas?.map (resolveAbs cwd)).getD cfg.casDir
    let deps := flags.deps.map (resolveAbs cwd)
    let outAbs := if outBin.isEmpty then [] else resolveAbs cwd outBin
    (buildExeAndSealMachine sock cas deps (resolveAbs cwd mainFile) entry outAbs).bind fun
      | .ok eSeal =>
        let line := asciiBytes "OK binBlob=" ++ eSeal.binBlobHash ++ asciiBytes " entry=" ++ eSeal.entry ++ [10]
        finishOut false line 0
      | .error e =>
        finishOut true (asciiBytes "REJECTED: " ++ e ++ [10]) 1

private def runLedgerShowMachine (cwd nodeDir : Bytes) :=
  let absDir := resolveAbs cwd nodeDir
  (loadNodeStateMachine absDir).bind fun st =>
    let body := formatLedger st.ledger ++
                asciiBytes "SESSION\t" ++ st.backend ++ [9] ++ st.sessionRef ++ [10]
    finishOut false body 0

private def runLedgerPutSolvedMachine (cwd : Bytes) (flags : CliFlags) (nodeDir key mainFile : Bytes) :=
  let absDir := resolveAbs cwd nodeDir
  (loadEffectiveConfigMachine cwd absDir).bind fun cfg =>
    let sock := (flags.sock?.map (resolveAbs cwd)).getD cfg.kernelSock
    let deps := flags.deps.map (resolveAbs cwd)
    (PosixMachine.ofFree (ensureNodeDirsFree absDir)).bind fun _ =>
      (loadNodeStateMachine absDir).bind fun st =>
        eitherMachine <|
          match (nodeCoalg.step st (.checkGate key [])).1 with
          | some (rKey, rSeal) =>
            .inl <| finishOut true
              (asciiBytes "BLOCKED refuted_key=" ++ rKey ++ asciiBytes " snap=" ++ rSeal.snapHash ++ [10]) 3
          | none =>
            .inr <|
              (verifyModuleMachine sock deps (resolveAbs cwd mainFile)).bind fun vRes =>
                eitherMachine <|
                  match vRes with
                  | .error e => .inl (finishOut true (asciiBytes "REJECTED: " ++ e ++ [10]) 1)
                  | .ok mSeal =>
                    let stepRes := nodeCoalg.step st (.recordSolved key mSeal)
                    let okRec : Bool := stepRes.1
                    let st1 : NodeState := stepRes.2
                    .inr <|
                      (saveNodeStateMachine absDir st1).bind fun _ =>
                        if okRec then
                          let line := asciiBytes "OK_SOLVED key=" ++ key ++
                                      asciiBytes " mod=" ++ mSeal.modName ++
                                      asciiBytes " snap=" ++ mSeal.snapHash ++ [10]
                          finishOut false line 0
                        else
                          finishOut true (asciiBytes "REJECTED: REFUTED_CONFLICT\n") 3

private def runLedgerPutRefutedMachine (cwd : Bytes) (flags : CliFlags)
    (nodeDir key refuteFile witnessDecl : Bytes) :=
  let absDir := resolveAbs cwd nodeDir
  (loadEffectiveConfigMachine cwd absDir).bind fun cfg =>
    let sock := (flags.sock?.map (resolveAbs cwd)).getD cfg.kernelSock
    let deps := flags.deps.map (resolveAbs cwd)
    (PosixMachine.ofFree (ensureNodeDirsFree absDir)).bind fun _ =>
      (loadNodeStateMachine absDir).bind fun st =>
        (verifyRefuteMachine sock deps (resolveAbs cwd refuteFile) witnessDecl flags.specType).bind fun vRes =>
          eitherMachine <|
            match vRes with
            | .error e => .inl (finishOut true (asciiBytes "REJECTED: " ++ e ++ [10]) 1)
            | .ok rSeal =>
              let st1 := (nodeCoalg.step st (.recordRefuted key rSeal)).2
              .inr <|
                (saveNodeStateMachine absDir st1).bind fun _ =>
                  let line := asciiBytes "OK_REFUTED key=" ++ key ++
                              asciiBytes " mod=" ++ rSeal.modName ++
                              asciiBytes " snap=" ++ rSeal.snapHash ++ [10]
                  finishOut false line 0

private def runWakeMachine (cwd orchBin : Bytes) (flags : CliFlags) (nodeDir taskKey promptFile : Bytes) :=
  let absDir := resolveAbs cwd nodeDir
  (loadEffectiveConfigMachine cwd absDir).bind fun cfg0 =>
    let cfg :=
      { cfg0 with
        kernelSock := (flags.sock?.map (resolveAbs cwd)).getD cfg0.kernelSock
        casDir     := (flags.cas?.map (resolveAbs cwd)).getD cfg0.casDir }
    let br : BranchSpec := {
      name       := asciiBytes "wake"
      role       := flags.role
      kind       := asciiBytes "persist"
      dir        := absDir
      mode       := flags.mode
      backend    := flags.backend
      model      := flags.model
      promptFile := promptFile
      witness    := flags.witness
      specType   := flags.specType
      deps       := []
    }
    (raceBranchesMachine cwd orchBin absDir cfg taskKey flags.premises flags.deps flags.timeout? [br]).bind
      printRaceOutcomeMachine

private def runRaceMachine (cwd orchBin : Bytes) (flags : CliFlags)
    (hostNodeDir taskKey : Bytes) (branchFiles : List Bytes) :=
  let absHost := resolveAbs cwd hostNodeDir
  (loadEffectiveConfigMachine cwd absHost).bind fun cfg0 =>
    let cfg :=
      { cfg0 with
        kernelSock := (flags.sock?.map (resolveAbs cwd)).getD cfg0.kernelSock
        casDir     := (flags.cas?.map (resolveAbs cwd)).getD cfg0.casDir }
    (loadBranchSpecsMachine cwd branchFiles).bind fun bRes =>
      eitherMachine <|
        match bRes with
        | .error e => .inl (finishOut true (asciiBytes "FAILED: " ++ e ++ [10]) 1)
        | .ok specs =>
          .inr <|
            (raceBranchesMachine cwd orchBin absHost cfg taskKey flags.premises flags.deps flags.timeout? specs).bind
              printRaceOutcomeMachine

private inductive ParsedCmd where
  | init             (nodeDir : Bytes)
  | verify           (flags : CliFlags) (mainFile : Bytes)
  | verifyRefute     (flags : CliFlags) (refuteFile witnessDecl : Bytes)
  | buildExe         (flags : CliFlags) (mainFile entry outBin : Bytes)
  | ledgerShow       (nodeDir : Bytes)
  | ledgerPutSolved  (flags : CliFlags) (nodeDir key mainFile : Bytes)
  | ledgerPutRefuted (flags : CliFlags) (nodeDir key refuteFile witnessDecl : Bytes)
  | wake             (flags : CliFlags) (nodeDir taskKey promptFile : Bytes)
  | race             (flags : CliFlags) (hostDir taskKey : Bytes) (branchFiles : List Bytes)
  | badUsage

private def parseCommand : List Bytes → ParsedCmd
  | [] => .badUsage
  | cmd :: rawTail =>
    let f := parseFlags rawTail
    if cmd == asciiBytes "init" then
      match f.rest with | [d] => .init d | _ => .badUsage
    else if cmd == asciiBytes "verify" then
      match f.rest with | [m] => .verify f m | _ => .badUsage
    else if cmd == asciiBytes "verify-refute" then
      match f.rest with | [rf, w] => .verifyRefute f rf w | _ => .badUsage
    else if cmd == asciiBytes "build-exe" then
      match f.rest with
      | [m, e]      => .buildExe f m e []
      | [m, e, out] => .buildExe f m e out
      | _           => .badUsage
    else if cmd == asciiBytes "ledger-show" then
      match f.rest with | [d] => .ledgerShow d | _ => .badUsage
    else if cmd == asciiBytes "ledger-put-solved" then
      match f.rest with | [d, k, m] => .ledgerPutSolved f d k m | _ => .badUsage
    else if cmd == asciiBytes "ledger-put-refuted" then
      match f.rest with | [d, k, rf, w] => .ledgerPutRefuted f d k rf w | _ => .badUsage
    else if cmd == asciiBytes "wake" then
      match f.rest with | [d, k, p] => .wake f d k p | _ => .badUsage
    else if cmd == asciiBytes "race" then
      match f.rest with | d :: k :: b1 :: bs => .race f d k (b1 :: bs) | _ => .badUsage
    else .badUsage

def app :=
  (PosixMachine.ofFree (A := Bytes × Bytes × ParsedCmd) do
    let cwdRes : Ret Bytes ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
    let cwd : Bytes := match cwdRes with | .ok p => p | _ => asciiBytes "."
    let a0Res : Ret Bytes ← FreeSys.call (PolyOp.getAttr .argv0).toSys hEnv
    let orchBin : Bytes := match a0Res with | .ok p => resolveAbs cwd p | _ => asciiBytes "lojita-orch"
    let argsRes : Ret (List Bytes) ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
    let args : List Bytes := match argsRes with | .ok xs => xs | _ => []
    return (cwd, orchBin, parseCommand args)
  ).bind fun (cwd, orchBin, cmd) =>
    eitherMachine <|
      match cmd with
      | .init d => .inl (eitherMachine (.inl (runInitMachine cwd d)))
      | .verify f m => .inl (eitherMachine (.inr (eitherMachine (.inl (runVerifyMachine cwd f m)))))
      | .verifyRefute f rf w =>
          .inl (eitherMachine (.inr (eitherMachine (.inr (eitherMachine (.inl (runVerifyRefuteMachine cwd f rf w)))))))
      | .buildExe f m e o =>
          .inl (eitherMachine (.inr (eitherMachine (.inr (eitherMachine (.inr (runBuildExeMachine cwd f m e o)))))))
      | .ledgerShow d => .inr (eitherMachine (.inl (runLedgerShowMachine cwd d)))
      | .ledgerPutSolved f d k m =>
          .inr (eitherMachine (.inr (eitherMachine (.inl (runLedgerPutSolvedMachine cwd f d k m)))))
      | .ledgerPutRefuted f d k rf w =>
          .inr (eitherMachine (.inr (eitherMachine (.inr (eitherMachine (.inl (runLedgerPutRefutedMachine cwd f d k rf w)))))))
      | .wake f d k p =>
          .inr (eitherMachine (.inr (eitherMachine (.inr (eitherMachine (.inr (eitherMachine (.inl (runWakeMachine cwd orchBin f d k p)))))))))
      | .race f d k bs =>
          .inr (eitherMachine (.inr (eitherMachine (.inr (eitherMachine (.inr (eitherMachine (.inr (eitherMachine (.inl (runRaceMachine cwd orchBin f d k bs)))))))))))
      | .badUsage =>
          .inr (eitherMachine (.inr (eitherMachine (.inr (eitherMachine (.inr (eitherMachine (.inr (eitherMachine (.inr (finishOut true usageText 2)))))))))))

end LojitaOrch.Main
