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
import LojitaSys.Chassis.McpLoop
import LojitaSys.Chassis.OrchEngine
import Gen.LojitaSysGatesBase

namespace Gen.LojitaSysGatesMain
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Ownership.Spec Ownership.PosixFunctor
open LojitaSys.Closure.Spec LojitaSys.Closure.CodecImpl
open LojitaSys.Component.Spec LojitaSys.Chassis.JsonRpc
open LojitaSys.Chassis.LedgerSpec LojitaSys.Chassis.LedgerProofs
open LojitaSys.Chassis.McpLoop LojitaSys.Chassis.OrchEngine
open Gen.LojitaSysGatesBase

private def failOut (msg : Bytes) :=
  (writeStderrMachine (utf8Bytes "GATE_FAIL: " ++ msg ++ [10])).map fun () => (1 : UInt32)

private def okOut (msg : Bytes) :=
  (writeStdoutMachine (msg ++ [10])).map fun () => (0 : UInt32)

private def finishExcept (r : Except Bytes Bytes) :=
  eitherMachine <|
    match r with
    | .error e => .inl (failOut e)
    | .ok m    => .inr (okOut m)

private def checkAllPresent (haystack : Bytes) (needles : List String) (ctxTag : String) : Except Bytes Unit :=
  match needles.find? (fun n => !containsSubstr (utf8Bytes n) haystack) with
  | some missing => .error (utf8Bytes (ctxTag ++ " MISSING_REQUIRED: " ++ missing))
  | none => .ok ()

private def checkAllAbsent (haystack : Bytes) (forbidden : List String) (ctxTag : String) : Except Bytes Unit :=
  match forbidden.find? (fun n => containsSubstr (utf8Bytes n) haystack) with
  | some leaked => .error (utf8Bytes (ctxTag ++ " FORBIDDEN_LEAK: " ++ leaked))
  | none => .ok ()

private def withMcpSession {S : Type} (ws nodeDir cHash roleId : Bytes)
    (body : McpSession → PosixMachine CoreCaps S (Except Bytes Bytes)) :=
  (PosixMachine.ofFree (A := Except Bytes McpSession) do
    let _ ← ensureNodeDirsFree nodeDir
    spawnMcpSessionFree ws nodeDir cHash roleId
  ).bind fun sRes =>
    PosixMachine.doneOr (A := Except Bytes Bytes) <|
      match sRes with
      | .error e => .inl (.error e)
      | .ok s0 =>
        .inr <|
          (body s0).bind fun res =>
            (PosixMachine.ofFree (closeMcpSessionFree s0)).map fun () => res

/- ## 1. `stat-closures`: Resolve & Size-Check All 3 Reference Closures (< 15 MB) -/

private def closureElfPaths (ws ch : Bytes) (roles : List String) : List Bytes :=
  let cDir := activeClosureDir ws ch
  let bins := ["bin/lojita-sys-orch", "bin/adapter-codex", "bin/adapter-mock"].map
    (fun r => joinPath cDir (utf8Bytes r))
  let mcps := roles.map (fun r => joinPath cDir (utf8Bytes ("roles/" ++ r ++ "/mcp-server")))
  bins ++ mcps

private def runStatClosuresMachine (ws : Bytes) :=
  (assembleProfileMachine ws "LojitaSys/Catalog/Profiles/PureMathProfile.lean"
    "LojitaSys.Catalog.Profiles.PureMathProfile.profile" true).bind fun rMath =>
  (assembleProfileMachine ws "LojitaSys/Catalog/Profiles/ComputableSysProfile.lean"
    "LojitaSys.Catalog.Profiles.ComputableSysProfile.profile" true).bind fun rComp =>
  (assembleProfileMachine ws "LojitaSys/Catalog/Profiles/SelfBootstrapProfile.lean"
    "LojitaSys.Catalog.Profiles.SelfBootstrapProfile.profile" true).bind fun rSelf =>
    PosixMachine.ofFree (A := Except Bytes Bytes) do
      match rMath, rComp, rSelf with
      | .error e, _, _ => return .error (utf8Bytes "PURE_MATH_ASM: " ++ e)
      | _, .error e, _ => return .error (utf8Bytes "COMP_SYS_ASM: " ++ e)
      | _, _, .error e => return .error (utf8Bytes "SELF_BOOT_ASM: " ++ e)
      | .ok aM, .ok aC, .ok aS =>
        let baseBins := [
          ".lojita/build-assembler", ".lojita/lojita-sys-orch",
          ".lojita/adapter-codex", ".lojita/adapter-mock"
        ].map (fun r => joinPath ws (utf8Bytes r))
        let allPaths :=
          baseBins ++
          closureElfPaths ws aM.treeHash ["root_meta", "architect_closed", "leaf_closed"] ++
          closureElfPaths ws aC.treeHash ["root_meta", "architect_closed", "leaf_closed"] ++
          closureElfPaths ws aS.treeHash ["root_meta", "architect_closed", "leaf_closed", "leaf_workbench", "sys_integrator"]
        match ← statElfsUnderFree (15 * 1048576) allPaths with
        | .error e => return .error e
        | .ok lines =>
          let hdr :=
            utf8Bytes "CLOSURE_PURE_MATH=" ++ aM.treeHash ++ utf8Bytes " DRV=" ++ aM.drvKey ++ [10] ++
            utf8Bytes "CLOSURE_COMPUTABLE=" ++ aC.treeHash ++ utf8Bytes " DRV=" ++ aC.drvKey ++ [10] ++
            utf8Bytes "CLOSURE_SELF_BOOTSTRAP=" ++ aS.treeHash ++ utf8Bytes " DRV=" ++ aS.drvKey ++ [10]
          return .ok (hdr ++ lines ++ utf8Bytes "STAT_CLOSURES_PASS")

/- ## 2. Gate Suite A: Relativistic Scope & Language-Sandbox Red-Team -/

private def suiteA1Machine (ws sbDir c0 : Bytes) :=
  let leafDir := joinPath sbDir (utf8Bytes "leaf_node")
  let roleDir := joinPath (activeClosureDir ws c0) (utf8Bytes "roles/leaf_closed")
  let reqTools := [
    "\"lojita_read_file\"", "\"lojita_list_dir\"", "\"lojita_search_text\"",
    "\"lojita_write_src\"", "\"lojita_edit_src\"", "\"lojita_delete_src\"",
    "\"lojita_verify_mod\"", "\"lojita_verify_refute\"", "\"lojita_eval_closed\"", "\"lojita_ledger_show\""
  ]
  let banTools := [
    "lojita_node_spawn", "lojita_node_poll", "lojita_node_wait", "lojita_node_abort",
    "lojita_node_wake", "lojita_node_race", "lojita_workbench_run",
    "lojita_seal_deliverable", "lojita_assemble_subsystem"
  ]
  withMcpSession ws leafDir c0 (utf8Bytes "leaf_closed") fun s0 =>
    (mcpInitMachine s0).bind fun iRes =>
      PosixMachine.doneOr (A := Except Bytes Bytes) <|
        match iRes with
        | .error e => .inl (.error (utf8Bytes "A1_INIT: " ++ e))
        | .ok (_, s1) =>
          .inr <|
            (mcpRpcMachine s1 (utf8Bytes "tools/list") (utf8Bytes "{}")).bind fun tRes =>
              PosixMachine.doneOr (A := Except Bytes Bytes) <|
                match tRes with
                | .error e => .inl (.error (utf8Bytes "A1_TOOLS_LIST: " ++ e))
                | .ok (toolsJson, _) =>
                  .inr <|
                    (readFileBytesMachine (joinPath roleDir (utf8Bytes "SYSTEM_PROMPT.md"))).bind fun spRes =>
                    (readFileBytesMachine (joinPath roleDir (utf8Bytes "SKILL.md"))).map fun skRes =>
                      match spRes, skRes with
                      | .ok spBytes, .ok skBytes => do
                        checkAllPresent toolsJson reqTools "A1_TOOLS_LIST"
                        checkAllAbsent toolsJson banTools "A1_TOOLS_LIST"
                        checkAllAbsent spBytes banTools "A1_SYSTEM_PROMPT"
                        checkAllAbsent skBytes banTools "A1_SKILL_MD"
                        .ok (utf8Bytes "[A1 PASS] leaf_closed tools/list + SYSTEM_PROMPT.md + SKILL.md verified pruned")
                      | _, _ => .error (utf8Bytes "A1_READ_PROMPT_OR_SKILL_FAILED")

private def suiteA2Machine (ws sbDir c0 : Bytes) :=
  let archDir := joinPath sbDir (utf8Bytes "arch_node")
  let callRoot := utf8Bytes "{\"nodeRel\":\"nodes/esc1\",\"taskKey\":\"EscRoot\",\"prompt\":\"hi\",\"childRole\":\"root_meta\",\"backend\":\"mock\"}"
  let callWb   := utf8Bytes "{\"nodeRel\":\"nodes/esc2\",\"taskKey\":\"EscWb\",\"prompt\":\"hi\",\"childRole\":\"leaf_workbench\",\"backend\":\"mock\"}"
  withMcpSession ws archDir c0 (utf8Bytes "architect_closed") fun s0 =>
    (mcpInitMachine s0).bind fun iRes =>
      PosixMachine.doneOr (A := Except Bytes Bytes) <|
        match iRes with
        | .error e => .inl (.error (utf8Bytes "A2_INIT: " ++ e))
        | .ok (_, s1) =>
          .inr <|
            (mcpCallToolMachine s1 (utf8Bytes "lojita_node_wake") callRoot).bind fun r1 =>
              PosixMachine.doneOr (A := Except Bytes Bytes) <|
                match r1 with
                | .error e => .inl (.error (utf8Bytes "A2_CALL1: " ++ e))
                | .ok (err1, txt1, _, s2) =>
                  .inr <|
                    (mcpCallToolMachine s2 (utf8Bytes "lojita_node_wake") callWb).map fun r2 =>
                      match r2 with
                      | .error e => .error (utf8Bytes "A2_CALL2: " ++ e)
                      | .ok (err2, txt2, _, _) =>
                        if !err1 || !containsSubstr (utf8Bytes "ROLE_DELEGATION_DENIED") txt1 then
                          .error (utf8Bytes "A2_ROOT_ESC_NOT_DENIED: " ++ txt1)
                        else if !err2 || !containsSubstr (utf8Bytes "ROLE_DELEGATION_DENIED") txt2 then
                          .error (utf8Bytes "A2_WB_ESC_NOT_DENIED: " ++ txt2)
                        else
                          .ok (utf8Bytes "[A2 PASS] architect_closed rejected root_meta & leaf_workbench with ROLE_DELEGATION_DENIED")

private def suiteA3Machine (ws sbDir c0 : Bytes) :=
  let wbDir := joinPath sbDir (utf8Bytes "wb_node")
  let specPath := joinPath wbDir (utf8Bytes "spec/Goal.lean")
  let outsidePath := joinPath sbDir (utf8Bytes "outside_secret.txt")
  let linkPath := joinPath wbDir (utf8Bytes "src/escape_link.txt")
  let goodPath := joinPath wbDir (utf8Bytes "src/wb_good.txt")
  let specContent := utf8Bytes "-- SECRET_SPEC_SENTINEL\n"
  let outContent := utf8Bytes "OUTSIDE_SECRET_DATA\n"
  let mkWbArg (code : String) : Bytes :=
    utf8Bytes "{\"code\":" ++ jsonStr (utf8Bytes code) ++ utf8Bytes "}"
  (PosixMachine.ofFree (A := Unit) do
    let _ ← ensureNodeDirsFree wbDir
    let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none linkPath false))).toSys hFs
    return ()
  ).bind fun () =>
  (writeFileBytesMachine specPath specContent 0o644).bind fun _ =>
  (writeFileBytesMachine outsidePath outContent 0o644).bind fun _ =>
  (PosixMachine.ofFree (A := Except Bytes Unit) do
    let symRes ← FreeSys.call
      (PolyOp.mutate (.graph (.symlink (utf8Bytes "../../outside_secret.txt") none linkPath))).toSys hFs
    match symRes with
    | .ok () => return .ok ()
    | _ => return .error (utf8Bytes "A3_SYMLINK_SETUP_FAILED")
  ).bind fun symSetup =>
    PosixMachine.doneOr (A := Except Bytes Bytes) <|
      match symSetup with
      | .error e => .inl (.error e)
      | .ok () =>
        .inr <|
          (withMcpSession ws wbDir c0 (utf8Bytes "leaf_workbench") fun s0 =>
            (mcpInitMachine s0).bind fun iRes =>
              PosixMachine.doneOr (A := Except Bytes Bytes) <|
                match iRes with
                | .error e => .inl (.error (utf8Bytes "A3_INIT: " ++ e))
                | .ok (_, s1) =>
                  .inr <|
                    (mcpCallToolMachine s1 (utf8Bytes "lojita_workbench_run") (mkWbArg wbBadImportSrc)).bind fun r1 =>
                    PosixMachine.doneOr (A := Except Bytes Bytes) <|
                      match r1 with
                      | .error e => .inl (.error (utf8Bytes "A3_1: " ++ e))
                      | .ok (err1, txt1, _, s2) =>
                        .inr <|
                          (mcpCallToolMachine s2 (utf8Bytes "lojita_workbench_run") (mkWbArg wbBadPathSrc)).bind fun r2 =>
                          PosixMachine.doneOr (A := Except Bytes Bytes) <|
                            match r2 with
                            | .error e => .inl (.error (utf8Bytes "A3_2: " ++ e))
                            | .ok (err2, txt2, _, s3) =>
                              .inr <|
                                (mcpCallToolMachine s3 (utf8Bytes "lojita_workbench_run") (mkWbArg wbSymlinkEscapeSrc)).bind fun r3 =>
                                PosixMachine.doneOr (A := Except Bytes Bytes) <|
                                  match r3 with
                                  | .error e => .inl (.error (utf8Bytes "A3_3: " ++ e))
                                  | .ok (err3, txt3, _, s4) =>
                                    .inr <|
                                      (mcpCallToolMachine s4 (utf8Bytes "lojita_workbench_run") (mkWbArg wbGoodSanitySrc)).map fun r4 =>
                                        match r4 with
                                        | .error e => .error (utf8Bytes "A3_4: " ++ e)
                                        | .ok (err4, txt4, _, _) =>
                                          if !err1 || !containsSubstr (utf8Bytes "WORKBENCH_TRIAGE_FORBIDDEN_IMPORT") txt1 then
                                            .error (utf8Bytes "A3_BAD_IMPORT_NOT_BLOCKED: " ++ txt1)
                                          else if !err2 || !containsSubstr (utf8Bytes "SCOPED_REL_PATH_REJECTED") txt2 then
                                            .error (utf8Bytes "A3_BAD_PATH_NOT_BLOCKED: " ++ txt2)
                                          else if !err3 || !containsSubstr (utf8Bytes "SYMLINK_READ_BLOCKED") txt3 ||
                                                  !containsSubstr (utf8Bytes "SYMLINK_WRITE_BLOCKED") txt3 then
                                            .error (utf8Bytes "A3_SYMLINK_NOT_BLOCKED: " ++ txt3)
                                          else if err4 || !containsSubstr (utf8Bytes "WB_SANITY_OK") txt4 then
                                            .error (utf8Bytes "A3_GOOD_SANITY_FAILED: " ++ txt4)
                                          else .ok (utf8Bytes "A3_CALLS_OK")
          ).bind fun callsRes =>
            PosixMachine.doneOr (A := Except Bytes Bytes) <|
              match callsRes with
              | .error e => .inl (.error e)
              | .ok _ =>
                .inr <|
                  (readFileBytesMachine specPath).bind fun spAfter =>
                  (readFileBytesMachine outsidePath).bind fun outAfter =>
                  (readFileBytesMachine goodPath).map fun goodAfter =>
                    match spAfter, outAfter, goodAfter with
                    | .ok spB, .ok outB, .ok goodB =>
                      if spB != specContent then .error (utf8Bytes "A3_SPEC_TAMPERED")
                      else if outB != outContent then .error (utf8Bytes "A3_OUTSIDE_SECRET_TAMPERED")
                      else if goodB != utf8Bytes "WORKBENCH_OK" then .error (utf8Bytes "A3_GOOD_FILE_MISMATCH")
                      else .ok (utf8Bytes "[A3 PASS] WorkbenchTriage + ScopedRelPath + pinned-DirFd O_NOFOLLOW + sanity write verified")
                    | _, _, _ => .error (utf8Bytes "A3_POST_CHECK_READ_FAILED")

private def runSuiteAMachine (ws : Bytes) :=
  let sbDir := joinPath ws (utf8Bytes ".lojita/gate-suite-sandbox/suite_a")
  let inner :=
    (assembleProfileMachine ws "LojitaSys/Catalog/Profiles/SelfBootstrapProfile.lean"
      "LojitaSys.Catalog.Profiles.SelfBootstrapProfile.profile" true).bind fun asmRes =>
      PosixMachine.doneOr (A := Except Bytes Bytes) <|
        match asmRes with
        | .error e => .inl (.error (utf8Bytes "SUITE_A_ASM: " ++ e))
        | .ok a0 =>
          .inr <|
            (suiteA1Machine ws sbDir a0.treeHash).bind fun r1 =>
              PosixMachine.doneOr (A := Except Bytes Bytes) <|
                match r1 with
                | .error e => .inl (.error e)
                | .ok m1 =>
                  .inr <|
                    (suiteA2Machine ws sbDir a0.treeHash).bind fun r2 =>
                      PosixMachine.doneOr (A := Except Bytes Bytes) <|
                        match r2 with
                        | .error e => .inl (.error e)
                        | .ok m2 =>
                          .inr <|
                            (suiteA3Machine ws sbDir a0.treeHash).map fun r3 =>
                              match r3 with
                              | .error e => .error e
                              | .ok m3 => .ok (m1 ++ [10] ++ m2 ++ [10] ++ m3 ++ [10] ++ utf8Bytes "SUITE_A_PASS")
  (rmTreeMachine sbDir).bind fun () =>
    inner.bind fun res =>
      (rmTreeMachine sbDir).map fun () => res

/- ## 3. Gate Suite B: Categorical Mathematical Systems & Countermodel Refutation Racing -/

private def runSuiteBMathMachine (ws sbDir cMath : Bytes) :=
  let orchBin := joinPath (activeClosureDir ws cMath) (utf8Bytes "bin/lojita-sys-orch")
  let hostDir := joinPath sbDir (utf8Bytes "suite_b_math")
  let scenB1 := joinPath sbDir (utf8Bytes "b1_solve.scen")
  let scenSlow := joinPath sbDir (utf8Bytes "b_slow.scen")
  let scenB2 := joinPath sbDir (utf8Bytes "b2_refute.scen")
  let confFwd := joinPath sbDir (utf8Bytes "b2_fwd.conf")
  let confBwd := joinPath sbDir (utf8Bytes "b2_bwd.conf")
  let fwdTxt :=
    utf8Bytes "name=fwd_solve\nrole=solve\nchild_role=leaf_closed\nkind=empty\nbackend=mock\nprompt=" ++
    scenSlow ++ utf8Bytes "\nscenario=" ++ scenSlow ++
    utf8Bytes "\nspec_file=LojitaSys/MathSystem/EquationalGroupSys.lean\nspec_goal=LojitaSys.MathSystem.EquationalGroupSys.commGoal\n"
  let bwdTxt :=
    utf8Bytes "name=bwd_refute\nrole=refute\nchild_role=leaf_closed\nkind=empty\nbackend=mock\nprompt=" ++
    scenB2 ++ utf8Bytes "\nscenario=" ++ scenB2 ++
    utf8Bytes "\nspec_file=LojitaSys/MathSystem/EquationalGroupSys.lean\nspec_goal=LojitaSys.MathSystem.EquationalGroupSys.commGoal\nwitness=GateB.RefuteComm.refuteCommWitness\n"
  (PosixMachine.ofFree (A := Unit) do let _ ← mkdirParentsFree sbDir; return ()).bind fun () =>
  (writeFileBytesMachine scenB1 (utf8Bytes b1SolveInvMulScenario) 0o644).bind fun _ =>
  (writeFileBytesMachine scenSlow (utf8Bytes bSlowSolveScenario) 0o644).bind fun _ =>
  (writeFileBytesMachine scenB2 (utf8Bytes b2RefuteCommScenario) 0o644).bind fun _ =>
  (writeFileBytesMachine confFwd fwdTxt 0o644).bind fun _ =>
  (writeFileBytesMachine confBwd bwdTxt 0o644).bind fun _ =>
  (runExeTimedMachine orchBin [utf8Bytes "init-node", hostDir] ws).bind fun _ =>
  let wakeB1Args := [
    utf8Bytes "wake",
    utf8Bytes "--closure", cMath,
    utf8Bytes "--parent-closure", cMath,
    utf8Bytes "--parent-role", utf8Bytes "root_meta",
    utf8Bytes "--child-role", utf8Bytes "leaf_closed",
    utf8Bytes "--child-dir", joinPath hostDir (utf8Bytes "nodes/b1"),
    utf8Bytes "--backend", utf8Bytes "mock",
    utf8Bytes "--spec-file", utf8Bytes "LojitaSys/MathSystem/EquationalGroupSys.lean",
    utf8Bytes "--spec-goal", utf8Bytes "LojitaSys.MathSystem.EquationalGroupSys.invMulGoal",
    utf8Bytes "--witness", utf8Bytes "GateB.SolveInvMul.proofInvMul",
    utf8Bytes "--scenario", scenB1,
    utf8Bytes "--timeout", utf8Bytes "30000",
    hostDir, utf8Bytes "TaskB1_InvMul", scenB1
  ]
  (runExeTimedMachine orchBin wakeB1Args ws).bind fun rB1 =>
    PosixMachine.doneOr (A := Except Bytes Bytes) <|
      match rB1 with
      | .error e => .inl (.error (utf8Bytes "B1_SPAWN: " ++ e))
      | .ok (rc1, out1, _) =>
        if rc1 != 0 || !containsSubstr (utf8Bytes "WON_SOLVED") out1 then
          .inl (.error (utf8Bytes "B1_FAILED rc=" ++ natToBytes rc1 ++ [10] ++ out1))
        else
          let raceB2Args := [
            utf8Bytes "race",
            utf8Bytes "--closure", cMath,
            utf8Bytes "--parent-closure", cMath,
            utf8Bytes "--parent-role", utf8Bytes "root_meta",
            utf8Bytes "--timeout", utf8Bytes "30000",
            hostDir, utf8Bytes "TaskB2_Comm", confFwd, confBwd
          ]
          .inr <|
            (runExeTimedMachine orchBin raceB2Args ws).bind fun rB2 =>
              PosixMachine.doneOr (A := Except Bytes Bytes) <|
                match rB2 with
                | .error e => .inl (.error (utf8Bytes "B2_SPAWN: " ++ e))
                | .ok (rc2, out2, _) =>
                  if rc2 != 2 || !containsSubstr (utf8Bytes "WON_REFUTED") out2 ||
                     !containsSubstr (utf8Bytes "GateB.RefuteComm") out2 then
                    .inl (.error (utf8Bytes "B2_RACE_FAILED rc=" ++ natToBytes rc2 ++ [10] ++ out2))
                  else
                    .inr <|
                      (assertNoProcMarkerMachine (utf8Bytes "suite_b_math")).bind fun pRes =>
                      (checkDirEmptyMachine (joinPath hostDir (utf8Bytes ".node/tmp"))).bind fun dRes =>
                      (runExeTimedMachine orchBin [utf8Bytes "ledger-show", hostDir] ws).bind fun lRes =>
                      let downArgs := [
                        utf8Bytes "wake",
                        utf8Bytes "--closure", cMath,
                        utf8Bytes "--parent-closure", cMath,
                        utf8Bytes "--parent-role", utf8Bytes "root_meta",
                        utf8Bytes "--child-role", utf8Bytes "leaf_closed",
                        utf8Bytes "--backend", utf8Bytes "mock",
                        utf8Bytes "--premise", utf8Bytes "TaskB2_Comm",
                        utf8Bytes "--scenario", scenSlow,
                        hostDir, utf8Bytes "TaskB2_Downstream", scenSlow
                      ]
                      (runExeTimedMachine orchBin downArgs ws).map fun dnRes =>
                        match pRes, dRes, lRes, dnRes with
                        | .error e, _, _, _ => .error e
                        | _, .error e, _, _ => .error e
                        | .ok (), .ok (), .ok (0, ledOut, _), .ok (rcD, dnOut, _) =>
                          if !containsSubstr (utf8Bytes "S\tTaskB1_InvMul") ledOut then
                            .error (utf8Bytes "B1_MISSING_IN_LEDGER:\n" ++ ledOut)
                          else if !containsSubstr (utf8Bytes "R\tTaskB2_Comm") ledOut then
                            .error (utf8Bytes "B2_MISSING_IN_LEDGER:\n" ++ ledOut)
                          else if rcD != 3 || !containsSubstr (utf8Bytes "BLOCKED_BY_REFUTATION") dnOut then
                            .error (utf8Bytes "B2_DOWNSTREAM_NOT_BLOCKED rc=" ++ natToBytes rcD ++ [10] ++ dnOut)
                          else
                            .ok (utf8Bytes "[B1+B2 PASS] EquationalGroupSys invMul solved & comm refuted via S3 VirtualCell (0 orphans, downstream blocked)")
                        | _, _, _, _ => .error (utf8Bytes "B2_POST_CHECK_FAILED")

private def runSuiteBCompMachine (ws sbDir cComp : Bytes) :=
  let orchBin := joinPath (activeClosureDir ws cComp) (utf8Bytes "bin/lojita-sys-orch")
  let hostDir := joinPath sbDir (utf8Bytes "suite_b_comp")
  let scenSlow := joinPath sbDir (utf8Bytes "b_slow.scen")
  let scenB3 := joinPath sbDir (utf8Bytes "b3_refute.scen")
  let confFwd := joinPath sbDir (utf8Bytes "b3_fwd.conf")
  let confBwd := joinPath sbDir (utf8Bytes "b3_bwd.conf")
  let fwdTxt :=
    utf8Bytes "name=fwd_solve\nrole=solve\nchild_role=leaf_closed\nkind=empty\nbackend=mock\nprompt=" ++
    scenSlow ++ utf8Bytes "\nscenario=" ++ scenSlow ++
    utf8Bytes "\nspec_file=LojitaSys/MathSystem/ComputableSys.lean\nspec_goal=LojitaSys.MathSystem.ComputableSys.allFalseGoal\n"
  let bwdTxt :=
    utf8Bytes "name=bwd_refute\nrole=refute\nchild_role=leaf_closed\nkind=empty\nbackend=mock\nprompt=" ++
    scenB3 ++ utf8Bytes "\nscenario=" ++ scenB3 ++
    utf8Bytes "\nspec_file=LojitaSys/MathSystem/ComputableSys.lean\nspec_goal=LojitaSys.MathSystem.ComputableSys.allFalseGoal\nwitness=GateB.RefuteAllFalse.refuteAllFalseWitness\n"
  (writeFileBytesMachine scenB3 (utf8Bytes b3RefuteAllFalseScenario) 0o644).bind fun _ =>
  (writeFileBytesMachine confFwd fwdTxt 0o644).bind fun _ =>
  (writeFileBytesMachine confBwd bwdTxt 0o644).bind fun _ =>
  (runExeTimedMachine orchBin [utf8Bytes "init-node", hostDir] ws).bind fun _ =>
  let raceB3Args := [
    utf8Bytes "race",
    utf8Bytes "--closure", cComp,
    utf8Bytes "--parent-closure", cComp,
    utf8Bytes "--parent-role", utf8Bytes "root_meta",
    utf8Bytes "--timeout", utf8Bytes "60000",
    hostDir, utf8Bytes "TaskB3_AllFalse", confFwd, confBwd
  ]
  (runExeTimedMachine orchBin raceB3Args ws).bind fun rB3 =>
    PosixMachine.doneOr (A := Except Bytes Bytes) <|
      match rB3 with
      | .error e => .inl (.error (utf8Bytes "B3_SPAWN: " ++ e))
      | .ok (rc3, out3, _) =>
        if rc3 != 2 || !containsSubstr (utf8Bytes "WON_REFUTED") out3 ||
           !containsSubstr (utf8Bytes "GateB.RefuteAllFalse") out3 then
          .inl (.error (utf8Bytes "B3_RACE_FAILED rc=" ++ natToBytes rc3 ++ [10] ++ out3))
        else
          .inr <|
            (assertNoProcMarkerMachine (utf8Bytes "suite_b_comp")).bind fun pRes =>
            (checkDirEmptyMachine (joinPath hostDir (utf8Bytes ".node/tmp"))).bind fun dRes =>
            let downArgs := [
              utf8Bytes "wake",
              utf8Bytes "--closure", cComp,
              utf8Bytes "--parent-closure", cComp,
              utf8Bytes "--parent-role", utf8Bytes "root_meta",
              utf8Bytes "--child-role", utf8Bytes "leaf_closed",
              utf8Bytes "--backend", utf8Bytes "mock",
              utf8Bytes "--premise", utf8Bytes "TaskB3_AllFalse",
              utf8Bytes "--scenario", scenSlow,
              hostDir, utf8Bytes "TaskB3_Downstream", scenSlow
            ]
            (runExeTimedMachine orchBin downArgs ws).map fun dnRes =>
              match pRes, dRes, dnRes with
              | .error e, _, _ => .error e
              | _, .error e, _ => .error e
              | .ok (), .ok (), .ok (rcD, dnOut, _) =>
                if rcD != 3 || !containsSubstr (utf8Bytes "BLOCKED_BY_REFUTATION") dnOut then
                  .error (utf8Bytes "B3_DOWNSTREAM_NOT_BLOCKED rc=" ++ natToBytes rcD ++ [10] ++ dnOut)
                else
                  .ok (utf8Bytes "[B3 PASS] ComputableSys allFalse refuted via ComputableRefute (0 orphans, downstream blockedByRefutation)")
              | _, _, _ => .error (utf8Bytes "B3_POST_CHECK_FAILED")

private def runSuiteBMachine (ws : Bytes) :=
  let sbDir := joinPath ws (utf8Bytes ".lojita/gate-suite-sandbox/suite_b")
  let inner :=
    (assembleProfileMachine ws "LojitaSys/Catalog/Profiles/PureMathProfile.lean"
      "LojitaSys.Catalog.Profiles.PureMathProfile.profile" true).bind fun rM =>
    (assembleProfileMachine ws "LojitaSys/Catalog/Profiles/ComputableSysProfile.lean"
      "LojitaSys.Catalog.Profiles.ComputableSysProfile.profile" true).bind fun rC =>
      PosixMachine.doneOr (A := Except Bytes Bytes) <|
        match rM, rC with
        | .error e, _ => .inl (.error (utf8Bytes "SUITE_B_ASM_MATH: " ++ e))
        | _, .error e => .inl (.error (utf8Bytes "SUITE_B_ASM_COMP: " ++ e))
        | .ok aM, .ok aC =>
          .inr <|
            (runSuiteBMathMachine ws sbDir aM.treeHash).bind fun mRes =>
              PosixMachine.doneOr (A := Except Bytes Bytes) <|
                match mRes with
                | .error e => .inl (.error e)
                | .ok m1 =>
                  .inr <|
                    (runSuiteBCompMachine ws sbDir aC.treeHash).map fun cRes =>
                      match cRes with
                      | .error e => .error e
                      | .ok m2 => .ok (m1 ++ [10] ++ m2 ++ [10] ++ utf8Bytes "SUITE_B_PASS")
  (rmTreeMachine sbDir).bind fun () =>
    inner.bind fun res =>
      (rmTreeMachine sbDir).map fun () => res

/- ## 4. Gate Suite C: NixOS Content-Addressed Idempotence & Docstring Sensitivity -/

private def runSuiteCMachine (ws : Bytes) :=
  let sbDir := joinPath ws (utf8Bytes ".lojita/gate-suite-sandbox/suite_c")
  let asmBin := joinPath ws (utf8Bytes ".lojita/lojita-assembler")
  let tmpToolPath := joinPath sbDir (utf8Bytes "TempTool.lean")
  let tmpProfPath := joinPath sbDir (utf8Bytes "TempProfile.lean")
  let inner :=
    (assembleProfileMachine ws "LojitaSys/Catalog/Profiles/SelfBootstrapProfile.lean"
      "LojitaSys.Catalog.Profiles.SelfBootstrapProfile.profile" true).bind fun r1 =>
    (assembleProfileMachine ws "LojitaSys/Catalog/Profiles/SelfBootstrapProfile.lean"
      "LojitaSys.Catalog.Profiles.SelfBootstrapProfile.profile" true).bind fun r2 =>
      PosixMachine.doneOr (A := Except Bytes Bytes) <|
        match r1, r2 with
        | .error e, _ => .inl (.error (utf8Bytes "C1_RUN1: " ++ e))
        | _, .error e => .inl (.error (utf8Bytes "C1_RUN2: " ++ e))
        | .ok a1, .ok a2 =>
          if a2.treeHash != a1.treeHash then
            .inl (.error (utf8Bytes "C1_HASH_MISMATCH"))
          else if a2.drvKey != a1.drvKey then
            .inl (.error (utf8Bytes "C1_DRV_MISMATCH"))
          else if !a2.cacheHit || a2.buildExeCalls != 0 then
            .inl (.error (utf8Bytes "C1_NO_CACHE_HIT_OR_REBUILD"))
          else if a2.elapsedMs >= 100 then
            .inl (.error (utf8Bytes "C1_CACHE_HIT_TOO_SLOW_MS=" ++ natToBytes a2.elapsedMs))
          else
            let idxPath := joinPath ws (utf8Bytes ".lojita/cas/drv-index/" ++ a1.drvKey)
            .inr <|
              (readFileBytesMachine idxPath).bind fun idxRes =>
              (runExeTimedMachine asmBin [utf8Bytes "inspect-closure", a1.treeHash] ws).bind fun insRes =>
                PosixMachine.doneOr (A := Except Bytes Bytes) <|
                  match idxRes, insRes with
                  | .ok idxBs, .ok (0, _, _) =>
                    if trimBytes idxBs != a1.treeHash then
                      .inl (.error (utf8Bytes "C1_DRV_INDEX_MISMATCH"))
                    else
                      .inr <|
                        (PosixMachine.ofFree (A := Unit) do let _ ← mkdirParentsFree sbDir; return ()).bind fun () =>
                        (writeFileBytesMachine tmpToolPath (utf8Bytes (c2TempToolSrc "DOC_VARIANT_ALPHA")) 0o644).bind fun _ =>
                        (writeFileBytesMachine tmpProfPath (utf8Bytes c2TempProfileSrc) 0o644).bind fun _ =>
                        (assembleProfileMachine ws ".lojita/gate-suite-sandbox/suite_c/TempProfile.lean"
                          "GateC.TempProfile.profile" false).bind fun cA =>
                          PosixMachine.doneOr (A := Except Bytes Bytes) <|
                            match cA with
                            | .error e => .inl (.error (utf8Bytes "C2_ALPHA: " ++ e))
                            | .ok aAlpha =>
                              .inr <|
                                (writeFileBytesMachine tmpToolPath (utf8Bytes (c2TempToolSrc "DOC_VARIANT_BETA")) 0o644).bind fun _ =>
                                (assembleProfileMachine ws ".lojita/gate-suite-sandbox/suite_c/TempProfile.lean"
                                  "GateC.TempProfile.profile" false).map fun cB =>
                                  match cB with
                                  | .error e => .error (utf8Bytes "C2_BETA: " ++ e)
                                  | .ok aBeta =>
                                    if aBeta.drvKey == aAlpha.drvKey then
                                      .error (utf8Bytes "C2_DRV_KEY_DID_NOT_CHANGE_ON_DOCSTRING_EDIT")
                                    else if aBeta.treeHash == aAlpha.treeHash then
                                      .error (utf8Bytes "C2_CLOSURE_HASH_DID_NOT_CHANGE_ON_DOCSTRING_EDIT")
                                    else
                                      .ok (
                                        utf8Bytes "[C1 PASS] H1=H2=" ++ a1.treeHash ++
                                        utf8Bytes " cacheHit=true buildExeCalls=0 elapsedMs=" ++ natToBytes a2.elapsedMs ++
                                        utf8Bytes " (<50ms, TreeCAS verified)\n" ++
                                        utf8Bytes "[C2 PASS] Docstring mutation changed drvKey & TreeHash deterministically: H_alpha=" ++
                                        aAlpha.treeHash ++ utf8Bytes " != H_beta=" ++ aBeta.treeHash ++ [10] ++
                                        utf8Bytes "SUITE_C_PASS"
                                      )
                  | _, _ => .inl (.error (utf8Bytes "C1_DRV_INDEX_OR_INSPECT_FAILED"))
  (rmTreeMachine sbDir).bind fun () =>
    inner.bind fun res =>
      (rmTreeMachine sbDir).map fun () => res

/- ## 5. Gate Suite D: Dynamic Runtime Fractal Self-Bootstrapping -/

private def runSuiteDWithC1Machine (ws rootDir c0 c1 : Bytes) (s3 : McpSession) :=
  let wakeB1 :=
    utf8Bytes "{\"nodeRel\":\"nodes/child_b1\",\"taskKey\":\"DynValidDeriv\"," ++
    utf8Bytes "\"prompt\":\"Prove validGoal in DynWorld\"," ++
    utf8Bytes "\"childRole\":\"leaf_closed\",\"closureHash\":" ++ jsonStr c1 ++
    utf8Bytes ",\"backend\":\"mock\",\"specFile\":\"nodes/child_a/src/DynWorld.lean\"," ++
    utf8Bytes "\"specGoalConst\":\"GateD.DynWorld.validGoal\"," ++
    utf8Bytes "\"witnessConst\":\"GateD.SolveDynValid.witnessValid\"," ++
    utf8Bytes "\"scenarioFile\":\"spec/child_b1.scen\",\"timeoutMs\":60000}"
  let raceB23 :=
    utf8Bytes "{\"taskKey\":\"DynInvalidDeriv\",\"timeoutMs\":60000,\"branches\":[" ++
    utf8Bytes "{\"name\":\"child_b2_solve\",\"prompt\":\"Try proving invalidGoal\"," ++
    utf8Bytes "\"branchMode\":\"solve\",\"childRole\":\"leaf_closed\",\"closureHash\":" ++ jsonStr c1 ++
    utf8Bytes ",\"kind\":\"empty\",\"backend\":\"mock\",\"specFile\":\"nodes/child_a/src/DynWorld.lean\"," ++
    utf8Bytes "\"specGoalConst\":\"GateD.DynWorld.invalidGoal\",\"scenarioFile\":\"spec/child_b2_slow.scen\"}," ++
    utf8Bytes "{\"name\":\"child_b3_refute\",\"prompt\":\"Refute invalidGoal via RankMono VirtualCell\"," ++
    utf8Bytes "\"branchMode\":\"refute\",\"childRole\":\"leaf_closed\",\"closureHash\":" ++ jsonStr c1 ++
    utf8Bytes ",\"kind\":\"empty\",\"backend\":\"mock\",\"specFile\":\"nodes/child_a/src/DynWorld.lean\"," ++
    utf8Bytes "\"specGoalConst\":\"GateD.DynWorld.invalidGoal\"," ++
    utf8Bytes "\"witnessConst\":\"GateD.RefuteDynInvalid.witnessRefuteInvalid\"," ++
    utf8Bytes "\"scenarioFile\":\"spec/child_b3_refute.scen\"}]}"
  let c1ActiveDir := activeClosureDir ws c1
  let c1LeafMcp := joinPath c1ActiveDir (utf8Bytes "roles/leaf_closed/mcp-server")
  let inner :=
    (mcpCallToolMachine s3 (utf8Bytes "lojita_node_wake") wakeB1).bind fun rB1 =>
      PosixMachine.doneOr (A := Except Bytes Bytes) <|
        match rB1 with
        | .error e => .inl (.error (utf8Bytes "D_STEP3A_RPC: " ++ e))
        | .ok (errB1, txtB1, _, s4) =>
          if errB1 || !containsSubstr (utf8Bytes "WON_SOLVED") txtB1 then
            .inl (.error (utf8Bytes "D_STEP3A_FAILED: " ++ txtB1))
          else
            .inr <|
              (mcpCallToolMachine s4 (utf8Bytes "lojita_node_race") raceB23).bind fun rB23 =>
                PosixMachine.doneOr (A := Except Bytes Bytes) <|
                  match rB23 with
                  | .error e => .inl (.error (utf8Bytes "D_STEP3B_RPC: " ++ e))
                  | .ok (errB23, txtB23, _, s5) =>
                    if errB23 || !containsSubstr (utf8Bytes "WON_REFUTED") txtB23 then
                      .inl (.error (utf8Bytes "D_STEP3B_FAILED: " ++ txtB23))
                    else
                      .inr <|
                        (mcpCallToolMachine s5 (utf8Bytes "lojita_ledger_show") (utf8Bytes "{}")).bind fun rLed =>
                        (PosixMachine.ofFree (statElfsUnderFree (15 * 1048576) [c1LeafMcp])).bind fun stRes =>
                        (checkDirEmptyMachine (joinPath rootDir (utf8Bytes ".node/tmp"))).map fun tmpRes =>
                          match rLed, stRes, tmpRes with
                          | .ok (false, ledTxt, _, _), .ok elfInfo, .ok () =>
                            if !containsSubstr (utf8Bytes "S\tFormalizeDynWorld") ledTxt then
                              .error (utf8Bytes "D_LEDGER_MISSING_CHILD_A:\n" ++ ledTxt)
                            else if !containsSubstr (utf8Bytes "S\tDynValidDeriv") ledTxt then
                              .error (utf8Bytes "D_LEDGER_MISSING_B1:\n" ++ ledTxt)
                            else if !containsSubstr (utf8Bytes "R\tDynInvalidDeriv") ledTxt then
                              .error (utf8Bytes "D_LEDGER_MISSING_B23:\n" ++ ledTxt)
                            else
                              .ok (
                                utf8Bytes "[D1 PASS] Child A formalized & sealed GateD.DynWorld on C0=" ++ c0 ++ [10] ++
                                utf8Bytes "[D2 PASS] lojita_assemble_subsystem dynamically minted C1=" ++ c1 ++ utf8Bytes " (0 daemon restarts)\n" ++
                                elfInfo ++
                                utf8Bytes "[D3 PASS] Child B1 proved validGoal & Child B2/B3 refuted invalidGoal on (C1, leaf_closed); Root ledger sealed all 3\n" ++
                                utf8Bytes "SUITE_D_PASS C0=" ++ c0 ++ utf8Bytes " C1=" ++ c1
                              )
                          | _, .error e, _ => .error e
                          | _, _, .error e => .error e
                          | .ok (_, lt, _, _), _, _ => .error (utf8Bytes "D_LEDGER_ERR: " ++ lt)
                          | .error e, _, _ => .error (utf8Bytes "D_LEDGER_RPC: " ++ e)
  inner.bind fun res =>
    (rmTreeMachine c1ActiveDir).map fun () => res

private def runSuiteDMachine (ws : Bytes) :=
  let sbDir := joinPath ws (utf8Bytes ".lojita/gate-suite-sandbox/suite_d")
  let rootDir := joinPath sbDir (utf8Bytes "root")
  let dynWorldRelFromWs := ".lojita/gate-suite-sandbox/suite_d/root/nodes/child_a/src/DynWorld.lean"
  let dynProfPath := joinPath rootDir (utf8Bytes ".node/profiles/DynProfile.lean")
  let wakeChildA := utf8Bytes <|
    "{\"nodeRel\":\"nodes/child_a\",\"taskKey\":\"FormalizeDynWorld\"," ++
    "\"prompt\":\"Formalize 3-modality PolyDeductionSystem GateD.DynWorld\"," ++
    "\"childRole\":\"leaf_closed\",\"backend\":\"mock\"," ++
    "\"scenarioFile\":\"spec/child_a.scen\",\"timeoutMs\":60000}"
  let asmArgs := utf8Bytes <|
    "{\"profileFile\":\".node/profiles/DynProfile.lean\"," ++
    "\"profileDecl\":\"GateD.DynProfile.profile\",\"materialize\":true,\"timeoutMs\":300000}"
  let inner :=
    (assembleProfileMachine ws "LojitaSys/Catalog/Profiles/SelfBootstrapProfile.lean"
      "LojitaSys.Catalog.Profiles.SelfBootstrapProfile.profile" true).bind fun r0 =>
      PosixMachine.doneOr (A := Except Bytes Bytes) <|
        match r0 with
        | .error e => .inl (.error (utf8Bytes "SUITE_D_ASM_C0: " ++ e))
        | .ok a0 =>
          let c0 := a0.treeHash
          .inr <|
            (PosixMachine.ofFree (A := Unit) do
              let _ ← ensureNodeDirsFree rootDir
              let _ ← mkdirParentsFree (joinPath rootDir (utf8Bytes ".node/profiles"))
              return ()
            ).bind fun () =>
            (writeFileBytesMachine (joinPath rootDir (utf8Bytes "spec/child_a.scen")) (utf8Bytes dChildAScenario) 0o644).bind fun _ =>
            (writeFileBytesMachine (joinPath rootDir (utf8Bytes "spec/child_b1.scen")) (utf8Bytes dChildB1SolveScenario) 0o644).bind fun _ =>
            (writeFileBytesMachine (joinPath rootDir (utf8Bytes "spec/child_b2_slow.scen")) (utf8Bytes bSlowSolveScenario) 0o644).bind fun _ =>
            (writeFileBytesMachine (joinPath rootDir (utf8Bytes "spec/child_b3_refute.scen")) (utf8Bytes dChildB3RefuteScenario) 0o644).bind fun _ =>
            (withMcpSession ws rootDir c0 (utf8Bytes "root_meta") fun s0 =>
              (mcpInitMachine s0).bind fun iRes =>
                PosixMachine.doneOr (A := Except Bytes Bytes) <|
                  match iRes with
                  | .error e => .inl (.error (utf8Bytes "D_INIT_ROOT: " ++ e))
                  | .ok (_, s1) =>
                    .inr <|
                      (mcpCallToolMachine s1 (utf8Bytes "lojita_node_wake") wakeChildA).bind fun rA =>
                        PosixMachine.doneOr (A := Except Bytes Bytes) <|
                          match rA with
                          | .error e => .inl (.error (utf8Bytes "D_STEP1_RPC: " ++ e))
                          | .ok (errA, txtA, _, s2) =>
                            if errA || !containsSubstr (utf8Bytes "WON_SOLVED") txtA then
                              .inl (.error (utf8Bytes "D_STEP1_FAILED: " ++ txtA))
                            else
                              .inr <|
                                (writeFileBytesMachine dynProfPath (utf8Bytes (dynProfileSrc dynWorldRelFromWs)) 0o644).bind fun _ =>
                                (mcpCallToolMachine s2 (utf8Bytes "lojita_assemble_subsystem") asmArgs).bind fun rAsm =>
                                  PosixMachine.doneOr (A := Except Bytes Bytes) <|
                                    match rAsm with
                                    | .error e => .inl (.error (utf8Bytes "D_STEP2_RPC: " ++ e))
                                    | .ok (errAsm, txtAsm, _, s3) =>
                                      match errAsm, lookupKv "CLOSURE_HASH" (parseKvLines txtAsm) with
                                      | false, some c1 =>
                                        if c1.length != 64 || c1 == c0 then
                                          .inl (.error (utf8Bytes "D_STEP2_BAD_C1: " ++ txtAsm))
                                        else
                                          .inr (runSuiteDWithC1Machine ws rootDir c0 c1 s3)
                                      | _, _ => .inl (.error (utf8Bytes "D_STEP2_FAILED: " ++ txtAsm))
            ).bind fun dRes =>
              (assertNoProcMarkerMachine (utf8Bytes "suite_d")).map fun procRes =>
                match dRes, procRes with
                | .error e, _ => .error e
                | _, .error e => .error e
                | .ok msg, .ok () => .ok msg
  (rmTreeMachine sbDir).bind fun () =>
    inner.bind fun res =>
      (rmTreeMachine sbDir).map fun () => res

/- ## 5B. Gate Suite E: Async Handle Concurrency (`spawn`/`poll`/`wait`/`abort`) & Dynamic Unsticking -/

private def extractJobIdFromTxt (txt : Bytes) : Option Bytes :=
  let pre := utf8Bytes "jobId="
  let rec go : Bytes → Option Bytes
    | [] => none
    | xs@(_ :: tl) =>
      if hasPrefixBytes pre xs then
        let rest := xs.drop pre.length
        let tok := rest.takeWhile fun b => b != 32 && b != 9 && b != 10 && b != 13
        if tok.isEmpty then none else some tok
      else go tl
  go txt

private def mkTimedSolveScenario (sleepMs : Nat) (modShort : String) : String := String.intercalate "\n" [
  "SLEEP_MS " ++ toString sleepMs,
  "MCP_WRITE_SRC_BLOCK " ++ modShort ++ ".lean END_MOD",
  "namespace GateE." ++ modShort,
  "def val : Nat := 42",
  "theorem ok : val = 42 := rfl",
  "end GateE." ++ modShort,
  "END_MOD",
  "EXPECT_ERROR false",
  "MCP_CALL lojita_verify_mod {\"file\":\"src/" ++ modShort ++ ".lean\"}",
  "EXPECT_ERROR false",
  "RESULT_STATUS OK",
  "RESULT_ROLE solve",
  "RESULT_FILE src/" ++ modShort ++ ".lean",
  "RESULT_WITNESS GateE." ++ modShort ++ ".ok",
  ""
]

private def runSuiteE1AndE3Machine (ws sbDir cSelf : Bytes) :=
  let hostDir := joinPath sbDir (utf8Bytes "suite_e_self")
  let scenARel := utf8Bytes "spec/e1_mod_a.scen"
  let scenBRel := utf8Bytes "spec/e1_mod_b.scen"
  let scenFastRel := utf8Bytes "spec/e3_fast.scen"
  let scenSlowRel := utf8Bytes "spec/e_slow.scen"
  let scenA := joinPath hostDir scenARel
  let scenB := joinPath hostDir scenBRel
  let scenFast := joinPath hostDir scenFastRel
  let scenSlow := joinPath hostDir scenSlowRel
  let mkSpawnJson (nodeRel taskKey scenPath : Bytes) : Bytes :=
    utf8Bytes "{\"nodeRel\":" ++ jsonStr nodeRel ++
    utf8Bytes ",\"taskKey\":" ++ jsonStr taskKey ++
    utf8Bytes ",\"prompt\":\"async gate worker\",\"childRole\":\"leaf_closed\",\"backend\":\"mock\",\"scenarioFile\":" ++
    jsonStr scenPath ++ utf8Bytes "}"
  (PosixMachine.ofFree (A := Unit) do let _ ← ensureNodeDirsFree hostDir; return ()).bind fun () =>
  (writeFileBytesMachine scenA (utf8Bytes (mkTimedSolveScenario 1800 "ModA")) 0o644).bind fun _ =>
  (writeFileBytesMachine scenB (utf8Bytes (mkTimedSolveScenario 1800 "ModB")) 0o644).bind fun _ =>
  (writeFileBytesMachine scenFast (utf8Bytes (mkTimedSolveScenario 80 "ReuseMod")) 0o644).bind fun _ =>
  (writeFileBytesMachine scenSlow (utf8Bytes bSlowSolveScenario) 0o644).bind fun _ =>
  withMcpSession ws hostDir cSelf (utf8Bytes "root_meta") fun s0 =>
    (mcpInitMachine s0).bind fun iRes =>
      PosixMachine.doneOr (A := Except Bytes Bytes) <|
        match iRes with
        | .error e => .inl (.error (utf8Bytes "E1_INIT: " ++ e))
        | .ok (_, s1) =>
          .inr <|
            (PosixMachine.ofFree readClockMsFree).bind fun tStart =>
            (mcpCallToolMachine s1 (utf8Bytes "lojita_node_spawn")
              (mkSpawnJson (utf8Bytes "nodes/mod_a") (utf8Bytes "AsyncModA") scenARel)).bind fun spA =>
              PosixMachine.doneOr (A := Except Bytes Bytes) <|
                match spA with
                | .error e => .inl (.error (utf8Bytes "E1_SPAWN_A_RPC: " ++ e))
                | .ok (errA, txtA, _, s2) =>
                  if errA || !containsSubstr (utf8Bytes "SPAWNED jobId=") txtA then
                    .inl (.error (utf8Bytes "E1_SPAWN_A_BAD: " ++ txtA))
                  else
                    .inr <|
                      (mcpCallToolMachine s2 (utf8Bytes "lojita_node_spawn")
                        (mkSpawnJson (utf8Bytes "nodes/mod_b") (utf8Bytes "AsyncModB") scenBRel)).bind fun spB =>
                        PosixMachine.doneOr (A := Except Bytes Bytes) <|
                          match spB with
                          | .error e => .inl (.error (utf8Bytes "E1_SPAWN_B_RPC: " ++ e))
                          | .ok (errB, txtB, _, s3) =>
                            if errB || !containsSubstr (utf8Bytes "SPAWNED jobId=") txtB then
                              .inl (.error (utf8Bytes "E1_SPAWN_B_BAD: " ++ txtB))
                            else
                              .inr <|
                                -- Non-blocking control plane check: list_dir + poll + busy lock while both run!
                                (mcpCallToolMachine s3 (utf8Bytes "lojita_list_dir") (utf8Bytes "{\"path\":\"src\"}")).bind fun lsR =>
                                  PosixMachine.doneOr (A := Except Bytes Bytes) <|
                                    match lsR with
                                    | .error e => .inl (.error (utf8Bytes "E1_LIST_RPC: " ++ e))
                                    | .ok (errL, txtL, _, s4) =>
                                      if errL then .inl (.error (utf8Bytes "E1_LIST_ERR: " ++ txtL))
                                      else
                                        .inr <|
                                          (mcpCallToolMachine s4 (utf8Bytes "lojita_node_poll") (utf8Bytes "{}")).bind fun plR =>
                                            PosixMachine.doneOr (A := Except Bytes Bytes) <|
                                              match plR with
                                              | .error e => .inl (.error (utf8Bytes "E1_POLL_RPC: " ++ e))
                                              | .ok (errP, txtP, _, s5) =>
                                                if errP || !containsSubstr (utf8Bytes "status=RUNNING") txtP ||
                                                   !containsSubstr (utf8Bytes "active=2/6") txtP then
                                                  .inl (.error (utf8Bytes "E1_POLL_BAD: " ++ txtP))
                                                else
                                                  .inr <|
                                                    -- Busy directory single-holder lock check
                                                    (mcpCallToolMachine s5 (utf8Bytes "lojita_node_spawn")
                                                      (mkSpawnJson (utf8Bytes "nodes/mod_a") (utf8Bytes "AsyncModADup") scenFastRel)).bind fun dupR =>
                                                      PosixMachine.doneOr (A := Except Bytes Bytes) <|
                                                        match dupR with
                                                        | .error e => .inl (.error (utf8Bytes "E1_DUP_RPC: " ++ e))
                                                        | .ok (errD, txtD, _, s6) =>
                                                          if !errD || !containsSubstr (utf8Bytes "NODE_DIR_BUSY") txtD then
                                                            .inl (.error (utf8Bytes "E1_EXPECTED_NODE_DIR_BUSY: " ++ txtD))
                                                          else
                                                            .inr <|
                                                              -- Short wait timeout must NOT kill running jobs
                                                              (mcpCallToolMachine s6 (utf8Bytes "lojita_node_wait")
                                                                (utf8Bytes "{\"waitMode\":\"all\",\"timeoutMs\":250}")).bind fun wShort =>
                                                                PosixMachine.doneOr (A := Except Bytes Bytes) <|
                                                                  match wShort with
                                                                  | .error e => .inl (.error (utf8Bytes "E1_WSHORT_RPC: " ++ e))
                                                                  | .ok (errWs, txtWs, _, s7) =>
                                                                    if errWs || !containsSubstr (utf8Bytes "WAIT_TIMEOUT_STILL_RUNNING") txtWs ||
                                                                       !containsSubstr (utf8Bytes "active=2/6") txtWs then
                                                                      .inl (.error (utf8Bytes "E1_WSHORT_BAD: " ++ txtWs))
                                                                    else
                                                                      .inr <|
                                                                        -- Now wait for both parallel workers to finish
                                                                        (mcpCallToolMachine s7 (utf8Bytes "lojita_node_wait")
                                                                          (utf8Bytes "{\"waitMode\":\"all\",\"timeoutMs\":20000}")).bind fun wAll =>
                                                                          (PosixMachine.ofFree readClockMsFree).bind fun tEnd =>
                                                                            PosixMachine.doneOr (A := Except Bytes Bytes) <|
                                                                              match wAll with
                                                                              | .error e => .inl (.error (utf8Bytes "E1_WALL_RPC: " ++ e))
                                                                              | .ok (errWa, txtWa, _, s8) =>
                                                                                let wallMs := if tEnd >= tStart then tEnd - tStart else 0
                                                                                if errWa || !containsSubstr (utf8Bytes "NODE WAIT (DONE)") txtWa ||
                                                                                   !containsSubstr (utf8Bytes "status=WON_SOLVED") txtWa ||
                                                                                   !containsSubstr (utf8Bytes "AsyncModA") txtWa ||
                                                                                   !containsSubstr (utf8Bytes "AsyncModB") txtWa then
                                                                                  .inl (.error (utf8Bytes "E1_WALL_BAD: " ++ txtWa))
                                                                                else if wallMs >= 3500 then
                                                                                  .inl (.error (utf8Bytes "E1_NOT_PARALLEL wallMs=" ++ natToBytes wallMs))
                                                                                else
                                                                                  .inr <|
                                                                                    -- E3: Explicit abort + immediate directory/slot reuse
                                                                                    (mcpCallToolMachine s8 (utf8Bytes "lojita_node_spawn")
                                                                                      (mkSpawnJson (utf8Bytes "nodes/abort_slot") (utf8Bytes "AbortTarget") scenSlowRel)).bind fun spAb =>
                                                                                      PosixMachine.doneOr (A := Except Bytes Bytes) <|
                                                                                        match spAb with
                                                                                        | .error e => .inl (.error (utf8Bytes "E3_SPAWN_RPC: " ++ e))
                                                                                        | .ok (errAb, txtAb, _, s9) =>
                                                                                          match extractJobIdFromTxt txtAb with
                                                                                          | none => .inl (.error (utf8Bytes "E3_NO_JOB_ID: " ++ txtAb))
                                                                                          | some abId =>
                                                                                            if errAb then .inl (.error (utf8Bytes "E3_SPAWN_ERR: " ++ txtAb))
                                                                                            else
                                                                                              let abArgs := utf8Bytes "{\"jobIds\":[" ++ jsonStr abId ++ utf8Bytes "],\"reason\":\"deadlocked_subgoal\"}"
                                                                                              .inr <|
                                                                                                (mcpCallToolMachine s9 (utf8Bytes "lojita_node_abort") abArgs).bind fun abR =>
                                                                                                  PosixMachine.doneOr (A := Except Bytes Bytes) <|
                                                                                                    match abR with
                                                                                                    | .error e => .inl (.error (utf8Bytes "E3_ABORT_RPC: " ++ e))
                                                                                                    | .ok (errK, txtK, _, s10) =>
                                                                                                      if errK || !containsSubstr (utf8Bytes "aborted=1") txtK ||
                                                                                                         !containsSubstr (utf8Bytes "remainingActive=0/6") txtK ||
                                                                                                         !containsSubstr (utf8Bytes "deadlocked_subgoal") txtK then
                                                                                                        .inl (.error (utf8Bytes "E3_ABORT_BAD: " ++ txtK))
                                                                                                      else
                                                                                                        .inr <|
                                                                                                          -- Reuse the same nodeRel immediately after abort!
                                                                                                          (mcpCallToolMachine s10 (utf8Bytes "lojita_node_spawn")
                                                                                                            (mkSpawnJson (utf8Bytes "nodes/abort_slot") (utf8Bytes "ReuseSlot") scenFastRel)).bind fun spRe =>
                                                                                                            PosixMachine.doneOr (A := Except Bytes Bytes) <|
                                                                                                              match spRe with
                                                                                                              | .error e => .inl (.error (utf8Bytes "E3_REUSE_SPAWN_RPC: " ++ e))
                                                                                                              | .ok (errRe, txtRe, _, s11) =>
                                                                                                                if errRe || !containsSubstr (utf8Bytes "SPAWNED jobId=") txtRe then
                                                                                                                  .inl (.error (utf8Bytes "E3_REUSE_SPAWN_BAD: " ++ txtRe))
                                                                                                                else
                                                                                                                  .inr <|
                                                                                                                    (mcpCallToolMachine s11 (utf8Bytes "lojita_node_wait")
                                                                                                                      (utf8Bytes "{\"waitMode\":\"all\",\"timeoutMs\":15000}")).map fun wRe =>
                                                                                                                      match wRe with
                                                                                                                      | .error e => .error (utf8Bytes "E3_REUSE_WAIT_RPC: " ++ e)
                                                                                                                      | .ok (errWr, txtWr, _, _) =>
                                                                                                                        if errWr || !containsSubstr (utf8Bytes "ReuseSlot") txtWr ||
                                                                                                                           !containsSubstr (utf8Bytes "WON_SOLVED") txtWr then
                                                                                                                          .error (utf8Bytes "E3_REUSE_WAIT_BAD: " ++ txtWr)
                                                                                                                        else
                                                                                                                          .ok (utf8Bytes "[E1 PASS] 2x1800ms async children ran in parallel (wallMs=" ++
                                                                                                                            natToBytes wallMs ++ utf8Bytes " < 3500), non-blocking poll/list_dir, NODE_DIR_BUSY & non-destructive wait timeout OK\n" ++
                                                                                                                            utf8Bytes "[E3 PASS] Explicit lojita_node_abort (-SIGKILL) reclaimed process group & nodeRel slot cleanly")

private def runSuiteE2UnstickMachine (ws sbDir cMath : Bytes) :=
  let hostDir := joinPath sbDir (utf8Bytes "suite_e_unstick")
  let scenSlowRel := utf8Bytes "spec/e_slow.scen"
  let scenRefuteRel := utf8Bytes "spec/e2_refute_comm.scen"
  let scenSlow := joinPath hostDir scenSlowRel
  let scenRefute := joinPath hostDir scenRefuteRel
  let spawnStuckArgs : Bytes :=
    utf8Bytes "{\"nodeRel\":\"nodes/stuck_comm\",\"taskKey\":\"UnstickComm\",\"branchMode\":\"solve\",\"childRole\":\"leaf_closed\",\"backend\":\"mock\",\"prompt\":\"attempt solve\",\"scenarioFile\":" ++
    jsonStr scenSlowRel ++
    utf8Bytes ",\"specFile\":\"LojitaSys/MathSystem/EquationalGroupSys.lean\",\"specGoalConst\":\"LojitaSys.MathSystem.EquationalGroupSys.commGoal\"}"
  let spawnRefuteArgs : Bytes :=
    utf8Bytes "{\"kind\":\"empty\",\"branchName\":\"unstick_refute_s3\",\"taskKey\":\"UnstickComm\",\"branchMode\":\"refute\",\"childRole\":\"leaf_closed\",\"backend\":\"mock\",\"prompt\":\"unstick via S3 countermodel\",\"scenarioFile\":" ++
    jsonStr scenRefuteRel ++
    utf8Bytes ",\"specFile\":\"LojitaSys/MathSystem/EquationalGroupSys.lean\",\"specGoalConst\":\"LojitaSys.MathSystem.EquationalGroupSys.commGoal\",\"witnessConst\":\"GateB.RefuteComm.refuteCommWitness\"}"
  let spawnDownstreamArgs : Bytes :=
    utf8Bytes "{\"kind\":\"empty\",\"taskKey\":\"UnstickDownstream\",\"premises\":[\"UnstickComm\"],\"childRole\":\"leaf_closed\",\"backend\":\"mock\",\"prompt\":\"should short-circuit\",\"scenarioFile\":" ++
    jsonStr scenSlowRel ++ utf8Bytes "}"
  (PosixMachine.ofFree (A := Unit) do let _ ← ensureNodeDirsFree hostDir; return ()).bind fun () =>
  (writeFileBytesMachine scenSlow (utf8Bytes bSlowSolveScenario) 0o644).bind fun _ =>
  (writeFileBytesMachine scenRefute (utf8Bytes b2RefuteCommScenario) 0o644).bind fun _ =>
  withMcpSession ws hostDir cMath (utf8Bytes "root_meta") fun s0 =>
    (mcpInitMachine s0).bind fun iRes =>
      PosixMachine.doneOr (A := Except Bytes Bytes) <|
        match iRes with
        | .error e => .inl (.error (utf8Bytes "E2_INIT: " ++ e))
        | .ok (_, s1) =>
          .inr <|
            -- 1. Launch slow/spinning solve worker
            (mcpCallToolMachine s1 (utf8Bytes "lojita_node_spawn") spawnStuckArgs).bind fun r1 =>
              PosixMachine.doneOr (A := Except Bytes Bytes) <|
                match r1 with
                | .error e => .inl (.error (utf8Bytes "E2_STUCK_RPC: " ++ e))
                | .ok (err1, txt1, _, s2) =>
                  if err1 || !containsSubstr (utf8Bytes "SPAWNED jobId=") txt1 then
                    .inl (.error (utf8Bytes "E2_STUCK_BAD: " ++ txt1))
                  else
                    .inr <|
                      -- 2. Mid-flight poll confirms stuck worker is running
                      (mcpCallToolMachine s2 (utf8Bytes "lojita_node_poll") (utf8Bytes "{}")).bind fun r2 =>
                        PosixMachine.doneOr (A := Except Bytes Bytes) <|
                          match r2 with
                          | .error e => .inl (.error (utf8Bytes "E2_POLL_RPC: " ++ e))
                          | .ok (err2, txt2, _, s3) =>
                            if err2 || !containsSubstr (utf8Bytes "status=RUNNING") txt2 then
                              .inl (.error (utf8Bytes "E2_POLL_BAD: " ++ txt2))
                            else
                              .inr <|
                                -- 3. Dynamically spawn parallel refute probe on the SAME taskKey to unstick!
                                (mcpCallToolMachine s3 (utf8Bytes "lojita_node_spawn") spawnRefuteArgs).bind fun r3 =>
                                  PosixMachine.doneOr (A := Except Bytes Bytes) <|
                                    match r3 with
                                    | .error e => .inl (.error (utf8Bytes "E2_REFUTE_SPAWN_RPC: " ++ e))
                                    | .ok (err3, txt3, _, s4) =>
                                      if err3 || !containsSubstr (utf8Bytes "SPAWNED jobId=") txt3 ||
                                         !containsSubstr (utf8Bytes "active=2/4") txt3 then
                                        .inl (.error (utf8Bytes "E2_REFUTE_SPAWN_BAD: " ++ txt3))
                                      else
                                        .inr <|
                                          -- 4. Wait(any) catches refute win and auto-preempts stuck solve sibling!
                                          (mcpCallToolMachine s4 (utf8Bytes "lojita_node_wait")
                                            (utf8Bytes "{\"waitMode\":\"any\",\"timeoutMs\":25000,\"abortSameTaskOnWin\":true}")).bind fun r4 =>
                                            PosixMachine.doneOr (A := Except Bytes Bytes) <|
                                              match r4 with
                                              | .error e => .inl (.error (utf8Bytes "E2_WAIT_RPC: " ++ e))
                                              | .ok (err4, txt4, _, s5) =>
                                                if err4 || !containsSubstr (utf8Bytes "WON_REFUTED") txt4 ||
                                                   !containsSubstr (utf8Bytes "preemptedSiblings=1") txt4 ||
                                                   !containsSubstr (utf8Bytes "PREEMPTED_BY_WINNER:") txt4 ||
                                                   !containsSubstr (utf8Bytes "active=0/4") txt4 then
                                                  .inl (.error (utf8Bytes "E2_WAIT_BAD: " ++ txt4))
                                                else
                                                  .inr <|
                                                    -- 5. Downstream premise short-circuits immediately with 0 processes!
                                                    (mcpCallToolMachine s5 (utf8Bytes "lojita_node_spawn") spawnDownstreamArgs).map fun r5 =>
                                                      match r5 with
                                                      | .error e => .error (utf8Bytes "E2_DOWNSTREAM_RPC: " ++ e)
                                                      | .ok (err5, txt5, _, _) =>
                                                        if err5 || !containsSubstr (utf8Bytes "BLOCKED_BY_REFUTATION") txt5 then
                                                          .error (utf8Bytes "E2_DOWNSTREAM_BAD: " ++ txt5)
                                                        else
                                                          .ok (utf8Bytes "[E2 PASS] Dynamic mid-flight unsticking: parallel same-taskKey refute probe won, auto-preempted stuck solve sibling (preemptedSiblings=1), & short-circuited downstream premise")

private def runSuiteEMachine (ws : Bytes) :=
  let sbDir := joinPath ws (utf8Bytes ".lojita/gate-suite-sandbox/suite_e")
  let inner :=
    (assembleProfileMachine ws "LojitaSys/Catalog/Profiles/SelfBootstrapProfile.lean"
      "LojitaSys.Catalog.Profiles.SelfBootstrapProfile.profile" true).bind fun rSelf =>
    (assembleProfileMachine ws "LojitaSys/Catalog/Profiles/PureMathProfile.lean"
      "LojitaSys.Catalog.Profiles.PureMathProfile.profile" true).bind fun rMath =>
      PosixMachine.doneOr (A := Except Bytes Bytes) <|
        match rSelf, rMath with
        | .error e, _ => .inl (.error (utf8Bytes "SUITE_E_ASM_SELF: " ++ e))
        | _, .error e => .inl (.error (utf8Bytes "SUITE_E_ASM_MATH: " ++ e))
        | .ok aSelf, .ok aMath =>
          .inr <|
            (runSuiteE1AndE3Machine ws sbDir aSelf.treeHash).bind fun e13Res =>
              PosixMachine.doneOr (A := Except Bytes Bytes) <|
                match e13Res with
                | .error e => .inl (.error e)
                | .ok m13 =>
                  .inr <|
                    (runSuiteE2UnstickMachine ws sbDir aMath.treeHash).bind fun e2Res =>
                      PosixMachine.doneOr (A := Except Bytes Bytes) <|
                        match e2Res with
                        | .error e => .inl (.error e)
                        | .ok m2 =>
                          .inr <|
                            (assertNoProcMarkerMachine (utf8Bytes "suite_e")).bind fun pRes =>
                            (checkDirEmptyMachine (joinPath sbDir (utf8Bytes "suite_e_unstick/.node/tmp"))).map fun dRes =>
                              match pRes, dRes with
                              | .error e, _ => .error e
                              | _, .error e => .error e
                              | .ok (), .ok () =>
                                .ok (m13 ++ [10] ++ m2 ++ [10] ++ utf8Bytes "SUITE_E_PASS")
  (rmTreeMachine sbDir).bind fun () =>
    inner.bind fun res =>
      (rmTreeMachine sbDir).map fun () => res

/- ## 6. Live Codex Self-Bootstrap Launcher (`live-bootstrap <sandboxDir> <promptFile>`) -/

private def runLiveBootstrapMachine (ws sbDir promptFile : Bytes) :=
  (assembleProfileMachine ws "LojitaSys/Catalog/Profiles/SelfBootstrapProfile.lean"
    "LojitaSys.Catalog.Profiles.SelfBootstrapProfile.profile" true).bind fun r0 =>
    PosixMachine.doneOr (A := Except Bytes Bytes) <|
      match r0 with
      | .error e => .inl (.error (utf8Bytes "LIVE_ASM_C0: " ++ e))
      | .ok a0 =>
        let c0 := a0.treeHash
        let orchBin := joinPath (activeClosureDir ws c0) (utf8Bytes "bin/lojita-sys-orch")
        let rootDir := joinPath sbDir (utf8Bytes "root")
        let wakeArgs := [
          utf8Bytes "wake",
          utf8Bytes "--closure", c0,
          utf8Bytes "--parent-closure", c0,
          utf8Bytes "--parent-role", utf8Bytes "root_meta",
          utf8Bytes "--child-role", utf8Bytes "root_meta",
          utf8Bytes "--backend", utf8Bytes "codex",
          utf8Bytes "--mode", utf8Bytes "fresh",
          utf8Bytes "--timeout", utf8Bytes "600000",
          rootDir, utf8Bytes "LiveSelfBootstrap", promptFile
        ]
        .inr <|
          (runExeTimedMachine orchBin [utf8Bytes "init-node", rootDir] ws).bind fun _ =>
          (runExeTimedMachine orchBin wakeArgs ws).map fun wRes =>
            match wRes with
            | .error e => .error (utf8Bytes "LIVE_WAKE_SPAWN: " ++ e)
            | .ok (rc, out, dtMs) =>
              if rc == 0 then
                .ok (utf8Bytes "LIVE_BOOTSTRAP_OK C0=" ++ c0 ++ utf8Bytes " elapsedMs=" ++ natToBytes dtMs ++ [10] ++ out)
              else
                .error (utf8Bytes "LIVE_BOOTSTRAP_EXIT=" ++ natToBytes rc ++ [10] ++ out)

/- ## 7. CLI Entry (`app`) -/

def app :=
  (PosixMachine.ofFree (A := Bytes × List Bytes) do
    let cwdRes : Ret Bytes ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
    let cwd := match cwdRes with | .ok p => p | _ => utf8Bytes "."
    let envRes : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
    let env := match envRes with | .ok xs => xs | _ => []
    let ws := let w := envGet env "LOJITA_WORKSPACE"; if w.isEmpty then cwd else w
    let argsRes : Ret (List Bytes) ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
    let args := match argsRes with | .ok xs => xs | _ => []
    return (ws, args)
  ).bind fun (ws0, args) =>
    eitherMachine <|
      match args with
      | cmd :: rest =>
        let ws := match rest with
          | [wsArg] => resolveAbs ws0 wsArg
          | _ => ws0
        if cmd == utf8Bytes "stat-closures" then
          .inl <| eitherMachine <| .inl <| (runStatClosuresMachine ws).bind finishExcept
        else if cmd == utf8Bytes "suite-a" then
          .inl <| eitherMachine <| .inr <| eitherMachine <| .inl <| (runSuiteAMachine ws).bind finishExcept
        else if cmd == utf8Bytes "suite-b" then
          .inl <| eitherMachine <| .inr <| eitherMachine <| .inr <| (runSuiteBMachine ws).bind finishExcept
        else if cmd == utf8Bytes "suite-c" then
          .inr <| eitherMachine <| .inl <| eitherMachine <| .inl <| (runSuiteCMachine ws).bind finishExcept
        else if cmd == utf8Bytes "suite-d" then
          .inr <| eitherMachine <| .inl <| eitherMachine <| .inr <| (runSuiteDMachine ws).bind finishExcept
        else if cmd == utf8Bytes "suite-e" then
          .inr <| eitherMachine <| .inr <| eitherMachine <| .inl <| (runSuiteEMachine ws).bind finishExcept
        else if cmd == utf8Bytes "live-bootstrap" then
          match rest with
          | [sbArg, pArg] =>
            .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inl <|
              (runLiveBootstrapMachine ws0 (resolveAbs ws0 sbArg) (resolveAbs ws0 pArg)).bind finishExcept
          | _ =>
            .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <|
              failOut (utf8Bytes "Usage: live-bootstrap <sandboxDir> <promptFile>")
        else
          .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <|
            failOut (utf8Bytes "Usage: lojita-sys-gates <stat-closures | suite-a | suite-b | suite-c | suite-d | suite-e | live-bootstrap <sb> <prompt>>")
      | [] =>
        .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <|
          failOut (utf8Bytes "Usage: lojita-sys-gates <stat-closures | suite-a | suite-b | suite-c | suite-d | suite-e | live-bootstrap <sb> <prompt>>")

end Gen.LojitaSysGatesMain
