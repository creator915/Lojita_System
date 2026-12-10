import Ownership.Spec
import LojitaSys.Component.Spec
import LojitaSys.Component.Profile

namespace LojitaSys.Catalog.Profiles.PureMathProfile
open Ownership.Spec LojitaSys.Component.Spec LojitaSys.Component.Profile

private def perceptionRefs : List DeclRef := [
  { moduleName := "LojitaSys.Catalog.PerceptionTools"
    declName   := "LojitaSys.Catalog.PerceptionTools.readFileTool" },
  { moduleName := "LojitaSys.Catalog.PerceptionTools"
    declName   := "LojitaSys.Catalog.PerceptionTools.listDirTool" },
  { moduleName := "LojitaSys.Catalog.PerceptionTools"
    declName   := "LojitaSys.Catalog.PerceptionTools.searchTextTool" }
]

private def srcEditRefs : List DeclRef := [
  { moduleName := "LojitaSys.Catalog.SrcEditTools"
    declName   := "LojitaSys.Catalog.SrcEditTools.writeSrcTool" },
  { moduleName := "LojitaSys.Catalog.SrcEditTools"
    declName   := "LojitaSys.Catalog.SrcEditTools.editSrcTool" },
  { moduleName := "LojitaSys.Catalog.SrcEditTools"
    declName   := "LojitaSys.Catalog.SrcEditTools.deleteSrcTool" }
]

private def refereeRefs : List DeclRef := [
  { moduleName := "LojitaSys.Catalog.RefereeTools"
    declName   := "LojitaSys.Catalog.RefereeTools.verifyModTool" },
  { moduleName := "LojitaSys.Catalog.RefereeTools"
    declName   := "LojitaSys.Catalog.RefereeTools.verifyRefuteTool" },
  { moduleName := "LojitaSys.Catalog.RefereeTools"
    declName   := "LojitaSys.Catalog.RefereeTools.evalClosedTool" },
  { moduleName := "LojitaSys.Catalog.RefereeTools"
    declName   := "LojitaSys.Catalog.RefereeTools.ledgerShowTool" },
  { moduleName := "LojitaSys.Catalog.RefereeTools"
    declName   := "LojitaSys.Catalog.RefereeTools.reportCheckpointTool" }
]

private def closedLeafTools : List DeclRef :=
  perceptionRefs ++ srcEditRefs ++ refereeRefs

private def architectOrchRefs : List DeclRef := [
  { moduleName := "LojitaSys.Catalog.FractalOrchTools"
    declName   := "LojitaSys.Catalog.FractalOrchTools.nodeSpawnTool" },
  { moduleName := "LojitaSys.Catalog.FractalOrchTools"
    declName   := "LojitaSys.Catalog.FractalOrchTools.nodePollTool" },
  { moduleName := "LojitaSys.Catalog.FractalOrchTools"
    declName   := "LojitaSys.Catalog.FractalOrchTools.nodeWaitTool" },
  { moduleName := "LojitaSys.Catalog.FractalOrchTools"
    declName   := "LojitaSys.Catalog.FractalOrchTools.nodeAbortTool" },
  { moduleName := "LojitaSys.Catalog.FractalOrchTools"
    declName   := "LojitaSys.Catalog.FractalOrchTools.nodeWakeTool" },
  { moduleName := "LojitaSys.Catalog.FractalOrchTools"
    declName   := "LojitaSys.Catalog.FractalOrchTools.nodeRaceTool" },
  { moduleName := "LojitaSys.Catalog.FractalOrchTools"
    declName   := "LojitaSys.Catalog.FractalOrchTools.nodeAuditTool" }
]

private def assembleSubRef : DeclRef := {
  moduleName := "LojitaSys.Catalog.FractalOrchTools"
  declName   := "LojitaSys.Catalog.FractalOrchTools.assembleSubsystemTool"
}

/-- Deeply-embedded `{0, 1}`-colored Equational Group Theory mathematical world package
    with positive derivation combinators and finite non-abelian `S3` `VirtualCell` countermodels. -/
def equationalGroupPkg : MathSysPkg where
  sysId             := "equational_group"
  mathSystemDecl    := {
    moduleName := "LojitaSys.MathSystem.EquationalGroupSys"
    declName   := "LojitaSys.MathSystem.EquationalGroupSys.groupMathSys"
  }
  allowedObjImports := [
    "LojitaCtx.ColoredPolycategory",
    "LojitaCtx.Oracle.Base",
    "LojitaKernel.Kernel",
    "LojitaSys.MathSystem"
  ]
  worldPreludeFiles := [
    "LojitaKernel/Kernel.lean",
    "LojitaSys/MathSystem/Base.lean",
    "LojitaSys/MathSystem/Proofs.lean",
    "LojitaSys/MathSystem/EquationalGroupSys.lean"
  ]
  highlightedDecls  := [
    { moduleName := "LojitaSys.MathSystem.EquationalGroupSys"
      declName   := "LojitaSys.MathSystem.EquationalGroupSys.groupPolyDeduction" },
    { moduleName := "LojitaSys.MathSystem.EquationalGroupSys"
      declName   := "LojitaSys.MathSystem.EquationalGroupSys.eqStmt" },
    { moduleName := "LojitaSys.MathSystem.EquationalGroupSys"
      declName   := "LojitaSys.MathSystem.EquationalGroupSys.invMulGoal" },
    { moduleName := "LojitaSys.MathSystem.EquationalGroupSys"
      declName   := "LojitaSys.MathSystem.EquationalGroupSys.commGoal" },
    { moduleName := "LojitaSys.MathSystem.EquationalGroupSys"
      declName   := "LojitaSys.MathSystem.EquationalGroupSys.grpValidChain_sound" },
    { moduleName := "LojitaSys.MathSystem.Proofs"
      declName   := "LojitaSys.MathSystem.Proofs.refute_by_virtual_countermodel" }
  ]
  enableEvalFast    := true

/-- Deeply-embedded Multiplicative Linear Implicational (`⊸`) mathematical world package
    (omitting contraction, equipped with `Int` net-polarity `VirtualCell` countermodels). -/
def linearPolyPkg : MathSysPkg where
  sysId             := "linear_poly"
  mathSystemDecl    := {
    moduleName := "LojitaSys.MathSystem.LinearPolySys"
    declName   := "LojitaSys.MathSystem.LinearPolySys.linearPolySys"
  }
  allowedObjImports := [
    "LojitaCtx.ColoredPolycategory",
    "LojitaCtx.Oracle.Base",
    "LojitaKernel.Kernel",
    "LojitaSys.MathSystem"
  ]
  worldPreludeFiles := [
    "LojitaKernel/Kernel.lean",
    "LojitaSys/MathSystem/Base.lean",
    "LojitaSys/MathSystem/Proofs.lean",
    "LojitaSys/MathSystem/LinearPolySys.lean"
  ]
  highlightedDecls  := [
    { moduleName := "LojitaSys.MathSystem.LinearPolySys"
      declName   := "LojitaSys.MathSystem.LinearPolySys.linearPolyDeduction" },
    { moduleName := "LojitaSys.MathSystem.LinearPolySys"
      declName   := "LojitaSys.MathSystem.LinearPolySys.contractionFormula" },
    { moduleName := "LojitaSys.MathSystem.LinearPolySys"
      declName   := "LojitaSys.MathSystem.LinearPolySys.linValidChain_sound" },
    { moduleName := "LojitaSys.MathSystem.Proofs"
      declName   := "LojitaSys.MathSystem.Proofs.refute_by_virtual_countermodel" }
  ]
  enableEvalFast    := true

/-- Reusable pure closed-world leaf role template (perception + src edit + kernel referee only; zero process spawning). -/
def mkClosedLeafRole (ms : MathSysPkg) : RoleSpec where
  roleId            := "leaf_closed"
  allowedScopeKinds := [.metaPerception, .metaSrcEdit, .metaReferee]
  metaTools         := closedLeafTools
  objectEnv         := { mathSys := ms, deliverableHasMain := false }
  allowedChildRoles := []
  defaultBackend    := "codex"
  defaultTimeoutMs  := 600000

/-- Composable pure closed-world architect role derived from `mkClosedLeafRole` via `RoleSpec.addTools` and `RoleSpec.withChildRoles`. -/
def mkClosedArchitectRole (ms : MathSysPkg) : RoleSpec :=
  let base := mkClosedLeafRole ms
  let withOrch : RoleSpec := {
    base with
    roleId            := "architect_closed"
    allowedScopeKinds := base.allowedScopeKinds ++ [.metaOrch]
  }
  (withOrch.addTools architectOrchRefs).withChildRoles ["architect_closed", "leaf_closed"]

/-- Composable pure-math root orchestrator role (adds dynamic subsystem assembly while remaining 100% free of host workbench/deliverable execution). -/
def mkPureMathRootRole (ms : MathSysPkg) : RoleSpec :=
  let arch := mkClosedArchitectRole ms
  let base : RoleSpec := { arch with roleId := "root_meta" }
  (base.addTools [assembleSubRef]).withChildRoles ["architect_closed", "leaf_closed"]

/-- Parametric builder instantiating a closed-world theorem proving & countermodel refutation `SystemProfile` for any `MathSysPkg`. -/
def mkPureMathProfile (name : String) (ms : MathSysPkg) : SystemProfile where
  profileName        := name
  roles              := [mkPureMathRootRole ms, mkClosedArchitectRole ms, mkClosedLeafRole ms]
  rootRole           := "root_meta"
  defaultLeafRole    := "leaf_closed"
  serviceActivations := [
    { serviceId := "checkpoint_srv", policy := .lazySocket (some 200) }
  ]
  maxConcurrency             := 4
  enableEmpiricalObservation := false
  customGlobalPrompt         :=
    "Pure closed-world formal mathematics profile. Prove valid conjectures by constructing points in `MathSystem.Prove` or refute independent/invalid conjectures via `VirtualCell` countermodels (`refute_by_virtual_countermodel`) in `MathSystem.Refute`."

/-- Canonical `PureMathProfile` mounting `EquationalGroupSys` (`{0, 1}`-colored Group Theory + `S3` countermodels). -/
def profile : SystemProfile :=
  mkPureMathProfile "pure_math" equationalGroupPkg

/-- Alternate `PureMathProfile` instantiation mounting `LinearPolySys` (demonstrating 1-line mathematical world swapping). -/
def linearPolyProfile : SystemProfile :=
  mkPureMathProfile "pure_math_linear" linearPolyPkg

theorem profile_static_contracts_valid :
    profile.validateStaticContracts = .ok () := rfl

theorem linearPolyProfile_static_contracts_valid :
    linearPolyProfile.validateStaticContracts = .ok () := rfl

end LojitaSys.Catalog.Profiles.PureMathProfile
