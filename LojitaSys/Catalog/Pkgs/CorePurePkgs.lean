import Ownership.Spec
import LojitaSys.Component.Spec
import LojitaSys.Component.Profile
import LojitaSys.Component.PkgSpec

namespace LojitaSys.Catalog.Pkgs.CorePurePkgs
open Ownership.Spec LojitaSys.Component.Spec LojitaSys.Component.Profile LojitaSys.Component.PkgSpec

/-
# Endogenous Component 2-Tuple Catalog (`LojitaSys.Catalog.Pkgs.CorePurePkgs`)

Midstream thin tuple bindings `PurePkg := (PromptSlot, Lean4 code/world/tool)`:
- Upstream `*Spec.lean` / `*Proofs.lean` / `*Tools.lean` stay 100% free of Prompt strings;
- Every `PromptSlot` binds an external fill-in-the-blank `.mdFile` under `LojitaSys/Prompts/`,
  live `exportedDecls : List DeclRef` (auto-reflected by `LojitaAssembler`), and real
  `lojita-kerneld`-verified `.lean` positive / `: False` refutation examples.
-/

/-- Shared downstream sink `PromptSlot` for Recipe Line A (`SolverSystemRecipe`):
    mounted identically onto BOTH `leaf` and `orch` roles! -/
def commonCategoricalSystemPromptSlot : PromptSlot where
  slotId  := "common_categorical_system"
  heading := "Categorical Programming System Specification"
  prose   := .mdFile "LojitaSys/Prompts/CommonCategoricalSystem.md"

/-- Independent downstream sink `PromptSlot` for Recipe Line B (`Lean4dAdminRecipe`):
    mounted onto the outer `lojita-lean4d` governance admin role. -/
def lean4dAdminSystemPromptSlot : PromptSlot where
  slotId  := "lean4d_admin_system"
  heading := "Outer lojita-lean4d Governance Specification"
  prose   := .mdFile "LojitaSys/Prompts/Lean4dAdminSystem.md"

/-- 1. Canonical Colored Polycategory & Virtual Equipment Core 2-tuple. -/
def polycatCorePkg : PurePkg where
  pkgId             := "polycat_core"
  allowedObjImports := ["LojitaCtx"]
  prompt := {
    slotId  := "polycat_core"
    heading := "Colored Polycategories, Nested ColorTree & Virtual Equipment"
    prose   := .mdFile "LojitaSys/Prompts/Components/PolycatCore.md"
    exportedDecls := [
      { moduleName := "LojitaCtx.ColoredPolycategory.Core"
        declName   := "LojitaCtx.ColoredPolycategory.ColorTree" },
      { moduleName := "LojitaCtx.ColoredPolycategory.Core"
        declName   := "LojitaCtx.ColoredPolycategory.LiftSpec" },
      { moduleName := "LojitaCtx.ColoredPolycategory.Functor"
        declName   := "LojitaCtx.ColoredPolycategory.BundledColorFunctor" },
      { moduleName := "LojitaCtx.ColoredPolycategory.Equipment"
        declName   := "LojitaCtx.ColoredPolycategory.VirtualCell" },
      { moduleName := "LojitaCtx.ColoredPolycategory.Equipment"
        declName   := "LojitaCtx.ColoredPolycategory.FunctorSquareCommutes" }
    ]
  }

/-- 2. Dual-Mechanism (`Lift` + Adaptive Stack `Descent`) & NixOS `Recipe` / `TransportPlan` 2-tuple. -/
def dualMechanismRecipePkg : PurePkg where
  pkgId             := "dual_mechanism_recipe"
  allowedObjImports := ["LojitaKernel", "LojitaSys"]
  worldPreludeFiles := [
    "LojitaKernel/Kernel.lean",
    "LojitaKernel/EquipmentProofs.lean",
    "LojitaKernel/Recipe.lean"
  ]
  prompt := {
    slotId  := "dual_mechanism_recipe"
    heading := "Dual-Mechanism Construction (Lift & Stack Descent) & NixOS Recipe Transport"
    prose   := .mdFile "LojitaSys/Prompts/Components/DualMechanismRecipe.md"
    exportedDecls := [
      { moduleName := "LojitaKernel.Kernel"
        declName   := "LojitaKernel.Kernel.liftTask" },
      { moduleName := "LojitaKernel.Kernel"
        declName   := "LojitaKernel.Kernel.Atlas" },
      { moduleName := "LojitaKernel.Kernel"
        declName   := "LojitaKernel.Kernel.StackCompat" },
      { moduleName := "LojitaKernel.Kernel"
        declName   := "LojitaKernel.Kernel.glueFunctor" },
      { moduleName := "LojitaKernel.Kernel"
        declName   := "LojitaKernel.Kernel.unliftArrowMap" },
      { moduleName := "LojitaKernel.Kernel"
        declName   := "LojitaKernel.Kernel.refuteGluePro" },
      { moduleName := "LojitaKernel.EquipmentProofs"
        declName   := "LojitaKernel.EquipmentProofs.functorSquareOfColorMapEq" },
      { moduleName := "LojitaKernel.Recipe"
        declName   := "LojitaKernel.Recipe.DerivedFunctor" },
      { moduleName := "LojitaKernel.Recipe"
        declName   := "LojitaKernel.Recipe.liftEarlyCutoff" },
      { moduleName := "LojitaKernel.Recipe"
        declName   := "LojitaKernel.Recipe.descentEarlyCutoff" },
      { moduleName := "LojitaKernel.Recipe"
        declName   := "LojitaKernel.Recipe.TransportPlan" }
    ]
    verifiedExamples := [
      { title       := "Mechanism 1 & 2 Prose Early Cutoff via TransportPlan.liftCutoff"
        leanFile    := "LojitaSys/Prompts/Examples/LiftCutoffExample.lean"
        witnessDecl := "LojitaSys.Prompts.Examples.LiftCutoffExample.prose_edit_preserves_codeIface"
        expectMode  := .prove },
      { title       := "Mechanism 2 Overlap Conflict Static Rejection (: False Refutation)"
        leanFile    := "LojitaSys/Prompts/Examples/ConflictRefuteExample.lean"
        witnessDecl := "LojitaSys.Prompts.Examples.ConflictRefuteExample.conflict_tool_name_refuted"
        expectMode  := .refute }
    ]
  }

/-- Standard Constructive `MathSysPkg` mounted by `dialecticaMathPkg`. -/
def constructiveMathSysPkg : MathSysPkg where
  sysId             := "constructive"
  mathSystemDecl    := {
    moduleName := "LojitaSys.MathSystem.ConstructiveSys"
    declName   := "LojitaSys.MathSystem.ConstructiveSys.constructiveSys0"
  }
  allowedObjImports := [
    "LojitaCtx", "Ownership", "LojitaKernel", "LojitaSys", "Mathlib", "Std", "Batteries"
  ]
  worldPreludeFiles := [
    "LojitaKernel/Kernel.lean",
    "LojitaSys/MathSystem/Base.lean",
    "LojitaSys/MathSystem/Proofs.lean",
    "LojitaSys/MathSystem/ConstructiveSys.lean"
  ]
  highlightedDecls := [
    { moduleName := "LojitaSys.MathSystem.ConstructiveSys"
      declName   := "LojitaSys.MathSystem.ConstructiveSys.specTask" },
    { moduleName := "LojitaSys.MathSystem.Base"
      declName   := "LojitaSys.MathSystem.Base.PolyDeductionSystem" },
    { moduleName := "LojitaSys.MathSystem.Proofs"
      declName   := "LojitaSys.MathSystem.Proofs.refute_by_virtual_countermodel" }
  ]
  enableEvalFast := true

/-- 3. Dialectica Sequents & Pluggable `MathSystem` 2-tuple. -/
def dialecticaMathPkg : PurePkg where
  pkgId             := "dialectica_math"
  mathSys?          := some constructiveMathSysPkg
  allowedObjImports := constructiveMathSysPkg.allowedObjImports
  worldPreludeFiles := constructiveMathSysPkg.worldPreludeFiles
  prompt := {
    slotId  := "dialectica_math"
    heading := "Dialectica Sequents, Pluggable MathSystem & Virtual Countermodel Refutation"
    prose   := .mdFile "LojitaSys/Prompts/Components/DialecticaMath.md"
    exportedDecls := [
      { moduleName := "LojitaSys.MathSystem.Base"
        declName   := "LojitaSys.MathSystem.Base.MathSystem" },
      { moduleName := "LojitaSys.MathSystem.Proofs"
        declName   := "LojitaSys.MathSystem.Proofs.refute_by_virtual_countermodel" },
      { moduleName := "LojitaKernel.ComputableRefute"
        declName   := "LojitaKernel.ComputableRefute.refute_halting" }
    ]
  }

/-- 4. Zero-Fuel Online Streaming Coalgebras (`ServerCoalg` / `coalgCat`) 2-tuple. -/
def streamCoalgPkg : PurePkg where
  pkgId             := "stream_coalg"
  allowedObjImports := ["LojitaCtx"]
  compileTimeGates := [
    { moduleName := "LojitaSys.Chassis.ChassisRecipeSpec"
      declName   := "LojitaSys.Chassis.ChassisRecipeSpec.checkCursorFrameModelGate" }
  ]
  prompt := {
    slotId  := "stream_coalg"
    heading := "Zero-Fuel Streaming & Reactive Server Coalgebras"
    prose   := .mdFile "LojitaSys/Prompts/Components/StreamCoalg.md"
    exportedDecls := [
      { moduleName := "LojitaCtx.Oracle.Base"
        declName   := "LojitaCtx.Oracle.ServiceBase" },
      { moduleName := "LojitaCtx.Oracle.Coalg"
        declName   := "LojitaCtx.Oracle.ServerCoalg" },
      { moduleName := "LojitaCtx.Oracle.Coalg"
        declName   := "LojitaCtx.Oracle.coalgFunctorOfHom" },
      { moduleName := "LojitaCtx.Oracle.Coalg"
        declName   := "LojitaCtx.Oracle.unfoldFunctor" },
      { moduleName := "LojitaSys.Chassis.ChassisRecipeSpec"
        declName   := "LojitaSys.Chassis.ChassisRecipeSpec.cursorFrameCoalg" }
    ]
    verifiedExamples := [
      { title       := "Mechanism 1 ByteArray Cursor Framing Refinement & Early Cutoff"
        leanFile    := "LojitaSys/Chassis/ChassisRecipeProofs.lean"
        witnessDecl := "LojitaSys.Chassis.ChassisRecipeProofs.chassis_frame_cutoff_realized"
        expectMode  := .prove },
      { title       := "Mechanism 1 Dropping Byte Framing Refuted (: False via coalgHomOfColorFunctor)"
        leanFile    := "LojitaSys/Chassis/ChassisRecipeProofs.lean"
        witnessDecl := "LojitaSys.Chassis.ChassisRecipeProofs.refute_dropping_frame_functor"
        expectMode  := .refute }
    ]
  }

/-- 5. Frozen POSIX Narrow Waist & 4-Quadrant `Ownership` 2-tuple. -/
def posixOwnershipPkg : PurePkg where
  pkgId              := "posix_ownership"
  allowedObjImports  := ["LojitaCtx", "Ownership"]
  deliverableHasMain := true
  compileTimeGates := [
    { moduleName := "LojitaSys.Chassis.ChassisRecipeSpec"
      declName   := "LojitaSys.Chassis.ChassisRecipeSpec.checkCodexSingletonModelGate" }
  ]
  prompt := {
    slotId  := "posix_ownership"
    heading := "Frozen POSIX Narrow Waist & 4-Quadrant Ownership"
    prose   := .mdFile "LojitaSys/Prompts/Components/PosixOwnership.md"
    exportedDecls := [
      { moduleName := "LojitaCtx.Posix.Program"
        declName   := "LojitaCtx.Posix.PosixMachine" },
      { moduleName := "LojitaCtx.Oracle.PosixFunctor"
        declName   := "LojitaCtx.Oracle.PosixMachine.doneOr" },
      { moduleName := "Ownership.Base"
        declName   := "Ownership.Base.OwnBase" },
      { moduleName := "Ownership.Spec"
        declName   := "Ownership.Spec.LoopServer" },
      { moduleName := "LojitaSys.Chassis.ChassisRecipeSpec"
        declName   := "LojitaSys.Chassis.ChassisRecipeSpec.CodexMuxBase" }
    ]
    verifiedExamples := [
      { title       := "Per-Node Codex Instance Spawn Refuted (: False via Virtual Countermodel)"
        leanFile    := "LojitaSys/Chassis/ChassisRecipeProofs.lean"
        witnessDecl := "LojitaSys.Chassis.ChassisRecipeProofs.refute_per_node_instance_spawn"
        expectMode  := .refute },
      { title       := "Session ScopedFs Collision Refuted (: False via StackCompat Descent)"
        leanFile    := "LojitaSys/Chassis/ChassisRecipeProofs.lean"
        witnessDecl := "LojitaSys.Chassis.ChassisRecipeProofs.refute_session_dir_collision"
        expectMode  := .refute }
    ]
  }

/-- 6. Pinned-`DirFd` Read-Only Workspace Perception Tools 2-tuple. -/
def perceptionPkg : PurePkg where
  pkgId          := "perception_tools"
  requiredScopes := [.metaPerception]
  nativeTools := [
    { toolName  := "lojita_read_file"
      scopeKind := .metaPerception
      decl      := { moduleName := "LojitaSys.Catalog.PerceptionTools"
                     declName   := "LojitaSys.Catalog.PerceptionTools.readFileTool" } },
    { toolName  := "lojita_list_dir"
      scopeKind := .metaPerception
      decl      := { moduleName := "LojitaSys.Catalog.PerceptionTools"
                     declName   := "LojitaSys.Catalog.PerceptionTools.listDirTool" } },
    { toolName  := "lojita_search_text"
      scopeKind := .metaPerception
      decl      := { moduleName := "LojitaSys.Catalog.PerceptionTools"
                     declName   := "LojitaSys.Catalog.PerceptionTools.searchTextTool" } }
  ]
  prompt := {
    slotId  := "perception_tools"
    heading := "Scoped Read-Only Workspace & Spec Perception"
    prose   := .mdFile "LojitaSys/Prompts/Components/WorkspacePerceptionEdit.md"
  }

/-- 7. Scoped `$LOJITA_NODE_DIR/src/` Object-Layer Source Editing Tools 2-tuple. -/
def srcEditPkg : PurePkg where
  pkgId          := "src_edit_tools"
  requiredScopes := [.metaSrcEdit]
  nativeTools := [
    { toolName  := "lojita_write_src"
      scopeKind := .metaSrcEdit
      decl      := { moduleName := "LojitaSys.Catalog.SrcEditTools"
                     declName   := "LojitaSys.Catalog.SrcEditTools.writeSrcTool" } },
    { toolName  := "lojita_edit_src"
      scopeKind := .metaSrcEdit
      decl      := { moduleName := "LojitaSys.Catalog.SrcEditTools"
                     declName   := "LojitaSys.Catalog.SrcEditTools.editSrcTool" } },
    { toolName  := "lojita_delete_src"
      scopeKind := .metaSrcEdit
      decl      := { moduleName := "LojitaSys.Catalog.SrcEditTools"
                     declName   := "LojitaSys.Catalog.SrcEditTools.deleteSrcTool" } }
  ]
  prompt := {
    slotId  := "src_edit_tools"
    heading := "Object-Layer Source Editing ($LOJITA_NODE_DIR/src/)"
    prose   := .empty
  }

/-- 8. Scoped `WorkbenchM` Local Probing 2-tuple. -/
def workbenchPkg : PurePkg where
  pkgId          := "workbench_tools"
  requiredScopes := [.metaWorkbench]
  nativeTools := [
    { toolName  := "lojita_workbench_run"
      scopeKind := .metaWorkbench
      decl      := { moduleName := "LojitaSys.Catalog.WorkbenchTools"
                     declName   := "LojitaSys.Catalog.WorkbenchTools.workbenchRunTool" } }
  ]
  prompt := {
    slotId  := "workbench_tools"
    heading := "Scoped Workbench Probing"
    prose   := .mdFile "LojitaSys/Prompts/Components/WorkbenchDeliverable.md"
  }

/-- 9. Sealed Deliverable Integration & Binary Testbed 2-tuple. -/
def deliverablePkg : PurePkg where
  pkgId              := "deliverable_tools"
  deliverableHasMain := true
  requiredScopes     := [.metaDeliverable]
  nativeTools := [
    { toolName  := "lojita_seal_deliverable"
      scopeKind := .metaDeliverable
      decl      := { moduleName := "LojitaSys.Catalog.DeliverableTools"
                     declName   := "LojitaSys.Catalog.DeliverableTools.sealDeliverableTool" } },
    { toolName  := "lojita_test_sealed_exe"
      scopeKind := .metaDeliverable
      decl      := { moduleName := "LojitaSys.Catalog.DeliverableTools"
                     declName   := "LojitaSys.Catalog.DeliverableTools.testSealedExeTool" } }
  ]
  prompt := {
    slotId  := "deliverable_tools"
    heading := "Sealed Deliverable Staging & Cleanroom Verification"
    prose   := .empty
  }

/-- 10. Meta-Layer `WorldRunner` (`PosixMachine CoreCaps` / `Ownership` `Prog` & `LoopServer`) 2-tuple. -/
def worldRunnerPkg : PurePkg where
  pkgId              := "world_runner_tools"
  deliverableHasMain := true
  requiredScopes     := [.metaOrch]
  nativeTools := [
    { toolName  := "lojita_world_run"
      scopeKind := .metaOrch
      decl      := { moduleName := "LojitaSys.Catalog.WorldRunnerTools"
                     declName   := "LojitaSys.Catalog.WorldRunnerTools.worldRunTool" } },
    { toolName  := "lojita_exe_run"
      scopeKind := .metaOrch
      decl      := { moduleName := "LojitaSys.Catalog.WorldRunnerTools"
                     declName   := "LojitaSys.Catalog.WorldRunnerTools.exeRunTool" } }
  ]
  prompt := {
    slotId  := "world_runner_tools"
    heading := "Meta-Layer WorldRunner & Sealed ELF Execution"
    prose   := .mdFile "LojitaSys/Prompts/Components/WorldRunner.md"
  }

/-- 11. Outer `lojita-lean4d` NixOS Configuration, `BudgetVec` Conservation & `EvictStrategy` 2-tuple
    (for Recipe Line B `Lean4dAdminRecipe`). -/
def lean4dConfigPkg : PurePkg where
  pkgId             := "lean4d_nix_config"
  mathSys?          := some constructiveMathSysPkg
  allowedObjImports := ["LojitaCtx", "Ownership", "LojitaKernel", "LojitaSys"]
  worldPreludeFiles := [
    "LojitaSys/Cache/Spec.lean",
    "LojitaSys/Resource/ElementSpec.lean",
    "LojitaSys/Lean4d/NixConfig.lean"
  ]
  prompt := {
    slotId  := "lean4d_nix_config"
    heading := "Outer lojita-lean4d NixOS Configuration & Certified EvictStrategy Algebra"
    prose   := .mdFile "LojitaSys/Prompts/Components/Lean4dAdminComponents.md"
    exportedDecls := [
      { moduleName := "LojitaSys.Resource.ElementSpec"
        declName   := "LojitaSys.Resource.ElementSpec.BudgetVec" },
      { moduleName := "LojitaSys.Resource.ElementSpec"
        declName   := "LojitaSys.Resource.ElementSpec.EvictCandidate" },
      { moduleName := "LojitaSys.Resource.ElementSpec"
        declName   := "LojitaSys.Resource.ElementSpec.EvictStrategy" },
      { moduleName := "LojitaSys.Lean4d.NixConfig"
        declName   := "LojitaSys.Lean4d.NixConfig.Lean4dNixConfig" },
      { moduleName := "LojitaSys.Admin.Spec"
        declName   := "LojitaSys.Admin.Spec.GenerationLedger" }
    ]
  }

end LojitaSys.Catalog.Pkgs.CorePurePkgs
