import Ownership.Spec
import LojitaSys.Component.Spec
import LojitaSys.Component.Profile
import LojitaSys.Component.PkgSpec
import LojitaSys.Catalog.ExtAssemblerTool
import LojitaSys.Catalog.ExtOrchCliTool
import LojitaSys.Catalog.ExtLean4dAdminTools

namespace LojitaSys.Catalog.Pkgs.CoreExtPkgs
open Ownership.Spec LojitaSys.Component.Spec LojitaSys.Component.Profile LojitaSys.Component.PkgSpec
open LojitaSys.Catalog.ExtAssemblerTool LojitaSys.Catalog.ExtOrchCliTool LojitaSys.Catalog.ExtLean4dAdminTools

/-- 1. Resident `lojita-kerneld` Referee Daemon 3-tuple (`KerneldReferee.md`, `Oracle.Spec` + `RefereeTools`, `kerneld.sock`). -/
def kerneldRefereeExtPkg : ExtPkg where
  pkgId := "kerneld_referee"
  prompt := {
    slotId  := "kerneld_referee"
    heading := "Resident Kernel Referee Daemon (lojita-kerneld)"
    prose   := .mdFile "LojitaSys/Prompts/Components/KerneldReferee.md"
    exportedDecls := [
      { moduleName := "LojitaCtx.Oracle.Spec"
        declName   := "LojitaCtx.Oracle.KernelOp" },
      { moduleName := "LojitaCtx.Oracle.Spec"
        declName   := "LojitaCtx.Oracle.ModSeal" },
      { moduleName := "LojitaCtx.Oracle.Spec"
        declName   := "LojitaCtx.Oracle.ExeSeal" },
      { moduleName := "LojitaCtx.Oracle.Spec"
        declName   := "LojitaCtx.Oracle.SealLedger" }
    ]
  }
  modelDecls := [
    { moduleName := "LojitaCtx.Oracle.Spec"
      declName   := "LojitaCtx.Oracle.KernelOp" },
    { moduleName := "LojitaCtx.Oracle.Spec"
      declName   := "LojitaCtx.Oracle.SealLedger" },
    { moduleName := "LojitaSys.Catalog.RefereeTools"
      declName   := "LojitaSys.Catalog.RefereeTools.verifyModTool" },
    { moduleName := "LojitaSys.Catalog.RefereeTools"
      declName   := "LojitaSys.Catalog.RefereeTools.verifyRefuteTool" },
    { moduleName := "LojitaSys.Catalog.RefereeTools"
      declName   := "LojitaSys.Catalog.RefereeTools.evalClosedTool" }
  ]
  requiredScopes := [.metaReferee]
  extTools := [
    { toolName  := "lojita_verify_mod"
      scopeKind := .metaReferee
      decl      := { moduleName := "LojitaSys.Catalog.RefereeTools"
                     declName   := "LojitaSys.Catalog.RefereeTools.verifyModTool" } },
    { toolName  := "lojita_verify_refute"
      scopeKind := .metaReferee
      decl      := { moduleName := "LojitaSys.Catalog.RefereeTools"
                     declName   := "LojitaSys.Catalog.RefereeTools.verifyRefuteTool" } },
    { toolName  := "lojita_eval_closed"
      scopeKind := .metaReferee
      decl      := { moduleName := "LojitaSys.Catalog.RefereeTools"
                     declName   := "LojitaSys.Catalog.RefereeTools.evalClosedTool" } }
  ]
  endpoint := .unixDaemon "LOJITA_KERNEL_SOCK" ".lojita/kerneld.sock" ""

/-- 2. `lojita-assembler` Closure Derivation CLI 3-tuple. -/
def assemblerExtPkg : ExtPkg where
  pkgId := "assembler_ext"
  prompt := {
    slotId  := "assembler_ext"
    heading := "SystemClosure Assembler CLI (lojita-assembler)"
    prose   := .mdFile "LojitaSys/Prompts/Components/AssemblerExt.md"
    exportedDecls := [
      { moduleName := "LojitaSys.Catalog.ExtAssemblerTool"
        declName   := "LojitaSys.Catalog.ExtAssemblerTool.AssemblerSubcmd" },
      { moduleName := "LojitaSys.Catalog.ExtAssemblerTool"
        declName   := "LojitaSys.Catalog.ExtAssemblerTool.AssemblerCliArgs" },
      { moduleName := "LojitaSys.Catalog.ExtAssemblerTool"
        declName   := "LojitaSys.Catalog.ExtAssemblerTool.assemblerCliTool" }
    ]
  }
  modelDecls := [
    { moduleName := "LojitaSys.Catalog.ExtAssemblerTool"
      declName   := "LojitaSys.Catalog.ExtAssemblerTool.AssemblerCliArgs" },
    { moduleName := "LojitaSys.Catalog.ExtAssemblerTool"
      declName   := "LojitaSys.Catalog.ExtAssemblerTool.assemblerCliTool" }
  ]
  requiredScopes := [.metaOrch]
  extTools := [
    { toolName  := "lojita_assembler_cli"
      scopeKind := .metaOrch
      decl      := { moduleName := "LojitaSys.Catalog.ExtAssemblerTool"
                     declName   := "LojitaSys.Catalog.ExtAssemblerTool.assemblerCliTool" } }
  ]
  endpoint := .pinnedBin ".lojita/lojita-assembler" none

/-- 3. `lojita-sys-orch` Fractal Orchestrator CLI 3-tuple. -/
def orchCliExtPkg : ExtPkg where
  pkgId := "orch_cli_ext"
  prompt := {
    slotId  := "orch_cli_ext"
    heading := "Fractal Orchestrator CLI (lojita-sys-orch)"
    prose   := .empty
    exportedDecls := [
      { moduleName := "LojitaSys.Catalog.ExtOrchCliTool"
        declName   := "LojitaSys.Catalog.ExtOrchCliTool.OrchCliSubcmd" },
      { moduleName := "LojitaSys.Catalog.ExtOrchCliTool"
        declName   := "LojitaSys.Catalog.ExtOrchCliTool.OrchCliArgs" },
      { moduleName := "LojitaSys.Catalog.ExtOrchCliTool"
        declName   := "LojitaSys.Catalog.ExtOrchCliTool.orchCliTool" }
    ]
  }
  modelDecls := [
    { moduleName := "LojitaSys.Catalog.ExtOrchCliTool"
      declName   := "LojitaSys.Catalog.ExtOrchCliTool.OrchCliArgs" },
    { moduleName := "LojitaSys.Catalog.ExtOrchCliTool"
      declName   := "LojitaSys.Catalog.ExtOrchCliTool.orchCliTool" }
  ]
  requiredScopes := [.metaOrch]
  extTools := [
    { toolName  := "lojita_orch_cli"
      scopeKind := .metaOrch
      decl      := { moduleName := "LojitaSys.Catalog.ExtOrchCliTool"
                     declName   := "LojitaSys.Catalog.ExtOrchCliTool.orchCliTool" } }
  ]
  endpoint := .pinnedBin ".lojita/lojita-sys-orch" none

/-- 4. Isolated Cleanroom Docker Reference Oracle Probe 3-tuple. -/
def cleanroomProbeExtPkg : ExtPkg where
  pkgId := "cleanroom_probe_ext"
  prompt := {
    slotId  := "cleanroom_probe_ext"
    heading := "Cleanroom Reference Oracle Probe (Docker)"
    prose   := .empty
    exportedDecls := [
      { moduleName := "LojitaSys.Chassis.ProtocolSpec"
        declName   := "LojitaSys.Chassis.ProtocolSpec.buildCleanroomDockerArgs" },
      { moduleName := "LojitaSys.Catalog.ExtRefOracleTool"
        declName   := "LojitaSys.Catalog.ExtRefOracleTool.RefOracleArgs" }
    ]
  }
  modelDecls := [
    { moduleName := "LojitaSys.Chassis.ProtocolSpec"
      declName   := "LojitaSys.Chassis.ProtocolSpec.buildCleanroomDockerArgs" },
    { moduleName := "LojitaSys.Catalog.ExtRefOracleTool"
      declName   := "LojitaSys.Catalog.ExtRefOracleTool.probeRefOracleTool" }
  ]
  requiredScopes := [.metaDeliverable]
  extTools := [
    { toolName  := "lojita_probe_ref_oracle"
      scopeKind := .metaDeliverable
      decl      := { moduleName := "LojitaSys.Catalog.ExtRefOracleTool"
                     declName   := "LojitaSys.Catalog.ExtRefOracleTool.probeRefOracleTool" } }
  ]
  endpoint := .pinnedBin "/usr/bin/docker" none

/-- 5. Read-Only Git Workspace Inspection 3-tuple. -/
def gitInspectExtPkg : ExtPkg where
  pkgId := "git_inspect_ext"
  prompt := {
    slotId  := "git_inspect_ext"
    heading := "Read-Only Git Workspace Inspection"
    prose   := .empty
    exportedDecls := [
      { moduleName := "LojitaSys.Catalog.ExtGitInspectTool"
        declName   := "LojitaSys.Catalog.ExtGitInspectTool.GitInspectArgs" },
      { moduleName := "LojitaSys.Catalog.ExtGitInspectTool"
        declName   := "LojitaSys.Catalog.ExtGitInspectTool.gitInspectTool" }
    ]
  }
  modelDecls := [
    { moduleName := "LojitaSys.Catalog.ExtGitInspectTool"
      declName   := "LojitaSys.Catalog.ExtGitInspectTool.gitInspectTool" }
  ]
  requiredScopes := [.metaPerception]
  extTools := [
    { toolName  := "lojita_git_inspect"
      scopeKind := .metaPerception
      decl      := { moduleName := "LojitaSys.Catalog.ExtGitInspectTool"
                     declName   := "LojitaSys.Catalog.ExtGitInspectTool.gitInspectTool" } }
  ]
  endpoint := .pinnedBin "/usr/bin/git" none

/-- 6. Outer `lojita-lean4d` Generation Governance & Rebuild CLIs 3-tuple (Recipe Line B). -/
def lean4dAdminExtPkg : ExtPkg where
  pkgId := "lean4d_admin_ext"
  prompt := {
    slotId  := "lean4d_admin_ext"
    heading := "Outer lojita-lean4d Generation Control & Rebuild CLIs"
    prose   := .mdFile "LojitaSys/Prompts/Components/Lean4dAdminComponents.md"
    exportedDecls := [
      { moduleName := "LojitaSys.Catalog.ExtLean4dAdminTools"
        declName   := "LojitaSys.Catalog.ExtLean4dAdminTools.lean4dCtlTool" },
      { moduleName := "LojitaSys.Catalog.ExtLean4dAdminTools"
        declName   := "LojitaSys.Catalog.ExtLean4dAdminTools.lean4dRebuildTool" },
      { moduleName := "LojitaSys.Lean4d.NixConfig"
        declName   := "LojitaSys.Lean4d.NixConfig.Lean4dNixConfig" }
    ]
  }
  modelDecls := [
    { moduleName := "LojitaSys.Catalog.ExtLean4dAdminTools"
      declName   := "LojitaSys.Catalog.ExtLean4dAdminTools.lean4dCtlTool" },
    { moduleName := "LojitaSys.Catalog.ExtLean4dAdminTools"
      declName   := "LojitaSys.Catalog.ExtLean4dAdminTools.lean4dRebuildTool" },
    { moduleName := "LojitaSys.Lean4d.NixConfig"
      declName   := "LojitaSys.Lean4d.NixConfig.Lean4dNixConfig" }
  ]
  requiredScopes := [.metaOrch]
  extTools := [
    { toolName  := "lojita_lean4d_ctl"
      scopeKind := .metaOrch
      decl      := { moduleName := "LojitaSys.Catalog.ExtLean4dAdminTools"
                     declName   := "LojitaSys.Catalog.ExtLean4dAdminTools.lean4dCtlTool" } },
    { toolName  := "lojita_lean4d_rebuild"
      scopeKind := .metaOrch
      decl      := { moduleName := "LojitaSys.Catalog.ExtLean4dAdminTools"
                     declName   := "LojitaSys.Catalog.ExtLean4dAdminTools.lean4dRebuildTool" } }
  ]
  endpoint := .pinnedBin ".lojita/lojita-lean4d-rebuild" none

theorem extPkg_toolNames_aligned :
    assemblerExtPkg.extTools.map (·.toolName) = [assemblerCliTool.toolName] ∧
    orchCliExtPkg.extTools.map (·.toolName) = [orchCliTool.toolName] ∧
    lean4dAdminExtPkg.extTools.map (·.toolName) = [lean4dCtlTool.toolName, lean4dRebuildTool.toolName] :=
  ⟨rfl, rfl, rfl⟩

theorem extPkg_toolScopes_aligned :
    assemblerExtPkg.extTools.map (·.scopeKind) = [assemblerCliTool.scopeKind] ∧
    orchCliExtPkg.extTools.map (·.scopeKind) = [orchCliTool.scopeKind] ∧
    lean4dAdminExtPkg.extTools.map (·.scopeKind) = [lean4dCtlTool.scopeKind, lean4dRebuildTool.scopeKind] :=
  ⟨rfl, rfl, rfl⟩

theorem extPkg_footprints_ok :
    externalFootprintMatchesScope assemblerCliTool.scopeKind assemblerCliTool.footprint = true ∧
    externalFootprintMatchesScope orchCliTool.scopeKind orchCliTool.footprint = true ∧
    externalFootprintMatchesScope lean4dCtlTool.scopeKind lean4dCtlTool.footprint = true ∧
    externalFootprintMatchesScope lean4dRebuildTool.scopeKind lean4dRebuildTool.footprint = true :=
  ⟨assemblerCliTool_footprint_ok, orchCliTool_footprint_ok,
   lean4dCtlTool_footprint_ok, lean4dRebuildTool_footprint_ok⟩

end LojitaSys.Catalog.Pkgs.CoreExtPkgs
