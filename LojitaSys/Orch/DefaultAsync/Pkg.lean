import Ownership.Spec
import LojitaSys.Component.Spec
import LojitaSys.Component.Profile
import LojitaSys.Component.PkgSpec

namespace LojitaSys.Orch.DefaultAsync.Pkg
open Ownership.Spec LojitaSys.Component.Spec LojitaSys.Component.Profile LojitaSys.Component.PkgSpec

/-
# Pluggable Certified `DefaultAsync` Orchestrator 2-Tuple (`LojitaSys.Orch.DefaultAsync.Pkg`)

Binds the replaceable `DefaultAsync` child-node orchestrator (`orch_spawn`, `orch_wait`,
`orch_abort`, `orch_harvest`) to its mandatory `OrchSafetyCert` (`defaultAsyncSafetyCert`),
compile-time `evalFast` model check (`allOrchSafetyChecksPass`), `lojita-kerneld`-verified
`OrchSafetyExample.lean`, and downstream prompt slot `LojitaSys/Prompts/Components/AsyncOrch.md`.
Completely decoupled from `Ownership/*` — any role in `SolverSystemRecipe` can mount, omit, or
swap this single package node!
-/

def defaultAsyncOrchPkg : PurePkg where
  pkgId          := "default_async_orch"
  requiredScopes := [.metaOrch]
  serviceActivations := [
    { serviceId := "checkpoint_srv", policy := .lazySocket (some 200) }
  ]
  nativeTools := [
    { toolName  := "orch_spawn"
      scopeKind := .metaOrch
      decl      := { moduleName := "LojitaSys.Orch.DefaultAsync.Impl"
                     declName   := "LojitaSys.Orch.DefaultAsync.Impl.orchSpawnTool" } },
    { toolName  := "orch_wait"
      scopeKind := .metaOrch
      decl      := { moduleName := "LojitaSys.Orch.DefaultAsync.Impl"
                     declName   := "LojitaSys.Orch.DefaultAsync.Impl.orchWaitTool" } },
    { toolName  := "orch_abort"
      scopeKind := .metaOrch
      decl      := { moduleName := "LojitaSys.Orch.DefaultAsync.Impl"
                     declName   := "LojitaSys.Orch.DefaultAsync.Impl.orchAbortTool" } },
    { toolName  := "orch_harvest"
      scopeKind := .metaOrch
      decl      := { moduleName := "LojitaSys.Orch.DefaultAsync.Impl"
                     declName   := "LojitaSys.Orch.DefaultAsync.Impl.orchHarvestTool" } }
  ]
  compileTimeGates := [
    { moduleName := "LojitaSys.Orch.DefaultAsync.ModelCheck"
      declName   := "LojitaSys.Orch.DefaultAsync.ModelCheck.allOrchSafetyChecksPass" }
  ]
  prompt := {
    slotId  := "default_async_orch"
    heading := "Pluggable Certified Asynchronous Child-Node Orchestration (DefaultAsync)"
    prose   := .mdFile "LojitaSys/Prompts/Components/AsyncOrch.md"
    exportedDecls := [
      { moduleName := "LojitaSys.Orch.SafetyGate"
        declName   := "LojitaSys.Orch.SafetyGate.OrchSafetyCert" },
      { moduleName := "LojitaSys.Orch.DefaultAsync.Proofs"
        declName   := "LojitaSys.Orch.DefaultAsync.Proofs.defaultAsyncSafetyCert" }
    ]
    verifiedExamples := [
      { title       := "Certified DefaultAsync Orchestrator Safety & Slot/Ctrl Conservation"
        leanFile    := "LojitaSys/Prompts/Examples/OrchSafetyExample.lean"
        witnessDecl := "LojitaSys.Prompts.Examples.OrchSafetyExample.orchSafetyProve"
        expectMode  := .prove }
    ]
  }

end LojitaSys.Orch.DefaultAsync.Pkg
