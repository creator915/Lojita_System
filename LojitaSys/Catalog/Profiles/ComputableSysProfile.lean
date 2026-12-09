import Ownership.Spec
import LojitaSys.Component.Spec
import LojitaSys.Component.Profile
import LojitaSys.Catalog.Profiles.PureMathProfile

namespace LojitaSys.Catalog.Profiles.ComputableSysProfile
open Ownership.Spec LojitaSys.Component.Spec LojitaSys.Component.Profile
open LojitaSys.Catalog.Profiles.PureMathProfile

/-- Pluggable computable subcategory `MathSysPkg` referencing `LojitaSys.MathSystem.ComputableSys`
    purely via `DeclRef` (zero `Mathlib` import in this profile file). -/
def computableSysPkg : MathSysPkg where
  sysId             := "computable"
  mathSystemDecl    := {
    moduleName := "LojitaSys.MathSystem.ComputableSys"
    declName   := "LojitaSys.MathSystem.ComputableSys.computableSys0"
  }
  allowedObjImports := [
    "LojitaCtx.ColoredPolycategory",
    "LojitaCtx.Oracle.Base",
    "LojitaKernel.Kernel",
    "LojitaKernel.ComputableRefute",
    "LojitaSys.MathSystem",
    "Mathlib.Computability"
  ]
  worldPreludeFiles := [
    "LojitaKernel/Kernel.lean",
    "LojitaKernel/ComputableRefute.lean",
    "LojitaSys/MathSystem/Base.lean",
    "LojitaSys/MathSystem/Proofs.lean",
    "LojitaSys/MathSystem/ComputableSys.lean"
  ]
  highlightedDecls  := [
    { moduleName := "LojitaSys.MathSystem.ComputableSys"
      declName   := "LojitaSys.MathSystem.ComputableSys.ComputableGoal" },
    { moduleName := "LojitaSys.MathSystem.ComputableSys"
      declName   := "LojitaSys.MathSystem.ComputableSys.mkDiscreteGoal" },
    { moduleName := "LojitaSys.MathSystem.ComputableSys"
      declName   := "LojitaSys.MathSystem.ComputableSys.refute_of_refuteComputable" },
    { moduleName := "LojitaSys.MathSystem.ComputableSys"
      declName   := "LojitaSys.MathSystem.ComputableSys.refute_haltingGoal" },
    { moduleName := "LojitaSys.MathSystem.ComputableSys"
      declName   := "LojitaSys.MathSystem.ComputableSys.refute_riceGoal" },
    { moduleName := "LojitaSys.MathSystem.ComputableSys"
      declName   := "LojitaSys.MathSystem.ComputableSys.refute_allFalseGoal" }
  ]
  enableEvalFast    := true

/-- Composable `ComputableSysProfile` obtained by swapping `MathSysPkg` across closed-world roles
    via `RoleSpec.withMathSys` and `SystemProfile.mergeRoles` (0 `import Mathlib`). -/
def profile : SystemProfile :=
  let base := PureMathProfile.profile
  let swappedRoles := base.roles.map (fun r => r.withMathSys computableSysPkg)
  let updated := {
    base with
    profileName        := "computable_sys"
    roles              := []
    customGlobalPrompt :=
      "Computable subcategory profile (`ComputableSys`). Synthesize computable color functors in `computableSys0.Prove` or refute uncomputable specifications via Rice's theorem (`refute_riceGoal`), halting (`refute_haltingGoal`), or continuity modulus (`refute_allFalseGoal`) in `computableSys0.Refute`."
  }
  updated.mergeRoles swappedRoles

theorem profile_static_contracts_valid :
    profile.validateStaticContracts = .ok () := rfl

end LojitaSys.Catalog.Profiles.ComputableSysProfile
