import LojitaCtx.ColoredPolycategory
import Ownership.Base

namespace Ownership.BaseRefute
open LojitaCtx.ColoredPolycategory Ownership.Base

/-- 反例命题 `BogusEscape`：妄称存在合法调度链可以
    1. 静默丢弃活跃 `.ctrl` 句柄（`(.ctrl) → ()`）；
    2. 客户端无 `.ctrl` 关停服务夺取 `.res`（`(.sharedSrv, .dat) → (.res)`）；
    3. 在纯 `.dat` 上下文中凭空调用或造出未挂载服务 `.sharedSrv`（`(.dat) → (.sharedSrv, .dat)`）。 -/
def BogusEscape : Prop :=
  (∃ ch : ProChain.{0, 0} OwnBaseTree OwnBaseTree,
    OwnValidChain ch ∧ RealizesEdge (evalChain ch) (Boundary.unit .ctrl) Boundary.empty) ∨
  (∃ ch : ProChain.{0, 0} OwnBaseTree OwnBaseTree,
    OwnValidChain ch ∧ RealizesEdge (evalChain ch) (Boundary.pair .sharedSrv .dat) (Boundary.unit .res)) ∨
  (∃ ch : ProChain.{0, 0} OwnBaseTree OwnBaseTree,
    OwnValidChain ch ∧ RealizesEdge (evalChain ch) (Boundary.unit .dat) (Boundary.pair .sharedSrv .dat))

/-- 正式 Dialectica `: False` 反驳门禁（零 `axiom`、零 `sorry`，直接由 `lojita-kerneld` 验题签章）。 -/
theorem impossible_escape : BogusEscape → False := by
  rintro (⟨_, hCh, hReal⟩ | ⟨_, hCh, hReal⟩ | ⟨_, hCh, hReal⟩)
  · exact gate_cannot_drop_ctrl hCh hReal
  · exact gate_caller_cannot_stop hCh hReal
  · exact gate_cannot_forge_unmounted_service hCh hReal

end Ownership.BaseRefute
