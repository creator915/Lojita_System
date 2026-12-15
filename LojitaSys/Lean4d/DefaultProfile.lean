import LojitaSys.Lean4d.NixConfig

namespace LojitaSys.Lean4d.DefaultProfile
open LojitaSys.Lean4d.NixConfig

/-- Canonical default NixOS-style Lean 4 configuration source for `lojita-lean4d`:
    7 Slim (4 GiB, 3 vCPU, 128 pids, Lean 4 defaults) + 1 Heavy (132 GiB, 11 vCPU, 512 pids,
    boot-preloading `Mathlib` + `Lean`) = 160 GiB / 32 vCPU exact linear conservation. -/
def config : Lean4dNixConfig := defaultLean4dConfig

theorem config_valid : config.validate = .ok () := rfl

end LojitaSys.Lean4d.DefaultProfile
