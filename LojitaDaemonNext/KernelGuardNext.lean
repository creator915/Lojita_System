import LojitaDaemonNext.KernelLimitsNext
import Lean.Environment

namespace LojitaDaemonNext.Kernel
open Lean Lojita.Kernel

/-- Run a pure bytecode-interpreter evaluation on a dedicated 64 MiB worker thread
    with a fresh C++ runtime heartbeat limit (`resetRuntimeHeartbeats` + `setRuntimeMaxHeartbeats`)
    and soft RSS cancellation telemetry, inside the worker's hard `cgroup v2` cage. -/
def runBoundedTask {α : Type} (declName : String := "") (maxHeartbeats : USize := 5000000)
    (act : IO α) : IO (Except KernelFault α) := do
  initKernelLimits
  recordStageProgress "eval_vm" declName 0
  let out ← withRssCancelWatchdog fun _tk => do
    let task ← IO.asTask (prio := .dedicated) do
      resetRuntimeHeartbeats
      setRuntimeMaxHeartbeats maxHeartbeats
      try
        act
      finally
        setRuntimeMaxHeartbeats 0
    IO.ofExcept (← IO.wait task)
  match out.result, out.reason? with
  | .ok val, none => return .ok val
  | _, some reason =>
    return .error {
      kind        := .killedOom
      stage       := "eval_vm"
      decl        := declName
      wallMs      := some out.wallMs
      rssPeakMiB  := some out.rssPeakMiB
      rssDeltaMiB := some out.rssDeltaMiB
      limitMiB    := some out.limitMiB
      detail      := reason
    }
  | .error err, none =>
    let msg := toString err
    let kind : FaultKind :=
      if msg.contains "excessive memory" then .killedOom
      else if msg.contains "deterministic timeout" || msg.contains "heartbeats" then .killedTimeout
      else if msg.contains "deep recursion" || msg.contains "stack space" then .crashed
      else .buildError
    return .error {
      kind
      stage       := "eval_vm"
      decl        := declName
      wallMs      := some out.wallMs
      rssPeakMiB  := some out.rssPeakMiB
      rssDeltaMiB := some out.rssDeltaMiB
      limitMiB    := some out.limitMiB
      detail      := msg
    }

end LojitaDaemonNext.Kernel
