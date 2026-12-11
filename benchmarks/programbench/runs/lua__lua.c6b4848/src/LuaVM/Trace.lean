import LuaVM.Types
import LuaVM.BaseDebug
namespace LuaVM.Trace
open LuaVM.Types

def event (invoke : Invoke) (kind : String) (line : Option Nat := none) : M Unit := fun vm =>
  if !vm.tracing || vm.hookBusy then .ok () vm
  else match LuaVM.BaseDebug.fireHook invoke kind line {vm with hookBusy := true} with
    | .ok _ s => .ok () {s with hookBusy := false}
    | .error f s => .error f {s with hookBusy := false}

def pulse (invoke : Invoke) (l : Nat) : M Unit := do
  let s ← get
  if !s.tracing || s.hookBusy then return ()
  let ticks := s.hookTicks+1
  if s.hookCount>0 then
    if ticks >= s.hookCount then
      modify fun v => {v with hookTicks := 0}
      event invoke "count"
    else modify fun v => {v with hookTicks := ticks}
  if s.hookLast != some (s.source,l) then
    modify fun v => {v with hookLast := some (s.source,l)}
    event invoke "line" (some l)

end LuaVM.Trace
