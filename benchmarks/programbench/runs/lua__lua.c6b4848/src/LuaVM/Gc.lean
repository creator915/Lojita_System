import LuaVM.Types
import LuaVM.BaseCore
import LuaVM.GcMark
namespace LuaVM.Gc

open LuaVM.Types
open LuaVM.BaseCore

-- Call after an internal metatable installation that bypasses BaseCore.putMeta.
-- Adding __gc to an already-installed metatable does NOT register its users.
def register (t : Val) : M Unit := registerFinalizer t

def withHeld {α : Type} (cells : List Nat) (vals : List Val) (body : M α) : M α :=
  holdRoots cells vals body

-- Optional pins for module-private VM objects referenced only by an opaque
-- native handle. Pins use actual object identity and never enter _G.
def pin (v : Val) : M Unit := do
  let mut p ← stateGet "gc:pins"
  if p.eqv .nil then
    p ← allocTab
    stateSet "gc:pins" p
  let old ← rawGet p v
  let n := match old with | .int i => i | _ => 0
  rawSet p v (.int (n+1))

def unpin (v : Val) : M Unit := do
  let p ← stateGet "gc:pins"
  if let .int n ← rawGet p v then rawSet p v (if n > 1 then .int (n-1) else .nil)

private def scopedFlag {α : Type} (key : String) (body : M α) : M α := do
  let was ← stateGet key
  stateSet key (.bool true)
  let leave := stateSet key was
  fun s =>
    match body s with
    | .ok x after => match leave after with
      | .ok _ last => .ok x last
      | .error e last => .error e last
    | .error e after => match leave after with
      | .ok _ last | .error _ last => .error e last

-- Use around an uninstrumented evaluator region whose hidden temporaries
-- cannot be enumerated. No weak pruning or ordinary finalization takes place
-- there. 'poll' can honor its request at the next root-complete safe point.
def withOpaqueRoots {α : Type} (body : M α) : M α := scopedFlag "gc:incomplete" body

def active : M Bool := do return (← stateGet "gc:busy").truth

def warnGc (s : VM) (err : Val) : VM :=
  if !s.warnings then s else
    let msg := match err with
      | .str text => String.ofList (text.toList.takeWhile (fun c => c.toNat != 0))
      | _ => "error object is not a string"
    {s with err := s.err ++ "Lua warning: error in __gc (" ++ msg ++ ")\n"}

private def runOne (invoke : Invoke) (stack : List String) (i : Nat) : M Unit := do
  if (← get).finalized.contains i then return ()
  let t := Val.tab i
  -- Re-read the current raw handler at delivery, not at registration time.
  let f ← rawGet (← getTab t).metatab (.str "__gc")
  modify fun s => {s with finalized := i :: s.finalized}
  if f.eqv .nil then return ()
  fun s =>
    match callOn invoke stack f [t] "metamethod 'gc'" s with
    | .ok _ after => .ok () after
    | .error (.lua e _) after => .ok () (warnGc after e)
    | .error (.needFile path) after =>
      .error (.needFile path) {after with finalized := after.finalized.erase i}
    | .error .needInput after =>
      .error .needInput {after with finalized := after.finalized.erase i}
    | .error (.needProc req) after =>
      .error (.needProc req) {after with finalized := after.finalized.erase i}
    | .error (.needWritable p) after =>
      .error (.needWritable p) {after with finalized := after.finalized.erase i}
    | .error (.quit code) after => .error (.quit code) after

private def recordId? : Val × Val → Option Nat
  | (.int (.ofNat n), _) => some n
  | _ => none

private def runCycle (invoke : Invoke) (closing : Bool) : M Bool := do
  let reg ← stateGet "gc:registrations"
  let all := (← getTab reg).entries.filterMap recordId?
  let s ← get
  let priv := (privateTable? s).getD .nil
  let safe := !(← stateGet "gc:incomplete").truth
  let initial := if safe then GcMark.firstMark s priv else GcMark.emptyMarks s
  let pending := all.filter fun i => i < s.tables.size && !s.finalized.contains i &&
    (closing || !GcMark.live initial (.tab i))
  if !initial.complete && !closing then return false

  -- Remove weak *values* before restoring pending finalizer subjects. Then
  -- trace their strong subgraphs and converge ephemerons again. Associated
  -- weak-key state is now available to __gc until at least the next cycle.
  if safe && initial.complete then
    let mid := {s with tables := GcMark.sweep initial false s.tables}
    let seeded := pending.foldl (fun m i => GcMark.shade m (.tab i)) initial
    let last := GcMark.converge mid priv (GcMark.budget mid + 1) seeded
    if last.complete then
      set {mid with tables := GcMark.sweep last true mid.tables}
    else if !closing then return false

  stateSet "gc:requested" .nil
  let stack := if closing then ["[C]: in ?"] else nativeStack s "collectgarbage"
  for i in pending do runOne invoke stack i

  -- Callbacks can register more objects. Keep those records for the next
  -- cycle; never replace the live queue with a stale pre-callback snapshot.
  let doneIds := (← get).finalized
  let records ← getTab reg
  let kept := records.entries.filter fun pair => !((recordId? pair).any (fun i => doneIds.contains i))
  setTab reg {records with entries := kept}
  return true

def tryCollect (invoke : Invoke) : M Bool := do
  if ← active then return false
  if (← stateGet "gc:incomplete").truth then
    stateSet "gc:requested" (.bool true)
    return false
  scopedFlag "gc:busy" (runCycle invoke false)

def collect (invoke : Invoke) : M Unit := do
  let _ ← tryCollect invoke
  pure ()

def poll (invoke : Invoke) : M Unit := do
  if (← stateGet "gc:requested").truth then collect invoke

-- Called once evaluation has finished, not at every lexical block exit.
-- Snapshot *all* registrations, even reachable ones. New registrations made
-- while closing are ignored. __close and host file teardown are separate.
def shutdown (invoke : Invoke) : M Unit := do
  if ← active then return ()
  let regs ← stateGet "gc:registrations"
  if (← getTab regs).entries.isEmpty then return ()
  let _ ← scopedFlag "gc:busy" (scopedFlag "gc:closing" (runCycle invoke true))
  pure ()

end LuaVM.Gc
