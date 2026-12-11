import FdFind.Completion
import FdFind.Types
import FdFind.Flow
import FdFind.Runtime
import FdFind.Walk
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
namespace FdFind.Engine
open FdFind.Types FdFind.Flow FdFind.Runtime FdFind.Walk LojitaCtx.Posix

structure Parts (C S T Q O : Type) where
  parse : List String → Except Message Config
  patternFn : Config → Except String (String → Bool)
  metadata : Config → RunEnv → M Q (Except String (Entry → Bool → Bool))
  validate : Config → Option String
  policy : Config → RunEnv → Policy C S T
  output : Config → RunEnv → List Entry → M O UInt32
  style : Message → Nat → Bool → Message := fun m _ _ => m

structure Setup where
  rt : RunEnv
  roots : Roots
  fatal : Option String

def setup (cfg : Config) : FreeSys CoreCaps Setup := do
  let baseError ← setupBase cfg.baseDir
  let rt ← environment
  if baseError.isSome then return ⟨rt, {}, baseError⟩
  let roots ← findRoots cfg rt
  if roots.valid.isEmpty then return ⟨rt, roots, some "[fd error]: No valid search paths given.\n"⟩
  return ⟨rt, roots, ← misplacedDirectory cfg⟩

private def ticks : FreeSys CoreCaps Nat := do
  match ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock with
  | .ok n => return n
  | _ => return 0

structure BufferState (C : Type) where
  walk : State C
  streaming : Bool

-- Buffer short searches to allow path ordering. Once the display deadline
-- passes, emit the buffered results in discovery order and send subsequent
-- results immediately, without retaining the entire output in memory.
def timed (p : Parts C S T Q O) (q : Query) (pol : Policy C S T) (s : Setup) :=
  thenM (liftF ticks) fun t₀ =>
    let deadline := t₀ + (q.cfg.bufferTime.getD 100)*1000000
    let init : BufferState C := ⟨{todo := s.roots.valid.map Pending.root}, q.cfg.bufferTime == some 0⟩
    iterate init fun b =>
      thenM (Walk.next q pol b.walk) fun
      | .inr f =>
        let endList := if b.streaming then f.rev.reverse else results q.cfg f
        choice <| .inl <| ((emit 2 f.warnings).andThen (p.output q.cfg s.rt endList)).map Sum.inr
      | .inl walk =>
        choice <| .inr <| thenM (liftF <|
          if b.streaming then pure true
          else if walk.found.rev.isEmpty then pure false
          else (ticks.bind fun n => pure (n >= deadline))) fun streamNow =>
            doneOr <| if !streamNow || walk.found.rev.isEmpty then .inl (.inl ⟨walk,streamNow⟩)
            else .inr <| (p.output q.cfg s.rt walk.found.rev.reverse).map fun rc =>
              if rc != 0 then .inr rc
              else .inl ⟨{walk with found := {walk.found with rev := []}}, true⟩

def search (p : Parts C S T Q O) (cfg : Config) (s : Setup)
    (metaFn : Entry → Bool → Bool) (test : String → Bool) :=
  thenM (emit 2 s.roots.warnings) fun _ =>
  let pol := p.policy cfg s.rt
  let q : Query := ⟨cfg, test, metaFn⟩
  if cfg.cmd.isEmpty && !cfg.quiet && !cfg.listDetails then choice (.inl (timed p q pol s))
  else choice <| .inr <| thenM (collect q pol s.roots.valid) fun f =>
    (emit 2 f.warnings).andThen (p.output cfg s.rt (results cfg f))

def checked (p : Parts C S T Q O) (cfg : Config) (s : Setup)
    (metaResult : Except String (Entry → Bool → Bool)) : Except Message ((Entry → Bool → Bool) × (String → Bool)) := do
  if let .error err := metaResult then
    if err.startsWith "error:" then throw {code := 2, err}
  if let some err := s.fatal then throw {code := 1, err := s.roots.warnings ++ err}
  let failMsg := fun (err : String) => ({code := 1, err := s.roots.warnings ++ err} : Message)
  let metaFn ← metaResult.mapError failMsg
  let test ← (p.patternFn cfg).mapError failMsg
  if let some err := p.validate cfg then throw (failMsg err)
  return (metaFn, test)

def runConfig (p : Parts C S T Q O) (cfg : Config) :=
  thenM (liftF (setup cfg)) fun s =>
  thenM (p.metadata cfg s.rt) fun m =>
    match checked p cfg s m with
    | .error msg => choice (.inl (styledMessage p.style msg))
    | .ok (metaFn, test) => choice (.inr (search p cfg s metaFn test))

def options (p : Parts C S T Q O) : FreeSys CoreCaps (Except Message Config) := do
  let res := p.parse (← argv)
  let .ok cfg := res | return res
  let some sh := cfg.completion | return res
  let rt ← environment
  let shell := if sh.isEmpty then (((rt.var "SHELL").getD "").splitOn "/").getLast?.getD "" else sh
  if let some out := FdFind.Completion.script? shell then return .error {code := 0, out}
  return .error {code := 1, err := "[fd error]: Unable to get shell from environment\n"}

def run (p : Parts C S T Q O) :=
  thenM (liftF (options p)) fun res =>
    match res with
    | .error msg => choice (.inl (styledMessage p.style msg))
    | .ok cfg => choice (.inr (runConfig p cfg))

end FdFind.Engine
