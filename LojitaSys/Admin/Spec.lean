import LojitaCtx.Posix.Types
import LojitaCtx.Oracle.Coalg
import Ownership.Base
import Ownership.Spec

namespace LojitaSys.Admin.Spec
open LojitaCtx.Posix LojitaCtx.Oracle Ownership.Base Ownership.Spec

/-
# Multi-Layer `Ownership.LoopServer` Governance & Decoupled Coalgebraic Brain (`LojitaSys.Admin.Spec`)

Strictly OUTSIDE `lojita-lean4d` (zero compiler internals, zero orphan request/driver structs):
1. Both decoupled LLM drivers and Admin decision brains are pure-`.dat` coalgebras over
   `BrainSig Ev Act := ⟨Ev, fun _ => Act⟩` (lifted via `ServiceBase.lift`);
2. Every Admin layer IS an `Ownership.Spec.LoopServer` ($s \longrightarrow s$) inheriting
   `Ownership.Spec.lazy_alwaysOn_equiv` directly;
3. Immutable `TreeCAS` `GenerationLedger` (pairs of `(closureHash : Bytes, healthy : Bool)`)
   for atomic switching and compiler-free Layer 0 rollback, plus `RecoveryEdge` acyclicity.
-/

/-- Canonical pure-`.dat` coalgebraic signature shared by decoupled LLM drivers (`Ev = Bytes`,
    `Act = Bytes`) and Admin decision brains (`Ev`/`Act` chosen by external Lean 4 scripts). -/
def BrainSig (Ev Act : Type) : Sig where
  Op  := Ev
  Ret := fun _ => Act

abbrev BrainCoalg (Ev Act S : Type) : Type := ServerCoalg (BrainSig Ev Act) S
abbrev BrainServer (Ev Act : Type) : Type := Server (BrainSig Ev Act)

/-- Compositional reflex-plus-brain combinator: deterministic microsecond reflex handles
    host-survival emergencies with 0 LLM latency, delegating everything else to `brain`. -/
def withDeterministicReflex {Ev Act S : Type}
    (reflex : Ev → Option Act)
    (brain : BrainCoalg Ev Act S) : BrainCoalg Ev Act S where
  step st ev :=
    match reflex ev with
    | some urgent => (urgent, st)
    | none        => brain.step st ev

/-- Wire signature & owned disk shape of an Admin `Ownership.Spec.LoopServer` ($s \longrightarrow s$). -/
abbrev adminLoopWireSig : WireSig where
  req := .bytes
  rep := .bytes

abbrev adminLoopResSt : ResSt :=
  .dir [([103, 101, 110], .file .bytes), ([115, 116, 97, 116, 101], .file .bytes)]

abbrev AdminLoopServerCoalg : Type := LoopServerCoalg adminLoopResSt adminLoopWireSig
abbrev AdminLoopServer : Type := LoopServer adminLoopResSt adminLoopWireSig

/-- Immutable `TreeCAS` generation snapshot (`(closureTreeHash, verifiedHealthy)`). -/
abbrev GenSnap : Type := Bytes × Bool

/-- Tracks active generation and last-known-good healthy generation so outer admins can recover
    in 1 step with zero `Lean.*` reflection or inner `lojita-lean4d` dependency. -/
structure GenerationLedger where
  active        : GenSnap
  lastKnownGood : GenSnap
  history       : List GenSnap := []
  deriving Repr, DecidableEq, Inhabited

def GenerationLedger.trySwitch (g : GenerationLedger) (candHash : Bytes)
    (buildAndSmokeOk : Bool) : GenerationLedger :=
  if buildAndSmokeOk then
    { g with
      active  := (candHash, false)
      history := g.active :: g.history }
  else
    g

def GenerationLedger.promoteActiveHealthy (g : GenerationLedger) : GenerationLedger :=
  let healthyActive : GenSnap := (g.active.1, true)
  { g with
    active        := healthyActive
    lastKnownGood := healthyActive }

def GenerationLedger.rollback (g : GenerationLedger) : GenerationLedger :=
  { g with
    active  := g.lastKnownGood
    history := g.active :: g.history }

/-- Strict outer-to-inner recovery ordering preventing cyclic recovery deadlocks across
    nested `Admin ▷ Cage` layers (Layer 0 deterministic watchdog < Layer 1 < Layer 2 < ...). -/
def RecoveryEdge (outerDepth innerDepth : Nat) : Prop :=
  outerDepth < innerDepth

end LojitaSys.Admin.Spec
