import LojitaCtx.ColoredPolycategory
import LojitaCtx.Posix.Types
import LojitaCtx.Oracle.Base
import LojitaCtx.Oracle.Coalg
import LojitaCtx.Oracle.Spec
import Ownership.Spec

namespace LojitaSys.Chassis.LedgerSpec
open LojitaCtx.ColoredPolycategory LojitaCtx.Posix LojitaCtx.Oracle Ownership.Spec

/-- Cognitive seal status of a task key within a persistent node ledger. -/
inductive TaskStatus where
  | pending | solved (modSeal : ModSeal) | refuted (modSeal : ModSeal)
  deriving Repr, DecidableEq, Inhabited

/-- Single sealed entry recorded in a node's monotonic ledger. -/
structure LedgerEntry where
  key     : Bytes
  modSeal : ModSeal
  deriving Repr, DecidableEq, Inhabited

/-- Monotonic cognitive seal ledger (`solved` and `refuted` entries only grow and never overwrite). -/
structure NodeLedger where
  solved  : List LedgerEntry := []
  refuted : List LedgerEntry := []
  deriving Repr, DecidableEq, Inhabited

def lookupEntry (k : Bytes) : List LedgerEntry → Option ModSeal
  | []      => none
  | e :: es => if e.key == k then some e.modSeal else lookupEntry k es

def lookupAnyRefuted (refuted : List LedgerEntry) : List Bytes → Option (Bytes × ModSeal)
  | []      => none
  | k :: ks => match lookupEntry k refuted with
    | some s => some (k, s)
    | none   => lookupAnyRefuted refuted ks

def NodeLedger.statusOf (L : NodeLedger) (k : Bytes) : TaskStatus :=
  match lookupEntry k L.refuted with
  | some s => .refuted s
  | none   => match lookupEntry k L.solved with
    | some s => .solved s
    | none   => .pending

/-- Monotonicity preorder on ledgers: neither `solved` nor `refuted` ever shrinks or overwrites a key. -/
def NodeLedger.Sub (L₁ L₂ : NodeLedger) : Prop :=
  (∀ e ∈ L₁.solved, e ∈ L₂.solved) ∧ (∀ e ∈ L₁.refuted, e ∈ L₂.refuted) ∧
  (∀ k s, lookupEntry k L₁.solved = some s → lookupEntry k L₂.solved = some s) ∧
  (∀ k s, lookupEntry k L₁.refuted = some s → lookupEntry k L₂.refuted = some s)

/-- Result of checking a node's dispatch gate before waking or racing child workers. -/
inductive DispatchGateResult where
  | allowed
  | blockedByRefutation (premiseKey : Bytes) (modSeal : ModSeal)
  | alreadySolved (modSeal : ModSeal)
  deriving Repr, DecidableEq, Inhabited

def DispatchGateResult.isBlockedByRefutation : DispatchGateResult → Bool
  | .blockedByRefutation _ _ => true
  | _                        => false

/-- Persistent state of a fractal node: monotonic ledger + closure-bound session metadata. -/
structure NodeState where
  ledger      : NodeLedger := {}
  backend     : Bytes := []
  sessionRef  : Bytes := []
  closureHash : Bytes := []
  role        : Bytes := []
  deriving Repr, DecidableEq, Inhabited

/-- Static `Ownership.Spec.ResSt` directory shape of a persistent node (§8.1). -/
def nodeResSt : ResSt :=
  .dir [
    ("spec".toUTF8.data.toList, .dir []), ("src".toUTF8.data.toList, .dir []),
    ("nodes".toUTF8.data.toList, .dir []),
    (".node".toUTF8.data.toList, .dir [
      ("ledger".toUTF8.data.toList, .file .bytes), ("session".toUTF8.data.toList, .file .bytes),
      ("scratch".toUTF8.data.toList, .dir []), ("profiles".toUTF8.data.toList, .dir [])
    ])
  ]

/-- Operations on the persistent node ledger coalgebra (`ServiceBase.lift`). -/
inductive NodeOp where
  | checkDispatchGate (target : Bytes) (premises : List Bytes)
  | recordSolved      (key : Bytes) (mSeal : ModSeal)
  | recordRefuted     (key : Bytes) (mSeal : ModSeal)
  | lookupStatus      (key : Bytes)
  | getSession
  | setSession        (backend sessionRef closureHash role : Bytes)
  deriving Repr, DecidableEq, Inhabited

def NodeOp.Ret : NodeOp → Type
  | .checkDispatchGate .. => DispatchGateResult
  | .recordSolved ..      => Bool
  | .recordRefuted ..     => Bool
  | .lookupStatus ..      => TaskStatus
  | .getSession           => Bytes × Bytes × Bytes × Bytes
  | .setSession ..        => Unit

def NodeSig : Sig := ⟨NodeOp, NodeOp.Ret⟩

/-- Total zero-`fuel` node state transition coalgebra enforcing monotonicity and mutual exclusion. -/
def nodeCoalg : ServerCoalg NodeSig NodeState where
  step s
    | .checkDispatchGate target premises =>
        match lookupAnyRefuted s.ledger.refuted (target :: premises) with
        | some (k, rSeal) => (.blockedByRefutation k rSeal, s)
        | none => match lookupEntry target s.ledger.solved with
          | some sSeal => (.alreadySolved sSeal, s)
          | none       => (.allowed, s)
    | .recordSolved key mSeal =>
        match lookupEntry key s.ledger.refuted with
        | some _ => (false, s)
        | none => match lookupEntry key s.ledger.solved with
          | some existing => (existing == mSeal, s)
          | none => (true, { s with ledger := { s.ledger with solved := ⟨key, mSeal⟩ :: s.ledger.solved } })
    | .recordRefuted key mSeal =>
        match lookupEntry key s.ledger.solved with
        | some _ => (false, s)
        | none => match lookupEntry key s.ledger.refuted with
          | some existing => (existing == mSeal, s)
          | none => (true, { s with ledger := { s.ledger with refuted := ⟨key, mSeal⟩ :: s.ledger.refuted } })
    | .lookupStatus key          => (s.ledger.statusOf key, s)
    | .getSession                => ((s.backend, s.sessionRef, s.closureHash, s.role), s)
    | .setSession bk ref ch rl   => ((), { s with backend := bk, sessionRef := ref, closureHash := ch, role := rl })

/-- Standard `ServiceBase.lift` colored polycategory for the persistent node coalgebra. -/
abbrev NodeCat : ColoredPolycategory.{0, 0} (ServiceLiftedTree NodeSig NodeState) := coalgCat nodeCoalg

theorem nodeCat_arrow_noCtrl (a : NodeCat.ArrowIdx) :
    NoCtrl (NodeCat.arrowEdge a).1 ∧ NoCtrl (NodeCat.arrowEdge a).2 :=
  coalgCat_arrow_noCtrl nodeCoalg a

/-- Abstract ledger domain color tree and monotonicity preorder proarrow. -/
abbrev NodeLedgerTree : ColorTree.{0, 0} := ColorTree.mono NodeLedger _root_.id

def nodeLedgerSubPro : Proarrow.{0, 0} NodeLedgerTree NodeLedgerTree :=
  .mk { p : NodeLedger × NodeLedger // p.1.Sub p.2 } (fun ⟨⟨L₁, L₂⟩, _⟩ => .base (Hyperedge.unary L₁ L₂))

def projNodeLedger : ColorMap.{0, 0} (StateTree NodeState) NodeLedgerTree :=
  .color (fun s => s.ledger) (fun s => .point s s.ledger)

def nodeHistoryChain : List NodeOp → ProChain.{0, 0} (StateTree NodeState) (StateTree NodeState)
  | []      => .nil (StateTree NodeState)
  | q :: qs => .cons (companion (stepStateMap nodeCoalg q)) (nodeHistoryChain qs)

/-- Blueprint statement 1: single-step `VirtualCell` monotonicity (proven in `LedgerProofs`). -/
abbrev LedgerStepSoundTy (q : NodeOp) : Type 1 :=
  VirtualCell projNodeLedger projNodeLedger (.single (companion (stepStateMap nodeCoalg q))) nodeLedgerSubPro

/-- Blueprint statement 2: permanent refutation short-circuit (proven in `LedgerProofs`). -/
def RefutedShortCircuitStmt : Prop :=
  ∀ (s : NodeState) (k : Bytes) (rSeal : ModSeal) (hNotSolved : lookupEntry k s.ledger.solved = none)
    (hs : List NodeOp) (target : Bytes) (premises : List Bytes) (hIn : k ∈ target :: premises),
    let s₁ := (nodeCoalg.step s (.recordRefuted k rSeal)).2
    let s₂ := nodeCoalg.runHistory s₁ hs
    ((nodeCoalg.step s₂ (.checkDispatchGate target premises)).1).isBlockedByRefutation = true

/-- Blueprint statement 3: mutual exclusion (proven in `LedgerProofs`). -/
def MutualExclusionStmt : Prop :=
  (∀ (s : NodeState) (k : Bytes) (rSeal mSeal : ModSeal) (hNotSolved : lookupEntry k s.ledger.solved = none)
    (hs : List NodeOp),
    let s₁ := (nodeCoalg.step s (.recordRefuted k rSeal)).2
    let s₂ := nodeCoalg.runHistory s₁ hs
    nodeCoalg.step s₂ (.recordSolved k mSeal) = (false, s₂)) ∧
  (∀ (s : NodeState) (k : Bytes) (sSeal rSeal : ModSeal) (hNotRefuted : lookupEntry k s.ledger.refuted = none)
    (hs : List NodeOp),
    let s₁ := (nodeCoalg.step s (.recordSolved k sSeal)).2
    let s₂ := nodeCoalg.runHistory s₁ hs
    nodeCoalg.step s₂ (.recordRefuted k rSeal) = (false, s₂))

end LojitaSys.Chassis.LedgerSpec
