import LojitaCtx.ColoredPolycategory
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.Base
import LojitaCtx.Oracle.Coalg
import LojitaCtx.Oracle.Spec
import LojitaCtx.Oracle.PosixFunctor
import Ownership.Spec
import LojitaSys.Chassis.LedgerSpec

namespace LojitaSys.Chassis.LedgerProofs
open LojitaCtx.ColoredPolycategory LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Ownership.Spec LojitaSys.Chassis.LedgerSpec

/- ## 1. Ledger Preorder & Non-Overwriting Monotonicity Proofs -/

theorem NodeLedger.sub_refl (L : NodeLedger) : L.Sub L :=
  ⟨fun _ h => h, fun _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem NodeLedger.sub_trans {L₁ L₂ L₃ : NodeLedger}
    (h₁₂ : L₁.Sub L₂) (h₂₃ : L₂.Sub L₃) : L₁.Sub L₃ :=
  ⟨fun e h => h₂₃.1 e (h₁₂.1 e h),
   fun e h => h₂₃.2.1 e (h₁₂.2.1 e h),
   fun k s h => h₂₃.2.2.1 k s (h₁₂.2.2.1 k s h),
   fun k s h => h₂₃.2.2.2 k s (h₁₂.2.2.2 k s h)⟩

theorem lookupEntry_cons_of_none {key : Bytes} {m : ModSeal} {xs : List LedgerEntry}
    (hNone : lookupEntry key xs = none) :
    ∀ k v, lookupEntry k xs = some v → lookupEntry k (⟨key, m⟩ :: xs) = some v := by
  intro k v hLk
  dsimp only [lookupEntry]
  cases hEq : (key == k) with
  | false => exact hLk
  | true =>
    have hSame : key = k := beq_iff_eq.mp hEq
    subst hSame
    rw [hNone] at hLk
    cases hLk

theorem lookupEntry_cons_self {key : Bytes} {m : ModSeal} {xs : List LedgerEntry} :
    lookupEntry key (⟨key, m⟩ :: xs) = some m := by
  dsimp only [lookupEntry]
  rw [beq_self_eq_true key]
  rfl

theorem nodeCoalg_step_sub (s : NodeState) (q : NodeOp) :
    s.ledger.Sub (nodeCoalg.step s q).2.ledger := by
  cases q with
  | checkDispatchGate target premises =>
    dsimp only [nodeCoalg]
    cases lookupAnyRefuted s.ledger.refuted (target :: premises) with
    | some _ => exact NodeLedger.sub_refl _
    | none =>
      cases lookupEntry target s.ledger.solved with
      | some _ => exact NodeLedger.sub_refl _
      | none   => exact NodeLedger.sub_refl _
  | recordSolved key mSeal =>
    dsimp only [nodeCoalg]
    cases hRef : lookupEntry key s.ledger.refuted with
    | some _ => exact NodeLedger.sub_refl _
    | none =>
      cases hSol : lookupEntry key s.ledger.solved with
      | some _ => exact NodeLedger.sub_refl _
      | none =>
        exact ⟨fun _ he => List.mem_cons_of_mem _ he,
               fun _ he => he,
               lookupEntry_cons_of_none hSol,
               fun _ _ h => h⟩
  | recordRefuted key mSeal =>
    dsimp only [nodeCoalg]
    cases hSol : lookupEntry key s.ledger.solved with
    | some _ => exact NodeLedger.sub_refl _
    | none =>
      cases hRef : lookupEntry key s.ledger.refuted with
      | some _ => exact NodeLedger.sub_refl _
      | none =>
        exact ⟨fun _ he => he,
               fun _ he => List.mem_cons_of_mem _ he,
               fun _ _ h => h,
               lookupEntry_cons_of_none hRef⟩
  | lookupStatus _ => exact NodeLedger.sub_refl _
  | getSession => exact NodeLedger.sub_refl _
  | setSession _ _ _ _ => exact NodeLedger.sub_refl _

/- ## 2. Virtual Equipment Monotonicity (`VirtualCell` + Reverse Extraction + Multi-Step `ProChain`) -/

/-- Single-step `VirtualCell` monotonicity: neither `solved` nor `refuted` shrinks or overwrites. -/
def ledgerStepSound (q : NodeOp) : LedgerStepSoundTy q :=
  .mk
    (fun s => ⟨(s.ledger, (nodeCoalg.step s q).2.ledger), nodeCoalg_step_sub s q⟩)
    (fun _ => .baseOfEq _ _ rfl)

/-- Reverse extraction proving `ledgerStepSound` is non-vacuous. -/
theorem ledgerStepSub_of_sound (q : NodeOp) (cell : LedgerStepSoundTy q) :
    ∀ s : NodeState, s.ledger.Sub (nodeCoalg.step s q).2.ledger := by
  cases cell with
  | mk mapK hetM =>
    intro s
    rcases hMap : mapK s with ⟨⟨L₁, L₂⟩, hSub⟩
    have hEdge := PolyArrowMap.edge_eq (hetM s)
    rw [hMap] at hEdge
    dsimp only [projNodeLedger, stepStateMap, companion, ColorMap.isPoint,
      ColorMap.mapObj, PolyArrow.edge, Hyperedge.map, Hyperedge.unary,
      Boundary.map, Boundary.unit] at hEdge
    have h1 := congrArg Prod.fst hEdge
    have h2 := congrArg Prod.snd hEdge
    injection h1 with _ hf1
    injection h2 with _ hf2
    have hL₁ : s.ledger = L₁ := congrFun hf1 PUnit.unit
    have hL₂ : (nodeCoalg.step s q).2.ledger = L₂ := congrFun hf2 PUnit.unit
    subst hL₁; subst hL₂
    exact hSub

private theorem isBase_of_arrowMap {S₁ S₂ T₁ T₂ : Type}
    {inC₁ : S₁ → ColorTree.{0, 0}} {inC₂ : S₂ → ColorTree.{0, 0}}
    {outC₁ : T₁ → ColorTree.{0, 0}} {outC₂ : T₂ → ColorTree.{0, 0}}
    {f : S₁ → S₂} {g : T₁ → T₂}
    {cmIn : (x : S₁) → ColorMap (inC₁ x) (inC₂ (f x))}
    {cmOut : (y : T₁) → ColorMap (outC₁ y) (outC₂ (g y))}
    {a₁ : PolyArrow inC₁ outC₁} {a₂ : PolyArrow inC₂ outC₂} :
    PolyArrowMap cmIn cmOut a₁ a₂ → a₁.isLifted = a₂.isLifted
  | .base _ _ _ => rfl
  | .lifted _ _ _ _ => rfl

private def composeArrowToNodeLedger
    {a₁ a₂ : PolyArrow (StateTree NodeState).subColor (StateTree NodeState).subColor}
    {L₁ L₂ L₂' L₃ : NodeLedger}
    (am₁ : PolyArrowMap projNodeLedger.sub projNodeLedger.sub a₁ (.base (Hyperedge.unary L₁ L₂)))
    (am₂ : PolyArrowMap projNodeLedger.sub projNodeLedger.sub a₂ (.base (Hyperedge.unary L₂' L₃)))
    (comp : Composable a₁ a₂) :
    PolyArrowMap projNodeLedger.sub projNodeLedger.sub (composeArrow a₁ a₂ comp)
      (.base (Hyperedge.unary L₁ L₃)) := by
  have hE₁ := PolyArrowMap.edge_eq am₁
  have hE₂ := PolyArrowMap.edge_eq am₂
  have hB₁ := isBase_of_arrowMap am₁
  cases a₁ with
  | base eA =>
    cases a₂ with
    | base eB =>
      cases eA with | mk inA midA =>
      cases eB with | mk midB outB =>
      have h1 : Boundary.map projNodeLedger.mapObj inA = Boundary.unit L₁ := congrArg Prod.fst hE₁
      have h2 : Boundary.map projNodeLedger.mapObj outB = Boundary.unit L₃ := congrArg Prod.snd hE₂
      exact .baseOfEq _ _ (Prod.ext h1 h2)
    | lifted _ _ => rcases comp with ⟨⟨⟨hKind, _⟩⟩⟩; exact Bool.noConfusion hKind
  | lifted _ _ => exact Bool.noConfusion hB₁

private def vcompNodeLedgerSub
    {P₁ P₂ : Proarrow.{0, 0} (StateTree NodeState) (StateTree NodeState)}
    (pm₁ : PolyProfunctorMap projNodeLedger.sub projNodeLedger.sub P₁ nodeLedgerSubPro)
    (pm₂ : PolyProfunctorMap projNodeLedger.sub projNodeLedger.sub P₂ nodeLedgerSubPro) :
    PolyProfunctorMap projNodeLedger.sub projNodeLedger.sub (vcompProf P₁ P₂) nodeLedgerSubPro :=
  match P₁, P₂, pm₁, pm₂ with
  | .mk _ het₁, .mk _ het₂, .mk mapK₁ hetM₁, .mk mapK₂ hetM₂ =>
    let mapPair (k₁ : _) (k₂ : _) (comp : Composable (het₁ k₁) (het₂ k₂)) :
        { p : NodeLedger × NodeLedger // p.1.Sub p.2 } :=
      let p₁ := mapK₁ k₁
      let p₂ := mapK₂ k₂
      have hMidL : p₁.1.2 = p₂.1.1 := by
        have hE₁ := PolyArrowMap.edge_eq (hetM₁ k₁)
        have hE₂ := PolyArrowMap.edge_eq (hetM₂ k₂)
        have hOut₁ := congrArg Prod.snd hE₁
        have hIn₂  := congrArg Prod.fst hE₂
        rcases comp with ⟨⟨⟨_, hMid⟩⟩⟩
        have hSame : Boundary.map projNodeLedger.mapObj (het₁ k₁).edge.2 =
                     Boundary.map projNodeLedger.mapObj (het₂ k₂).edge.1 :=
          congrArg (Boundary.map projNodeLedger.mapObj) hMid
        have hEq : Boundary.unit p₁.1.2 = Boundary.unit p₂.1.1 :=
          hOut₁.symm.trans (hSame.trans hIn₂)
        injection hEq with _ hf
        exact congrFun hf PUnit.unit
      ⟨(p₁.1.1, p₂.1.2), NodeLedger.sub_trans p₁.2 (hMidL ▸ p₂.2)⟩
    .mk (fun ⟨k₁, k₂, comp⟩ => mapPair k₁ k₂ comp)
        (fun ⟨k₁, k₂, comp⟩ => composeArrowToNodeLedger (hetM₁ k₁) (hetM₂ k₂) comp)

private def evalNodeHistorySoundAux :
    (P : Proarrow.{0, 0} (StateTree NodeState) (StateTree NodeState)) →
    (hs : List NodeOp) →
    PolyProfunctorMap projNodeLedger.sub projNodeLedger.sub P nodeLedgerSubPro →
    PolyProfunctorMap projNodeLedger.sub projNodeLedger.sub
      (evalChainAux P (nodeHistoryChain hs)) nodeLedgerSubPro
  | _, [],      pmP => pmP
  | _, q :: qs, pmP =>
    vcompNodeLedgerSub pmP (evalNodeHistorySoundAux _ qs (ledgerStepSound q))

/-- Multi-step history `VirtualCell` monotonicity over arbitrary `List NodeOp`. -/
def ledgerHistorySound (hs : List NodeOp) :
    VirtualCell projNodeLedger projNodeLedger (nodeHistoryChain hs) nodeLedgerSubPro :=
  match hs with
  | [] =>
    .mk (fun s => ⟨(s.ledger, s.ledger), NodeLedger.sub_refl s.ledger⟩)
        (fun _ => .baseOfEq _ _ rfl)
  | q :: qs =>
    evalNodeHistorySoundAux _ qs (ledgerStepSound q)

theorem nodeCoalg_history_sub (s : NodeState) (hs : List NodeOp) :
    s.ledger.Sub (nodeCoalg.runHistory s hs).ledger := by
  induction hs generalizing s with
  | nil => exact NodeLedger.sub_refl _
  | cons q qs ih =>
    exact NodeLedger.sub_trans (nodeCoalg_step_sub s q) (ih (nodeCoalg.step s q).2)

/- ## 3. Permanent Refutation Short-Circuit & Mutual Exclusion Theorems -/

private theorem lookupAnyRefuted_isSome_of_lookup {refuted : List LedgerEntry}
    {ks : List Bytes} {k : Bytes} {m : ModSeal}
    (hLk : lookupEntry k refuted = some m) (hIn : k ∈ ks) :
    (lookupAnyRefuted refuted ks).isSome = true := by
  induction ks with
  | nil => cases hIn
  | cons x xs ih =>
    dsimp only [lookupAnyRefuted]
    cases hX : lookupEntry x refuted with
    | some _ => rfl
    | none =>
      cases hIn with
      | head => rw [hLk] at hX; cases hX
      | tail _ hTl => exact ih hTl

private theorem recordRefuted_lookup_isSome (s : NodeState) (k : Bytes) (rSeal : ModSeal)
    (hNotSolved : lookupEntry k s.ledger.solved = none) :
    ∃ s', lookupEntry k (nodeCoalg.step s (.recordRefuted k rSeal)).2.ledger.refuted = some s' := by
  dsimp only [nodeCoalg]
  rw [hNotSolved]
  cases hRef : lookupEntry k s.ledger.refuted with
  | some existing => exact ⟨existing, hRef⟩
  | none => exact ⟨rSeal, lookupEntry_cons_self⟩

private theorem recordSolved_lookup_isSome (s : NodeState) (k : Bytes) (sSeal : ModSeal)
    (hNotRefuted : lookupEntry k s.ledger.refuted = none) :
    ∃ s', lookupEntry k (nodeCoalg.step s (.recordSolved k sSeal)).2.ledger.solved = some s' := by
  dsimp only [nodeCoalg]
  rw [hNotRefuted]
  cases hSol : lookupEntry k s.ledger.solved with
  | some existing => exact ⟨existing, hSol⟩
  | none => exact ⟨sSeal, lookupEntry_cons_self⟩

/-- Permanent short-circuit directly from any refuted lookup in `s`. -/
theorem refuted_short_circuit_of_lookup (s : NodeState) (k : Bytes) (rSeal : ModSeal)
    (hRef : lookupEntry k s.ledger.refuted = some rSeal)
    (hs : List NodeOp) (target : Bytes) (premises : List Bytes)
    (hIn : k ∈ target :: premises) :
    let s₂ := nodeCoalg.runHistory s hs
    ((nodeCoalg.step s₂ (.checkDispatchGate target premises)).1).isBlockedByRefutation = true := by
  intro s₂
  have hSub : s.ledger.Sub s₂.ledger := nodeCoalg_history_sub s hs
  have hLk2 : lookupEntry k s₂.ledger.refuted = some rSeal := hSub.2.2.2 k rSeal hRef
  have hAny := lookupAnyRefuted_isSome_of_lookup hLk2 hIn
  dsimp only [nodeCoalg]
  cases hRes : lookupAnyRefuted s₂.ledger.refuted (target :: premises) with
  | none => rw [hRes] at hAny; cases hAny
  | some p => rfl

/-- Permanent refutation short-circuit theorem (§8.1): once `k` is refuted,
    `checkDispatchGate` permanently returns `.blockedByRefutation` across all future histories. -/
theorem refuted_short_circuit_permanent : RefutedShortCircuitStmt := by
  intro s k rSeal hNotSolved hs target premises hIn
  rcases recordRefuted_lookup_isSome s k rSeal hNotSolved with ⟨s', hLk1⟩
  exact refuted_short_circuit_of_lookup (nodeCoalg.step s (.recordRefuted k rSeal)).2
    k s' hLk1 hs target premises hIn

/-- Mutual exclusion 1: once `k` is refuted, `recordSolved` is permanently rejected. -/
theorem cannot_solve_after_refute (s : NodeState) (k : Bytes) (rSeal mSeal : ModSeal)
    (hNotSolved : lookupEntry k s.ledger.solved = none) (hs : List NodeOp) :
    let s₁ := (nodeCoalg.step s (.recordRefuted k rSeal)).2
    let s₂ := nodeCoalg.runHistory s₁ hs
    nodeCoalg.step s₂ (.recordSolved k mSeal) = (false, s₂) := by
  intro s₁ s₂
  rcases recordRefuted_lookup_isSome s k rSeal hNotSolved with ⟨s', hLk1⟩
  have hSub : s₁.ledger.Sub s₂.ledger := nodeCoalg_history_sub s₁ hs
  have hLk2 : lookupEntry k s₂.ledger.refuted = some s' := hSub.2.2.2 k s' hLk1
  dsimp only [nodeCoalg]
  rw [hLk2]
  rfl

/-- Mutual exclusion 2: once `k` is solved, `recordRefuted` is permanently rejected. -/
theorem cannot_refute_after_solve (s : NodeState) (k : Bytes) (sSeal rSeal : ModSeal)
    (hNotRefuted : lookupEntry k s.ledger.refuted = none) (hs : List NodeOp) :
    let s₁ := (nodeCoalg.step s (.recordSolved k sSeal)).2
    let s₂ := nodeCoalg.runHistory s₁ hs
    nodeCoalg.step s₂ (.recordRefuted k rSeal) = (false, s₂) := by
  intro s₁ s₂
  rcases recordSolved_lookup_isSome s k sSeal hNotRefuted with ⟨s', hLk1⟩
  have hSub : s₁.ledger.Sub s₂.ledger := nodeCoalg_history_sub s₁ hs
  have hLk2 : lookupEntry k s₂.ledger.solved = some s' := hSub.2.2.1 k s' hLk1
  dsimp only [nodeCoalg]
  rw [hLk2]
  rfl

theorem mutual_exclusion_sound : MutualExclusionStmt :=
  ⟨cannot_solve_after_refute, cannot_refute_after_solve⟩

/- ## 4. Persistent Ledger & Session Codec + Frozen-IO Load/Save Machines -/

private def toBytes (s : String) : Bytes := s.toUTF8.data.toList

private def isSpaceB (b : UInt8) : Bool := b == 32 || b == 9 || b == 13

private def trimLB : Bytes → Bytes
  | [] => []
  | b :: bs => if isSpaceB b then trimLB bs else b :: bs

private def trimB (bs : Bytes) : Bytes :=
  (trimLB (trimLB bs).reverse).reverse

private def splitB (sep : UInt8) : Bytes → List Bytes
  | [] => [[]]
  | b :: bs =>
    let rest := splitB sep bs
    if b == sep then [] :: rest
    else match rest with | [] => [[b]] | r :: rs => (b :: r) :: rs

private def splitFirstB (sep : UInt8) : Bytes → Option (Bytes × Bytes)
  | [] => none
  | b :: bs =>
    if b == sep then some ([], bs)
    else (splitFirstB sep bs).map fun (l, r) => (b :: l, r)

private def parseKvB (raw : Bytes) : List (Bytes × Bytes) :=
  (splitB 10 raw).filterMap fun line =>
    let t := trimB line
    match t with
    | [] => none
    | 35 :: _ => none
    | _ =>
      match splitFirstB 61 t with
      | none => none
      | some (k, v) =>
        let kt := trimB k
        if kt.isEmpty then none else some (kt, trimB v)

private def findKvB (k : String) (kvs : List (Bytes × Bytes)) : Bytes :=
  let kb := toBytes k
  match kvs.find? (fun p => p.1 == kb) with
  | some (_, v) => v
  | none        => []

def formatLedger (L : NodeLedger) : Bytes :=
  let fmtRow (tag : UInt8) (e : LedgerEntry) : Bytes :=
    [tag, 9] ++ e.key ++ [9] ++ e.modSeal.modName ++ [9] ++ e.modSeal.snapHash ++ [10]
  let sRows := L.solved.reverse.foldl (fun acc e => acc ++ fmtRow 83 e) []
  let rRows := L.refuted.reverse.foldl (fun acc e => acc ++ fmtRow 82 e) []
  sRows ++ rRows

def parseLedger (raw : Bytes) : NodeLedger :=
  (splitB 10 raw).foldl (fun acc line =>
    match splitB 9 line with
    | [[83], k, mn, sh] =>
      { acc with solved := ⟨k, ⟨sh, mn⟩⟩ :: acc.solved }
    | [[82], k, mn, sh] =>
      { acc with refuted := ⟨k, ⟨sh, mn⟩⟩ :: acc.refuted }
    | _ => acc) {}

def formatSession (backend sessionRef closureHash role : Bytes) : Bytes :=
  toBytes "backend=" ++ backend ++ [10] ++
  toBytes "session_ref=" ++ sessionRef ++ [10] ++
  toBytes "closure_hash=" ++ closureHash ++ [10] ++
  toBytes "role=" ++ role ++ [10]

def parseSession (raw : Bytes) : Bytes × Bytes × Bytes × Bytes :=
  let kvs := parseKvB raw
  (findKvB "backend" kvs,
   findKvB "session_ref" kvs,
   findKvB "closure_hash" kvs,
   findKvB "role" kvs)

theorem ledger_codec_roundtrip_sample :
    let L : NodeLedger := {
      solved  := [⟨toBytes "T1", ⟨toBytes "aaa", toBytes "Mod1"⟩⟩]
      refuted := [⟨toBytes "T2", ⟨toBytes "bbb", toBytes "Ref2"⟩⟩]
    }
    parseLedger (formatLedger L) = L := rfl

private def hIoL : .fdIoCap   ∈ CoreCaps := .head _
private def hFsL : .fsPathCap ∈ CoreCaps := .tail _ (.head _)

private def joinP (dir name : Bytes) : Bytes :=
  if dir.isEmpty then name
  else if name.head? == some 47 then name
  else if dir.getLast? == some 47 then dir ++ name
  else dir ++ [47] ++ name

private def readFileL (path : Bytes) :=
  let flags : OpenFlags := { access := .readOnly, cloexec := true }
  let openAct : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none path flags 0)).toSys hFsL
  (PosixMachine.ofFree openAct).bind fun oRes =>
    PosixMachine.doneOr (A := Except Errno Bytes) <|
      match oRes with
      | .err e        => .inl (.error e)
      | .wouldBlock _ => .inl (.error .EAGAIN)
      | .ok fd        =>
        .inr <|
          (readAll hIoL { fd := fd }).bind fun (rRes, _) =>
            PosixMachine.ofFree do
              let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIoL
              match rRes with
              | .ok bs        => return .ok bs
              | .err e        => return .error e
              | .wouldBlock _ => return .error .EAGAIN

private def writeFileAtomicL (path content : Bytes) :=
  let tmpPath := path ++ toBytes ".tmp"
  let flags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
  let openAct : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none tmpPath flags 0o644)).toSys hFsL
  (PosixMachine.ofFree openAct).bind fun oRes =>
    PosixMachine.doneOr (A := Except Errno Unit) <|
      match oRes with
      | .err e        => .inl (.error e)
      | .wouldBlock _ => .inl (.error .EAGAIN)
      | .ok fd        =>
        .inr <|
          (writeAll hIoL { fd := fd, remaining := content }).bind fun (wRes, _) =>
            PosixMachine.ofFree do
              let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIoL
              match wRes with
              | .ok () =>
                let rn ← FreeSys.call
                  (PolyOp.mutate (.graph (.rename none tmpPath none path false false))).toSys hFsL
                match rn with
                | .ok ()        => return .ok ()
                | .err e        => return .error e
                | .wouldBlock _ => return .error .EAGAIN
              | .err e        => return .error e
              | .wouldBlock _ => return .error .EAGAIN

/-- Load persistent node ledger and session state from `<nodeDir>/.node/{ledger,session}`. -/
def loadNodeStateMachine (nodeDir : Bytes) :=
  let ledgerPath  := joinP nodeDir (toBytes ".node/ledger")
  let sessionPath := joinP nodeDir (toBytes ".node/session")
  (readFileL ledgerPath).bind fun lRes =>
    (readFileL sessionPath).map fun sRes =>
      let led := match lRes with | .ok bs => parseLedger bs | .error _ => {}
      let (bk, ref, ch, rl) :=
        match sRes with | .ok bs => parseSession bs | .error _ => ([], [], [], [])
      ({ ledger := led, backend := bk, sessionRef := ref, closureHash := ch, role := rl } : NodeState)

/-- Atomically persist node ledger and session state to `<nodeDir>/.node/{ledger,session}`. -/
def saveNodeStateMachine (nodeDir : Bytes) (st : NodeState) :=
  let ledgerPath  := joinP nodeDir (toBytes ".node/ledger")
  let sessionPath := joinP nodeDir (toBytes ".node/session")
  (writeFileAtomicL ledgerPath (formatLedger st.ledger)).bind fun r1 =>
    (writeFileAtomicL sessionPath (formatSession st.backend st.sessionRef st.closureHash st.role)).map fun r2 =>
      match r1, r2 with
      | .ok (), .ok () => Except.ok ()
      | .error e, _    => .error e
      | _, .error e    => .error e

end LojitaSys.Chassis.LedgerProofs
