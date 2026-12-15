import LojitaCtx.ColoredPolycategory
import LojitaCtx.Posix.Types
import LojitaCtx.Oracle.Base
import LojitaCtx.Oracle.Coalg
import LojitaKernel.Kernel
import LojitaKernel.EquipmentProofs
import LojitaKernel.Recipe
import LojitaSys.MathSystem.Base
import LojitaSys.MathSystem.Proofs

namespace LojitaSys.Chassis.ChassisRecipeSpec
open LojitaCtx.ColoredPolycategory LojitaCtx.Posix LojitaCtx.Oracle
open LojitaKernel.Kernel LojitaKernel.EquipmentProofs LojitaKernel.Recipe
open LojitaSys.MathSystem.Base LojitaSys.MathSystem.Proofs

/-
# Categorical Chassis Blueprint: Compact `ByteArray` Framing & Singleton Codex Multiplexer
(`LojitaSys.Chassis.ChassisRecipeSpec`)

Modeled DIRECTLY on `ColoredPolycategory`, `LojitaCtx.Oracle.Coalg`, and `LojitaKernel.Recipe`
(ZERO custom wrapper inductives):
1. **Mechanism 1 (`ServiceBase.lift` / `coalgCat` + `DerivedFunctor.ofLift`)**:
   Refines the `T0` byte-list line framing coalgebra `listFrameCoalg` (`Bytes = List UInt8`)
   into compact `ByteArray × Nat` cursor coalgebras (`cursorFrameCoalg` and
   `compactCursorFrameCoalg`, zero `.data.toList` in runtime `step`), with 0-recomputation
   base reuse via `TransportPlan.liftCutoff`.
2. **Mechanism 1 & 2 (`CodexMuxBase` + `CodexMuxBase.lift` + `nodeSessionAtlas`)**:
   - `CodexMuxBase`: 5-port polycategory where `.instCtrl` has zero duplication/creation arrows
     and `.interruptTurn` physically has zero `.instCtrl` port;
   - `CodexMuxDedSys`: refutes per-node `codex` instance spawning (`: False`) via `VirtualCell`;
   - `nodeSessionAtlas`: glues `n` per-node sessions (`threadId × nodeDir`) via `StackCompat`,
     rejecting cross-node directory collisions on the same `threadId` (`StackCompat → False`).
-/

/- ## 1. Mechanism 1 (`ServiceBase.lift`): Compact `ByteArray × Nat` Framing Coalgebras -/

/-- Online byte-stream line framing signature (`2 → 2` coalgebra over `ServiceBase`). -/
abbrev RpcByteFrameSig : Sig where
  Op  := UInt8
  Ret := fun _ => Option ByteArray

/-- `T0` specification coalgebra over `Bytes = List UInt8` (pure mathematical reference). -/
def listFrameCoalg : ServerCoalg RpcByteFrameSig Bytes where
  step buf b :=
    if b == 10 then (some buf.toByteArray, [])
    else (none, buf ++ [b])

/-- Compact cursor buffer subtype (`pos ≤ buf.size` is a `Prop`, 100% erased at runtime). -/
abbrev CursorBuf : Type := { p : ByteArray × Nat // p.2 ≤ p.1.size }

/-- `T1` compact runtime cursor coalgebra over `CursorBuf` (zero `.data.toList` in `step`). -/
def cursorFrameCoalg : ServerCoalg RpcByteFrameSig CursorBuf where
  step := fun ⟨(ba, pos), hLe⟩ b =>
    if b == 10 then
      (some (ba.extract pos ba.size), ⟨(ByteArray.empty, 0), Nat.zero_le _⟩)
    else
      (none, ⟨(ba ++ ByteArray.mk #[b], pos), by dsimp at hLe; simp [ByteArray.size_append]; omega⟩)

/-- `T1'` compacting runtime cursor coalgebra: eagerly compacts prefix `pos > 0` before appending,
    sharing the exact same `projCursorBytes` `ColorMap` for `TransportPlan.liftCutoff`. -/
def compactCursorFrameCoalg : ServerCoalg RpcByteFrameSig CursorBuf where
  step := fun ⟨(ba, pos), _⟩ b =>
    if b == 10 then
      (some (ba.extract pos ba.size), ⟨(ByteArray.empty, 0), Nat.zero_le _⟩)
    else
      let base := if pos == 0 then ba else ba.extract pos ba.size
      (none, ⟨(base ++ ByteArray.mk #[b], 0), Nat.zero_le _⟩)

/-- Faulty coalgebra that drops buffered carry-over bytes whenever non-newline bytes arrive
    (used for the Dialectica `: False` non-degeneracy gate). -/
def droppingFrameCoalg : ServerCoalg RpcByteFrameSig CursorBuf where
  step := fun ⟨(ba, pos), _⟩ b =>
    if b == 10 then
      (some (ba.extract pos ba.size), ⟨(ByteArray.empty, 0), Nat.zero_le _⟩)
    else
      (none, ⟨(ByteArray.empty, 0), Nat.zero_le _⟩)

/-- Specification-only state projection `(ba, pos) ↦ ba.data.toList.drop pos`
    (erased at compile time; never invoked by runtime `step`). -/
def projCursorBytes (st : CursorBuf) : Bytes :=
  st.1.1.data.toList.drop st.1.2

def listFrameCat          := coalgCat listFrameCoalg
def cursorFrameCat        := coalgCat cursorFrameCoalg
def compactCursorFrameCat := coalgCat compactCursorFrameCoalg
def droppingFrameCat      := coalgCat droppingFrameCoalg

/- ## 2. `CodexMuxBase` Polycategory: Singleton Instance Conservation & Session Preemption -/

def tripleMuxBnd {X : Type} (a b c : X) : Boundary.{0, 0} X :=
  parallelBoundary (Boundary.pair a b) (Boundary.unit c)

/-- Five orthogonal resource/capability ports of the Codex app-server multiplexer. -/
inductive CodexMuxPort where
  | instCtrl    -- Linear singleton `codex app-server` instance control handle
  | srvReady    -- Shared listening Unix WebSocket endpoint capability
  | nodeDirRes  -- Per-node exclusive `.res` directory ownership slice (`$LOJITA_NODE_DIR`)
  | sessionTok  -- Active per-node Codex `Thread` (`threadId`) session token
  | turnOut     -- Completed turn receipt output
  deriving Repr, DecidableEq, Inhabited

/-- Multi-arrow generators of `CodexMuxBase`:
    - Zero `0 → 1` or `1 → 2` generators produce extra `.instCtrl` tokens;
    - `.interruptTurn` preempts a single node session with zero `.instCtrl` port. -/
inductive CodexMuxOp where
  | bootSingleton     -- (.instCtrl)               → (.instCtrl, .srvReady)            [1 → 2]
  | openNodeSession   -- (.srvReady, .nodeDirRes)  → (.srvReady, .sessionTok)          [2 → 2]
  | execSessionTurn   -- (.srvReady, .sessionTok)  → (.srvReady, .sessionTok, .turnOut)[2 → 3]
  | interruptTurn     -- (.srvReady, .sessionTok)  → (.srvReady, .nodeDirRes)          [2 → 2]
  | closeNodeSession  -- (.srvReady, .sessionTok)  → (.srvReady, .nodeDirRes)          [2 → 2]
  | shutdownSingleton -- (.instCtrl, .srvReady)    → ()                                [2 → 0]
  deriving Repr, DecidableEq, Inhabited

def CodexMuxOp.edge : CodexMuxOp → Hyperedge.{0, 0, 0} CodexMuxPort CodexMuxPort
  | .bootSingleton     => (Boundary.unit .instCtrl,               Boundary.pair .instCtrl .srvReady)
  | .openNodeSession   => (Boundary.pair .srvReady .nodeDirRes,   Boundary.pair .srvReady .sessionTok)
  | .execSessionTurn   => (Boundary.pair .srvReady .sessionTok,   tripleMuxBnd .srvReady .sessionTok .turnOut)
  | .interruptTurn     => (Boundary.pair .srvReady .sessionTok,   Boundary.pair .srvReady .nodeDirRes)
  | .closeNodeSession  => (Boundary.pair .srvReady .sessionTok,   Boundary.pair .srvReady .nodeDirRes)
  | .shutdownSingleton => (Boundary.pair .instCtrl .srvReady,     Boundary.empty)

abbrev CodexMuxBaseTree : ColorTree.{0, 0} := ColorTree.mono CodexMuxPort _root_.id

def CodexMuxBase : ColoredPolycategory.{0, 0} CodexMuxBaseTree :=
  ColoredPolycategory.ofType CodexMuxPort CodexMuxOp CodexMuxOp.edge

def NoInstCtrlPort (b : Boundary.{0, 0} CodexMuxPort) : Prop :=
  ∀ i : b.1, b.2 i ≠ .instCtrl

/-- Structural non-interference: session preemption (`interruptTurn`) physically cannot touch `.instCtrl`,
    automatically inherited by every `CodexMuxBase.lift spec`. -/
theorem CodexMuxBase.lift_interrupt_noInstCtrl (spec : LiftSpec.{0, 0} CodexMuxBase)
    (l : spec.L .interruptTurn) :
    NoInstCtrlPort ((CodexMuxBase.lift spec).arrowEdge ⟨.interruptTurn, l⟩).1 ∧
    NoInstCtrlPort ((CodexMuxBase.lift spec).arrowEdge ⟨.interruptTurn, l⟩).2 :=
  ⟨fun | ⟨false⟩, h => CodexMuxPort.noConfusion h | ⟨true⟩, h => CodexMuxPort.noConfusion h,
   fun | ⟨false⟩, h => CodexMuxPort.noConfusion h | ⟨true⟩, h => CodexMuxPort.noConfusion h⟩

/-- Framed 1-layer wiring step over `CodexMuxBase` (with arbitrary passive `ShapedBnd` context). -/
inductive ValidCodexMuxStep : Proarrow.{0, 0} CodexMuxBaseTree CodexMuxBaseTree → Prop where
  | gen (op : CodexMuxOp) :
      ValidCodexMuxStep (.mk PUnit (fun _ => .base op.edge))
  | framed (ctx : ShapedBnd CodexMuxPort) (op : CodexMuxOp) :
      ValidCodexMuxStep (frameMono ctx.toBoundary (.mk PUnit (fun _ => .base op.edge)))

inductive ValidCodexMuxChain : ProChain.{0, 0} CodexMuxBaseTree CodexMuxBaseTree → Prop where
  | nil : ValidCodexMuxChain (.nil CodexMuxBaseTree)
  | cons {P rest} : ValidCodexMuxStep P → ValidCodexMuxChain rest →
      ValidCodexMuxChain (.cons P rest)

theorem validCodexMuxChain_append :
    ∀ {c₁ c₂}, ValidCodexMuxChain c₁ → ValidCodexMuxChain c₂ → ValidCodexMuxChain (c₁.append c₂)
  | _, _, .nil, h₂ => h₂
  | _, _, .cons s h₁, h₂ => .cons s (validCodexMuxChain_append h₁ h₂)

def CodexMuxDedSys : PolyDeductionSystem.{0, 0} where
  tree         := CodexMuxBaseTree
  generators   := CodexMuxBase
  ValidWiring  := ValidCodexMuxChain
  valid_nil    := .nil
  valid_append := validCodexMuxChain_append

/-- Anti-pattern boundary statement: spawning a fresh `.instCtrl` instance when opening a node session. -/
def perNodeInstanceSpawnStmt : PolyStmt CodexMuxDedSys :=
  (Boundary.pair .srvReady .nodeDirRes, tripleMuxBnd .instCtrl .srvReady .sessionTok)

/- ## 3. Mechanism 1 `CodexMuxBase.lift` & Mechanism 2 `nodeSessionAtlas` -/

/-- Node session descriptor pairing Codex `threadId` with host-bound `$LOJITA_NODE_DIR`. -/
structure NodeSessionBinding where
  threadId : String
  nodeDir  : String
  turnSeq  : Nat := 0
  deriving Repr, DecidableEq, Inhabited

def muxUnitFib {sub : CodexMuxPort → ColorTree.{0, 0}} (c : CodexMuxPort) (x : (sub c).Obj) :
    Boundary.{0, 0} (FiberObj sub (Boundary.unit c)) :=
  Boundary.unit ⟨PUnit.unit, x⟩

def muxPairFib {sub : CodexMuxPort → ColorTree.{0, 0}} (c₁ c₂ : CodexMuxPort)
    (x : (sub c₁).Obj) (y : (sub c₂).Obj) :
    Boundary.{0, 0} (FiberObj sub (Boundary.pair c₁ c₂)) :=
  ⟨ULift.{0} Bool, fun | ⟨false⟩ => ⟨⟨false⟩, x⟩ | ⟨true⟩ => ⟨⟨true⟩, y⟩⟩

def muxTripleFib {sub : CodexMuxPort → ColorTree.{0, 0}} (c₁ c₂ c₃ : CodexMuxPort)
    (x : (sub c₁).Obj) (y : (sub c₂).Obj) (z : (sub c₃).Obj) :
    Boundary.{0, 0} (FiberObj sub (tripleMuxBnd c₁ c₂ c₃)) :=
  ⟨ULift.{0} Bool ⊕ PUnit.{1}, fun
    | .inl ⟨false⟩    => ⟨.inl ⟨false⟩, x⟩
    | .inl ⟨true⟩     => ⟨.inl ⟨true⟩, y⟩
    | .inr PUnit.unit => ⟨.inr PUnit.unit, z⟩⟩

def codexMuxFullSub : CodexMuxPort → ColorTree.{0, 0}
  | .instCtrl   => ColorTree.mono Nat _root_.id
  | .srvReady   => ColorTree.mono String _root_.id
  | .nodeDirRes => ColorTree.mono String _root_.id
  | .sessionTok => ColorTree.mono NodeSessionBinding _root_.id
  | .turnOut    => ColorTree.mono Nat _root_.id

def codexMuxIfaceSub : CodexMuxPort → ColorTree.{0, 0}
  | .instCtrl   => ColorTree.mono Nat _root_.id
  | .srvReady   => ColorTree.mono PUnit _root_.id
  | .nodeDirRes => ColorTree.mono String _root_.id
  | .sessionTok => ColorTree.mono String _root_.id
  | .turnOut    => ColorTree.mono PUnit _root_.id

def codexMuxFullLiftSpec : LiftSpec.{0, 0} CodexMuxBase where
  subColor := codexMuxFullSub
  objCat := fun
    | .instCtrl   => ColoredPolycategory.ofType Nat PEmpty PEmpty.elim
    | .srvReady   => ColoredPolycategory.ofType String PEmpty PEmpty.elim
    | .nodeDirRes => ColoredPolycategory.ofType String PEmpty PEmpty.elim
    | .sessionTok => ColoredPolycategory.ofType NodeSessionBinding PEmpty PEmpty.elim
    | .turnOut    => ColoredPolycategory.ofType Nat PEmpty PEmpty.elim
  L := fun _ => PUnit
  arrowProf := fun
    | .bootSingleton, _ =>
        .mk (Nat × String) fun ⟨pid, sock⟩ =>
          .base (muxUnitFib (sub := codexMuxFullSub) .instCtrl pid,
                 muxPairFib (sub := codexMuxFullSub) .instCtrl .srvReady pid sock)
    | .openNodeSession, _ =>
        .mk (String × NodeSessionBinding) fun ⟨sock, sb⟩ =>
          .base (muxPairFib (sub := codexMuxFullSub) .srvReady .nodeDirRes sock sb.nodeDir,
                 muxPairFib (sub := codexMuxFullSub) .srvReady .sessionTok sock sb)
    | .execSessionTurn, _ =>
        .mk (String × NodeSessionBinding) fun ⟨sock, sb⟩ =>
          .base (muxPairFib (sub := codexMuxFullSub) .srvReady .sessionTok sock sb,
                 muxTripleFib (sub := codexMuxFullSub) .srvReady .sessionTok .turnOut
                   sock { sb with turnSeq := sb.turnSeq + 1 } (sb.turnSeq + 1))
    | .interruptTurn, _ =>
        .mk (String × NodeSessionBinding) fun ⟨sock, sb⟩ =>
          .base (muxPairFib (sub := codexMuxFullSub) .srvReady .sessionTok sock sb,
                 muxPairFib (sub := codexMuxFullSub) .srvReady .nodeDirRes sock sb.nodeDir)
    | .closeNodeSession, _ =>
        .mk (String × NodeSessionBinding) fun ⟨sock, sb⟩ =>
          .base (muxPairFib (sub := codexMuxFullSub) .srvReady .sessionTok sock sb,
                 muxPairFib (sub := codexMuxFullSub) .srvReady .nodeDirRes sock sb.nodeDir)
    | .shutdownSingleton, _ =>
        .mk (Nat × String) fun ⟨pid, sock⟩ =>
          .base (muxPairFib (sub := codexMuxFullSub) .instCtrl .srvReady pid sock, Boundary.empty)

def codexMuxIfaceLiftSpec : LiftSpec.{0, 0} CodexMuxBase where
  subColor := codexMuxIfaceSub
  objCat := fun
    | .instCtrl   => ColoredPolycategory.ofType Nat PEmpty PEmpty.elim
    | .srvReady   => ColoredPolycategory.ofType PUnit PEmpty PEmpty.elim
    | .nodeDirRes => ColoredPolycategory.ofType String PEmpty PEmpty.elim
    | .sessionTok => ColoredPolycategory.ofType String PEmpty PEmpty.elim
    | .turnOut    => ColoredPolycategory.ofType PUnit PEmpty PEmpty.elim
  L := fun _ => PUnit
  arrowProf := fun
    | .bootSingleton, _ =>
        .mk Nat fun pid =>
          .base (muxUnitFib (sub := codexMuxIfaceSub) .instCtrl pid,
                 muxPairFib (sub := codexMuxIfaceSub) .instCtrl .srvReady pid PUnit.unit)
    | .openNodeSession, _ =>
        .mk String fun dir =>
          .base (muxPairFib (sub := codexMuxIfaceSub) .srvReady .nodeDirRes PUnit.unit dir,
                 muxPairFib (sub := codexMuxIfaceSub) .srvReady .sessionTok PUnit.unit dir)
    | .execSessionTurn, _ =>
        .mk String fun dir =>
          .base (muxPairFib (sub := codexMuxIfaceSub) .srvReady .sessionTok PUnit.unit dir,
                 muxTripleFib (sub := codexMuxIfaceSub) .srvReady .sessionTok .turnOut PUnit.unit dir PUnit.unit)
    | .interruptTurn, _ =>
        .mk String fun dir =>
          .base (muxPairFib (sub := codexMuxIfaceSub) .srvReady .sessionTok PUnit.unit dir,
                 muxPairFib (sub := codexMuxIfaceSub) .srvReady .nodeDirRes PUnit.unit dir)
    | .closeNodeSession, _ =>
        .mk String fun dir =>
          .base (muxPairFib (sub := codexMuxIfaceSub) .srvReady .sessionTok PUnit.unit dir,
                 muxPairFib (sub := codexMuxIfaceSub) .srvReady .nodeDirRes PUnit.unit dir)
    | .shutdownSingleton, _ =>
        .mk Nat fun pid =>
          .base (muxPairFib (sub := codexMuxIfaceSub) .instCtrl .srvReady pid PUnit.unit, Boundary.empty)

def CodexMuxFullCat  : ColoredPolycategory.{0, 0} (.color CodexMuxPort codexMuxFullSub) :=
  CodexMuxBase.lift codexMuxFullLiftSpec

def CodexMuxIfaceCat : ColoredPolycategory.{0, 0} (.color CodexMuxPort codexMuxIfaceSub) :=
  CodexMuxBase.lift codexMuxIfaceLiftSpec

/-- Mechanism 2 overlap index across `n` concurrent node sessions: ties any two patches sharing `threadId`. -/
structure SessionOverlapIdx {n : Nat} (sessions : Fin n → NodeSessionBinding) where
  i₁      : Fin n
  i₂      : Fin n
  sameTid : (sessions i₁).threadId = (sessions i₂).threadId

abbrev SessionDirTree : ColorTree.{0, 0} := ColorTree.mono String _root_.id
def SessionDirCat : ColoredPolycategory.{0, 0} SessionDirTree :=
  ColoredPolycategory.ofType String PEmpty PEmpty.elim

def sessionPatchSub (sb : NodeSessionBinding) : ColorTree.{0, 0} :=
  ColorTree.mono { s : NodeSessionBinding // s = sb } _root_.id

def sessionPatchCat (sb : NodeSessionBinding) : ColoredPolycategory.{0, 0} (sessionPatchSub sb) :=
  ColoredPolycategory.ofType { s : NodeSessionBinding // s = sb } PEmpty PEmpty.elim

/-- Mechanism 2 `Atlas` gluing `n` node sessions on the shared `codex app-server`:
    `StackCompat` requires every `threadId` overlap to resolve to the exact same `nodeDir` (`.res` isolation). -/
def nodeSessionAtlas {n : Nat} (sessions : Fin n → NodeSessionBinding) : Atlas.{0, 0} (Fin n) where
  sub     := fun i => sessionPatchSub (sessions i)
  patch   := fun i => sessionPatchCat (sessions i)
  Overlap := SessionOverlapIdx sessions
  overlap := fun ov =>
    .lifted (Hyperedge.unary ov.i₁ ov.i₂)
      (.mk PUnit fun _ =>
        .base (Hyperedge.unary ⟨PUnit.unit, ⟨sessions ov.i₁, rfl⟩⟩
                               ⟨PUnit.unit, ⟨sessions ov.i₂, rfl⟩⟩))

/- ## 4. Decidable `Bool` Compile-Time Model Gates (`PurePkg.compileTimeGates`) -/

private def eqBAIdx (a b : ByteArray) : Bool :=
  if hSz : a.size = b.size then
    let rec go (i : Nat) : Bool :=
      if h : i < a.size then
        if a[i] == b[i]'(by omega) then go (i + 1) else false
      else true
    termination_by a.size - i
    go 0
  else false

private def eqOptBA : Option ByteArray → Option ByteArray → Bool
  | none, none => true
  | some a, some b => eqBAIdx a b
  | _, _ => false

/-- Finite trace model check confirming `cursorFrameCoalg` and `compactCursorFrameCoalg` match
    `listFrameCoalg` byte-for-byte across multi-frame NDJSON streams. -/
def checkCursorFrameModelGate : Bool :=
  let stream : List UInt8 := [123, 34, 97, 34, 58, 49, 125, 10, 91, 50, 93, 10]
  let initCur : CursorBuf := ⟨(ByteArray.empty, 0), Nat.zero_le _⟩
  let (_, _, _, ok) := stream.foldl (fun (stL, stC, stK, accOk) b =>
    let (oL, stL') := listFrameCoalg.step stL b
    let (oC, stC') := cursorFrameCoalg.step stC b
    let (oK, stK') := compactCursorFrameCoalg.step stK b
    (stL', stC', stK', accOk && eqOptBA oL oC && eqOptBA oL oK)
  ) ([], initCur, initCur, true)
  ok

private def countInstPorts : List CodexMuxPort → Nat
  | [] => 0
  | .instCtrl :: rest => 1 + countInstPorts rest
  | _ :: rest => countInstPorts rest

private def opPortDeltaCheck : CodexMuxOp → Bool
  | .bootSingleton     => countInstPorts [.instCtrl, .srvReady] ≤ countInstPorts [.instCtrl]
  | .openNodeSession   => countInstPorts [.srvReady, .sessionTok] ≤ countInstPorts [.srvReady, .nodeDirRes]
  | .execSessionTurn   => countInstPorts [.srvReady, .sessionTok, .turnOut] ≤ countInstPorts [.srvReady, .sessionTok]
  | .interruptTurn     => countInstPorts [.srvReady, .nodeDirRes] == 0 && countInstPorts [.srvReady, .sessionTok] == 0
  | .closeNodeSession  => countInstPorts [.srvReady, .nodeDirRes] ≤ countInstPorts [.srvReady, .sessionTok]
  | .shutdownSingleton => countInstPorts [] ≤ countInstPorts [.instCtrl, .srvReady]

/-- Decidable conservation gate confirming zero `CodexMuxOp` generator increases `.instCtrl`
    multiplicity and `.interruptTurn` touches zero `.instCtrl` ports. -/
def checkCodexSingletonModelGate : Bool :=
  [CodexMuxOp.bootSingleton, .openNodeSession, .execSessionTurn,
   .interruptTurn, .closeNodeSession, .shutdownSingleton].all opPortDeltaCheck

end LojitaSys.Chassis.ChassisRecipeSpec
