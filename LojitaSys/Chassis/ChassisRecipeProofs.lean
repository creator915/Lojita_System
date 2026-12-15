import LojitaSys.Chassis.ChassisRecipeSpec

namespace LojitaSys.Chassis.ChassisRecipeProofs
open LojitaCtx.ColoredPolycategory LojitaCtx.Posix LojitaCtx.Oracle
open LojitaKernel.Kernel LojitaKernel.EquipmentProofs LojitaKernel.Recipe
open LojitaSys.MathSystem.Base LojitaSys.MathSystem.Proofs
open LojitaSys.Chassis.ChassisRecipeSpec

/-
# Constructive Proofs, `: False` Refutation Gates & NixOS `TransportPlan` for Chassis Upgrades
(`LojitaSys.Chassis.ChassisRecipeProofs`)

1. **Mechanism 1 (`ServiceBase.lift` / `coalgCat` + `TransportPlan.liftCutoff`)**:
   - `cursorToListFunctor` & `compactToListFunctor`: `ColorFunctor` simulation of `listFrameCoalg`
     by zero-`.data.toList` `ByteArray × Nat` cursor coalgebras;
   - `refute_dropping_frame_functor`: `: False` gate via `coalgHomOfColorFunctor`;
   - `frameLiftDerived` & `frameCutoffPlan`: `DerivedFunctor.ofLift` + `TransportPlan.liftCutoff`.
2. **Mechanism 1 & 2 (`CodexMuxBase` + `nodeSessionAtlas` + `TransportPlan`)**:
   - `refute_per_node_instance_spawn`: `: False` gate via `refute_by_virtual_countermodel`;
   - `mkSessionAtlasDerived` & `refute_session_dir_collision`: Mechanism 2 `DerivedFunctor.ofDescent`
     and `: False` cross-node directory collision gate via `unliftArrowMap` (`refuteGluePro`).
-/

/- ## 1. Mechanism 1 Proofs: Compact `ByteArray × Nat` Cursor Coalgebra Refinement -/

private theorem extract_toEnd_eq_drop_toByteArray (ba : ByteArray) (pos : Nat) (hLe : pos ≤ ba.size) :
    ba.extract pos ba.size = (ba.data.toList.drop pos).toByteArray := by
  apply ByteArray.ext
  apply Array.ext'
  rw [ByteArray.data_extract, List.data_toByteArray, Array.toList_extract]
  have hLen : ba.data.toList.length = ba.size := by
    rw [Array.length_toList, ByteArray.size_data]
  have hDropLen : (ba.data.toList.drop pos).length ≤ ba.data.size - pos := by
    rw [List.length_drop, Array.length_toList]; exact Nat.le_refl _
  exact List.take_of_length_le hDropLen

private theorem push_byte_drop_eq (ba : ByteArray) (pos : Nat) (hLe : pos ≤ ba.size) (b : UInt8) :
    (ba ++ ByteArray.mk #[b]).data.toList.drop pos = ba.data.toList.drop pos ++ [b] := by
  rw [ByteArray.toList_data_append]
  have hSing : (ByteArray.mk #[b]).data.toList = [b] := rfl
  rw [hSing]
  have hLen : pos ≤ ba.data.toList.length := by
    rw [Array.length_toList, ByteArray.size_data]; exact hLe
  exact List.drop_append_of_le_length hLen

theorem cursorFrame_isCoalgHom :
    IsCoalgHom cursorFrameCoalg listFrameCoalg projCursorBytes := by
  intro ⟨(ba, pos), hLe⟩ b
  dsimp only [cursorFrameCoalg, listFrameCoalg, projCursorBytes]
  cases b == 10 with
  | true =>
    exact ⟨congrArg some (extract_toEnd_eq_drop_toByteArray ba pos hLe).symm, rfl⟩
  | false =>
    exact ⟨rfl, (push_byte_drop_eq ba pos hLe b).symm⟩

theorem compactCursorFrame_isCoalgHom :
    IsCoalgHom compactCursorFrameCoalg listFrameCoalg projCursorBytes := by
  intro ⟨(ba, pos), hLe⟩ b
  dsimp only [compactCursorFrameCoalg, listFrameCoalg, projCursorBytes]
  cases b == 10 with
  | true =>
    exact ⟨congrArg some (extract_toEnd_eq_drop_toByteArray ba pos hLe).symm, rfl⟩
  | false =>
    refine ⟨rfl, ?_⟩
    cases pos with
    | zero =>
      change ba.data.toList ++ [b] = (ba ++ ByteArray.mk #[b]).data.toList
      rw [ByteArray.toList_data_append]
    | succ p =>
      change ba.data.toList.drop (p + 1) ++ [b] =
        (ba.extract (p + 1) ba.size ++ ByteArray.mk #[b]).data.toList
      rw [ByteArray.toList_data_append,
          extract_toEnd_eq_drop_toByteArray ba (p + 1) hLe, packed_bytes_view]

def cursorToListFunctor : BundledColorFunctor cursorFrameCat listFrameCat :=
  ⟨stateColorMap RpcByteFrameSig projCursorBytes, coalgFunctorOfHom cursorFrame_isCoalgHom⟩

def compactToListFunctor : BundledColorFunctor compactCursorFrameCat listFrameCat :=
  ⟨stateColorMap RpcByteFrameSig projCursorBytes, coalgFunctorOfHom compactCursorFrame_isCoalgHom⟩

/-- Dialectica `: False` Gate 1: dropping buffered carry-over bytes across chunks cannot
    admit a `ColorFunctor` into `listFrameCat` (proved in 4 lines via `coalgHomOfColorFunctor`). -/
theorem refute_dropping_frame_functor :
    ColorFunctor (stateColorMap RpcByteFrameSig projCursorBytes) droppingFrameCat listFrameCat → False := by
  intro F
  have hHom := coalgHomOfColorFunctor F
  have hStep := (hHom ⟨(ByteArray.mk #[65], 0), by decide⟩ 65).2
  dsimp only [droppingFrameCoalg, listFrameCoalg, projCursorBytes] at hStep
  exact absurd hStep (by decide)

/-- Endofunctor on `compactCursorFrameCat` normalizing `(ba, pos)` to `(ba.extract pos ba.size, 0)`
    while leaving `projCursorBytes` strictly invariant (enabling `TransportPlan.liftCutoff`). -/
def normalizeCursorState (st : CursorBuf) : CursorBuf :=
  ⟨(st.1.1.extract st.1.2 st.1.1.size, 0), Nat.zero_le _⟩

theorem projCursorBytes_normalize (st : CursorBuf) :
    projCursorBytes (normalizeCursorState st) = projCursorBytes st := by
  rcases st with ⟨⟨ba, pos⟩, hLe⟩
  dsimp only [projCursorBytes, normalizeCursorState]
  rw [List.drop_zero, extract_toEnd_eq_drop_toByteArray ba pos hLe, packed_bytes_view]

theorem normalizeCursor_isCoalgHom :
    IsCoalgHom compactCursorFrameCoalg compactCursorFrameCoalg normalizeCursorState := by
  intro ⟨(ba, pos), hLe⟩ b
  by_cases hB : b = 10
  · refine ⟨?_, ?_⟩
    · simp [-ByteArray.size_extract, compactCursorFrameCoalg, normalizeCursorState, hB]
    · apply Subtype.ext
      simp [-ByteArray.size_extract, compactCursorFrameCoalg, normalizeCursorState, hB]
  · refine ⟨?_, ?_⟩
    · simp [-ByteArray.size_extract, compactCursorFrameCoalg, normalizeCursorState, hB]
    · apply Subtype.ext
      cases pos <;> simp [-ByteArray.size_extract, -ByteArray.size_append, compactCursorFrameCoalg, normalizeCursorState, hB]

def normalizeCursorEndo : BundledColorFunctor compactCursorFrameCat compactCursorFrameCat :=
  ⟨stateColorMap RpcByteFrameSig normalizeCursorState, coalgFunctorOfHom normalizeCursor_isCoalgHom⟩

def listFrameBaseDerived : DerivedFunctor listFrameCat listFrameCat :=
  DerivedFunctor.id listFrameCat

def frameIdentityComm :
    FunctorSquareCommutes
      (BundledColorFunctor.id compactCursorFrameCat).functor
      listFrameBaseDerived.eval.functor
      compactToListFunctor.functor
      compactToListFunctor.functor :=
  functorSquareOfColorMapEq _ _ _ _
    ((ColorMap.comp_id _).trans (ColorMap.id_comp _).symm)

/-- Initial Mechanism-1 `DerivedFunctor` lifting `listFrameCat` to `compactCursorFrameCat`. -/
def frameLiftDerivedV1 : DerivedFunctor compactCursorFrameCat compactCursorFrameCat :=
  DerivedFunctor.ofLift compactToListFunctor compactToListFunctor
    listFrameBaseDerived (.id compactCursorFrameCat) frameIdentityComm

private theorem colorMap_mono_ext {α β : Type} {f g : α → β} (h : f = g) :
    (ColorMap.color (sub₁ := fun x => ColorTree.point.{0, 0} x)
      (sub₂ := fun y => ColorTree.point.{0, 0} y) f (fun x => .point x (f x))) =
    (ColorMap.color (sub₁ := fun x => ColorTree.point.{0, 0} x)
      (sub₂ := fun y => ColorTree.point.{0, 0} y) g (fun x => .point x (g x))) := by
  cases h; rfl

theorem normalizeCursor_preserves_listProjection :
    compactToListFunctor.colorMap.comp normalizeCursorEndo.colorMap =
      compactToListFunctor.colorMap.comp (BundledColorFunctor.id compactCursorFrameCat).colorMap := by
  rw [BundledColorFunctor.id, ColorMap.comp_id]
  change ColorMap.color _root_.id
      (fun o => ((stateColorMap RpcByteFrameSig projCursorBytes).sub o).comp
        ((stateColorMap RpcByteFrameSig normalizeCursorState).sub o)) =
    stateColorMap RpcByteFrameSig projCursorBytes
  apply congrArg (ColorMap.color _root_.id)
  funext o
  cases o with
  | ctrl => rfl
  | srv  => exact colorMap_mono_ext (funext projCursorBytes_normalize)
  | req  => exact ColorMap.id_comp _
  | resp => exact ColorMap.id_comp _

/-- Explicit NixOS `TransportPlan.liftCutoff` switching upper cursor compaction while reusing
    `listFrameBaseDerived` with 0 base recomputation. -/
def frameCutoffPlan :
    TransportPlan frameLiftDerivedV1.recipe compactCursorFrameCat compactCursorFrameCat
      normalizeCursorEndo.colorMap :=
  .liftCutoff listFrameBaseDerived.recipe frameIdentityComm
    normalizeCursorEndo normalizeCursor_preserves_listProjection

def frameLiftDerivedV2 : DerivedFunctor compactCursorFrameCat compactCursorFrameCat :=
  frameCutoffPlan.apply

/- ## 2. `CodexMuxBase` Singleton Instance Conservation (`VirtualCell` `: False` Gate) -/

def isInstCtrlPort : CodexMuxPort → Bool
  | .instCtrl => true
  | _         => false

def HasInstFlag (b : Boundary.{0, 0} Bool) : Prop :=
  ∃ i : b.1, b.2 i = true

/-- Monotonic non-creation invariant: if `.instCtrl` appears in output, it already existed in input. -/
def NoNewInstInv (bIn bOut : Boundary.{0, 0} Bool) : Prop :=
  HasInstFlag bOut → HasInstFlag bIn

theorem noNewInstInv_refl (b : Boundary.{0, 0} Bool) : NoNewInstInv b b :=
  fun h => h

theorem noNewInstInv_trans {b₁ b₂ b₃ : Boundary.{0, 0} Bool}
    (h₁₂ : NoNewInstInv b₁ b₂) (h₂₃ : NoNewInstInv b₂ b₃) : NoNewInstInv b₁ b₃ :=
  fun h₃ => h₁₂ (h₂₃ h₃)

theorem noNewInstInv_frame (ctxM : Boundary.{0, 0} Bool) {b₁ b₂ : Boundary.{0, 0} Bool}
    (hInv : NoNewInstInv b₁ b₂) :
    NoNewInstInv (parallelBoundary ctxM b₁) (parallelBoundary ctxM b₂) := by
  intro ⟨idx, hTrue⟩
  cases idx with
  | inl i => exact ⟨.inl i, hTrue⟩
  | inr j =>
    rcases hInv ⟨j, hTrue⟩ with ⟨j', hj'⟩
    exact ⟨.inr j', hj'⟩

def opShapedPair : CodexMuxOp →
    { p : ShapedBnd Bool × ShapedBnd Bool // NoNewInstInv p.1.toBoundary p.2.toBoundary }
  | .bootSingleton =>
    ⟨(ShapedBnd.unit true, ShapedBnd.pair true false), fun _ => ⟨PUnit.unit, rfl⟩⟩
  | .openNodeSession =>
    ⟨(ShapedBnd.pair false false, ShapedBnd.pair false false), fun ⟨⟨b⟩, h⟩ => by
      cases b <;> exact Bool.noConfusion h⟩
  | .execSessionTurn =>
    ⟨(ShapedBnd.pair false false, ShapedBnd.par (ShapedBnd.pair false false) (ShapedBnd.unit false)),
     fun ⟨idx, h⟩ => by
      cases idx with
      | inl b => cases b with | up bv => cases bv <;> exact Bool.noConfusion h
      | inr _ => exact Bool.noConfusion h⟩
  | .interruptTurn =>
    ⟨(ShapedBnd.pair false false, ShapedBnd.pair false false), fun ⟨⟨b⟩, h⟩ => by
      cases b <;> exact Bool.noConfusion h⟩
  | .closeNodeSession =>
    ⟨(ShapedBnd.pair false false, ShapedBnd.pair false false), fun ⟨⟨b⟩, h⟩ => by
      cases b <;> exact Bool.noConfusion h⟩
  | .shutdownSingleton =>
    ⟨(ShapedBnd.pair true false, ShapedBnd.empty), fun ⟨i, _⟩ => PEmpty.elim i⟩

private theorem opEdge_matches_shaped (op : CodexMuxOp) :
    Hyperedge.map isInstCtrlPort isInstCtrlPort op.edge =
      ((opShapedPair op).1.1.toBoundary, (opShapedPair op).1.2.toBoundary) := by
  cases op with
  | bootSingleton =>
    refine Prod.ext (Sigma.ext rfl (heq_of_eq (funext fun _ => rfl)))
      (Sigma.ext rfl (heq_of_eq (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl)))
  | openNodeSession =>
    refine Prod.ext
      (Sigma.ext rfl (heq_of_eq (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl)))
      (Sigma.ext rfl (heq_of_eq (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl)))
  | execSessionTurn =>
    refine Prod.ext
      (Sigma.ext rfl (heq_of_eq (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl)))
      (Sigma.ext rfl (heq_of_eq (funext fun
        | .inl ⟨false⟩ => rfl
        | .inl ⟨true⟩  => rfl
        | .inr .unit   => rfl)))
  | interruptTurn =>
    refine Prod.ext
      (Sigma.ext rfl (heq_of_eq (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl)))
      (Sigma.ext rfl (heq_of_eq (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl)))
  | closeNodeSession =>
    refine Prod.ext
      (Sigma.ext rfl (heq_of_eq (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl)))
      (Sigma.ext rfl (heq_of_eq (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl)))
  | shutdownSingleton =>
    refine Prod.ext
      (Sigma.ext rfl (heq_of_eq (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl)))
      (Sigma.ext rfl (heq_of_eq (funext fun i => PEmpty.elim i)))

theorem step_safeNoNewInst {P : Proarrow.{0, 0} CodexMuxBaseTree CodexMuxBaseTree}
    (hs : ValidCodexMuxStep P) :
    Nonempty (PolyProfunctorMap (monoColorMap isInstCtrlPort).sub (monoColorMap isInstCtrlPort).sub
      P (safeShapedModel NoNewInstInv)) := by
  cases hs with
  | gen op =>
    exact ⟨.mk (fun _ => opShapedPair op) (fun _ =>
      PolyArrowMap.baseOfEq (monoColorMap isInstCtrlPort).sub (monoColorMap isInstCtrlPort).sub
        (opEdge_matches_shaped op))⟩
  | framed ctx op =>
    exact ⟨frameMono_safeShapedModel isInstCtrlPort NoNewInstInv noNewInstInv_frame ctx
      (.mk (fun _ => opShapedPair op) (fun _ =>
        PolyArrowMap.baseOfEq (monoColorMap isInstCtrlPort).sub (monoColorMap isInstCtrlPort).sub
          (opEdge_matches_shaped op)))⟩

private theorem chainAux_safeNoNewInst :
    ∀ {P : Proarrow.{0, 0} CodexMuxBaseTree CodexMuxBaseTree}
      {rest : ProChain.{0, 0} CodexMuxBaseTree CodexMuxBaseTree},
      Nonempty (PolyProfunctorMap (monoColorMap isInstCtrlPort).sub (monoColorMap isInstCtrlPort).sub
        P (safeShapedModel NoNewInstInv)) →
      ValidCodexMuxChain rest →
      Nonempty (PolyProfunctorMap (monoColorMap isInstCtrlPort).sub (monoColorMap isInstCtrlPort).sub
        (evalChainAux P rest) (safeShapedModel NoNewInstInv))
  | _, _, hP, .nil => hP
  | _, _, ⟨hP⟩, .cons s hRest => by
    rcases chainAux_safeNoNewInst (step_safeNoNewInst s) hRest with ⟨hTail⟩
    exact ⟨vcomp_safeShapedModel isInstCtrlPort NoNewInstInv noNewInstInv_trans hP hTail⟩

theorem validCodexMuxChain_sound {ch : ProChain.{0, 0} CodexMuxBaseTree CodexMuxBaseTree}
    (hValid : ValidCodexMuxChain ch) :
    Nonempty (VirtualCell (monoColorMap isInstCtrlPort) (monoColorMap isInstCtrlPort)
      ch (safeShapedModel NoNewInstInv)) := by
  cases hValid with
  | nil => exact ⟨nil_safeShapedModel isInstCtrlPort NoNewInstInv noNewInstInv_refl⟩
  | cons s rest => exact chainAux_safeNoNewInst (step_safeNoNewInst s) rest

/-- Dialectica `: False` Gate 2: Spawning a fresh `codex` `.instCtrl` instance per node session
    (`(.srvReady, .nodeDirRes) → (.instCtrl, .srvReady, .sessionTok)`) is formally impossible. -/
theorem refute_per_node_instance_spawn :
    CodexMuxDedSys.toMathSystem.Refute perNodeInstanceSpawnStmt := by
  refine refute_by_virtual_countermodel
    (D := CodexMuxDedSys)
    (monoColorMap isInstCtrlPort)
    (safeShapedModel NoNewInstInv)
    (fun hV => validCodexMuxChain_sound hV)
    perNodeInstanceSpawnStmt
    ?_
  intro ⟨⟨s, t⟩, hInv⟩ hEdge
  have hInEq : s.toBoundary = Boundary.map isInstCtrlPort perNodeInstanceSpawnStmt.1 :=
    congrArg Prod.fst hEdge
  have hOutEq : t.toBoundary = Boundary.map isInstCtrlPort perNodeInstanceSpawnStmt.2 :=
    congrArg Prod.snd hEdge
  have hOutTrue : HasInstFlag t.toBoundary := by
    rw [hOutEq]
    exact ⟨.inl ⟨false⟩, rfl⟩
  have hInTrue : HasInstFlag s.toBoundary := hInv hOutTrue
  rw [hInEq] at hInTrue
  rcases hInTrue with ⟨⟨b⟩, hb⟩
  cases b <;> exact Bool.noConfusion hb

/- ## 3. Mechanism 2 Proofs: Per-Node Session `Atlas` Gluing, `Descent` & Overlap Collision `: False` -/

def sessionPatchColorMap (sb : NodeSessionBinding) :
    ColorMap.{0, 0} (sessionPatchSub sb) SessionDirTree :=
  .color (fun s => s.1.nodeDir) (fun s => .point s s.1.nodeDir)

def sessionPatchFunctor (sb : NodeSessionBinding) :
    BundledColorFunctor (sessionPatchCat sb) SessionDirCat :=
  ⟨sessionPatchColorMap sb,
   .color (fun s => .point s s.1.nodeDir) PEmpty.elim (fun a => PEmpty.elim a)⟩

/-- Construct `StackCompat` across `n` node sessions whenever equal `threadId`s bind equal `nodeDir`s. -/
def mkSessionStackCompat {n : Nat} (sessions : Fin n → NodeSessionBinding)
    (hConsistent : ∀ i₁ i₂ : Fin n,
      (sessions i₁).threadId = (sessions i₂).threadId →
      (sessions i₁).nodeDir = (sessions i₂).nodeDir) :
    StackCompat (nodeSessionAtlas sessions) SessionDirCat
      (companion (ColorMap.id SessionDirTree))
      (fun i => sessionPatchFunctor (sessions i)) := fun ov =>
  let cmAll : ColorMap (.color (Fin n) (nodeSessionAtlas sessions).sub)
      (.color PUnit (fun _ => SessionDirTree)) :=
    .color (fun _ => PUnit.unit) (fun i => sessionPatchColorMap (sessions i))
  .lifted (inC₁ := (nodeSessionAtlas sessions).sub) (inC₂ := fun _ => SessionDirTree)
    (outC₁ := (nodeSessionAtlas sessions).sub) (outC₂ := fun _ => SessionDirTree)
    (f := fun _ => PUnit.unit) (g := fun _ => PUnit.unit)
    cmAll.sub cmAll.sub (Hyperedge.unary ov.i₁ ov.i₂)
    (.mk (fun _ => (sessions ov.i₁).nodeDir) (fun _ => by
      have hDir : (sessions ov.i₁).nodeDir = (sessions ov.i₂).nodeDir :=
        hConsistent ov.i₁ ov.i₂ ov.sameTid
      refine .baseOfEq _ _ (Prod.ext rfl ?_)
      refine Sigma.ext rfl (heq_of_eq (funext fun _ => ?_))
      dsimp only [mapFiberObj, cmAll, sessionPatchColorMap]
      exact Sigma.ext rfl (heq_of_eq hDir.symm)))

/-- Certified Mechanism-2 `DerivedFunctor` gluing `n` per-node sessions on the shared `codex app-server`. -/
def mkSessionAtlasDerived {n : Nat} (sessions : Fin n → NodeSessionBinding)
    (hConsistent : ∀ i₁ i₂ : Fin n,
      (sessions i₁).threadId = (sessions i₂).threadId →
      (sessions i₁).nodeDir = (sessions i₂).nodeDir) :
    DerivedFunctor (nodeSessionAtlas sessions).toCat (codomainEnvelope SessionDirCat) :=
  DerivedFunctor.ofDescent (nodeSessionAtlas sessions)
    (companion (ColorMap.id SessionDirTree))
    (DescentCover.unflattened (nodeSessionAtlas sessions) SessionDirCat)
    (fun i => DerivedFunctor.ofAtom (sessionPatchFunctor (sessions i)))
    (mkSessionStackCompat sessions hConsistent)

/-- Concrete 2-node conflict witness: two nodes sharing `threadId = "thr_shared"` with distinct `nodeDir`s. -/
def collidingSessions : Fin 2 → NodeSessionBinding
  | ⟨0, _⟩ => { threadId := "thr_shared", nodeDir := "nodes/alpha" }
  | ⟨1, _⟩ => { threadId := "thr_shared", nodeDir := "nodes/beta" }

/-- Dialectica `: False` Gate 3: Cross-node session collision (`thr_shared` bound to both
    `nodes/alpha` and `nodes/beta`) violates `StackCompat`, generating `refuteGluePro`! -/
theorem refute_session_dir_collision :
    StackCompat (nodeSessionAtlas collidingSessions) SessionDirCat
      (companion (ColorMap.id SessionDirTree))
      (fun i => sessionPatchFunctor (collidingSessions i)) → False := by
  intro compat
  let ov : SessionOverlapIdx collidingSessions :=
    { i₁ := ⟨0, by decide⟩, i₂ := ⟨1, by decide⟩, sameTid := rfl }
  cases unliftArrowMap (compat ov) rfl rfl with
  | mk mapK hetM =>
    let uPt (s : String) : FiberObj (fun (_ : PUnit.{1}) => SessionDirTree) (Boundary.unit PUnit.unit) :=
      ⟨PUnit.unit, s⟩
    have hEdge :
        Hyperedge.unary.{0, 0, 0} (uPt "nodes/alpha") (uPt "nodes/beta") =
        Hyperedge.unary (uPt (mapK PUnit.unit)) (uPt (mapK PUnit.unit)) :=
      PolyArrowMap.edge_eq (hetM PUnit.unit)
    obtain ⟨h1, h2⟩ := hyperedge_unary_inj hEdge
    have hd1 : "nodes/alpha" = mapK PUnit.unit := congrArg Sigma.snd h1
    have hd2 : "nodes/beta" = mapK PUnit.unit := congrArg Sigma.snd h2
    exact absurd (hd1.trans hd2.symm) (by decide)

def sessionCollisionRefutePro : SeqPro.{1} :=
  refuteGluePro
    (DescentCover.unflattened (nodeSessionAtlas collidingSessions) SessionDirCat)
    (functorTask (nodeSessionAtlas collidingSessions).toCat (codomainEnvelope SessionDirCat)
      (fun _ => True) (fun _ => True))
    rfl
    (fun i => sessionPatchFunctor (collidingSessions i))
    refute_session_dir_collision

/-- Canonical disjoint 2-node session witness (`nodes/alpha` on `thr_a`, `nodes/beta` on `thr_b`)
    sealed as a `DerivedFunctor` and transported across turn updates via `descentEarlyCutoff`. -/
def cleanTwoNodeSessionsV1 : Fin 2 → NodeSessionBinding
  | ⟨0, _⟩ => { threadId := "thr_alpha", nodeDir := "nodes/alpha", turnSeq := 0 }
  | ⟨1, _⟩ => { threadId := "thr_beta",  nodeDir := "nodes/beta",  turnSeq := 0 }

theorem cleanTwoNodeSessions_consistent :
    ∀ i₁ i₂ : Fin 2,
      (cleanTwoNodeSessionsV1 i₁).threadId = (cleanTwoNodeSessionsV1 i₂).threadId →
      (cleanTwoNodeSessionsV1 i₁).nodeDir = (cleanTwoNodeSessionsV1 i₂).nodeDir
  | ⟨0, _⟩, ⟨0, _⟩, _ => rfl
  | ⟨1, _⟩, ⟨1, _⟩, _ => rfl
  | ⟨0, _⟩, ⟨1, _⟩, h => by dsimp only [cleanTwoNodeSessionsV1] at h; exact absurd h (by decide)
  | ⟨1, _⟩, ⟨0, _⟩, h => by dsimp only [cleanTwoNodeSessionsV1] at h; exact absurd h (by decide)

def cleanTwoNodeSessionRecipe :
    DerivedFunctor (nodeSessionAtlas cleanTwoNodeSessionsV1).toCat (codomainEnvelope SessionDirCat) :=
  mkSessionAtlasDerived cleanTwoNodeSessionsV1 cleanTwoNodeSessions_consistent

/-- Cut-eliminated `LojitaKernel.Kernel` sequent witness for the Mechanism-1 `frameCutoffPlan` upgrade. -/
abbrev FrameRecipeTask : Task.{1} :=
  recipeTask compactCursorFrameCat compactCursorFrameCat (fun _ => True) (fun _ => True)

def frameInitSolvePro : SeqPro.{1} :=
  solvePro FrameRecipeTask ⟨frameLiftDerivedV1, trivial, trivial⟩

def frameCutoffTransportPro : SeqPro.{1} :=
  recipeTransportPro (E₁ := compactCursorFrameCat) (E₂ := compactCursorFrameCat)
    (E'₁ := compactCursorFrameCat) (E'₂ := compactCursorFrameCat)
    (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True)
    (fun d => ⟨frameLiftDerivedV2.eval.colorMap, .replace d.recipe frameLiftDerivedV2⟩)
    (fun _ h => h) (fun _ _ h => h)

theorem chassis_frame_cutoff_realized :
    ∃ f, Realizes (vcompProf frameInitSolvePro frameCutoffTransportPro)
      Boundary.empty (Boundary.unit FrameRecipeTask) f :=
  ⟨_, realizes_vcomp (realizes_seqPro _ _ _) (realizes_seqPro _ _ _)⟩

end LojitaSys.Chassis.ChassisRecipeProofs
