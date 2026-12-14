import LojitaKernel.Kernel
import LojitaKernel.EquipmentProofs
import LojitaKernel.Recipe

/-
# `LojitaKernel`（双机制 `Lift` / 任意阶叠 `Descent` + NixOS 配方逐层 `Transport`）端到端验证

1. **多层吹胀 `ColorTree` 上的机制 1（`.lift`）+ 机制 2（`.descent`）混合派生**；
2. **跨片重叠冲突的 Dialectica `: False` 反驳（`refuteGluePro` + `soundness`）**；
3. **顺着 `Recipe` 树的逐层 `TransportPlan`（含 `.keep`、`.liftCutoff` 截断与靶端/图册牵动）及 `evalChain` 切消**。
-/

namespace LojitaKernel.TestRecipe
open LojitaCtx.ColoredPolycategory LojitaKernel.Kernel LojitaKernel.EquipmentProofs LojitaKernel.Recipe

/- ## 1. 二层吹胀空间与机制 1（底层蓝图 `base` 提升为高层函子 `upperA ≠ upperB`） -/

abbrev natTree : ColorTree.{0, 0} := ColorTree.mono Nat _root_.id
abbrev natCat : ColoredPolycategory.{0, 0} natTree := ColoredPolycategory.ofType Nat PEmpty PEmpty.elim
def natMap (fn : Nat → Nat) : ColorMap natTree natTree := .color fn (fun n => .point n (fn n))
def natEndo (fn : Nat → Nat) : ColorFunctor (natMap fn) natCat natCat :=
  .color (fun n => .point n (fn n)) PEmpty.elim (fun a => PEmpty.elim a)

/-- 底蓝图 `baseB`：含 `false`（常规单点纤维）与 `true`（待吹胀奇点单点纤维）两个模式及一条自环。 -/
abbrev baseSub (b : Bool) : ColorTree.{0, 0} := ColorTree.mono PUnit (fun _ => b)
abbrev baseTree : ColorTree.{0, 0} := .color Bool baseSub
def baseB : ColoredPolycategory.{0, 0} baseTree :=
  .color (fun b => ColoredPolycategory.mono PUnit (fun _ => b) PEmpty PEmpty.elim) PUnit
    (fun _ => .lifted (Hyperedge.unary true true)
      (.mk PUnit (fun _ => .base (Hyperedge.unary ⟨PUnit.unit, PUnit.unit⟩ ⟨PUnit.unit, PUnit.unit⟩))))

/-- 奇点吹胀空间 `blownCat`：每个单点纤维被吹胀为 `Nat` 纤维，自环分裂为 `Bool` 标记的两条水平箭头。 -/
abbrev blownTree : ColorTree.{0, 0} := .color Bool (fun _ => natTree)
def blownCat : ColoredPolycategory.{0, 0} blownTree :=
  .color (fun _ => natCat) (PUnit × Bool)
    (fun _ => .lifted (Hyperedge.unary true true)
      (.mk Nat (fun n => .base (Hyperedge.unary ⟨PUnit.unit, n⟩ ⟨PUnit.unit, n⟩))))

/-- 吹胀坍缩投影 `projB : blownCat → baseB`（将吹胀出的 `Nat` 纤维投回底单点 `PUnit`）。 -/
def projCm : ColorMap blownTree baseTree :=
  .color _root_.id (fun b => .color (fun _ => PUnit.unit) (fun n => .point n b))

def projB : BundledColorFunctor blownCat baseB :=
  ⟨projCm, .color
    (fun b => .color (fun n => .point n b) PEmpty.elim (fun a => PEmpty.elim a))
    Prod.fst
    (fun _ => .lifted (inC₁ := fun _ => natTree) (inC₂ := baseSub)
      (outC₁ := fun _ => natTree) (outC₂ := baseSub) (f := _root_.id) (g := _root_.id)
      projCm.sub projCm.sub (Hyperedge.unary true true)
      (.mk (fun _ => PUnit.unit) (fun n => .base
        (fiberColorMap (f := _root_.id) projCm.sub (Boundary.unit true))
        (fiberColorMap (f := _root_.id) projCm.sub (Boundary.unit true))
        (Hyperedge.unary ⟨PUnit.unit, n⟩ ⟨PUnit.unit, n⟩))))⟩

def baseId : DerivedFunctor baseB baseB := DerivedFunctor.id baseB

def mkBlownFunctor (fn : Bool → Nat → Nat) (swapTag : Bool → Bool) : BundledColorFunctor blownCat blownCat :=
  let cm : ColorMap blownTree blownTree := .color _root_.id (fun b => natMap (fn b))
  ⟨cm, .color (fun b => natEndo (fn b)) (fun ⟨u, tag⟩ => ⟨u, swapTag tag⟩) (fun ⟨PUnit.unit, _⟩ =>
    .lifted (inC₁ := blownTree.subColor) (inC₂ := blownTree.subColor)
      (outC₁ := blownTree.subColor) (outC₂ := blownTree.subColor)
      (f := _root_.id) (g := _root_.id)
      cm.sub cm.sub (Hyperedge.unary true true)
      (.mk (fn true) (fun n => .base
        (fiberColorMap cm.sub (Boundary.unit true))
        (fiberColorMap cm.sub (Boundary.unit true))
        (Hyperedge.unary ⟨PUnit.unit, n⟩ ⟨PUnit.unit, n⟩))))⟩

/-- 同一底蓝图 `baseId` 上的两个不同高层提升函子 `upperA` 与 `upperB`（具有相同 `ColorMap`，在纤维内箭头映射上不同）。 -/
def upperA : BundledColorFunctor blownCat blownCat :=
  mkBlownFunctor (fun b n => if b then 2 * n else n + 1) _root_.id
def upperB : BundledColorFunctor blownCat blownCat :=
  mkBlownFunctor (fun b n => if b then 2 * n else n + 1) Bool.not

def liftComm : FunctorSquareCommutes upperA.functor baseId.eval.functor projB.functor projB.functor :=
  functorSquareOfColorMapEq _ _ _ _ rfl

def liftPatch0 : DerivedFunctor blownCat blownCat :=
  DerivedFunctor.ofLift projB projB baseId upperA liftComm

/- ## 2. 机制 2：两碎片二阶叠图册 `twoPatchAtlas`、正向下降黏合与负向重叠冲突反驳 -/

/-- 重叠箭头：碎片 `false` 与碎片 `true` 在吹胀奇点分支 `(b = true, n)` 上重合（代表同一输入同时出现在两碎片中）。 -/
def overlapProf : PolyProfunctor
    (fiberColor (fun (_ : Bool) => blownTree) (Boundary.unit false))
    (fiberColor (fun (_ : Bool) => blownTree) (Boundary.unit true)) :=
  .mk Nat (fun n =>
    .lifted (Hyperedge.unary ⟨PUnit.unit, true⟩ ⟨PUnit.unit, true⟩)
      (.mk PUnit (fun _ => .base (Hyperedge.unary ⟨PUnit.unit, n⟩ ⟨PUnit.unit, n⟩))))

def twoPatchAtlas : Atlas.{0, 0} Bool where
  sub     := fun _ => blownTree
  patch   := fun _ => blownCat
  Overlap := PUnit
  overlap := fun _ => .lifted (Hyperedge.unary false true) overlapProf

/-- 碎片 `true` 的局部情况函子：在常规区做 `n + 10`，但在重叠奇点区同样做 `2 * n`（与碎片 `false` 严格相容）。 -/
def atomPatch1 : DerivedFunctor blownCat blownCat :=
  DerivedFunctor.ofAtom (mkBlownFunctor (fun b n => if b then 2 * n else n + 10) _root_.id)

def patchesGood : (i : Bool) → DerivedFunctor (twoPatchAtlas.patch i) blownCat
  | false => liftPatch0
  | true  => atomPatch1

def compatGood : StackCompat twoPatchAtlas blownCat (companion (ColorMap.id blownTree))
    (fun i => (patchesGood i).eval) := fun _ =>
  let cmAll : ColorMap (.color Bool twoPatchAtlas.sub) (.color PUnit (fun _ => blownTree)) :=
    .color (fun _ => PUnit.unit) (fun i => (patchesGood i).eval.colorMap)
  let fcFalse := fiberColorMap cmAll.sub (Boundary.unit false)
  let fcTrue  := fiberColorMap cmAll.sub (Boundary.unit true)
  .lifted (inC₁ := twoPatchAtlas.sub) (inC₂ := fun _ => blownTree)
    (outC₁ := twoPatchAtlas.sub) (outC₂ := fun _ => blownTree)
    (f := fun _ => PUnit.unit) (g := fun _ => PUnit.unit) cmAll.sub cmAll.sub
    (Hyperedge.unary false true)
    (.mk (fun _ => true) (fun n =>
      .lifted fcFalse fcTrue
        (Hyperedge.unary ⟨PUnit.unit, true⟩ ⟨PUnit.unit, true⟩)
        (.mk (fun _ => 2 * n) (fun _ => by exact .baseOfEq _ _ rfl))))

/-- 混合配方（外层 `.descent` 黏合内层 `.lift` 与 `.atom`）成功下降为总体嵌套保色复函子，并验证 `unglue_glue`。 -/
def globalDerived : DerivedFunctor twoPatchAtlas.toCat (codomainEnvelope blownCat) :=
  DerivedFunctor.ofDescent twoPatchAtlas _ (DescentCover.unflattened twoPatchAtlas blownCat) patchesGood compatGood

theorem unglue_roundtrip :
    (unglueFunctor twoPatchAtlas blownCat _ globalDerived.eval).patches false = upperA := rfl

/-- 负向测试：碎片 `true` 若将重叠奇点 `(true, 1)` 映射为 `3`（而碎片 `false` 映射为 `2`），则任意阶叠相容空间为空（`→ False`），
    触发 `refuteGluePro` 相继式反驳与 `soundness` 一致性门禁。 -/
def badPatch1 : BundledColorFunctor blownCat blownCat :=
  mkBlownFunctor (fun b n => if b then 2 * n + 1 else n + 10) _root_.id

def fsBad : (i : Bool) → BundledColorFunctor (twoPatchAtlas.patch i) blownCat
  | false => upperA
  | true  => badPatch1

theorem overlap_conflict_refute :
    StackCompat twoPatchAtlas blownCat (companion (ColorMap.id blownTree)) fsBad → False := by
  intro compat
  cases unliftArrowMap (compat PUnit.unit) rfl rfl with
  | mk mapK hetM =>
    have inner := hetM 1
    have hEdge1 : Hyperedge.unary.{0, 0, 0} (uIn true) (uIn true) = Hyperedge.unary (uIn (mapK 1)) (uIn (mapK 1)) :=
      PolyArrowMap.edge_eq inner
    have hK : true = mapK 1 := congrArg Sigma.snd (hyperedge_unary_inj hEdge1).1
    rw [← hK] at inner
    cases unliftArrowMap inner rfl rfl with
    | mk mapN hetN =>
      have hEdge2 : Hyperedge.unary.{0, 0, 0} (uIn (2 : Nat)) (uIn (3 : Nat)) =
          Hyperedge.unary (uIn (mapN PUnit.unit)) (uIn (mapN PUnit.unit)) :=
        PolyArrowMap.edge_eq (hetN PUnit.unit)
      obtain ⟨h1, h2⟩ := hyperedge_unary_inj hEdge2
      have hIn : (2 : Nat) = mapN PUnit.unit := congrArg Sigma.snd h1
      have hOut : (3 : Nat) = mapN PUnit.unit := congrArg Sigma.snd h2
      exact absurd (hIn.trans hOut.symm) (by decide)

def badGlueRefuteSeq : SeqPro.{1} :=
  refuteGluePro (DescentCover.unflattened twoPatchAtlas blownCat)
    (functorTask twoPatchAtlas.toCat (codomainEnvelope blownCat) (fun _ => True) (fun _ => True))
    rfl fsBad overlap_conflict_refute

/- ## 3. 顺着 `Recipe` 树的跨层 `TransportPlan`（Early Cutoff + 靶端演化）与 `evalChain` 切消 -/

def scaleTarget : DerivedFunctor blownCat blownCat :=
  DerivedFunctor.ofAtom (mkBlownFunctor (fun _ n => 3 * n) _root_.id)

/-- 第一步跨层 `TransportPlan`：
    - 碎片 `false`（`.lift` 子树）触发 `.liftCutoff`（`upperA ⇝ upperB`，底蓝图 `baseId` 零重算复用）；
    - 碎片 `true`（`.atom` 子树）触发 `.keep`（$O(1)$ Early Cutoff）；
    - 外层 `.descent` 自动复用原二阶叠胶水 `compatGood`！ -/
def planCutoff :
    TransportPlan globalDerived.recipe
      twoPatchAtlas.toCat (codomainEnvelope blownCat) globalDerived.eval.colorMap :=
  .descent compatGood (AtlasMorphism.id twoPatchAtlas) (.id blownCat) (ProEquiv.refl _).toFun
    (DescentCover.unflattened twoPatchAtlas blownCat)
    (cmPatches' := fun i => (patchesGood i).eval.colorMap)
    (fun i => match i with
      | false => .liftCutoff (p₁ := projB) (p₂ := projB) (upper := upperA) baseId.recipe liftComm upperB rfl
      | true  => .keep atomPatch1.recipe)
    (fun i => ((ColorMap.id_comp _).trans (ColorMap.comp_id _)).symm)
    globalDerived.eval.colorMap
    (fun _ hd => congrArg (ColorMap.color _) (funext hd))

def afterCutoff : DerivedFunctor twoPatchAtlas.toCat (codomainEnvelope blownCat) :=
  planCutoff.apply

/-- 第二步靶端搬运 + 相继式切消验证（`∅ ⊢ [task₀] ⊙ [task₀] ⊢ [task₁]` 切消为闭合解）。 -/
def transportedTarget : DerivedFunctor twoPatchAtlas.toCat (codomainEnvelope blownCat) :=
  transportDescentTargetStrict twoPatchAtlas scaleTarget
    (DescentCover.unflattened twoPatchAtlas blownCat) patchesGood compatGood

abbrev RTask := recipeTask twoPatchAtlas.toCat (codomainEnvelope blownCat) (fun _ => True) (fun _ => True)

def solveStep0 : SeqPro.{1} := solvePro RTask ⟨globalDerived, trivial, trivial⟩

def transportStep1 : SeqPro.{1} :=
  recipeTransportPro (E₁ := twoPatchAtlas.toCat) (E₂ := codomainEnvelope blownCat)
    (E'₁ := twoPatchAtlas.toCat) (E'₂ := codomainEnvelope blownCat)
    (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True)
    (fun d => ⟨d.eval.colorMap, .keep d.recipe⟩)
    (fun _ h => h) (fun _ _ h => h)

theorem cut_eliminated_recipe_chain :
    ∃ f, Realizes (vcompProf solveStep0 transportStep1) Boundary.empty (Boundary.unit RTask) f :=
  ⟨_, realizes_vcomp (realizes_seqPro _ _ _) (realizes_seqPro _ _ _)⟩

end LojitaKernel.TestRecipe
