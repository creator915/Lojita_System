import LojitaKernel.Kernel
import LojitaKernel.EquipmentProofs

/-
# NixOS 式双机制函子组装配方与逐层搬运代数（`LojitaKernel.Recipe`）

1. **双机制派生配方 `Recipe` 与 `DerivedFunctor`**：
   将嵌套保色复函子表达为由 `.atom`、`.comp`、机制 1 `.lift`（底层蓝图提升）与机制 2 `.descent`
   （局部情况经任意阶自适应 `ColorTree` 叠相容性下降）正交组合的声明式派生树。
2. **顺着配方的单层搬运与 Early Cutoff**：
   - 机制 1 纵向：`liftEarlyCutoff`（底蓝图零重算复用）、`transportLift`（底与高层同步牵动）；
   - 机制 2 横向：`AtlasMorphism`、`transportDescent`（统一源端加细、靶端演化与片内重派生），
     特化导出 `descentEarlyCutoff`、`transportDescentTarget` / `Strict`、`transportDescentAtlas`。
3. **跨层递归搬运树 `TransportPlan`**：
   顺着任意深度嵌套的 `Recipe` 树逐层递归执行搬运与 `.keep` / `.liftCutoff` 截断，并桥接为 `Kernel.SeqPro`。
-/

namespace LojitaKernel.Recipe
open LojitaCtx.ColoredPolycategory LojitaKernel.Kernel LojitaKernel.EquipmentProofs

/- ## 1. NixOS 式双机制函子组装配方 `Recipe` 与 `DerivedFunctor` -/

/-- NixOS 式双机制函子配方（按派生出的嵌套保色复函子索引，`.lift` 与 `.descent` 可任意深度正交互嵌）：
    - `atom`：原子叶函子；
    - `comp`：前后流水线复合；
    - `lift`：机制 1 —— 先派生底层蓝图函子 `base`，再提升为高层函子 `upper`；
    - `descent`：机制 2 —— 先派生各具体情况子配方 `patches i`，再经任意阶叠相容性 `compat` 下降至总体函子。 -/
inductive Recipe.{u, w} :
    {c₁ c₂ : ColorTree.{u, w}} →
    {E₁ : ColoredPolycategory.{u, w} c₁} → {E₂ : ColoredPolycategory.{u, w} c₂} →
    BundledColorFunctor E₁ E₂ → Type (max (u + 1) (w + 1)) where
  | atom {c₁ c₂ : ColorTree.{u, w}}
      {E₁ : ColoredPolycategory.{u, w} c₁} {E₂ : ColoredPolycategory.{u, w} c₂}
      (f : BundledColorFunctor E₁ E₂) : Recipe f
  | comp {c₁ c₂ c₃ : ColorTree.{u, w}}
      {E₁ : ColoredPolycategory.{u, w} c₁} {E₂ : ColoredPolycategory.{u, w} c₂} {E₃ : ColoredPolycategory.{u, w} c₃}
      {f₂ : BundledColorFunctor E₂ E₃} {f₁ : BundledColorFunctor E₁ E₂}
      (r₂ : Recipe f₂) (r₁ : Recipe f₁) : Recipe (f₂.comp f₁)
  | lift {cE₁ cE₂ cB₁ cB₂ : ColorTree.{u, w}}
      {E₁ : ColoredPolycategory.{u, w} cE₁} {E₂ : ColoredPolycategory.{u, w} cE₂}
      {B₁ : ColoredPolycategory.{u, w} cB₁} {B₂ : ColoredPolycategory.{u, w} cB₂}
      {fBase : BundledColorFunctor B₁ B₂}
      (p₁ : BundledColorFunctor E₁ B₁) (p₂ : BundledColorFunctor E₂ B₂)
      (base : Recipe fBase) (upper : BundledColorFunctor E₁ E₂)
      (comm : FunctorSquareCommutes upper.functor fBase.functor p₁.functor p₂.functor) : Recipe upper
  | descent {I : Type w} {cD cE cDOut : ColorTree.{u, w}}
      {D : ColoredPolycategory.{u, w} cD}
      {E : ColoredPolycategory.{u, w} cE} {DOut : ColoredPolycategory.{u, w} cDOut}
      (A : Atlas.{u, w} I) (coh : Proarrow.{u, w} cD cD) (cover : DescentCover A D coh E DOut)
      {fs : (i : I) → BundledColorFunctor (A.patch i) D}
      (patches : (i : I) → Recipe (fs i)) (compat : StackCompat A D coh fs) :
      Recipe (cover.descend ⟨fs, compat⟩)

/-- 携带完整构建配方谱系的派生函子。 -/
structure DerivedFunctor.{u, w} {c₁ c₂ : ColorTree.{u, w}}
    (E₁ : ColoredPolycategory.{u, w} c₁) (E₂ : ColoredPolycategory.{u, w} c₂) :
    Type (max (u + 1) (w + 1)) where
  eval   : BundledColorFunctor E₁ E₂
  recipe : Recipe eval

def DerivedFunctor.ofAtom.{u, w} {c₁ c₂ : ColorTree.{u, w}}
    {E₁ : ColoredPolycategory.{u, w} c₁} {E₂ : ColoredPolycategory.{u, w} c₂}
    (f : BundledColorFunctor E₁ E₂) : DerivedFunctor E₁ E₂ :=
  ⟨f, .atom f⟩

def DerivedFunctor.id.{u, w} {c : ColorTree.{u, w}}
    (E : ColoredPolycategory.{u, w} c) : DerivedFunctor E E :=
  DerivedFunctor.ofAtom (.id E)

def DerivedFunctor.comp.{u, w} {c₁ c₂ c₃ : ColorTree.{u, w}}
    {E₁ : ColoredPolycategory.{u, w} c₁} {E₂ : ColoredPolycategory.{u, w} c₂} {E₃ : ColoredPolycategory.{u, w} c₃}
    (d₂ : DerivedFunctor E₂ E₃) (d₁ : DerivedFunctor E₁ E₂) : DerivedFunctor E₁ E₃ :=
  ⟨d₂.eval.comp d₁.eval, .comp d₂.recipe d₁.recipe⟩

def DerivedFunctor.ofLift.{u, w} {cE₁ cE₂ cB₁ cB₂ : ColorTree.{u, w}}
    {E₁ : ColoredPolycategory.{u, w} cE₁} {E₂ : ColoredPolycategory.{u, w} cE₂}
    {B₁ : ColoredPolycategory.{u, w} cB₁} {B₂ : ColoredPolycategory.{u, w} cB₂}
    (p₁ : BundledColorFunctor E₁ B₁) (p₂ : BundledColorFunctor E₂ B₂)
    (base : DerivedFunctor B₁ B₂) (upper : BundledColorFunctor E₁ E₂)
    (comm : FunctorSquareCommutes upper.functor base.eval.functor p₁.functor p₂.functor) :
    DerivedFunctor E₁ E₂ :=
  ⟨upper, .lift p₁ p₂ base.recipe upper comm⟩

def DerivedFunctor.ofDescent.{u, w} {I : Type w} {cD cE cDOut : ColorTree.{u, w}}
    {D : ColoredPolycategory.{u, w} cD}
    {E : ColoredPolycategory.{u, w} cE} {DOut : ColoredPolycategory.{u, w} cDOut}
    (A : Atlas.{u, w} I) (coh : Proarrow.{u, w} cD cD) (cover : DescentCover A D coh E DOut)
    (patches : (i : I) → DerivedFunctor (A.patch i) D)
    (compat : StackCompat A D coh (fun i => (patches i).eval)) : DerivedFunctor E DOut :=
  ⟨cover.descend ⟨fun i => (patches i).eval, compat⟩, .descent A coh cover (fun i => (patches i).recipe) compat⟩

def DerivedFunctor.toSol.{u, w} {c₁ c₂ : ColorTree.{u, w}}
    {E₁ : ColoredPolycategory.{u, w} c₁} {E₂ : ColoredPolycategory.{u, w} c₂}
    (d : DerivedFunctor E₁ E₂) {Adm Spec : BundledColorFunctor E₁ E₂ → Prop}
    (hAdm : Adm d.eval) (hSpec : Spec d.eval) : Sol (functorTask E₁ E₂ Adm Spec) :=
  ⟨d.eval, hAdm, hSpec⟩

/- ## 2. 机制 1 与机制 2 的单层搬运（`Transport`）与边界截断（Early Cutoff） -/

/-- **机制 1 纵向截断（`liftEarlyCutoff`）**：高层在纤维内重构且投影 `p₂ ∘ upper'` 颜色不变时，底层配方 `base` 零重算复用。 -/
def liftEarlyCutoff.{u, w} {cE₁ cE₂ cB₁ cB₂ : ColorTree.{u, w}}
    {E₁ : ColoredPolycategory.{u, w} cE₁} {E₂ : ColoredPolycategory.{u, w} cE₂}
    {B₁ : ColoredPolycategory.{u, w} cB₁} {B₂ : ColoredPolycategory.{u, w} cB₂}
    (p₁ : BundledColorFunctor E₁ B₁) (p₂ : BundledColorFunctor E₂ B₂)
    (base : DerivedFunctor B₁ B₂) {upper : BundledColorFunctor E₁ E₂}
    (comm : FunctorSquareCommutes upper.functor base.eval.functor p₁.functor p₂.functor)
    (upper' : BundledColorFunctor E₁ E₂)
    (hProj : p₂.colorMap.comp upper'.colorMap = p₂.colorMap.comp upper.colorMap) :
    DerivedFunctor E₁ E₂ :=
  DerivedFunctor.ofLift p₁ p₂ base upper'
    (functorSquareOfColorMapEq _ _ _ _ (hProj.trans (colorMapEqOfFunctorSquare comm)))

/-- **机制 1 纵向牵动搬运（`transportLift`）**：底层配方递归搬运为 `base'` 后，高层沿保投影适配器 `(ε₁, ε₂)` 同步牵动。 -/
def transportLift.{u, w} {cE₁ cE₂ cB₁ cB₂ cE'₁ cE'₂ cB'₁ cB'₂ : ColorTree.{u, w}}
    {E₁ : ColoredPolycategory.{u, w} cE₁} {E₂ : ColoredPolycategory.{u, w} cE₂}
    {B₁ : ColoredPolycategory.{u, w} cB₁} {B₂ : ColoredPolycategory.{u, w} cB₂}
    {E'₁ : ColoredPolycategory.{u, w} cE'₁} {E'₂ : ColoredPolycategory.{u, w} cE'₂}
    {B'₁ : ColoredPolycategory.{u, w} cB'₁} {B'₂ : ColoredPolycategory.{u, w} cB'₂}
    {p₁ : BundledColorFunctor E₁ B₁} {p₂ : BundledColorFunctor E₂ B₂}
    (p'₁ : BundledColorFunctor E'₁ B'₁) (p'₂ : BundledColorFunctor E'₂ B'₂)
    {base : DerivedFunctor B₁ B₂} {upper : BundledColorFunctor E₁ E₂}
    (comm : FunctorSquareCommutes upper.functor base.eval.functor p₁.functor p₂.functor)
    (β₁ : BundledColorFunctor B'₁ B₁) (β₂ : BundledColorFunctor B₂ B'₂)
    (base' : DerivedFunctor B'₁ B'₂)
    (hBase : base'.eval.colorMap = (β₂.comp (base.eval.comp β₁)).colorMap)
    (ε₁ : BundledColorFunctor E'₁ E₁) (ε₂ : BundledColorFunctor E₂ E'₂)
    (sq₁ : FunctorSquareCommutes ε₁.functor β₁.functor p'₁.functor p₁.functor)
    (sq₂ : FunctorSquareCommutes ε₂.functor β₂.functor p₂.functor p'₂.functor) :
    DerivedFunctor E'₁ E'₂ :=
  have sqMid := square_hpaste (square_hpaste sq₁ comm) sq₂
  DerivedFunctor.ofLift p'₁ p'₂ base' (ε₂.comp (upper.comp ε₁))
    (functorSquareOfColorMapEq _ _ _ _
      ((colorMapEqOfFunctorSquare sqMid).trans (congrArg (·.comp p'₁.colorMap) hBase.symm)))

/-- 图册态射（覆盖加细 / 奇点再分片 / 局部域适配 / 未变片 `Keep` / 废弃片 `Drop`）。 -/
structure AtlasMorphism.{u, w} {I' I : Type w} (A' : Atlas.{u, w} I') (A : Atlas.{u, w} I) :
    Type (max (u + 1) (w + 1)) where
  mapIdx     : I' → I
  patchPre   : (i' : I') → DerivedFunctor (A'.patch i') (A.patch (mapIdx i'))
  mapOverlap : A'.Overlap → A.Overlap
  overlapMap : (a' : A'.Overlap) →
    PolyArrowMap (f := mapIdx) (g := mapIdx)
      (fun i' => (patchPre i').eval.colorMap) (fun i' => (patchPre i').eval.colorMap)
      (A'.overlap a') (A.overlap (mapOverlap a'))

def AtlasMorphism.id.{u, w} {I : Type w} (A : Atlas.{u, w} I) : AtlasMorphism A A :=
  ⟨_root_.id, fun i => DerivedFunctor.id (A.patch i), _root_.id, fun a => PolyArrowMap.id (A.overlap a)⟩

def AtlasMorphism.toFunctor.{u, w} {I' I : Type w} {A' : Atlas.{u, w} I'} {A : Atlas.{u, w} I}
    (M : AtlasMorphism A' A) : BundledColorFunctor A'.toCat A.toCat :=
  ⟨.color M.mapIdx (fun i' => (M.patchPre i').eval.colorMap),
   .color (fun i' => (M.patchPre i').eval.functor) M.mapOverlap M.overlapMap⟩

/-- 双侧任意阶叠相容性搬运：同时沿源端图册态射 `M` 拉回、沿靶端演化 `H` 推前，并对齐任意片内重派生后的 `fs'`。 -/
def transportStackCompat.{u, w} {I' I : Type w} {cD cD' : ColorTree.{u, w}}
    {A' : Atlas.{u, w} I'} {A : Atlas.{u, w} I}
    {D : ColoredPolycategory.{u, w} cD} {D' : ColoredPolycategory.{u, w} cD'}
    {coh : Proarrow.{u, w} cD cD} {coh' : Proarrow.{u, w} cD' cD'}
    (M : AtlasMorphism A' A) (H : BundledColorFunctor D D')
    (hCoh : PolyProfunctorMap H.colorMap.sub H.colorMap.sub coh coh')
    {fs : (i : I) → BundledColorFunctor (A.patch i) D} (compat : StackCompat A D coh fs)
    {fs' : (i' : I') → BundledColorFunctor (A'.patch i') D'}
    (hCm : ∀ i', (fs' i').colorMap = H.colorMap.comp ((fs (M.mapIdx i')).colorMap.comp (M.patchPre i').eval.colorMap)) :
    StackCompat A' D' coh' fs' :=
  let envMap : PolyArrowMap (f := _root_.id) (g := _root_.id)
      (fun _ : PUnit.{w + 1} => H.colorMap) (fun _ : PUnit.{w + 1} => H.colorMap)
      (envelopeArrow coh) (envelopeArrow coh') :=
    .lifted (inC₁ := fun _ => cD) (inC₂ := fun _ => cD')
      (outC₁ := fun _ => cD) (outC₂ := fun _ => cD')
      (f := _root_.id) (g := _root_.id)
      (fun _ : PUnit.{w + 1} => H.colorMap) (fun _ : PUnit.{w + 1} => H.colorMap)
      (Hyperedge.unary PUnit.unit PUnit.unit)
      (unitPushProfMap hCoh)
  let raw : StackCompatOn A' coh'
      (fun i' => H.colorMap.comp ((fs (M.mapIdx i')).colorMap.comp (M.patchPre i').eval.colorMap)) :=
    fun a' => envMap.comp ((compat (M.mapOverlap a')).comp (M.overlapMap a'))
  show StackCompatOn A' coh' (fun i' => (fs' i').colorMap) from (funext hCm).symm ▸ raw

/-- **机制 2 通用下降搬运（`transportDescent`）**：
    支持各局部碎片先在各自子配方内递归完成搬运（如片内 `.lift` 牵动或嵌套 `.descent` 搬运）得到 `patches'`，
    只要颜色骨架对齐 `H ∘ fs ∘ M.patchPre`，即自动合成新图册与新靶上的任意阶叠相容见证并下降为新总体派生函子。 -/
def transportDescent.{u, w} {I' I : Type w} {cD cD' cE' cDOut' : ColorTree.{u, w}}
    {A' : Atlas.{u, w} I'} {A : Atlas.{u, w} I}
    {D : ColoredPolycategory.{u, w} cD} {D' : ColoredPolycategory.{u, w} cD'}
    {coh : Proarrow.{u, w} cD cD} {coh' : Proarrow.{u, w} cD' cD'}
    {E' : ColoredPolycategory.{u, w} cE'} {DOut' : ColoredPolycategory.{u, w} cDOut'}
    (M : AtlasMorphism A' A) (H : BundledColorFunctor D D')
    (hCoh : PolyProfunctorMap H.colorMap.sub H.colorMap.sub coh coh')
    (cover' : DescentCover A' D' coh' E' DOut')
    (patches : (i : I) → DerivedFunctor (A.patch i) D)
    (compat : StackCompat A D coh (fun i => (patches i).eval))
    (patches' : (i' : I') → DerivedFunctor (A'.patch i') D')
    (hPatches : ∀ i', (patches' i').eval.colorMap =
      H.colorMap.comp (((patches (M.mapIdx i')).eval.colorMap).comp (M.patchPre i').eval.colorMap)) :
    DerivedFunctor E' DOut' :=
  DerivedFunctor.ofDescent A' coh' cover' patches'
    (transportStackCompat M H hCoh compat hPatches)

/-- **机制 2 横向截断（`descentEarlyCutoff`）**：片内重派生不改各片 `ColorMap` 时，跨片叠胶水 `compat` 零重证直接复用。 -/
def descentEarlyCutoff.{u, w} {I : Type w} {cD cE cDOut : ColorTree.{u, w}}
    {D : ColoredPolycategory.{u, w} cD}
    {E : ColoredPolycategory.{u, w} cE} {DOut : ColoredPolycategory.{u, w} cDOut}
    (A : Atlas.{u, w} I) (coh : Proarrow.{u, w} cD cD) (cover : DescentCover A D coh E DOut)
    (patches patches' : (i : I) → DerivedFunctor (A.patch i) D)
    (compat : StackCompat A D coh (fun i => (patches i).eval))
    (hCm : ∀ i, (patches' i).eval.colorMap = (patches i).eval.colorMap) : DerivedFunctor E DOut :=
  DerivedFunctor.ofDescent A coh cover patches'
    (show StackCompatOn A coh (fun i => (patches' i).eval.colorMap) from (funext hCm).symm ▸ compat)

/-- **机制 2 靶端牵动搬运（`transportDescentTarget`）**：靶范畴沿 `H : DerivedFunctor D D'` 演化时自动分发并搬运叠胶水。 -/
def transportDescentTarget.{u, w} {I : Type w} {cD cD' cE cDOut : ColorTree.{u, w}}
    {D : ColoredPolycategory.{u, w} cD} {D' : ColoredPolycategory.{u, w} cD'}
    {E : ColoredPolycategory.{u, w} cE} {DOut : ColoredPolycategory.{u, w} cDOut}
    (A : Atlas.{u, w} I) {coh : Proarrow.{u, w} cD cD} {coh' : Proarrow.{u, w} cD' cD'}
    (H : DerivedFunctor D D') (hCoh : PolyProfunctorMap H.eval.colorMap.sub H.eval.colorMap.sub coh coh')
    (cover' : DescentCover A D' coh' E DOut)
    (patches : (i : I) → DerivedFunctor (A.patch i) D)
    (compat : StackCompat A D coh (fun i => (patches i).eval)) : DerivedFunctor E DOut :=
  transportDescent (AtlasMorphism.id A) H.eval hCoh cover' patches compat
    (fun i => H.comp (patches i))
    (fun i => congrArg (H.eval.colorMap.comp ·) (ColorMap.comp_id _).symm)

def transportDescentTargetStrict.{u, w} {I : Type w} {cD cD' cE cDOut : ColorTree.{u, w}}
    {D : ColoredPolycategory.{u, w} cD} {D' : ColoredPolycategory.{u, w} cD'}
    {E : ColoredPolycategory.{u, w} cE} {DOut : ColoredPolycategory.{u, w} cDOut}
    (A : Atlas.{u, w} I) (H : DerivedFunctor D D')
    (cover' : DescentCover A D' (companion (ColorMap.id cD')) E DOut)
    (patches : (i : I) → DerivedFunctor (A.patch i) D)
    (compat : StackCompat A D (companion (ColorMap.id cD)) (fun i => (patches i).eval)) :
    DerivedFunctor E DOut :=
  transportDescentTarget A H (companionIdMap H.eval.colorMap) cover' patches compat

/-- **机制 2 源端图册牵动搬运（`transportDescentAtlas`）**：沿 `M : AtlasMorphism A' A` 拉回局部配方与叠胶水。 -/
def transportDescentAtlas.{u, w} {I' I : Type w} {cD cE' cDOut : ColorTree.{u, w}}
    {A' : Atlas.{u, w} I'} {A : Atlas.{u, w} I}
    {D : ColoredPolycategory.{u, w} cD} {coh : Proarrow.{u, w} cD cD}
    {E' : ColoredPolycategory.{u, w} cE'} {DOut : ColoredPolycategory.{u, w} cDOut}
    (M : AtlasMorphism A' A) (cover' : DescentCover A' D coh E' DOut)
    (patches : (i : I) → DerivedFunctor (A.patch i) D)
    (compat : StackCompat A D coh (fun i => (patches i).eval)) : DerivedFunctor E' DOut :=
  have idCoh : PolyProfunctorMap (ColorMap.id cD).sub (ColorMap.id cD).sub coh coh :=
    (ProEquiv.refl coh).toFun
  transportDescent M (.id D) idCoh cover' patches compat
    (fun i' => (patches (M.mapIdx i')).comp (M.patchPre i'))
    (fun _ => (ColorMap.id_comp _).symm)

/- ## 3. 顺着 NixOS 式配方树逐层递归搬运（`TransportPlan`）与相继式桥接 -/

/-- 顺着任意深度嵌套 `Recipe` 树逐层递归搬运的声明式计划（在任意深度均支持 `.keep` / `.liftCutoff` Early Cutoff）：
    类型索引静态锁定搬运后的颜色映射 `cm'`，从而使嵌套 `.lift` 与 `.descent` 的跨层牵动零互递归一步闭合。 -/
inductive TransportPlan.{u, w} :
    {c₁ c₂ : ColorTree.{u, w}} →
    {E₁ : ColoredPolycategory.{u, w} c₁} → {E₂ : ColoredPolycategory.{u, w} c₂} →
    {f : BundledColorFunctor E₁ E₂} → Recipe f →
    {c'₁ c'₂ : ColorTree.{u, w}} →
    (E'₁ : ColoredPolycategory.{u, w} c'₁) → (E'₂ : ColoredPolycategory.{u, w} c'₂) →
    ColorMap c'₁ c'₂ → Type (max (u + 1) (w + 1)) where
  | keep {c₁ c₂ : ColorTree.{u, w}}
      {E₁ : ColoredPolycategory.{u, w} c₁} {E₂ : ColoredPolycategory.{u, w} c₂}
      {f : BundledColorFunctor E₁ E₂} (r : Recipe f) :
      TransportPlan r E₁ E₂ f.colorMap
  | replace {c₁ c₂ c'₁ c'₂ : ColorTree.{u, w}}
      {E₁ : ColoredPolycategory.{u, w} c₁} {E₂ : ColoredPolycategory.{u, w} c₂}
      {E'₁ : ColoredPolycategory.{u, w} c'₁} {E'₂ : ColoredPolycategory.{u, w} c'₂}
      {f : BundledColorFunctor E₁ E₂} (r : Recipe f) (d' : DerivedFunctor E'₁ E'₂) :
      TransportPlan r E'₁ E'₂ d'.eval.colorMap
  | comp {c₁ c₂ c₃ c'₁ c'₂ c'₃ : ColorTree.{u, w}}
      {E₁ : ColoredPolycategory.{u, w} c₁} {E₂ : ColoredPolycategory.{u, w} c₂} {E₃ : ColoredPolycategory.{u, w} c₃}
      {E'₁ : ColoredPolycategory.{u, w} c'₁} {E'₂ : ColoredPolycategory.{u, w} c'₂} {E'₃ : ColoredPolycategory.{u, w} c'₃}
      {f₂ : BundledColorFunctor E₂ E₃} {f₁ : BundledColorFunctor E₁ E₂}
      {r₂ : Recipe f₂} {r₁ : Recipe f₁} {cm'₂ : ColorMap c'₂ c'₃} {cm'₁ : ColorMap c'₁ c'₂}
      (plan₂ : TransportPlan r₂ E'₂ E'₃ cm'₂) (plan₁ : TransportPlan r₁ E'₁ E'₂ cm'₁) :
      TransportPlan (.comp r₂ r₁) E'₁ E'₃ (cm'₂.comp cm'₁)
  | liftCutoff {cE₁ cE₂ cB₁ cB₂ : ColorTree.{u, w}}
      {E₁ : ColoredPolycategory.{u, w} cE₁} {E₂ : ColoredPolycategory.{u, w} cE₂}
      {B₁ : ColoredPolycategory.{u, w} cB₁} {B₂ : ColoredPolycategory.{u, w} cB₂}
      {p₁ : BundledColorFunctor E₁ B₁} {p₂ : BundledColorFunctor E₂ B₂}
      {fBase : BundledColorFunctor B₁ B₂} (base : Recipe fBase) {upper : BundledColorFunctor E₁ E₂}
      (comm : FunctorSquareCommutes upper.functor fBase.functor p₁.functor p₂.functor)
      (upper' : BundledColorFunctor E₁ E₂)
      (hProj : p₂.colorMap.comp upper'.colorMap = p₂.colorMap.comp upper.colorMap) :
      TransportPlan (.lift p₁ p₂ base upper comm) E₁ E₂ upper'.colorMap
  | lift {cE₁ cE₂ cB₁ cB₂ cE'₁ cE'₂ cB'₁ cB'₂ : ColorTree.{u, w}}
      {E₁ : ColoredPolycategory.{u, w} cE₁} {E₂ : ColoredPolycategory.{u, w} cE₂}
      {B₁ : ColoredPolycategory.{u, w} cB₁} {B₂ : ColoredPolycategory.{u, w} cB₂}
      {E'₁ : ColoredPolycategory.{u, w} cE'₁} {E'₂ : ColoredPolycategory.{u, w} cE'₂}
      {B'₁ : ColoredPolycategory.{u, w} cB'₁} {B'₂ : ColoredPolycategory.{u, w} cB'₂}
      {p₁ : BundledColorFunctor E₁ B₁} {p₂ : BundledColorFunctor E₂ B₂}
      (p'₁ : BundledColorFunctor E'₁ B'₁) (p'₂ : BundledColorFunctor E'₂ B'₂)
      {fBase : BundledColorFunctor B₁ B₂} {base : Recipe fBase} {upper : BundledColorFunctor E₁ E₂}
      (comm : FunctorSquareCommutes upper.functor fBase.functor p₁.functor p₂.functor)
      (β₁ : BundledColorFunctor B'₁ B₁) (β₂ : BundledColorFunctor B₂ B'₂)
      {cmBase' : ColorMap cB'₁ cB'₂} (planBase : TransportPlan base B'₁ B'₂ cmBase')
      (hBase : cmBase' = (β₂.comp (fBase.comp β₁)).colorMap)
      (ε₁ : BundledColorFunctor E'₁ E₁) (ε₂ : BundledColorFunctor E₂ E'₂)
      (sq₁ : FunctorSquareCommutes ε₁.functor β₁.functor p'₁.functor p₁.functor)
      (sq₂ : FunctorSquareCommutes ε₂.functor β₂.functor p₂.functor p'₂.functor) :
      TransportPlan (.lift p₁ p₂ base upper comm) E'₁ E'₂ (ε₂.comp (upper.comp ε₁)).colorMap
  | descent {I' I : Type w} {cD cD' cE cDOut cE' cDOut' : ColorTree.{u, w}}
      {A' : Atlas.{u, w} I'} {A : Atlas.{u, w} I}
      {D : ColoredPolycategory.{u, w} cD} {D' : ColoredPolycategory.{u, w} cD'}
      {coh : Proarrow.{u, w} cD cD} {coh' : Proarrow.{u, w} cD' cD'}
      {E : ColoredPolycategory.{u, w} cE} {DOut : ColoredPolycategory.{u, w} cDOut}
      {E' : ColoredPolycategory.{u, w} cE'} {DOut' : ColoredPolycategory.{u, w} cDOut'}
      {cover : DescentCover A D coh E DOut}
      {fs : (i : I) → BundledColorFunctor (A.patch i) D}
      {patches : (i : I) → Recipe (fs i)} (compat : StackCompat A D coh fs)
      (M : AtlasMorphism A' A) (H : BundledColorFunctor D D')
      (hCoh : PolyProfunctorMap H.colorMap.sub H.colorMap.sub coh coh')
      (cover' : DescentCover A' D' coh' E' DOut')
      {cmPatches' : (i' : I') → ColorMap (A'.sub i') cD'}
      (planPatches : (i' : I') → TransportPlan (patches (M.mapIdx i')) (A'.patch i') D' (cmPatches' i'))
      (hPatches : ∀ i', cmPatches' i' =
        H.colorMap.comp ((fs (M.mapIdx i')).colorMap.comp (M.patchPre i').eval.colorMap))
      (cmOut : ColorMap cE' cDOut')
      (hCover : ∀ d : DescentDatum A' D' coh',
        (∀ i', (d.patches i').colorMap = cmPatches' i') → (cover'.descend d).colorMap = cmOut) :
      TransportPlan (.descent A coh cover patches compat) E' DOut' cmOut

/-- 逐层递归求值 `TransportPlan`，同时携带搬运后颜色映射严格守恒证明。 -/
def TransportPlan.applyTyped.{u, w}
    {c₁ c₂ c'₁ c'₂ : ColorTree.{u, w}}
    {E₁ : ColoredPolycategory.{u, w} c₁} {E₂ : ColoredPolycategory.{u, w} c₂}
    {E'₁ : ColoredPolycategory.{u, w} c'₁} {E'₂ : ColoredPolycategory.{u, w} c'₂}
    {f : BundledColorFunctor E₁ E₂} {r : Recipe f} {cm' : ColorMap c'₁ c'₂} :
    TransportPlan r E'₁ E'₂ cm' → { d : DerivedFunctor E'₁ E'₂ // d.eval.colorMap = cm' }
  | .keep r => ⟨⟨_, r⟩, rfl⟩
  | .replace _ d' => ⟨d', rfl⟩
  | .comp plan₂ plan₁ =>
      let ⟨d₂, h₂⟩ := plan₂.applyTyped
      let ⟨d₁, h₁⟩ := plan₁.applyTyped
      ⟨d₂.comp d₁, by dsimp only [DerivedFunctor.comp, BundledColorFunctor.comp]; rw [h₂, h₁]⟩
  | .liftCutoff base comm upper' hProj =>
      ⟨liftEarlyCutoff _ _ ⟨_, base⟩ comm upper' hProj, rfl⟩
  | .lift (base := base) p'₁ p'₂ comm β₁ β₂ planBase hBase ε₁ ε₂ sq₁ sq₂ =>
      let ⟨dBase', hBaseCm⟩ := planBase.applyTyped
      ⟨transportLift (base := ⟨_, base⟩) p'₁ p'₂ comm β₁ β₂ dBase' (hBaseCm.trans hBase) ε₁ ε₂ sq₁ sq₂, rfl⟩
  | .descent (patches := patches) compat M H hCoh cover' planPatches hPatches _ hCover =>
      let res := fun i' => (planPatches i').applyTyped
      ⟨transportDescent M H hCoh cover' (fun i => ⟨_, patches i⟩) compat
        (fun i' => (res i').1) (fun i' => ((res i').2).trans (hPatches i')),
       hCover _ (fun i' => (res i').2)⟩

def TransportPlan.apply.{u, w}
    {c₁ c₂ c'₁ c'₂ : ColorTree.{u, w}}
    {E₁ : ColoredPolycategory.{u, w} c₁} {E₂ : ColoredPolycategory.{u, w} c₂}
    {E'₁ : ColoredPolycategory.{u, w} c'₁} {E'₂ : ColoredPolycategory.{u, w} c'₂}
    {f : BundledColorFunctor E₁ E₂} {r : Recipe f} {cm' : ColorMap c'₁ c'₂}
    (plan : TransportPlan r E'₁ E'₂ cm') : DerivedFunctor E'₁ E'₂ :=
  plan.applyTyped.1

theorem TransportPlan.apply_colorMap.{u, w}
    {c₁ c₂ c'₁ c'₂ : ColorTree.{u, w}}
    {E₁ : ColoredPolycategory.{u, w} c₁} {E₂ : ColoredPolycategory.{u, w} c₂}
    {E'₁ : ColoredPolycategory.{u, w} c'₁} {E'₂ : ColoredPolycategory.{u, w} c'₂}
    {f : BundledColorFunctor E₁ E₂} {r : Recipe f} {cm' : ColorMap c'₁ c'₂}
    (plan : TransportPlan r E'₁ E'₂ cm') : plan.apply.eval.colorMap = cm' :=
  plan.applyTyped.2

/-- 配方级任务：载体直接为携带完整构建谱系的 `DerivedFunctor E₁ E₂`。 -/
def recipeTask.{u, w} {c₁ c₂ : ColorTree.{u, w}}
    (E₁ : ColoredPolycategory.{u, w} c₁) (E₂ : ColoredPolycategory.{u, w} c₂)
    (Adm Spec : DerivedFunctor E₁ E₂ → Prop) : Task.{max (u + 1) (w + 1)} :=
  ⟨DerivedFunctor E₁ E₂, Adm, Spec⟩

/-- 将顺着配方树的搬运直接提升为 `LojitaKernel.Kernel` 相继式 `[recipeTask E₁ E₂] ⊢ [recipeTask E'₁ E'₂]`，
    无缝汇入 `evalChain` 切消与 Dialectica 反驳传播。 -/
def recipeTransportPro.{u, w} {c₁ c₂ c'₁ c'₂ : ColorTree.{u, w}}
    {E₁ : ColoredPolycategory.{u, w} c₁} {E₂ : ColoredPolycategory.{u, w} c₂}
    {E'₁ : ColoredPolycategory.{u, w} c'₁} {E'₂ : ColoredPolycategory.{u, w} c'₂}
    (Adm Spec : DerivedFunctor E₁ E₂ → Prop)
    (Adm' Spec' : DerivedFunctor E'₁ E'₂ → Prop)
    (step : (d : DerivedFunctor E₁ E₂) →
      (cm' : ColorMap c'₁ c'₂) × TransportPlan d.recipe E'₁ E'₂ cm')
    (hAdm : ∀ d, Adm d → Adm' (step d).2.apply)
    (hSpec : ∀ d, Adm d → Spec d → Spec' (step d).2.apply) : SeqPro.{max (u + 1) (w + 1)} :=
  transportPro (recipeTask E₁ E₂ Adm Spec) (recipeTask E'₁ E'₂ Adm' Spec')
    (fun d => (step d).2.apply) hAdm hSpec

end LojitaKernel.Recipe
