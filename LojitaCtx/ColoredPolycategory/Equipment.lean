import LojitaCtx.ColoredPolycategory.Functor

/-!
# Lojita System 基础底座（虚装备层）：伴随嵌入、拉回限制与统一交换图判定
-/

namespace LojitaCtx.ColoredPolycategory

universe u w

/-! ## 1. 伴随嵌入 `companion` (`f_*`) 与余伴随嵌入 `conjoint` (`f^*`) -/

/-- 伴随提升 `companion` (`f_*`)：把任意保色映射嵌入为正向虚箭头 `c₁ \proarrow c₂` -/
def companion {c₁ c₂ : ColorTree.{u, w}} (cm : ColorMap c₁ c₂) : Proarrow c₁ c₂ :=
  match c₁, c₂, cm with
  | _, _, .point _ _ => .mk PUnit.{w + 1} (fun _ => .base (Hyperedge.unary PUnit.unit PUnit.unit))
  | _, _, .color mapO subMap =>
      .mk _ (fun o =>
        match (subMap o).isPoint with
        | true  => .base (Hyperedge.unary o (mapO o))
        | false =>
            .lifted (Hyperedge.unary o (mapO o))
              (pushProf (fun x => ⟨PUnit.unit, x⟩) (fun y => ⟨PUnit.unit, y⟩) (companion (subMap o))))
termination_by structural cm

/-- 余伴随提升 `conjoint` (`f^*`)：把任意保色映射嵌入为反向虚箭头 `c₂ \proarrow c₁` -/
def conjoint {c₁ c₂ : ColorTree.{u, w}} (cm : ColorMap c₁ c₂) : Proarrow c₂ c₁ :=
  match c₁, c₂, cm with
  | _, _, .point _ _ => .mk PUnit.{w + 1} (fun _ => .base (Hyperedge.unary PUnit.unit PUnit.unit))
  | _, _, .color mapO subMap =>
      .mk _ (fun o =>
        match (subMap o).isPoint with
        | true  => .base (Hyperedge.unary (mapO o) o)
        | false =>
            .lifted (Hyperedge.unary (mapO o) o)
              (pushProf (fun y => ⟨PUnit.unit, y⟩) (fun x => ⟨PUnit.unit, x⟩) (conjoint (subMap o))))
termination_by structural cm

def ColorFunctor.companion {c₁ c₂ : ColorTree.{u, w}} {cm : ColorMap c₁ c₂}
    {E₁ : ColoredPolycategory.{u, w} c₁} {E₂ : ColoredPolycategory.{u, w} c₂}
    (_ : ColorFunctor cm E₁ E₂) : ColorPolyProfunctor E₁ E₂ :=
  LojitaCtx.ColoredPolycategory.companion cm

def ColorFunctor.conjoint {c₁ c₂ : ColorTree.{u, w}} {cm : ColorMap c₁ c₂}
    {E₁ : ColoredPolycategory.{u, w} c₁} {E₂ : ColoredPolycategory.{u, w} c₂}
    (_ : ColorFunctor cm E₁ E₂) : ColorPolyProfunctor E₂ E₁ :=
  LojitaCtx.ColoredPolycategory.conjoint cm

/-! ## 2. 笛卡尔拉回限制 `restrict` (`Q(f, g)`) 与典范笛卡尔 2-胞腔 -/

/-- 虚装备拉回限制的边界原像索引（留在 `Type w` 内） -/
structure RestrictIdx {S₁ S₂ T₁ T₂ : Type w} (f : S₁ → S₂) (g : T₁ → T₂)
    (e₂ : Hyperedge.{w, w, w} S₂ T₂) : Type w where
  s₁ : e₂.1.1 → S₁
  t₁ : e₂.2.1 → T₁
  hs : ULift.{w} (PLift ((fun i => f (s₁ i)) = e₂.1.2))
  ht : ULift.{w} (PLift ((fun j => g (t₁ j)) = e₂.2.2))

private def restrictFMap {X₁ X₂ : Type w} {c₁ : X₁ → ColorTree.{u, w}} (c₂ : X₂ → ColorTree.{u, w})
    (f : X₁ → X₂) {I : Type w} (s₁ : I → X₁) {s₂ : I → X₂} (hs : (fun i => f (s₁ i)) = s₂)
    (cm : (x : X₁) → ColorMap (c₁ x) (c₂ (f x))) :
    FiberObj c₁ ⟨I, s₁⟩ → FiberObj c₂ ⟨I, s₂⟩ := by
  cases hs; exact mapFiberObj cm ⟨I, s₁⟩

private def restrictCm {X₁ X₂ : Type w} {c₁ : X₁ → ColorTree.{u, w}} {c₂ : X₂ → ColorTree.{u, w}}
    {f : X₁ → X₂} (cm : (x : X₁) → ColorMap (c₁ x) (c₂ (f x)))
    {I : Type w} (s₁ : I → X₁) {s₂ : I → X₂} (hs : (fun i => f (s₁ i)) = s₂) :
    (p : FiberObj c₁ ⟨I, s₁⟩) → ColorMap (fiberColor c₁ ⟨I, s₁⟩ p) (fiberColor c₂ ⟨I, s₂⟩ (restrictFMap c₂ f s₁ hs cm p)) := by
  cases hs; exact fiberColorMap cm ⟨I, s₁⟩

mutual
  def restrictArrow {S₁ S₂ T₁ T₂ : Type w}
      {inC₁ : S₁ → ColorTree.{u, w}} {inC₂ : S₂ → ColorTree.{u, w}}
      {outC₁ : T₁ → ColorTree.{u, w}} {outC₂ : T₂ → ColorTree.{u, w}}
      {f : S₁ → S₂} {g : T₁ → T₂}
      (cmIn : (x : S₁) → ColorMap (inC₁ x) (inC₂ (f x)))
      (cmOut : (y : T₁) → ColorMap (outC₁ y) (outC₂ (g y)))
      (a₂ : PolyArrow inC₂ outC₂) (idx : RestrictIdx f g a₂.edge) : PolyArrow inC₁ outC₁ :=
    match a₂, idx with
    | .base (⟨I, _⟩, ⟨J, _⟩), ⟨s₁, t₁, _, _⟩ => .base (⟨I, s₁⟩, ⟨J, t₁⟩)
    | .lifted (⟨I, _⟩, ⟨J, _⟩) prof₂, ⟨s₁, t₁, ⟨⟨hs⟩⟩, ⟨⟨ht⟩⟩⟩ =>
        .lifted (⟨I, s₁⟩, ⟨J, t₁⟩) (restrictProf (restrictCm cmIn s₁ hs) (restrictCm cmOut t₁ ht) prof₂)
  termination_by structural a₂

  /-- 虚装备的拉回限制 `restrictProf` (`Q(f, g)`) -/
  def restrictProf {S₁ S₂ T₁ T₂ : Type w}
      {inC₁ : S₁ → ColorTree.{u, w}} {inC₂ : S₂ → ColorTree.{u, w}}
      {outC₁ : T₁ → ColorTree.{u, w}} {outC₂ : T₂ → ColorTree.{u, w}}
      {f : S₁ → S₂} {g : T₁ → T₂}
      (cmIn : (x : S₁) → ColorMap (inC₁ x) (inC₂ (f x)))
      (cmOut : (y : T₁) → ColorMap (outC₁ y) (outC₂ (g y)))
      (Q : PolyProfunctor inC₂ outC₂) : PolyProfunctor inC₁ outC₁ :=
    match Q with
    | .mk K₂ het₂ =>
        .mk ((k₂ : K₂) × RestrictIdx f g (het₂ k₂).edge)
          (fun ⟨k₂, idx⟩ => restrictArrow cmIn cmOut (het₂ k₂) idx)
  termination_by structural Q
end

private def restrictLiftedStep {S₁ S₂ T₁ T₂ : Type w}
    {inC₁ : S₁ → ColorTree.{u, w}} {inC₂ : S₂ → ColorTree.{u, w}}
    {outC₁ : T₁ → ColorTree.{u, w}} {outC₂ : T₂ → ColorTree.{u, w}}
    {f : S₁ → S₂} {g : T₁ → T₂}
    (cmIn : (x : S₁) → ColorMap (inC₁ x) (inC₂ (f x)))
    (cmOut : (y : T₁) → ColorMap (outC₁ y) (outC₂ (g y)))
    {I J : Type w} (s₁ : I → S₁) (t₁ : J → T₁) {s₂ : I → S₂} {t₂ : J → T₂}
    (hs : (fun i => f (s₁ i)) = s₂) (ht : (fun j => g (t₁ j)) = t₂)
    (prof₂ : PolyProfunctor (fiberColor inC₂ ⟨I, s₂⟩) (fiberColor outC₂ ⟨J, t₂⟩))
    (ih : PolyProfunctorMap (restrictCm cmIn s₁ hs) (restrictCm cmOut t₁ ht)
      (restrictProf (restrictCm cmIn s₁ hs) (restrictCm cmOut t₁ ht) prof₂) prof₂) :
    PolyArrowMap cmIn cmOut
      (.lifted (⟨I, s₁⟩, ⟨J, t₁⟩) (restrictProf (restrictCm cmIn s₁ hs) (restrictCm cmOut t₁ ht) prof₂))
      (.lifted (⟨I, s₂⟩, ⟨J, t₂⟩) prof₂) := by
  cases hs; cases ht; exact .lifted cmIn cmOut (⟨I, s₁⟩, ⟨J, t₁⟩) ih

mutual
  def restrictArrowMap {S₁ S₂ T₁ T₂ : Type w}
      {inC₁ : S₁ → ColorTree.{u, w}} {inC₂ : S₂ → ColorTree.{u, w}}
      {outC₁ : T₁ → ColorTree.{u, w}} {outC₂ : T₂ → ColorTree.{u, w}}
      {f : S₁ → S₂} {g : T₁ → T₂}
      (cmIn : (x : S₁) → ColorMap (inC₁ x) (inC₂ (f x)))
      (cmOut : (y : T₁) → ColorMap (outC₁ y) (outC₂ (g y)))
      (a₂ : PolyArrow inC₂ outC₂) (idx : RestrictIdx f g a₂.edge) :
      PolyArrowMap cmIn cmOut (restrictArrow cmIn cmOut a₂ idx) a₂ :=
    match a₂, idx with
    | .base (⟨_, _⟩, ⟨_, _⟩), ⟨_, _, ⟨⟨hs⟩⟩, ⟨⟨ht⟩⟩⟩ =>
        PolyArrowMap.baseOfEq cmIn cmOut
          (Prod.ext (Sigma.ext rfl (heq_of_eq hs)) (Sigma.ext rfl (heq_of_eq ht)))
    | .lifted (⟨_, _⟩, ⟨_, _⟩) prof₂, ⟨s₁, t₁, ⟨⟨hs⟩⟩, ⟨⟨ht⟩⟩⟩ =>
        restrictLiftedStep cmIn cmOut s₁ t₁ hs ht prof₂
          (restrictProfMap (restrictCm cmIn s₁ hs) (restrictCm cmOut t₁ ht) prof₂)
  termination_by structural a₂

  /-- 拉回限制的典范投影态射 `Q(f, g) ⇒ Q` -/
  def restrictProfMap {S₁ S₂ T₁ T₂ : Type w}
      {inC₁ : S₁ → ColorTree.{u, w}} {inC₂ : S₂ → ColorTree.{u, w}}
      {outC₁ : T₁ → ColorTree.{u, w}} {outC₂ : T₂ → ColorTree.{u, w}}
      {f : S₁ → S₂} {g : T₁ → T₂}
      (cmIn : (x : S₁) → ColorMap (inC₁ x) (inC₂ (f x)))
      (cmOut : (y : T₁) → ColorMap (outC₁ y) (outC₂ (g y)))
      (Q : PolyProfunctor inC₂ outC₂) :
      PolyProfunctorMap cmIn cmOut (restrictProf cmIn cmOut Q) Q :=
    match Q with
    | .mk _ het₂ => .mk (fun ⟨k₂, _⟩ => k₂) (fun ⟨k₂, idx⟩ => restrictArrowMap cmIn cmOut (het₂ k₂) idx)
  termination_by structural Q
end

/-- `Proarrow` 层面的拉回限制 `Q(f, g)` -/
def restrict {c_A c_B c_C c_D : ColorTree.{u, w}}
    (cm_f : ColorMap c_A c_C) (cm_g : ColorMap c_B c_D) (Q : Proarrow c_C c_D) : Proarrow c_A c_B :=
  restrictProf cm_f.sub cm_g.sub Q

/-! ## 3. 虚箭头虚拟复合 `vcompProf` 与虚箭头链 `ProChain` -/

abbrev Composable {S M T : Type w}
    {c₁ : S → ColorTree.{u, w}} {c₂ : M → ColorTree.{u, w}} {c₃ : T → ColorTree.{u, w}}
    (a₁ : PolyArrow c₁ c₂) (a₂ : PolyArrow c₂ c₃) : Type w :=
  ULift.{w} (PLift (a₁.isLifted = a₂.isLifted ∧ a₁.edge.2 = a₂.edge.1))

mutual
  def composeArrow {S M T : Type w}
      {c₁ : S → ColorTree.{u, w}} {c₂ : M → ColorTree.{u, w}} {c₃ : T → ColorTree.{u, w}}
      (a₁ : PolyArrow c₁ c₂) (a₂ : PolyArrow c₂ c₃) (comp : Composable a₁ a₂) : PolyArrow c₁ c₃ :=
    match a₁, a₂, comp with
    | .base (bIn, _), .base (_, bOut), _ => .base (bIn, bOut)
    | .lifted (bIn, _) prof₁, .lifted (_, bOut) prof₂, ⟨⟨⟨_, hMid⟩⟩⟩ =>
        .lifted (bIn, bOut) (vcompProf (hMid ▸ prof₁) prof₂)
    | .base _, .lifted _ _, ⟨⟨⟨hKind, _⟩⟩⟩ => Bool.noConfusion hKind
    | .lifted _ _, .base _, ⟨⟨⟨hKind, _⟩⟩⟩ => Bool.noConfusion hKind
  termination_by structural a₂

  /-- 两个 `PolyProfunctor` 的虚拟复合求值 -/
  def vcompProf {S M T : Type w}
      {c₁ : S → ColorTree.{u, w}} {c₂ : M → ColorTree.{u, w}} {c₃ : T → ColorTree.{u, w}}
      (P₁ : PolyProfunctor c₁ c₂) (P₂ : PolyProfunctor c₂ c₃) : PolyProfunctor c₁ c₃ :=
    match P₁, P₂ with
    | .mk K₁ het₁, .mk K₂ het₂ =>
        .mk ((k₁ : K₁) × (k₂ : K₂) × Composable (het₁ k₁) (het₂ k₂))
          (fun ⟨k₁, k₂, comp⟩ => composeArrow (het₁ k₁) (het₂ k₂) comp)
  termination_by structural P₂
end

/-- 虚装备顶边的虚箭头链 `ProChain`（0 步、1 步及任意 n 步） -/
inductive ProChain : ColorTree.{u, w} → ColorTree.{u, w} → Type (max (u + 1) (w + 1)) where
  | nil  (c : ColorTree.{u, w}) : ProChain c c
  | cons {c₁ c₂ c₃ : ColorTree.{u, w}} (P : Proarrow c₁ c₂) (rest : ProChain c₂ c₃) : ProChain c₁ c₃

def ProChain.single {c₁ c₂ : ColorTree.{u, w}} (P : Proarrow c₁ c₂) : ProChain c₁ c₂ := .cons P (.nil c₂)

def ProChain.snoc : {c₁ c₂ c₃ : ColorTree.{u, w}} → ProChain c₁ c₂ → Proarrow c₂ c₃ → ProChain c₁ c₃
  | _, _, _, .nil _, Q => .cons Q (.nil _)
  | _, _, _, .cons P rest, Q => .cons P (rest.snoc Q)

def ProChain.append : {c₁ c₂ c₃ : ColorTree.{u, w}} → ProChain c₁ c₂ → ProChain c₂ c₃ → ProChain c₁ c₃
  | _, _, _, .nil _, ch₂ => ch₂
  | _, _, _, .cons P rest, ch₂ => .cons P (rest.append ch₂)

def evalChainAux : {c₁ c₂ c₃ : ColorTree.{u, w}} →
    Proarrow.{u, w} c₁ c₂ → ProChain.{u, w} c₂ c₃ → Proarrow.{u, w} c₁ c₃
  | _, _, _, P, .nil _ => P
  | _, _, _, P, .cons Q rest => vcompProf P (evalChainAux Q rest)

def evalChain : {c₁ c₂ : ColorTree.{u, w}} → ProChain.{u, w} c₁ c₂ → Proarrow.{u, w} c₁ c₂
  | c, _, .nil _ => companion (ColorMap.id c)
  | _, _, .cons P rest => evalChainAux P rest

/-! ## 4. 虚装备多胞腔 `VirtualCell` 与统一交换图判定 `SquareCommutes` -/

/-- 虚装备多胞腔 `VirtualCell`（有向 Lax 交换判定） -/
abbrev VirtualCell {c_A c_B c_C c_D : ColorTree.{u, w}}
    (cm_f : ColorMap c_A c_C) (cm_g : ColorMap c_B c_D)
    (top : ProChain c_A c_B) (Q : Proarrow c_C c_D) : Type (max (u + 1) (w + 1)) :=
  PolyProfunctorMap cm_f.sub cm_g.sub (evalChain top) Q

/-- 拉回限制 `Q(f, g)` 的典范笛卡尔 2-胞腔 `Q(f, g) ⇒ Q` -/
def restrictCartCell {c_A c_B c_C c_D : ColorTree.{u, w}}
    (cm_f : ColorMap c_A c_C) (cm_g : ColorMap c_B c_D) (Q : Proarrow c_C c_D) :
    VirtualCell cm_f cm_g (.single (restrict cm_f cm_g Q)) Q :=
  restrictProfMap cm_f.sub cm_g.sub Q

/-- 同边界两个虚箭头之间的等价（双向存在恒等侧边 2-胞腔） -/
structure ProEquiv {c₁ c₂ : ColorTree.{u, w}} (P Q : Proarrow c₁ c₂) : Type (max (u + 1) (w + 1)) where
  toFun  : PolyProfunctorMap (ColorMap.id c₁).sub (ColorMap.id c₂).sub P Q
  invFun : PolyProfunctorMap (ColorMap.id c₁).sub (ColorMap.id c₂).sub Q P

def ProEquiv.refl {c₁ c₂ : ColorTree.{u, w}} (P : Proarrow c₁ c₂) : ProEquiv P P :=
  let idM := PolyProfunctorMap.congrCm
    (funext fun x => (ColorMap.id_mapObj c₁ x).symm)
    (funext fun y => (ColorMap.id_mapObj c₂ y).symm)
    (fun x => (ColorMap.id_sub c₁ x).symm)
    (fun y => (ColorMap.id_sub c₂ y).symm)
    (PolyProfunctorMap.id P)
  ⟨idM, idM⟩

def ProEquiv.symm {c₁ c₂ : ColorTree.{u, w}} {P Q : Proarrow c₁ c₂} (e : ProEquiv P Q) : ProEquiv Q P :=
  ⟨e.invFun, e.toFun⟩

private def proIdComp {c₁ c₂ : ColorTree.{u, w}} {P Q R : Proarrow c₁ c₂}
    (pm₂ : PolyProfunctorMap (ColorMap.id c₁).sub (ColorMap.id c₂).sub Q R)
    (pm₁ : PolyProfunctorMap (ColorMap.id c₁).sub (ColorMap.id c₂).sub P Q) :
    PolyProfunctorMap (ColorMap.id c₁).sub (ColorMap.id c₂).sub P R :=
  PolyProfunctorMap.congrCm
    (funext fun x => by rw [ColorMap.id_mapObj])
    (funext fun y => by rw [ColorMap.id_mapObj])
    (fun x => by cases c₁ with | point _ => exact HEq.rfl | color _ sub => exact heq_of_eq (ColorMap.id_comp (ColorMap.id (sub x))))
    (fun y => by cases c₂ with | point _ => exact HEq.rfl | color _ sub => exact heq_of_eq (ColorMap.id_comp (ColorMap.id (sub y))))
    (PolyProfunctorMap.comp pm₂ pm₁)

def ProEquiv.trans {c₁ c₂ : ColorTree.{u, w}} {P Q R : Proarrow c₁ c₂}
    (e₁ : ProEquiv P Q) (e₂ : ProEquiv Q R) : ProEquiv P R :=
  ⟨proIdComp e₂.toFun e₁.toFun, proIdComp e₁.invFun e₂.invFun⟩

/-- **统一交换图判定 `SquareCommutes`**：比较顶-右路径 `top ∘ g_*` 与左-底路径 `f_* ∘ bot` 是否等价 -/
abbrev SquareCommutes {c_A c_B c_C c_D : ColorTree.{u, w}}
    (cm_f : ColorMap c_A c_C) (cm_g : ColorMap c_B c_D)
    (top : ProChain c_A c_B) (bot : ProChain c_C c_D) : Type (max (u + 1) (w + 1)) :=
  ProEquiv (evalChain (top.snoc (companion cm_g))) (evalChain (.cons (companion cm_f) bot))

/-- **图 1（纯保色函子交换方块）** -/
abbrev FunctorSquareCommutes {c_A c_B c_C c_D : ColorTree.{u, w}}
    {A : ColoredPolycategory.{u, w} c_A} {B : ColoredPolycategory.{u, w} c_B}
    {C : ColoredPolycategory.{u, w} c_C} {D : ColoredPolycategory.{u, w} c_D}
    {cm_u : ColorMap c_A c_B} {cm_v : ColorMap c_C c_D}
    {cm_f : ColorMap c_A c_C} {cm_g : ColorMap c_B c_D}
    (u : ColorFunctor cm_u A B) (v : ColorFunctor cm_v C D)
    (_f : ColorFunctor cm_f A C) (_g : ColorFunctor cm_g B D) : Type (max (u + 1) (w + 1)) :=
  SquareCommutes cm_f cm_g (.single u.companion) (.single v.companion)

/-- **图 2（保色 `PolyProfunctor` 路径交换方块）** -/
abbrev ProarrowSquareCommutes {c_A c_B c_C c_D : ColorTree.{u, w}}
    {A : ColoredPolycategory.{u, w} c_A} {B : ColoredPolycategory.{u, w} c_B}
    {C : ColoredPolycategory.{u, w} c_C} {D : ColoredPolycategory.{u, w} c_D}
    {cm_f : ColorMap c_A c_C} {cm_g : ColorMap c_B c_D}
    (P : ColorPolyProfunctor A B) (Q : ColorPolyProfunctor C D)
    (_f : ColorFunctor cm_f A C) (_g : ColorFunctor cm_g B D) : Type (max (u + 1) (w + 1)) :=
  SquareCommutes cm_f cm_g (.single P) (.single Q)

/-- **图 2 拉回精确交换（Cartesian 方块 `P ≃ Q(f, g)`）** -/
abbrev CartesianSquare {c_A c_B c_C c_D : ColorTree.{u, w}}
    (cm_f : ColorMap c_A c_C) (cm_g : ColorMap c_B c_D)
    (P : Proarrow c_A c_B) (Q : Proarrow c_C c_D) : Type (max (u + 1) (w + 1)) :=
  ProEquiv P (restrict cm_f cm_g Q)

end LojitaCtx.ColoredPolycategory
