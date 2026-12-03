import LojitaCtx.ColoredPolycategory.Core

/-!
# Lojita System 基础底座（函子层）：保色映射、保色函子与保色 Poly-Profunctor 态射
-/

namespace LojitaCtx.ColoredPolycategory

universe u w

/-! ## 1. 颜色树保色映射 `ColorMap` -/

/-- 颜色树之间的保色映射（逐层保持嵌套色块划分，直至底层单点） -/
inductive ColorMap : ColorTree.{u, w} → ColorTree.{u, w} → Type (max (u + 1) (w + 1)) where
  | point {α β : Type u} (x : α) (y : β) : ColorMap (.point x) (.point y)
  | color {O₁ O₂ : Type w} {sub₁ : O₁ → ColorTree.{u, w}} {sub₂ : O₂ → ColorTree.{u, w}}
      (mapO : O₁ → O₂) (subMap : (o : O₁) → ColorMap (sub₁ o) (sub₂ (mapO o))) :
      ColorMap (.color O₁ sub₁) (.color O₂ sub₂)

namespace ColorMap

def id : (c : ColorTree.{u, w}) → ColorMap c c
  | .point x => .point x x
  | .color _ sub => .color _root_.id (fun o => id (sub o))

def isPoint : {c₁ c₂ : ColorTree.{u, w}} → ColorMap c₁ c₂ → Bool
  | _, _, .point _ _ => true
  | _, _, .color _ _ => false

def mapObj : {c₁ c₂ : ColorTree.{u, w}} → ColorMap c₁ c₂ → c₁.Obj → c₂.Obj
  | _, _, .point _ _, _ => PUnit.unit
  | _, _, .color mapO _, o => mapO o

def sub : {c₁ c₂ : ColorTree.{u, w}} → (cm : ColorMap c₁ c₂) →
    (x : c₁.Obj) → ColorMap (c₁.subColor x) (c₂.subColor (cm.mapObj x))
  | _, _, .point x y, _ => .point x y
  | _, _, .color _ subMap, o => subMap o

/-- 保色映射的复合辅助核（兼容 `-DgenCtorIdx=false`） -/
def compAux {c₁ c₂ c₂' c₃ : ColorTree.{u, w}}
    (cm₂ : ColorMap c₂' c₃) (cm₁ : ColorMap c₁ c₂) (hEq : c₂ = c₂') : ColorMap c₁ c₃ :=
  match c₂', c₃, cm₂, c₁, c₂, cm₁ with
  | _, _, .point _ z, _, _, .point x _ => .point x z
  | _, _, .color mapO₂ subMap₂, _, _, .color mapO₁ subMap₁ =>
      let ⟨hO, hSub⟩ := ColorTree.color_inj hEq
      .color (fun o => mapO₂ (cast hO (mapO₁ o))) (fun o =>
        (subMap₂ (cast hO (mapO₁ o))).compAux (subMap₁ o) (by cases hO; cases eq_of_heq hSub; rfl))
  | _, _, .point _ _, _, _, .color _ _ => Bool.noConfusion (congrArg ColorTree.isColor hEq)
  | _, _, .color _ _, _, _, .point _ _ => Bool.noConfusion (congrArg ColorTree.isColor hEq)
termination_by structural cm₁

def comp {c₁ c₂ c₃ : ColorTree.{u, w}} (cm₂ : ColorMap c₂ c₃) (cm₁ : ColorMap c₁ c₂) : ColorMap c₁ c₃ :=
  cm₂.compAux cm₁ rfl

theorem id_mapObj (c : ColorTree.{u, w}) (x : c.Obj) : (id c).mapObj x = x := by cases c <;> rfl
theorem id_sub (c : ColorTree.{u, w}) (x : c.Obj) : HEq ((id c).sub x) (id (c.subColor x)) := by cases c <;> rfl

theorem compAux_mapObj :
    {c₁ c₂ c₂' c₃ : ColorTree.{u, w}} → (cm₂ : ColorMap c₂' c₃) → (cm₁ : ColorMap c₁ c₂) →
    (hEq : c₂ = c₂') → (x : c₁.Obj) →
    (cm₂.compAux cm₁ hEq).mapObj x = cm₂.mapObj (cast (congrArg ColorTree.Obj hEq) (cm₁.mapObj x))
  | _, _, _, _, .point _ _, .point _ _, _, _ => rfl
  | _, _, _, _, .color _ _, .color _ _, hEq, _ => by cases hEq; rfl
  | _, _, _, _, .point _ _, .color _ _, hEq, _ => Bool.noConfusion (congrArg ColorTree.isColor hEq)
  | _, _, _, _, .color _ _, .point _ _, hEq, _ => Bool.noConfusion (congrArg ColorTree.isColor hEq)

theorem comp_mapObj {c₁ c₂ c₃ : ColorTree.{u, w}} (cm₂ : ColorMap c₂ c₃) (cm₁ : ColorMap c₁ c₂) (x : c₁.Obj) :
    (cm₂.comp cm₁).mapObj x = cm₂.mapObj (cm₁.mapObj x) :=
  compAux_mapObj cm₂ cm₁ rfl x

theorem compAux_sub :
    {c₁ c₂ c₂' c₃ : ColorTree.{u, w}} → (cm₂ : ColorMap c₂' c₃) → (cm₁ : ColorMap c₁ c₂) →
    (hEq : c₂ = c₂') → (x : c₁.Obj) →
    HEq ((cm₂.compAux cm₁ hEq).sub x)
      ((cm₂.sub (cast (congrArg ColorTree.Obj hEq) (cm₁.mapObj x))).compAux (cm₁.sub x) (by cases hEq; rfl))
  | _, _, _, _, .point _ _, .point _ _, hEq, _ => by cases hEq; exact HEq.rfl
  | _, _, _, _, .color _ _, .color _ _, hEq, _ => by cases hEq; exact HEq.rfl
  | _, _, _, _, .point _ _, .color _ _, hEq, _ => Bool.noConfusion (congrArg ColorTree.isColor hEq)
  | _, _, _, _, .color _ _, .point _ _, hEq, _ => Bool.noConfusion (congrArg ColorTree.isColor hEq)

theorem comp_sub {c₁ c₂ c₃ : ColorTree.{u, w}} (cm₂ : ColorMap c₂ c₃) (cm₁ : ColorMap c₁ c₂) (x : c₁.Obj) :
    HEq ((cm₂.comp cm₁).sub x) ((cm₂.sub (cm₁.mapObj x)).comp (cm₁.sub x)) :=
  compAux_sub cm₂ cm₁ rfl x

theorem id_comp {c₁ c₂ : ColorTree.{u, w}} (cm : ColorMap c₁ c₂) : (id c₂).comp cm = cm :=
  match c₁, c₂, cm with
  | _, _, .point _ _ => rfl
  | _, _, .color mapO subMap => by
      change ColorMap.color mapO (fun o => (id _).comp (subMap o)) = .color mapO subMap
      rw [show (fun o => (id _).comp (subMap o)) = subMap from funext fun o => id_comp (subMap o)]
termination_by structural cm

theorem comp_id {c₁ c₂ : ColorTree.{u, w}} (cm : ColorMap c₁ c₂) : cm.comp (id c₁) = cm :=
  match c₁, c₂, cm with
  | _, _, .point _ _ => rfl
  | _, _, .color mapO subMap => by
      change ColorMap.color mapO (fun o => (subMap o).comp (id _)) = .color mapO subMap
      rw [show (fun o => (subMap o).comp (id _)) = subMap from funext fun o => comp_id (subMap o)]
termination_by structural cm

end ColorMap

/-! ## 2. 多箭头态射 `PolyArrowMap` 与 `PolyProfunctorMap` -/

/-- 外层 `ColorMap` 自动诱导出展开纤维对象上的映射 -/
def mapFiberObj {X₁ X₂ : Type w} {c₁ : X₁ → ColorTree.{u, w}} {c₂ : X₂ → ColorTree.{u, w}}
    {f : X₁ → X₂} (cm : (x : X₁) → ColorMap (c₁ x) (c₂ (f x))) (b : Boundary.{w, w} X₁) :
    FiberObj c₁ b → FiberObj c₂ (Boundary.map f b) :=
  fun ⟨i, x⟩ => ⟨i, (cm (b.2 i)).mapObj x⟩

/-- 外层 `ColorMap` 自动诱导出展开纤维对象上的下一层 `ColorMap`（定义相等对齐，零 `cast`） -/
def fiberColorMap {X₁ X₂ : Type w} {c₁ : X₁ → ColorTree.{u, w}} {c₂ : X₂ → ColorTree.{u, w}}
    {f : X₁ → X₂} (cm : (x : X₁) → ColorMap (c₁ x) (c₂ (f x))) (b : Boundary.{w, w} X₁) :
    (p : FiberObj c₁ b) → ColorMap (fiberColor c₁ b p) (fiberColor c₂ (Boundary.map f b) (mapFiberObj cm b p)) :=
  fun ⟨i, x⟩ => (cm (b.2 i)).sub x

mutual
  /-- 沿保色映射提升的多箭头态射 -/
  inductive PolyArrowMap :
      {S₁ S₂ T₁ T₂ : Type w} →
      {inC₁ : S₁ → ColorTree.{u, w}} → {inC₂ : S₂ → ColorTree.{u, w}} →
      {outC₁ : T₁ → ColorTree.{u, w}} → {outC₂ : T₂ → ColorTree.{u, w}} →
      {f : S₁ → S₂} → {g : T₁ → T₂} →
      ((x : S₁) → ColorMap (inC₁ x) (inC₂ (f x))) →
      ((y : T₁) → ColorMap (outC₁ y) (outC₂ (g y))) →
      PolyArrow inC₁ outC₁ → PolyArrow inC₂ outC₂ →
      Type (max (u + 1) (w + 1)) where
    | base {S₁ S₂ T₁ T₂ : Type w}
        {inC₁ : S₁ → ColorTree.{u, w}} {inC₂ : S₂ → ColorTree.{u, w}}
        {outC₁ : T₁ → ColorTree.{u, w}} {outC₂ : T₂ → ColorTree.{u, w}}
        {f : S₁ → S₂} {g : T₁ → T₂}
        (cmIn : (x : S₁) → ColorMap (inC₁ x) (inC₂ (f x)))
        (cmOut : (y : T₁) → ColorMap (outC₁ y) (outC₂ (g y)))
        (edge : Hyperedge.{w, w, w} S₁ T₁) :
        PolyArrowMap cmIn cmOut (.base edge) (.base (Hyperedge.map f g edge))
    | lifted {S₁ S₂ T₁ T₂ : Type w}
        {inC₁ : S₁ → ColorTree.{u, w}} {inC₂ : S₂ → ColorTree.{u, w}}
        {outC₁ : T₁ → ColorTree.{u, w}} {outC₂ : T₂ → ColorTree.{u, w}}
        {f : S₁ → S₂} {g : T₁ → T₂}
        (cmIn : (x : S₁) → ColorMap (inC₁ x) (inC₂ (f x)))
        (cmOut : (y : T₁) → ColorMap (outC₁ y) (outC₂ (g y)))
        (edge : Hyperedge.{w, w, w} S₁ T₁)
        {prof₁ : PolyProfunctor (fiberColor inC₁ edge.1) (fiberColor outC₁ edge.2)}
        {prof₂ : PolyProfunctor (fiberColor inC₂ (Boundary.map f edge.1)) (fiberColor outC₂ (Boundary.map g edge.2))}
        (pm : PolyProfunctorMap (fiberColorMap cmIn edge.1) (fiberColorMap cmOut edge.2) prof₁ prof₂) :
        PolyArrowMap cmIn cmOut (.lifted edge prof₁) (.lifted (Hyperedge.map f g edge) prof₂)

  /-- 沿保色映射提升的 `PolyProfunctor` 态射（即虚装备中的有向二维胞腔核） -/
  inductive PolyProfunctorMap :
      {S₁ S₂ T₁ T₂ : Type w} →
      {inC₁ : S₁ → ColorTree.{u, w}} → {inC₂ : S₂ → ColorTree.{u, w}} →
      {outC₁ : T₁ → ColorTree.{u, w}} → {outC₂ : T₂ → ColorTree.{u, w}} →
      {f : S₁ → S₂} → {g : T₁ → T₂} →
      ((x : S₁) → ColorMap (inC₁ x) (inC₂ (f x))) →
      ((y : T₁) → ColorMap (outC₁ y) (outC₂ (g y))) →
      PolyProfunctor inC₁ outC₁ → PolyProfunctor inC₂ outC₂ →
      Type (max (u + 1) (w + 1)) where
    | mk {S₁ S₂ T₁ T₂ : Type w}
        {inC₁ : S₁ → ColorTree.{u, w}} {inC₂ : S₂ → ColorTree.{u, w}}
        {outC₁ : T₁ → ColorTree.{u, w}} {outC₂ : T₂ → ColorTree.{u, w}}
        {f : S₁ → S₂} {g : T₁ → T₂}
        {cmIn : (x : S₁) → ColorMap (inC₁ x) (inC₂ (f x))}
        {cmOut : (y : T₁) → ColorMap (outC₁ y) (outC₂ (g y))}
        {K₁ K₂ : Type w} {het₁ : K₁ → PolyArrow inC₁ outC₁} {het₂ : K₂ → PolyArrow inC₂ outC₂}
        (mapK : K₁ → K₂)
        (hetMap : (k : K₁) → PolyArrowMap cmIn cmOut (het₁ k) (het₂ (mapK k))) :
        PolyProfunctorMap cmIn cmOut (.mk K₁ het₁) (.mk K₂ het₂)
end

section PolyMapOps

variable {S₁ S₂ S₃ T₁ T₂ T₃ : Type w}
  {inC₁ : S₁ → ColorTree.{u, w}} {inC₂ : S₂ → ColorTree.{u, w}} {inC₃ : S₃ → ColorTree.{u, w}}
  {outC₁ : T₁ → ColorTree.{u, w}} {outC₂ : T₂ → ColorTree.{u, w}} {outC₃ : T₃ → ColorTree.{u, w}}

def PolyArrowMap.baseOfEq {f : S₁ → S₂} {g : T₁ → T₂}
    (cmIn : (x : S₁) → ColorMap (inC₁ x) (inC₂ (f x)))
    (cmOut : (y : T₁) → ColorMap (outC₁ y) (outC₂ (g y)))
    {edge₁ : Hyperedge.{w, w, w} S₁ T₁} {edge₂ : Hyperedge.{w, w, w} S₂ T₂}
    (h : Hyperedge.map f g edge₁ = edge₂) :
    PolyArrowMap cmIn cmOut (.base edge₁) (.base edge₂) :=
  h ▸ .base cmIn cmOut edge₁

/-- 任意多箭头态射必然保持底超边边界（Displayed 投影自然性） -/
theorem PolyArrowMap.edge_eq {f : S₁ → S₂} {g : T₁ → T₂}
    {cmIn : (x : S₁) → ColorMap (inC₁ x) (inC₂ (f x))}
    {cmOut : (y : T₁) → ColorMap (outC₁ y) (outC₂ (g y))}
    {a₁ : PolyArrow inC₁ outC₁} {a₂ : PolyArrow inC₂ outC₂} :
    PolyArrowMap cmIn cmOut a₁ a₂ → Hyperedge.map f g a₁.edge = a₂.edge
  | .base _ _ _ => rfl
  | .lifted _ _ _ _ => rfl

def PolyProfunctorMap.congrCm {f₁ f₂ : S₁ → S₂} {g₁ g₂ : T₁ → T₂}
    {cmIn₁ : (x : S₁) → ColorMap (inC₁ x) (inC₂ (f₁ x))}
    {cmIn₂ : (x : S₁) → ColorMap (inC₁ x) (inC₂ (f₂ x))}
    {cmOut₁ : (y : T₁) → ColorMap (outC₁ y) (outC₂ (g₁ y))}
    {cmOut₂ : (y : T₁) → ColorMap (outC₁ y) (outC₂ (g₂ y))}
    (hf : f₁ = f₂) (hg : g₁ = g₂)
    (hIn : (x : S₁) → HEq (cmIn₁ x) (cmIn₂ x)) (hOut : (y : T₁) → HEq (cmOut₁ y) (cmOut₂ y))
    {P : PolyProfunctor inC₁ outC₁} {Q : PolyProfunctor inC₂ outC₂}
    (pm : PolyProfunctorMap cmIn₁ cmOut₁ P Q) : PolyProfunctorMap cmIn₂ cmOut₂ P Q := by
  cases hf; cases hg
  cases (funext fun x => eq_of_heq (hIn x) : cmIn₁ = cmIn₂)
  cases (funext fun y => eq_of_heq (hOut y) : cmOut₁ = cmOut₂)
  exact pm

mutual
  def PolyArrowMap.id {S T : Type w} {inC : S → ColorTree.{u, w}} {outC : T → ColorTree.{u, w}}
      (a : PolyArrow inC outC) :
      PolyArrowMap (f := _root_.id) (g := _root_.id)
        (fun s => ColorMap.id (inC s)) (fun t => ColorMap.id (outC t)) a a :=
    match a with
    | .base edge => .base (fun s => ColorMap.id (inC s)) (fun t => ColorMap.id (outC t)) edge
    | .lifted edge prof =>
        .lifted (fun s => ColorMap.id (inC s)) (fun t => ColorMap.id (outC t)) edge
          (PolyProfunctorMap.congrCm
            (funext fun ⟨i, x⟩ => Sigma.ext rfl (heq_of_eq (ColorMap.id_mapObj (inC (edge.1.2 i)) x).symm))
            (funext fun ⟨j, y⟩ => Sigma.ext rfl (heq_of_eq (ColorMap.id_mapObj (outC (edge.2.2 j)) y).symm))
            (fun ⟨i, x⟩ => (ColorMap.id_sub (inC (edge.1.2 i)) x).symm)
            (fun ⟨j, y⟩ => (ColorMap.id_sub (outC (edge.2.2 j)) y).symm)
            (PolyProfunctorMap.id prof))
  termination_by structural a

  def PolyProfunctorMap.id {S T : Type w} {inC : S → ColorTree.{u, w}} {outC : T → ColorTree.{u, w}}
      (P : PolyProfunctor inC outC) :
      PolyProfunctorMap (f := _root_.id) (g := _root_.id)
        (fun s => ColorMap.id (inC s)) (fun t => ColorMap.id (outC t)) P P :=
    match P with
    | .mk _ het => .mk _root_.id (fun k => PolyArrowMap.id (het k))
  termination_by structural P
end

private def PolyArrowMap.stepBase {f₁ : S₁ → S₂} {f₂ : S₂ → S₃} {g₁ : T₁ → T₂} {g₂ : T₂ → T₃}
    (cmIn₁ : (x : S₁) → ColorMap (inC₁ x) (inC₂ (f₁ x)))
    (cmIn₂ : (x : S₂) → ColorMap (inC₂ x) (inC₃ (f₂ x)))
    (cmOut₁ : (y : T₁) → ColorMap (outC₁ y) (outC₂ (g₁ y)))
    (cmOut₂ : (y : T₂) → ColorMap (outC₂ y) (outC₃ (g₂ y)))
    (edge₁ : Hyperedge.{w, w, w} S₁ T₁) {a₂' : PolyArrow inC₂ outC₂} {a₃ : PolyArrow inC₃ outC₃}
    (am₂ : PolyArrowMap cmIn₂ cmOut₂ a₂' a₃)
    (hEq : (PolyArrow.base (Hyperedge.map f₁ g₁ edge₁) : PolyArrow inC₂ outC₂) = a₂') :
    PolyArrowMap (f := fun x => f₂ (f₁ x)) (g := fun y => g₂ (g₁ y))
      (fun x => (cmIn₂ (f₁ x)).comp (cmIn₁ x)) (fun y => (cmOut₂ (g₁ y)).comp (cmOut₁ y))
      (.base edge₁) a₃ := by
  cases am₂ with
  | base _ _ _ =>
      exact PolyArrowMap.baseOfEq _ _ (congrArg (Hyperedge.map f₂ g₂) (congrArg PolyArrow.edge hEq))
  | lifted _ _ _ _ => exact Bool.noConfusion (congrArg PolyArrow.isLifted hEq)

private def PolyArrowMap.stepLifted {f₁ : S₁ → S₂} {f₂ : S₂ → S₃} {g₁ : T₁ → T₂} {g₂ : T₂ → T₃}
    (cmIn₁ : (x : S₁) → ColorMap (inC₁ x) (inC₂ (f₁ x)))
    (cmIn₂ : (x : S₂) → ColorMap (inC₂ x) (inC₃ (f₂ x)))
    (cmOut₁ : (y : T₁) → ColorMap (outC₁ y) (outC₂ (g₁ y)))
    (cmOut₂ : (y : T₂) → ColorMap (outC₂ y) (outC₃ (g₂ y)))
    (edge₁ : Hyperedge.{w, w, w} S₁ T₁)
    {prof₁ : PolyProfunctor (fiberColor inC₁ edge₁.1) (fiberColor outC₁ edge₁.2)}
    {prof₂ : PolyProfunctor (fiberColor inC₂ (Boundary.map f₁ edge₁.1)) (fiberColor outC₂ (Boundary.map g₁ edge₁.2))}
    (ih : ∀ {S₃' T₃' : Type w} {inC₃' : S₃' → ColorTree.{u, w}} {outC₃' : T₃' → ColorTree.{u, w}}
      {f₂' : FiberObj inC₂ (Boundary.map f₁ edge₁.1) → S₃'}
      {g₂' : FiberObj outC₂ (Boundary.map g₁ edge₁.2) → T₃'}
      {cmIn₂' : (x : _) → ColorMap (fiberColor inC₂ (Boundary.map f₁ edge₁.1) x) (inC₃' (f₂' x))}
      {cmOut₂' : (y : _) → ColorMap (fiberColor outC₂ (Boundary.map g₁ edge₁.2) y) (outC₃' (g₂' y))}
      {P₃ : PolyProfunctor inC₃' outC₃'},
      PolyProfunctorMap cmIn₂' cmOut₂' prof₂ P₃ →
      PolyProfunctorMap
        (f := fun x => f₂' (mapFiberObj cmIn₁ edge₁.1 x))
        (g := fun y => g₂' (mapFiberObj cmOut₁ edge₁.2 y))
        (fun x => (cmIn₂' (mapFiberObj cmIn₁ edge₁.1 x)).comp (fiberColorMap cmIn₁ edge₁.1 x))
        (fun y => (cmOut₂' (mapFiberObj cmOut₁ edge₁.2 y)).comp (fiberColorMap cmOut₁ edge₁.2 y))
        prof₁ P₃)
    {a₂' : PolyArrow inC₂ outC₂} {a₃ : PolyArrow inC₃ outC₃}
    (am₂ : PolyArrowMap cmIn₂ cmOut₂ a₂' a₃)
    (hEq : PolyArrow.lifted (Hyperedge.map f₁ g₁ edge₁) prof₂ = a₂') :
    PolyArrowMap (f := fun x => f₂ (f₁ x)) (g := fun y => g₂ (g₁ y))
      (fun x => (cmIn₂ (f₁ x)).comp (cmIn₁ x)) (fun y => (cmOut₂ (g₁ y)).comp (cmOut₁ y))
      (.lifted edge₁ prof₁) a₃ := by
  cases am₂ with
  | base _ _ _ => exact Bool.noConfusion (congrArg PolyArrow.isLifted hEq)
  | lifted _ _ _ pm₂ =>
      let ⟨hEdge, hProf⟩ := PolyArrow.lifted_inj hEq
      cases hEdge; cases eq_of_heq hProf
      exact .lifted (fun x => (cmIn₂ (f₁ x)).comp (cmIn₁ x)) (fun y => (cmOut₂ (g₁ y)).comp (cmOut₁ y)) edge₁
        (PolyProfunctorMap.congrCm
          (funext fun ⟨i, x⟩ => Sigma.ext rfl (heq_of_eq (ColorMap.comp_mapObj (cmIn₂ (f₁ (edge₁.1.2 i))) (cmIn₁ (edge₁.1.2 i)) x).symm))
          (funext fun ⟨j, y⟩ => Sigma.ext rfl (heq_of_eq (ColorMap.comp_mapObj (cmOut₂ (g₁ (edge₁.2.2 j))) (cmOut₁ (edge₁.2.2 j)) y).symm))
          (fun ⟨i, x⟩ => (ColorMap.comp_sub (cmIn₂ (f₁ (edge₁.1.2 i))) (cmIn₁ (edge₁.1.2 i)) x).symm)
          (fun ⟨j, y⟩ => (ColorMap.comp_sub (cmOut₂ (g₁ (edge₁.2.2 j))) (cmOut₁ (edge₁.2.2 j)) y).symm)
          (ih pm₂))

end PolyMapOps

mutual
  def PolyArrowMap.compAux
      {S₁ S₂ T₁ T₂ : Type w} {inC₁ : S₁ → ColorTree.{u, w}} {inC₂ : S₂ → ColorTree.{u, w}}
      {outC₁ : T₁ → ColorTree.{u, w}} {outC₂ : T₂ → ColorTree.{u, w}} {f₁ : S₁ → S₂} {g₁ : T₁ → T₂}
      {cmIn₁ : (x : S₁) → ColorMap (inC₁ x) (inC₂ (f₁ x))}
      {cmOut₁ : (y : T₁) → ColorMap (outC₁ y) (outC₂ (g₁ y))}
      {a₁ : PolyArrow inC₁ outC₁} {a₂ : PolyArrow inC₂ outC₂}
      (am₁ : PolyArrowMap cmIn₁ cmOut₁ a₁ a₂)
      {S₃ T₃ : Type w} {inC₃ : S₃ → ColorTree.{u, w}} {outC₃ : T₃ → ColorTree.{u, w}}
      {f₂ : S₂ → S₃} {g₂ : T₂ → T₃}
      {cmIn₂ : (x : S₂) → ColorMap (inC₂ x) (inC₃ (f₂ x))}
      {cmOut₂ : (y : T₂) → ColorMap (outC₂ y) (outC₃ (g₂ y))}
      {a₂' : PolyArrow inC₂ outC₂} {a₃ : PolyArrow inC₃ outC₃}
      (am₂ : PolyArrowMap cmIn₂ cmOut₂ a₂' a₃) (hEq : a₂ = a₂') :
      PolyArrowMap (f := fun x => f₂ (f₁ x)) (g := fun y => g₂ (g₁ y))
        (fun x => (cmIn₂ (f₁ x)).comp (cmIn₁ x)) (fun y => (cmOut₂ (g₁ y)).comp (cmOut₁ y))
        a₁ a₃ :=
    match a₁, a₂, am₁ with
    | _, _, .base cmIn₁ cmOut₁ edge₁ => PolyArrowMap.stepBase cmIn₁ cmIn₂ cmOut₁ cmOut₂ edge₁ am₂ hEq
    | _, _, .lifted cmIn₁ cmOut₁ edge₁ pm₁ =>
        PolyArrowMap.stepLifted cmIn₁ cmIn₂ cmOut₁ cmOut₂ edge₁
          (fun pm₂' => PolyProfunctorMap.comp pm₂' pm₁) am₂ hEq
  termination_by structural am₁

  def PolyProfunctorMap.comp
      {S₁ S₂ S₃ T₁ T₂ T₃ : Type w}
      {inC₁ : S₁ → ColorTree.{u, w}} {inC₂ : S₂ → ColorTree.{u, w}} {inC₃ : S₃ → ColorTree.{u, w}}
      {outC₁ : T₁ → ColorTree.{u, w}} {outC₂ : T₂ → ColorTree.{u, w}} {outC₃ : T₃ → ColorTree.{u, w}}
      {f₁ : S₁ → S₂} {f₂ : S₂ → S₃} {g₁ : T₁ → T₂} {g₂ : T₂ → T₃}
      {cmIn₁ : (x : S₁) → ColorMap (inC₁ x) (inC₂ (f₁ x))}
      {cmIn₂ : (x : S₂) → ColorMap (inC₂ x) (inC₃ (f₂ x))}
      {cmOut₁ : (y : T₁) → ColorMap (outC₁ y) (outC₂ (g₁ y))}
      {cmOut₂ : (y : T₂) → ColorMap (outC₂ y) (outC₃ (g₂ y))}
      {P₁ : PolyProfunctor inC₁ outC₁} {P₂ : PolyProfunctor inC₂ outC₂} {P₃ : PolyProfunctor inC₃ outC₃}
      (pm₂ : PolyProfunctorMap cmIn₂ cmOut₂ P₂ P₃) (pm₁ : PolyProfunctorMap cmIn₁ cmOut₁ P₁ P₂) :
      PolyProfunctorMap (f := fun x => f₂ (f₁ x)) (g := fun y => g₂ (g₁ y))
        (fun x => (cmIn₂ (f₁ x)).comp (cmIn₁ x)) (fun y => (cmOut₂ (g₁ y)).comp (cmOut₁ y))
        P₁ P₃ :=
    match P₁, P₂, pm₁ with
    | _, _, .mk mapK₁ hetM₁ =>
        match P₃, pm₂ with
        | _, .mk mapK₂ hetM₂ =>
            .mk (fun k => mapK₂ (mapK₁ k)) (fun k => PolyArrowMap.compAux (hetM₁ k) (hetM₂ (mapK₁ k)) rfl)
  termination_by structural pm₁
end

def PolyArrowMap.comp
    {S₁ S₂ S₃ T₁ T₂ T₃ : Type w}
    {inC₁ : S₁ → ColorTree.{u, w}} {inC₂ : S₂ → ColorTree.{u, w}} {inC₃ : S₃ → ColorTree.{u, w}}
    {outC₁ : T₁ → ColorTree.{u, w}} {outC₂ : T₂ → ColorTree.{u, w}} {outC₃ : T₃ → ColorTree.{u, w}}
    {f₁ : S₁ → S₂} {f₂ : S₂ → S₃} {g₁ : T₁ → T₂} {g₂ : T₂ → T₃}
    {cmIn₁ : (x : S₁) → ColorMap (inC₁ x) (inC₂ (f₁ x))}
    {cmIn₂ : (x : S₂) → ColorMap (inC₂ x) (inC₃ (f₂ x))}
    {cmOut₁ : (y : T₁) → ColorMap (outC₁ y) (outC₂ (g₁ y))}
    {cmOut₂ : (y : T₂) → ColorMap (outC₂ y) (outC₃ (g₂ y))}
    {a₁ : PolyArrow inC₁ outC₁} {a₂ : PolyArrow inC₂ outC₂} {a₃ : PolyArrow inC₃ outC₃}
    (am₂ : PolyArrowMap cmIn₂ cmOut₂ a₂ a₃) (am₁ : PolyArrowMap cmIn₁ cmOut₁ a₁ a₂) :
    PolyArrowMap (f := fun x => f₂ (f₁ x)) (g := fun y => g₂ (g₁ y))
      (fun x => (cmIn₂ (f₁ x)).comp (cmIn₁ x)) (fun y => (cmOut₂ (g₁ y)).comp (cmOut₁ y))
      a₁ a₃ :=
  PolyArrowMap.compAux am₁ am₂ rfl

/-! ## 3. 保色函子 `ColorFunctor` 与保色虚箭头 `Proarrow` -/

/-- 保色函子（全函子）：将 `ColorMap` 提升为保各层颜色、内部点、块内多箭头与跨块 `PolyProfunctor` 的函子 -/
inductive ColorFunctor :
    {c₁ c₂ : ColorTree.{u, w}} → ColorMap c₁ c₂ →
    ColoredPolycategory c₁ → ColoredPolycategory c₂ → Type (max (u + 1) (w + 1)) where
  | point {α β : Type u} (x : α) (y : β) : ColorFunctor (.point x y) (.point x) (.point y)
  | color {O₁ O₂ : Type w} {sub₁ : O₁ → ColorTree.{u, w}} {sub₂ : O₂ → ColorTree.{u, w}}
      {mapO : O₁ → O₂} {subMap : (o : O₁) → ColorMap (sub₁ o) (sub₂ (mapO o))}
      {fib₁ : (o : O₁) → ColoredPolycategory (sub₁ o)} {fib₂ : (o : O₂) → ColoredPolycategory (sub₂ o)}
      {A₁ A₂ : Type w} {arr₁ : A₁ → PolyArrow sub₁ sub₁} {arr₂ : A₂ → PolyArrow sub₂ sub₂}
      (fibFunctor : (o : O₁) → ColorFunctor (subMap o) (fib₁ o) (fib₂ (mapO o)))
      (mapA : A₁ → A₂)
      (arrMap : (a : A₁) → PolyArrowMap subMap subMap (arr₁ a) (arr₂ (mapA a))) :
      ColorFunctor (.color mapO subMap) (.color fib₁ A₁ arr₁) (.color fib₂ A₂ arr₂)

/-- 打包底颜色映射 `ColorMap` 的保色函子 -/
structure BundledColorFunctor {c₁ c₂ : ColorTree.{u, w}}
    (E₁ : ColoredPolycategory.{u, w} c₁) (E₂ : ColoredPolycategory.{u, w} c₂) :
    Type (max (u + 1) (w + 1)) where
  colorMap : ColorMap c₁ c₂
  functor  : ColorFunctor colorMap E₁ E₂

namespace ColorFunctor

def id : {c : ColorTree.{u, w}} → (E : ColoredPolycategory.{u, w} c) → ColorFunctor (ColorMap.id c) E E
  | _, .point x => .point x x
  | _, .color fib _ arr => .color (fun o => id (fib o)) _root_.id (fun a => PolyArrowMap.id (arr a))

private def stepPoint {α β : Type u} (x : α) (y : β)
    {c₂' c₃ : ColorTree.{u, w}} {cm₂ : ColorMap c₂' c₃}
    {E₂' : ColoredPolycategory.{u, w} c₂'} {E₃ : ColoredPolycategory.{u, w} c₃}
    (F₂ : ColorFunctor cm₂ E₂' E₃) (hC : ColorTree.point y = c₂') :
    ColorFunctor (cm₂.compAux (.point x y) hC) (.point x) E₃ := by
  cases F₂ with
  | point _ z => exact .point x z
  | color _ _ _ => exact Bool.noConfusion (congrArg ColorTree.isColor hC)

private def stepColor
    {O₁ O₂ : Type w} {sub₁ : O₁ → ColorTree.{u, w}} {sub₂ : O₂ → ColorTree.{u, w}}
    {mapO₁ : O₁ → O₂} {subMap₁ : (o : O₁) → ColorMap (sub₁ o) (sub₂ (mapO₁ o))}
    {fib₁ : (o : O₁) → ColoredPolycategory (sub₁ o)} {fib₂ : (o : O₂) → ColoredPolycategory (sub₂ o)}
    {A₁ A₂ : Type w} {arr₁ : A₁ → PolyArrow sub₁ sub₁} {arr₂ : A₂ → PolyArrow sub₂ sub₂}
    (mapA₁ : A₁ → A₂) (arrM₁ : (a : A₁) → PolyArrowMap subMap₁ subMap₁ (arr₁ a) (arr₂ (mapA₁ a)))
    (ih : (o : O₁) → ∀ {c₂' c₃ : ColorTree.{u, w}} {cm₂ : ColorMap c₂' c₃}
      {E₂' : ColoredPolycategory.{u, w} c₂'} {E₃ : ColoredPolycategory.{u, w} c₃},
      ColorFunctor cm₂ E₂' E₃ → (hC : sub₂ (mapO₁ o) = c₂') → HEq (fib₂ (mapO₁ o)) E₂' →
      ColorFunctor (cm₂.compAux (subMap₁ o) hC) (fib₁ o) E₃)
    {c₂' c₃ : ColorTree.{u, w}} {cm₂ : ColorMap c₂' c₃}
    {E₂' : ColoredPolycategory.{u, w} c₂'} {E₃ : ColoredPolycategory.{u, w} c₃}
    (F₂ : ColorFunctor cm₂ E₂' E₃) (hC : ColorTree.color O₂ sub₂ = c₂')
    (hE : HEq (ColoredPolycategory.color fib₂ A₂ arr₂) E₂') :
    ColorFunctor (cm₂.compAux (.color mapO₁ subMap₁) hC) (.color fib₁ A₁ arr₁) E₃ := by
  cases F₂ with
  | point _ _ => exact Bool.noConfusion (congrArg ColorTree.isColor hC)
  | color fibF₂ mapA₂ arrM₂ =>
      let ⟨hO, hSub⟩ := ColorTree.color_inj hC
      cases hO; cases eq_of_heq hSub; cases eq_of_heq hE
      exact .color (fun o => ih o (fibF₂ (mapO₁ o)) rfl HEq.rfl)
        (fun a => mapA₂ (mapA₁ a)) (fun a => PolyArrowMap.comp (arrM₂ (mapA₁ a)) (arrM₁ a))

def compAux {c₁ c₂ : ColorTree.{u, w}} {cm₁ : ColorMap c₁ c₂}
    {E₁ : ColoredPolycategory.{u, w} c₁} {E₂ : ColoredPolycategory.{u, w} c₂}
    (F₁ : ColorFunctor cm₁ E₁ E₂)
    {c₂' c₃ : ColorTree.{u, w}} {cm₂ : ColorMap c₂' c₃}
    {E₂' : ColoredPolycategory.{u, w} c₂'} {E₃ : ColoredPolycategory.{u, w} c₃}
    (F₂ : ColorFunctor cm₂ E₂' E₃) (hC : c₂ = c₂') (hE : HEq E₂ E₂') :
    ColorFunctor (cm₂.compAux cm₁ hC) E₁ E₃ :=
  match c₁, c₂, cm₁, E₁, E₂, F₁ with
  | _, _, _, _, _, .point x y => stepPoint x y F₂ hC
  | _, _, _, _, _, .color fibF₁ mapA₁ arrM₁ =>
      stepColor mapA₁ arrM₁ (fun o {_ _ _ _ _} F₂' hC' hE' => compAux (fibF₁ o) F₂' hC' hE') F₂ hC hE
termination_by structural F₁

def comp {c₁ c₂ c₃ : ColorTree.{u, w}} {cm₁ : ColorMap c₁ c₂} {cm₂ : ColorMap c₂ c₃}
    {E₁ : ColoredPolycategory.{u, w} c₁} {E₂ : ColoredPolycategory.{u, w} c₂} {E₃ : ColoredPolycategory.{u, w} c₃}
    (F₂ : ColorFunctor cm₂ E₂ E₃) (F₁ : ColorFunctor cm₁ E₁ E₂) :
    ColorFunctor (cm₂.comp cm₁) E₁ E₃ :=
  compAux F₁ F₂ rfl HEq.rfl

end ColorFunctor

def BundledColorFunctor.id {c : ColorTree.{u, w}} (E : ColoredPolycategory.{u, w} c) :
    BundledColorFunctor E E :=
  ⟨ColorMap.id c, ColorFunctor.id E⟩

def BundledColorFunctor.comp {c₁ c₂ c₃ : ColorTree.{u, w}}
    {E₁ : ColoredPolycategory.{u, w} c₁} {E₂ : ColoredPolycategory.{u, w} c₂} {E₃ : ColoredPolycategory.{u, w} c₃}
    (F₂ : BundledColorFunctor E₂ E₃) (F₁ : BundledColorFunctor E₁ E₂) :
    BundledColorFunctor E₁ E₃ :=
  ⟨F₂.colorMap.comp F₁.colorMap, F₂.functor.comp F₁.functor⟩

/-- 两个颜色树之间的保色虚箭头（Proarrow `\proarrow`） -/
abbrev Proarrow (c₁ c₂ : ColorTree.{u, w}) : Type (max (u + 1) (w + 1)) :=
  PolyProfunctor c₁.subColor c₂.subColor

/-- 两个有色复范畴之间的保色 `PolyProfunctor` -/
abbrev ColorPolyProfunctor {c₁ c₂ : ColorTree.{u, w}}
    (_ : ColoredPolycategory.{u, w} c₁) (_ : ColoredPolycategory.{u, w} c₂) :
    Type (max (u + 1) (w + 1)) :=
  Proarrow c₁ c₂

end LojitaCtx.ColoredPolycategory
