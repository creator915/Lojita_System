import LojitaCtx.ColoredPolycategory

/-
# 虚装备伴随复合与二维方块拼贴见证层（`LojitaKernel.EquipmentProofs`）

为 `LojitaKernel.Kernel` 与 `LojitaKernel.Recipe` 提供纯无公理构造见证（兼容 `-DgenCtorIdx=false`）：
1. `ColorMap` 复合严格结合律 `colorMap_comp_assoc`；
2. 任意 `ColorMap` 保恒等对角虚箭头 `companionIdMap`；
3. `companion` 保复合等价 `companionCompEquiv` 与忠实单射 `companionEqOfProEquiv`；
4. 任意嵌套 `ColorTree` 深度下 `FunctorSquareCommutes` 的充要判据及纵/横向拼贴定理 `square_vpaste` / `square_hpaste`。
-/

namespace LojitaKernel.EquipmentProofs
open LojitaCtx.ColoredPolycategory

theorem colorMap_compAux_assoc.{u, w} :
    {c₁ c₂ c₂' c₃ c₃' c₄ : ColorTree.{u, w}} →
    (cm₃ : ColorMap c₃' c₄) → (cm₂ : ColorMap c₂' c₃) → (cm₁ : ColorMap c₁ c₂) →
    (h₁ : c₂ = c₂') → (h₂ : c₃ = c₃') →
    (cm₃.compAux cm₂ h₂).compAux cm₁ h₁ = cm₃.compAux (cm₂.compAux cm₁ h₁) h₂
  | _, _, _, _, _, _, .point _ _, .point _ _, .point _ _, _, _ => rfl
  | _, _, _, _, _, _, .color mapO₃ sub₃, .color mapO₂ sub₂, .color mapO₁ sub₁, h₁, h₂ => by
      obtain ⟨hO₁, hs₁⟩ := ColorTree.color_inj h₁; cases hO₁; cases eq_of_heq hs₁
      obtain ⟨hO₂, hs₂⟩ := ColorTree.color_inj h₂; cases hO₂; cases eq_of_heq hs₂
      change ColorMap.color (fun o => mapO₃ (mapO₂ (mapO₁ o)))
          (fun o => ((sub₃ (mapO₂ (mapO₁ o))).compAux (sub₂ (mapO₁ o)) rfl).compAux (sub₁ o) rfl) =
        ColorMap.color (fun o => mapO₃ (mapO₂ (mapO₁ o)))
          (fun o => (sub₃ (mapO₂ (mapO₁ o))).compAux ((sub₂ (mapO₁ o)).compAux (sub₁ o) rfl) rfl)
      exact congrArg (ColorMap.color _)
        (funext fun o => colorMap_compAux_assoc (sub₃ (mapO₂ (mapO₁ o))) (sub₂ (mapO₁ o)) (sub₁ o) rfl rfl)
  | _, _, _, _, _, _, _, .point _ _, .color _ _, h₁, _ => Bool.noConfusion (congrArg ColorTree.isColor h₁)
  | _, _, _, _, _, _, _, .color _ _, .point _ _, h₁, _ => Bool.noConfusion (congrArg ColorTree.isColor h₁)
  | _, _, _, _, _, _, .point _ _, .color _ _, .color _ _, _, h₂ => Bool.noConfusion (congrArg ColorTree.isColor h₂)
  | _, _, _, _, _, _, .color _ _, .point _ _, .point _ _, _, h₂ => Bool.noConfusion (congrArg ColorTree.isColor h₂)

theorem colorMap_comp_assoc.{u, w} {c₁ c₂ c₃ c₄ : ColorTree.{u, w}}
    (cm₃ : ColorMap c₃ c₄) (cm₂ : ColorMap c₂ c₃) (cm₁ : ColorMap c₁ c₂) :
    (cm₃.comp cm₂).comp cm₁ = cm₃.comp (cm₂.comp cm₁) :=
  colorMap_compAux_assoc cm₃ cm₂ cm₁ rfl rfl

private def asPoint.{u, w} : ColorTree.{u, w} → Option ((γ : Type u) × γ)
  | .point val => some ⟨_, val⟩
  | .color _ _ => none

private theorem point_inj.{u, w} {α₁ α₂ : Type u} {v₁ : α₁} {v₂ : α₂}
    (h : ColorTree.point.{u, w} v₁ = ColorTree.point.{u, w} v₂) :
    α₁ = α₂ ∧ HEq v₁ v₂ := by
  have hOpt : (some ⟨α₁, v₁⟩ : Option ((γ : Type u) × γ)) = some ⟨α₂, v₂⟩ := congrArg asPoint h
  injection hOpt with hSig
  injection hSig with hα hv
  exact ⟨hα, hv⟩

abbrev uIn.{w} {X : Type w} (x : X) : (_ : PUnit.{w + 1}) × X := ⟨PUnit.unit, x⟩
abbrev uOut.{w} {X : Type w} (p : (_ : PUnit.{w + 1}) × X) : X := p.2

abbrev unitPushProf.{u, w} {S T : Type w}
    {inC : S → ColorTree.{u, w}} {outC : T → ColorTree.{u, w}} (P : PolyProfunctor inC outC) :
    PolyProfunctor (fun p : (_ : PUnit.{w + 1}) × S => inC p.2) (fun q : (_ : PUnit.{w + 1}) × T => outC q.2) :=
  pushProf (inC₂ := fun p => inC p.2) (outC₂ := fun q => outC q.2) uIn uIn P

private def unitPushArrowMap.{u, w} {S₁ S₂ T₁ T₂ : Type w}
    {inC₁ : S₁ → ColorTree.{u, w}} {inC₂ : S₂ → ColorTree.{u, w}}
    {outC₁ : T₁ → ColorTree.{u, w}} {outC₂ : T₂ → ColorTree.{u, w}}
    {f : S₁ → S₂} {g : T₁ → T₂}
    {cmIn : (x : S₁) → ColorMap (inC₁ x) (inC₂ (f x))} {cmOut : (y : T₁) → ColorMap (outC₁ y) (outC₂ (g y))}
    {a₁ : PolyArrow inC₁ outC₁} {a₂ : PolyArrow inC₂ outC₂} (am : PolyArrowMap cmIn cmOut a₁ a₂) :
    PolyArrowMap (inC₁ := fun p : (_ : PUnit.{w + 1}) × S₁ => inC₁ p.2)
      (inC₂ := fun p : (_ : PUnit.{w + 1}) × S₂ => inC₂ p.2)
      (outC₁ := fun q : (_ : PUnit.{w + 1}) × T₁ => outC₁ q.2)
      (outC₂ := fun q : (_ : PUnit.{w + 1}) × T₂ => outC₂ q.2)
      (f := fun p => uIn (f p.2)) (g := fun q => uIn (g q.2))
      (fun p => cmIn p.2) (fun q => cmOut q.2) (pushArrow uIn uIn a₁) (pushArrow uIn uIn a₂) :=
  match a₁, a₂, am with
  | _, _, @PolyArrowMap.base S₁' S₂' T₁' T₂' inC₁' inC₂' outC₁' outC₂' f' g' cmIn' cmOut' edge =>
      .base (inC₁ := fun p : (_ : PUnit.{w + 1}) × S₁' => inC₁' p.2)
        (inC₂ := fun p : (_ : PUnit.{w + 1}) × S₂' => inC₂' p.2)
        (outC₁ := fun q : (_ : PUnit.{w + 1}) × T₁' => outC₁' q.2)
        (outC₂ := fun q : (_ : PUnit.{w + 1}) × T₂' => outC₂' q.2)
        (f := fun p => uIn (f' p.2)) (g := fun q => uIn (g' q.2))
        (fun p => cmIn' p.2) (fun q => cmOut' q.2) (Hyperedge.map uIn uIn edge)
  | _, _, @PolyArrowMap.lifted S₁' S₂' T₁' T₂' inC₁' inC₂' outC₁' outC₂' f' g' cmIn' cmOut' edge _ _ pm =>
      .lifted (inC₁ := fun p : (_ : PUnit.{w + 1}) × S₁' => inC₁' p.2)
        (inC₂ := fun p : (_ : PUnit.{w + 1}) × S₂' => inC₂' p.2)
        (outC₁ := fun q : (_ : PUnit.{w + 1}) × T₁' => outC₁' q.2)
        (outC₂ := fun q : (_ : PUnit.{w + 1}) × T₂' => outC₂' q.2)
        (f := fun p => uIn (f' p.2)) (g := fun q => uIn (g' q.2))
        (fun p => cmIn' p.2) (fun q => cmOut' q.2) (Hyperedge.map uIn uIn edge) pm

def unitPushProfMap.{u, w} {S₁ S₂ T₁ T₂ : Type w}
    {inC₁ : S₁ → ColorTree.{u, w}} {inC₂ : S₂ → ColorTree.{u, w}}
    {outC₁ : T₁ → ColorTree.{u, w}} {outC₂ : T₂ → ColorTree.{u, w}}
    {f : S₁ → S₂} {g : T₁ → T₂}
    {cmIn : (x : S₁) → ColorMap (inC₁ x) (inC₂ (f x))} {cmOut : (y : T₁) → ColorMap (outC₁ y) (outC₂ (g y))}
    {P₁ : PolyProfunctor inC₁ outC₁} {P₂ : PolyProfunctor inC₂ outC₂} :
    PolyProfunctorMap cmIn cmOut P₁ P₂ →
    PolyProfunctorMap (inC₁ := fun p : (_ : PUnit.{w + 1}) × S₁ => inC₁ p.2)
      (inC₂ := fun p : (_ : PUnit.{w + 1}) × S₂ => inC₂ p.2)
      (outC₁ := fun q : (_ : PUnit.{w + 1}) × T₁ => outC₁ q.2)
      (outC₂ := fun q : (_ : PUnit.{w + 1}) × T₂ => outC₂ q.2)
      (f := fun p => uIn (f p.2)) (g := fun q => uIn (g q.2))
      (fun p => cmIn p.2) (fun q => cmOut q.2) (pushProf uIn uIn P₁) (pushProf uIn uIn P₂)
  | .mk mapK hetM => .mk mapK (fun k => unitPushArrowMap (hetM k))

private def unitUnpushArrowMap.{u, w} {S₁ S₂ T₁ T₂ : Type w}
    {inC₁ : S₁ → ColorTree.{u, w}} {inC₂ : S₂ → ColorTree.{u, w}}
    {outC₁ : T₁ → ColorTree.{u, w}} {outC₂ : T₂ → ColorTree.{u, w}}
    {f : ((_ : PUnit.{w + 1}) × S₁) → ((_ : PUnit.{w + 1}) × S₂)}
    {g : ((_ : PUnit.{w + 1}) × T₁) → ((_ : PUnit.{w + 1}) × T₂)}
    {cmIn : (p : (_ : PUnit.{w + 1}) × S₁) → ColorMap (inC₁ p.2) (inC₂ (f p).2)}
    {cmOut : (q : (_ : PUnit.{w + 1}) × T₁) → ColorMap (outC₁ q.2) (outC₂ (g q).2)}
    (a₁ : PolyArrow inC₁ outC₁) (a₂ : PolyArrow inC₂ outC₂)
    {a₁' : PolyArrow (fun p : (_ : PUnit.{w + 1}) × S₁ => inC₁ p.2) (fun q : (_ : PUnit.{w + 1}) × T₁ => outC₁ q.2)}
    {a₂' : PolyArrow (fun p : (_ : PUnit.{w + 1}) × S₂ => inC₂ p.2) (fun q : (_ : PUnit.{w + 1}) × T₂ => outC₂ q.2)}
    (am : PolyArrowMap (inC₁ := fun p : (_ : PUnit.{w + 1}) × S₁ => inC₁ p.2)
      (inC₂ := fun p : (_ : PUnit.{w + 1}) × S₂ => inC₂ p.2)
      (outC₁ := fun q : (_ : PUnit.{w + 1}) × T₁ => outC₁ q.2)
      (outC₂ := fun q : (_ : PUnit.{w + 1}) × T₂ => outC₂ q.2) cmIn cmOut a₁' a₂')
    (h₁ : pushArrow uIn uIn a₁ = a₁') (h₂ : pushArrow uIn uIn a₂ = a₂') :
    PolyArrowMap (f := fun x => (f (uIn x)).2) (g := fun y => (g (uIn y)).2)
      (fun x => cmIn (uIn x)) (fun y => cmOut (uIn y)) a₁ a₂ := by
  cases a₁ with
  | base e₁ =>
    cases a₂ with
    | base e₂ =>
      have hEdge := PolyArrowMap.edge_eq am; rw [← h₁, ← h₂] at hEdge
      exact .baseOfEq _ _ (congrArg (Hyperedge.map uOut uOut) hEdge)
    | lifted _ _ =>
      have hK : a₁'.isLifted = a₂'.isLifted := by cases am <;> rfl
      rw [← h₁, ← h₂] at hK; exact Bool.noConfusion hK
  | lifted e₁ prof₁ =>
    cases a₂ with
    | base _ =>
      have hK : a₁'.isLifted = a₂'.isLifted := by cases am <;> rfl
      rw [← h₁, ← h₂] at hK; exact Bool.noConfusion hK
    | lifted e₂ prof₂ =>
      cases am with
      | base _ _ _ => exact Bool.noConfusion (congrArg PolyArrow.isLifted h₁)
      | lifted _ _ e' pm =>
        obtain ⟨hE₁, hP₁⟩ := PolyArrow.lifted_inj h₁
        obtain ⟨hE₂, hP₂⟩ := PolyArrow.lifted_inj h₂
        have he₂ : e₂ = Hyperedge.map (fun x => (f (uIn x)).2) (fun y => (g (uIn y)).2) e₁ := by
          have h := congrArg (Hyperedge.map uOut uOut) hE₂; rw [← hE₁] at h; exact h
        cases he₂; cases hE₁; cases eq_of_heq hP₁; cases eq_of_heq hP₂
        exact .lifted (fun x => cmIn (uIn x)) (fun y => cmOut (uIn y)) e₁ pm

private def unitUnpushProfMap.{u, w} {S₁ S₂ T₁ T₂ : Type w}
    {inC₁ : S₁ → ColorTree.{u, w}} {inC₂ : S₂ → ColorTree.{u, w}}
    {outC₁ : T₁ → ColorTree.{u, w}} {outC₂ : T₂ → ColorTree.{u, w}}
    {f : ((_ : PUnit.{w + 1}) × S₁) → ((_ : PUnit.{w + 1}) × S₂)}
    {g : ((_ : PUnit.{w + 1}) × T₁) → ((_ : PUnit.{w + 1}) × T₂)}
    {cmIn : (p : (_ : PUnit.{w + 1}) × S₁) → ColorMap (inC₁ p.2) (inC₂ (f p).2)}
    {cmOut : (q : (_ : PUnit.{w + 1}) × T₁) → ColorMap (outC₁ q.2) (outC₂ (g q).2)}
    (P₁ : PolyProfunctor inC₁ outC₁) (P₂ : PolyProfunctor inC₂ outC₂)
    (pm : PolyProfunctorMap (inC₁ := fun p : (_ : PUnit.{w + 1}) × S₁ => inC₁ p.2)
      (inC₂ := fun p : (_ : PUnit.{w + 1}) × S₂ => inC₂ p.2)
      (outC₁ := fun q : (_ : PUnit.{w + 1}) × T₁ => outC₁ q.2)
      (outC₂ := fun q : (_ : PUnit.{w + 1}) × T₂ => outC₂ q.2)
      cmIn cmOut (pushProf uIn uIn P₁) (pushProf uIn uIn P₂)) :
    PolyProfunctorMap (f := fun x => (f (uIn x)).2) (g := fun y => (g (uIn y)).2)
      (fun x => cmIn (uIn x)) (fun y => cmOut (uIn y)) P₁ P₂ :=
  match P₁, P₂ with
  | .mk _ het₁, .mk _ het₂ =>
    match pm with
    | .mk mapK hetM =>
      .mk mapK (fun k => unitUnpushArrowMap (het₁ k) (het₂ (mapK k)) (hetM k) rfl rfl)

private theorem colorMap_cases.{u, w} {t₁ t₂ : ColorTree.{u, w}} (cm : ColorMap t₁ t₂) :
    (∃ (α β : Type u) (x : α) (y : β),
      t₁ = ColorTree.point.{u, w} x ∧ t₂ = ColorTree.point.{u, w} y ∧ HEq cm (ColorMap.point.{u, w} x y)) ∨
    (∃ (O₁ O₂ : Type w) (s₁ : O₁ → ColorTree.{u, w}) (s₂ : O₂ → ColorTree.{u, w})
       (m : O₁ → O₂) (sm : (o : O₁) → ColorMap (s₁ o) (s₂ (m o))),
       t₁ = .color O₁ s₁ ∧ t₂ = .color O₂ s₂ ∧ HEq cm (ColorMap.color.{u, w} m sm)) := by
  cases cm with
  | point x y => exact .inl ⟨_, _, x, y, rfl, rfl, HEq.rfl⟩
  | color m sm => exact .inr ⟨_, _, _, _, m, sm, rfl, rfl, HEq.rfl⟩

private theorem isPoint_eq_not_isColor.{u, w} :
    {t₁ t₂ : ColorTree.{u, w}} → (cm : ColorMap t₁ t₂) →
    cm.isPoint = !t₁.isColor ∧ cm.isPoint = !t₂.isColor
  | _, _, .point _ _ => ⟨rfl, rfl⟩
  | _, _, .color _ _ => ⟨rfl, rfl⟩

private theorem isPoint_id_left.{u, w} {t₁ t₂ : ColorTree.{u, w}} (cm : ColorMap t₁ t₂) :
    (ColorMap.id t₁).isPoint = cm.isPoint :=
  (isPoint_eq_not_isColor (ColorMap.id t₁)).1.trans (isPoint_eq_not_isColor cm).1.symm

private theorem isPoint_id_right.{u, w} {t₁ t₂ : ColorTree.{u, w}} (cm : ColorMap t₁ t₂) :
    (ColorMap.id t₂).isPoint = cm.isPoint :=
  (isPoint_eq_not_isColor (ColorMap.id t₂)).1.trans (isPoint_eq_not_isColor cm).2.symm

private theorem isPoint_chain.{u, w} {t₁ t₂ t₃ : ColorTree.{u, w}}
    (cm₁ : ColorMap t₁ t₂) (cm₂ : ColorMap t₂ t₃) : cm₂.isPoint = cm₁.isPoint :=
  (isPoint_eq_not_isColor cm₂).1.trans (isPoint_eq_not_isColor cm₁).2.symm

private theorem isPoint_comp.{u, w} {t₁ t₂ t₃ : ColorTree.{u, w}}
    (cm₁ : ColorMap t₁ t₂) (cm₂ : ColorMap t₂ t₃) : (cm₂.compAux cm₁ rfl).isPoint = cm₁.isPoint :=
  (isPoint_eq_not_isColor (cm₂.compAux cm₁ rfl)).1.trans (isPoint_eq_not_isColor cm₁).1.symm

private theorem id_sub_self_heq.{u, w} (c : ColorTree.{u, w}) (x : c.Obj) :
    HEq ((ColorMap.id (c.subColor x)).comp (ColorMap.id (c.subColor x))) ((ColorMap.id c).sub x) :=
  (heq_of_eq (ColorMap.id_comp (ColorMap.id (c.subColor x)))).trans (ColorMap.id_sub c x).symm

/-- 任意 `ColorMap` 自动保持严格对角虚箭头 `companion (ColorMap.id _)`。 -/
def companionIdMap.{u, w} {c₁ c₂ : ColorTree.{u, w}} (cm : ColorMap c₁ c₂) :
    PolyProfunctorMap cm.sub cm.sub (companion (ColorMap.id c₁)) (companion (ColorMap.id c₂)) :=
  match c₁, c₂, cm with
  | _, _, .point x y =>
      .mk _root_.id (fun _ => .base (ColorMap.point x y).sub (ColorMap.point x y).sub
        (Hyperedge.unary PUnit.unit PUnit.unit))
  | _, _, .color mapO subMap =>
      .mk mapO fun o =>
        let ih := companionIdMap (subMap o)
        by
          dsimp only [ColorMap.id, companion]
          rw [isPoint_id_left (subMap o), isPoint_id_right (subMap o)]
          cases (subMap o).isPoint with
          | true  => exact .base subMap subMap (Hyperedge.unary o o)
          | false => exact .lifted subMap subMap (Hyperedge.unary o o) (unitPushProfMap ih)
termination_by structural cm

private theorem unary_fst_eq.{w} {X : Type w} {a b : X}
    (h : (Boundary.unit a : Boundary.{w, w} X) = Boundary.unit b) : a = b := by
  injection h with _ hf; exact congrFun hf PUnit.unit

theorem hyperedge_unary_inj.{w} {S T : Type w} {s₁ s₂ : S} {t₁ t₂ : T}
    (h : (Hyperedge.unary s₁ t₁ : Hyperedge.{w, w, w} S T) = Hyperedge.unary s₂ t₂) :
    s₁ = s₂ ∧ t₁ = t₂ :=
  ⟨unary_fst_eq (congrArg Prod.fst h), unary_fst_eq (congrArg Prod.snd h)⟩

private theorem pushArrow_isLifted.{u, w} {S T : Type w}
    {c₁ : S → ColorTree.{u, w}} {c₂ : T → ColorTree.{u, w}} (a : PolyArrow c₁ c₂) :
    (pushArrow (inC₂ := fun p : (_ : PUnit.{w + 1}) × S => c₁ p.2)
               (outC₂ := fun q : (_ : PUnit.{w + 1}) × T => c₂ q.2) uIn uIn a).isLifted = a.isLifted := by
  cases a <;> rfl

private theorem pushArrow_edge_snd.{u, w} {S T : Type w}
    {c₁ : S → ColorTree.{u, w}} {c₂ : T → ColorTree.{u, w}} (a : PolyArrow c₁ c₂) :
    Boundary.map uOut (pushArrow (inC₂ := fun p : (_ : PUnit.{w + 1}) × S => c₁ p.2)
      (outC₂ := fun q : (_ : PUnit.{w + 1}) × T => c₂ q.2) uIn uIn a).edge.2 = a.edge.2 := by
  cases a <;> rfl

private theorem pushArrow_edge_fst.{u, w} {S T : Type w}
    {c₁ : S → ColorTree.{u, w}} {c₂ : T → ColorTree.{u, w}} (a : PolyArrow c₁ c₂) :
    Boundary.map uOut (pushArrow (inC₂ := fun p : (_ : PUnit.{w + 1}) × S => c₁ p.2)
      (outC₂ := fun q : (_ : PUnit.{w + 1}) × T => c₂ q.2) uIn uIn a).edge.1 = a.edge.1 := by
  cases a <;> rfl

private theorem compose_pushArrow_eq.{u, w} {S M T : Type w}
    {c₁ : S → ColorTree.{u, w}} {c₂ : M → ColorTree.{u, w}} {c₃ : T → ColorTree.{u, w}}
    (a₁ : PolyArrow c₁ c₂) (a₂ : PolyArrow c₂ c₃) (c : Composable a₁ a₂)
    (c' : Composable
      (pushArrow (inC₂ := fun p : (_ : PUnit.{w + 1}) × S => c₁ p.2)
                 (outC₂ := fun q : (_ : PUnit.{w + 1}) × M => c₂ q.2) uIn uIn a₁)
      (pushArrow (inC₂ := fun p : (_ : PUnit.{w + 1}) × M => c₂ p.2)
                 (outC₂ := fun q : (_ : PUnit.{w + 1}) × T => c₃ q.2) uIn uIn a₂)) :
    composeArrow _ _ c' =
      pushArrow (inC₂ := fun p : (_ : PUnit.{w + 1}) × S => c₁ p.2)
                (outC₂ := fun q : (_ : PUnit.{w + 1}) × T => c₃ q.2) uIn uIn (composeArrow a₁ a₂ c) := by
  cases a₁ with
  | base _ => cases a₂ with | base _ => rfl | lifted _ _ => exact Bool.noConfusion c.down.down.1
  | lifted e₁ _ => cases a₂ with
    | base _ => exact Bool.noConfusion c.down.down.1
    | lifted e₂ _ =>
      rcases e₁ with ⟨_, bMid⟩; rcases e₂ with ⟨bMid', _⟩
      have hM : bMid = bMid' := c.down.down.2; cases hM; rfl

private def vcompUnitPushFwd.{u, w} {S M T : Type w}
    {c₁ : S → ColorTree.{u, w}} {c₂ : M → ColorTree.{u, w}} {c₃ : T → ColorTree.{u, w}}
    (P₁ : PolyProfunctor c₁ c₂) (P₂ : PolyProfunctor c₂ c₃) :
    PolyProfunctorMap (f := _root_.id) (g := _root_.id)
      (fun p : (_ : PUnit.{w + 1}) × S => ColorMap.id (c₁ p.2))
      (fun q : (_ : PUnit.{w + 1}) × T => ColorMap.id (c₃ q.2))
      (vcompProf (unitPushProf P₁) (unitPushProf P₂)) (unitPushProf (vcompProf P₁ P₂)) :=
  match P₁, P₂ with
  | .mk _ het₁, .mk _ het₂ =>
      let toBase (k₁ k₂) (c' : Composable _ _) : Composable (het₁ k₁) (het₂ k₂) :=
        ⟨⟨⟨(pushArrow_isLifted (het₁ k₁)).symm.trans (c'.down.down.1.trans (pushArrow_isLifted (het₂ k₂))),
           (pushArrow_edge_snd (het₁ k₁)).symm.trans
             ((congrArg (Boundary.map uOut) c'.down.down.2).trans (pushArrow_edge_fst (het₂ k₂)))⟩⟩⟩
      .mk (fun ⟨k₁, k₂, c'⟩ => ⟨k₁, k₂, toBase k₁ k₂ c'⟩)
        (fun ⟨k₁, k₂, c'⟩ => compose_pushArrow_eq (het₁ k₁) (het₂ k₂) (toBase k₁ k₂ c') c' ▸ PolyArrowMap.id _)

private def vcompUnitPushBwd.{u, w} {S M T : Type w}
    {c₁ : S → ColorTree.{u, w}} {c₂ : M → ColorTree.{u, w}} {c₃ : T → ColorTree.{u, w}}
    (P₁ : PolyProfunctor c₁ c₂) (P₂ : PolyProfunctor c₂ c₃) :
    PolyProfunctorMap (f := _root_.id) (g := _root_.id)
      (fun p : (_ : PUnit.{w + 1}) × S => ColorMap.id (c₁ p.2))
      (fun q : (_ : PUnit.{w + 1}) × T => ColorMap.id (c₃ q.2))
      (unitPushProf (vcompProf P₁ P₂)) (vcompProf (unitPushProf P₁) (unitPushProf P₂)) :=
  match P₁, P₂ with
  | .mk _ het₁, .mk _ het₂ =>
      let toPush (k₁ k₂) (c : Composable (het₁ k₁) (het₂ k₂)) :
          Composable
            (pushArrow (inC₂ := fun p : (_ : PUnit.{w + 1}) × S => c₁ p.2)
                       (outC₂ := fun q : (_ : PUnit.{w + 1}) × M => c₂ q.2) uIn uIn (het₁ k₁))
            (pushArrow (inC₂ := fun p : (_ : PUnit.{w + 1}) × M => c₂ p.2)
                       (outC₂ := fun q : (_ : PUnit.{w + 1}) × T => c₃ q.2) uIn uIn (het₂ k₂)) :=
        ⟨⟨⟨(pushArrow_isLifted (het₁ k₁)).trans (c.down.down.1.trans (pushArrow_isLifted (het₂ k₂)).symm), by
          have e1 : (pushArrow (inC₂ := fun p : (_ : PUnit.{w + 1}) × S => c₁ p.2)
              (outC₂ := fun q : (_ : PUnit.{w + 1}) × M => c₂ q.2) uIn uIn (het₁ k₁)).edge.2 =
              Boundary.map uIn (het₁ k₁).edge.2 := by cases het₁ k₁ <;> rfl
          have e2 : (pushArrow (inC₂ := fun p : (_ : PUnit.{w + 1}) × M => c₂ p.2)
              (outC₂ := fun q : (_ : PUnit.{w + 1}) × T => c₃ q.2) uIn uIn (het₂ k₂)).edge.1 =
              Boundary.map uIn (het₂ k₂).edge.1 := by cases het₂ k₂ <;> rfl
          exact e1.trans ((congrArg (Boundary.map uIn) c.down.down.2).trans e2.symm)⟩⟩⟩
      .mk (fun ⟨k₁, k₂, c⟩ => ⟨k₁, k₂, toPush k₁ k₂ c⟩)
        (fun ⟨k₁, k₂, c⟩ => (compose_pushArrow_eq (het₁ k₁) (het₂ k₂) c (toPush k₁ k₂ c)).symm ▸ PolyArrowMap.id _)

private abbrev companionArrow.{u, w} {O₁ O₂ : Type w}
    {sA : O₁ → ColorTree.{u, w}} {sB : O₂ → ColorTree.{u, w}}
    (mapO : O₁ → O₂) (subMap : (o : O₁) → ColorMap (sA o) (sB (mapO o))) (o : O₁) : PolyArrow sA sB :=
  match (subMap o).isPoint with
  | true  => .base (Hyperedge.unary o (mapO o))
  | false => .lifted (Hyperedge.unary o (mapO o)) (unitPushProf (companion (subMap o)))

private theorem companionArrow_edge.{u, w} {O₁ O₂ : Type w}
    {sA : O₁ → ColorTree.{u, w}} {sB : O₂ → ColorTree.{u, w}}
    (mapO : O₁ → O₂) (subMap : (o : O₁) → ColorMap (sA o) (sB (mapO o))) (o : O₁) :
    (companionArrow mapO subMap o).edge = Hyperedge.unary o (mapO o) := by
  dsimp only [companionArrow]; cases (subMap o).isPoint <;> rfl

private theorem companionArrow_isLifted.{u, w} {O₁ O₂ : Type w}
    {sA : O₁ → ColorTree.{u, w}} {sB : O₂ → ColorTree.{u, w}}
    (mapO : O₁ → O₂) (subMap : (o : O₁) → ColorMap (sA o) (sB (mapO o))) (o : O₁) :
    (companionArrow mapO subMap o).isLifted = !(subMap o).isPoint := by
  dsimp only [companionArrow]; cases (subMap o).isPoint <;> rfl

private def companionArrowCompFwd.{u, w} {O₁ O₂ O₃ : Type w}
    {sA : O₁ → ColorTree.{u, w}} {sB : O₂ → ColorTree.{u, w}} {sC : O₃ → ColorTree.{u, w}}
    (mapO₁ : O₁ → O₂) (sub₁ : (o : O₁) → ColorMap (sA o) (sB (mapO₁ o)))
    (mapO₂ : O₂ → O₃) (sub₂ : (o : O₂) → ColorMap (sB o) (sC (mapO₂ o))) (o₁ : O₁)
    (ih : PolyProfunctorMap (ColorMap.id (sA o₁)).sub (ColorMap.id (sC (mapO₂ (mapO₁ o₁)))).sub
      (vcompProf (companion (sub₁ o₁)) (companion (sub₂ (mapO₁ o₁))))
      (companion ((sub₂ (mapO₁ o₁)).compAux (sub₁ o₁) rfl)))
    (a₁ : PolyArrow sA sB) (a₂ : PolyArrow sB sC) (a₃ : PolyArrow sA sC)
    (ha₁ : a₁ = companionArrow mapO₁ sub₁ o₁) (ha₂ : a₂ = companionArrow mapO₂ sub₂ (mapO₁ o₁))
    (ha₃ : a₃ = companionArrow (fun o => mapO₂ (mapO₁ o)) (fun o => (sub₂ (mapO₁ o)).compAux (sub₁ o) rfl) o₁)
    (comp : Composable a₁ a₂) :
    PolyArrowMap (f := _root_.id) (g := _root_.id)
      (fun o => ColorMap.id (sA o)) (fun o => ColorMap.id (sC o)) (composeArrow a₁ a₂ comp) a₃ := by
  dsimp only [companionArrow] at ha₁ ha₂ ha₃
  rw [isPoint_chain (sub₁ o₁) (sub₂ (mapO₁ o₁))] at ha₂
  rw [isPoint_comp (sub₁ o₁) (sub₂ (mapO₁ o₁))] at ha₃
  cases hb : (sub₁ o₁).isPoint with
  | true =>
    rw [hb] at ha₁ ha₂ ha₃; subst ha₁; subst ha₂; subst ha₃
    exact PolyArrowMap.id (.base (Hyperedge.unary o₁ (mapO₂ (mapO₁ o₁))))
  | false =>
    rw [hb] at ha₁ ha₂ ha₃; subst ha₁; subst ha₂; subst ha₃
    have pmPush := PolyProfunctorMap.congrCm
      (f₂ := _root_.id) (g₂ := _root_.id)
      (cmIn₂ := fun p => ColorMap.id ((sA o₁).subColor p.2))
      (cmOut₂ := fun q => ColorMap.id ((sC (mapO₂ (mapO₁ o₁))).subColor q.2))
      (funext fun ⟨_, x⟩ => congrArg uIn (ColorMap.id_mapObj (sA o₁) x))
      (funext fun ⟨_, y⟩ => congrArg uIn (ColorMap.id_mapObj (sC (mapO₂ (mapO₁ o₁))) y))
      (fun ⟨_, x⟩ => ColorMap.id_sub (sA o₁) x) (fun ⟨_, y⟩ => ColorMap.id_sub (sC (mapO₂ (mapO₁ o₁))) y)
      (unitPushProfMap ih)
    have pmAll := PolyProfunctorMap.comp pmPush
      (vcompUnitPushFwd (companion (sub₁ o₁)) (companion (sub₂ (mapO₁ o₁))))
    exact .lifted (fun o => ColorMap.id (sA o)) (fun o => ColorMap.id (sC o))
      (Hyperedge.unary o₁ (mapO₂ (mapO₁ o₁)))
      (PolyProfunctorMap.congrCm
        (funext fun ⟨_, x⟩ => congrArg uIn (ColorMap.id_mapObj (sA o₁) x).symm)
        (funext fun ⟨_, y⟩ => congrArg uIn (ColorMap.id_mapObj (sC (mapO₂ (mapO₁ o₁))) y).symm)
        (fun ⟨_, x⟩ => id_sub_self_heq (sA o₁) x)
        (fun ⟨_, y⟩ => id_sub_self_heq (sC (mapO₂ (mapO₁ o₁))) y) pmAll)

private def companionArrowCompBwd.{u, w} {O₁ O₂ O₃ : Type w}
    {sA : O₁ → ColorTree.{u, w}} {sB : O₂ → ColorTree.{u, w}} {sC : O₃ → ColorTree.{u, w}}
    (mapO₁ : O₁ → O₂) (sub₁ : (o : O₁) → ColorMap (sA o) (sB (mapO₁ o)))
    (mapO₂ : O₂ → O₃) (sub₂ : (o : O₂) → ColorMap (sB o) (sC (mapO₂ o))) (o₁ : O₁)
    (ih : PolyProfunctorMap (ColorMap.id (sA o₁)).sub (ColorMap.id (sC (mapO₂ (mapO₁ o₁)))).sub
      (companion ((sub₂ (mapO₁ o₁)).compAux (sub₁ o₁) rfl))
      (vcompProf (companion (sub₁ o₁)) (companion (sub₂ (mapO₁ o₁)))))
    (a₁ : PolyArrow sA sB) (a₂ : PolyArrow sB sC) (a₃ : PolyArrow sA sC)
    (ha₁ : a₁ = companionArrow mapO₁ sub₁ o₁) (ha₂ : a₂ = companionArrow mapO₂ sub₂ (mapO₁ o₁))
    (ha₃ : a₃ = companionArrow (fun o => mapO₂ (mapO₁ o)) (fun o => (sub₂ (mapO₁ o)).compAux (sub₁ o) rfl) o₁)
    (comp : Composable a₁ a₂) :
    PolyArrowMap (f := _root_.id) (g := _root_.id)
      (fun o => ColorMap.id (sA o)) (fun o => ColorMap.id (sC o)) a₃ (composeArrow a₁ a₂ comp) := by
  dsimp only [companionArrow] at ha₁ ha₂ ha₃
  rw [isPoint_chain (sub₁ o₁) (sub₂ (mapO₁ o₁))] at ha₂
  rw [isPoint_comp (sub₁ o₁) (sub₂ (mapO₁ o₁))] at ha₃
  cases hb : (sub₁ o₁).isPoint with
  | true =>
    rw [hb] at ha₁ ha₂ ha₃; subst ha₁; subst ha₂; subst ha₃
    exact PolyArrowMap.id (.base (Hyperedge.unary o₁ (mapO₂ (mapO₁ o₁))))
  | false =>
    rw [hb] at ha₁ ha₂ ha₃; subst ha₁; subst ha₂; subst ha₃
    have pmPush := PolyProfunctorMap.congrCm
      (f₂ := _root_.id) (g₂ := _root_.id)
      (cmIn₂ := fun p => ColorMap.id ((sA o₁).subColor p.2))
      (cmOut₂ := fun q => ColorMap.id ((sC (mapO₂ (mapO₁ o₁))).subColor q.2))
      (funext fun ⟨_, x⟩ => congrArg uIn (ColorMap.id_mapObj (sA o₁) x))
      (funext fun ⟨_, y⟩ => congrArg uIn (ColorMap.id_mapObj (sC (mapO₂ (mapO₁ o₁))) y))
      (fun ⟨_, x⟩ => ColorMap.id_sub (sA o₁) x) (fun ⟨_, y⟩ => ColorMap.id_sub (sC (mapO₂ (mapO₁ o₁))) y)
      (unitPushProfMap ih)
    have pmAll := PolyProfunctorMap.comp
      (vcompUnitPushBwd (companion (sub₁ o₁)) (companion (sub₂ (mapO₁ o₁)))) pmPush
    exact .lifted (fun o => ColorMap.id (sA o)) (fun o => ColorMap.id (sC o))
      (Hyperedge.unary o₁ (mapO₂ (mapO₁ o₁)))
      (PolyProfunctorMap.congrCm
        (funext fun ⟨_, x⟩ => congrArg uIn (ColorMap.id_mapObj (sA o₁) x).symm)
        (funext fun ⟨_, y⟩ => congrArg uIn (ColorMap.id_mapObj (sC (mapO₂ (mapO₁ o₁))) y).symm)
        (fun ⟨_, x⟩ => id_sub_self_heq (sA o₁) x)
        (fun ⟨_, y⟩ => id_sub_self_heq (sC (mapO₂ (mapO₁ o₁))) y) pmAll)

private def companionCompStepPoint.{u, w} {α β : Type u} (x : α) (y : β)
    {c₂' c₃ : ColorTree.{u, w}} (cm₂ : ColorMap c₂' c₃) (hEq : ColorTree.point.{u, w} y = c₂') :
    ProEquiv (vcompProf (hEq ▸ companion (.point x y)) (companion cm₂))
      (companion (cm₂.compAux (.point x y) hEq)) :=
  match c₂', c₃, cm₂ with
  | _, _, .color _ _ => Bool.noConfusion (congrArg ColorTree.isColor hEq)
  | _, _, .point y' z => by
      obtain ⟨hβ, hy⟩ := point_inj hEq; cases hβ; cases eq_of_heq hy
      exact
        { toFun := .mk (fun _ => PUnit.unit)
            (fun _ => PolyArrowMap.id (.base (Hyperedge.unary PUnit.unit PUnit.unit)))
          invFun := .mk (fun _ => ⟨PUnit.unit, PUnit.unit, ⟨⟨⟨rfl, rfl⟩⟩⟩⟩)
            (fun _ => PolyArrowMap.id (.base (Hyperedge.unary PUnit.unit PUnit.unit))) }

private def companionCompStepColor.{u, w} {O₁ O₂ : Type w}
    {sA : O₁ → ColorTree.{u, w}} {sB : O₂ → ColorTree.{u, w}}
    (mapO₁ : O₁ → O₂) (sub₁ : (o : O₁) → ColorMap (sA o) (sB (mapO₁ o)))
    (ih : (o : O₁) → ∀ {c₂' c₃ : ColorTree.{u, w}} (cm₂ : ColorMap c₂' c₃) (hEq : sB (mapO₁ o) = c₂'),
      ProEquiv (vcompProf (hEq ▸ companion (sub₁ o)) (companion cm₂))
        (companion (cm₂.compAux (sub₁ o) hEq)))
    {c₂' c₃ : ColorTree.{u, w}} (cm₂ : ColorMap c₂' c₃) (hEq : ColorTree.color O₂ sB = c₂') :
    ProEquiv (vcompProf (hEq ▸ companion (.color mapO₁ sub₁)) (companion cm₂))
      (companion (cm₂.compAux (.color mapO₁ sub₁) hEq)) :=
  match c₂', c₃, cm₂ with
  | _, _, .point _ _ => Bool.noConfusion (congrArg ColorTree.isColor hEq)
  | _, _, @ColorMap.color _ _ sB' sC mapO₂ sub₂ => by
      obtain ⟨hO, hsB⟩ := ColorTree.color_inj hEq; cases hO; cases eq_of_heq hsB
      let mkComp (o₁ : O₁) : Composable (companionArrow mapO₁ sub₁ o₁) (companionArrow mapO₂ sub₂ (mapO₁ o₁)) :=
        ⟨⟨⟨(companionArrow_isLifted mapO₁ sub₁ o₁).trans
             ((congrArg Bool.not (isPoint_chain (sub₁ o₁) (sub₂ (mapO₁ o₁)))).symm.trans
               (companionArrow_isLifted mapO₂ sub₂ (mapO₁ o₁)).symm),
           (congrArg Prod.snd (companionArrow_edge mapO₁ sub₁ o₁)).trans
             (congrArg Prod.fst (companionArrow_edge mapO₂ sub₂ (mapO₁ o₁))).symm⟩⟩⟩
      exact
        { toFun := .mk (fun ⟨o₁, _, _⟩ => o₁) (fun ⟨o₁, o₂, comp⟩ => by
            have hEqO : mapO₁ o₁ = o₂ :=
              unary_fst_eq ((congrArg Prod.snd (companionArrow_edge mapO₁ sub₁ o₁)).symm.trans
                (comp.down.down.2.trans (congrArg Prod.fst (companionArrow_edge mapO₂ sub₂ o₂))))
            cases hEqO
            exact companionArrowCompFwd mapO₁ sub₁ mapO₂ sub₂ o₁
              (ih o₁ (sub₂ (mapO₁ o₁)) rfl).toFun _ _ _ rfl rfl rfl comp)
          invFun := .mk (fun o₁ => ⟨o₁, mapO₁ o₁, mkComp o₁⟩) (fun o₁ =>
            companionArrowCompBwd mapO₁ sub₁ mapO₂ sub₂ o₁
              (ih o₁ (sub₂ (mapO₁ o₁)) rfl).invFun _ _ _ rfl rfl rfl (mkComp o₁)) }

def companionCompAuxEquiv.{u, w} {c₁ c₂ : ColorTree.{u, w}} (cm₁ : ColorMap c₁ c₂) :
    ∀ {c₂' c₃ : ColorTree.{u, w}} (cm₂ : ColorMap c₂' c₃) (hEq : c₂ = c₂'),
    ProEquiv (vcompProf (hEq ▸ companion cm₁) (companion cm₂)) (companion (cm₂.compAux cm₁ hEq)) :=
  match c₁, c₂, cm₁ with
  | _, _, .point x y => fun cm₂ hEq => companionCompStepPoint x y cm₂ hEq
  | _, _, .color mapO₁ sub₁ => fun cm₂ hEq =>
      companionCompStepColor mapO₁ sub₁ (fun o {_ _} cm₂' hEq' => companionCompAuxEquiv (sub₁ o) cm₂' hEq') cm₂ hEq
termination_by structural cm₁

def companionCompEquiv.{u, w} {c₁ c₂ c₃ : ColorTree.{u, w}}
    (cm₁ : ColorMap c₁ c₂) (cm₂ : ColorMap c₂ c₃) :
    ProEquiv (vcompProf (companion cm₁) (companion cm₂)) (companion (cm₂.comp cm₁)) :=
  companionCompAuxEquiv cm₁ cm₂ rfl

private def extractLiftedProfMap.{u, w} {S T : Type w}
    {inC : S → ColorTree.{u, w}} {outC : T → ColorTree.{u, w}}
    (e : Hyperedge.{w, w, w} S T)
    (P₁ P₂ : PolyProfunctor (fiberColor inC e.1) (fiberColor outC e.2))
    {a₁ a₂ : PolyArrow inC outC}
    (am : PolyArrowMap (f := _root_.id) (g := _root_.id)
      (fun s => ColorMap.id (inC s)) (fun t => ColorMap.id (outC t)) a₁ a₂)
    (h₁ : PolyArrow.lifted e P₁ = a₁) (h₂ : PolyArrow.lifted e P₂ = a₂) :
    PolyProfunctorMap (fiberColorMap (fun s => ColorMap.id (inC s)) e.1)
      (fiberColorMap (fun t => ColorMap.id (outC t)) e.2) P₁ P₂ := by
  cases am with
  | base _ _ _ => exact Bool.noConfusion (congrArg PolyArrow.isLifted h₁)
  | lifted _ _ e' pm =>
    rcases e' with ⟨⟨_, _⟩, ⟨_, _⟩⟩
    obtain ⟨hE₁, hP₁⟩ := PolyArrow.lifted_inj h₁; subst hE₁; cases eq_of_heq hP₁
    obtain ⟨_, hP₂⟩ := PolyArrow.lifted_inj h₂; cases eq_of_heq hP₂
    exact pm

private theorem companionEqStepColor.{u, w} {O₁ O₂ : Type w}
    {subA : O₁ → ColorTree.{u, w}} {subB : O₂ → ColorTree.{u, w}}
    (mapO₁ : O₁ → O₂) (sub₁ : (o : O₁) → ColorMap (subA o) (subB (mapO₁ o)))
    (subIh : (o : O₁) → ∀ {cmSub : ColorMap (subA o) (subB (mapO₁ o))},
      ProEquiv (companion (sub₁ o)) (companion cmSub) → sub₁ o = cmSub)
    {cm₂ : ColorMap (.color O₁ subA) (.color O₂ subB)}
    (eqv : ProEquiv (companion (.color mapO₁ sub₁)) (companion cm₂)) :
    ColorMap.color mapO₁ sub₁ = cm₂ := by
  rcases colorMap_cases cm₂ with ⟨_, _, _, _, ht₁, _, _⟩ | ⟨_, _, sA', sB', mapO₂, sub₂, ht₁, ht₂, hcm₂⟩
  · exact Bool.noConfusion (congrArg ColorTree.isColor ht₁)
  · obtain ⟨hO₁, hSA⟩ := ColorTree.color_inj ht₁; obtain ⟨hO₂, hSB⟩ := ColorTree.color_inj ht₂
    cases hO₁; cases eq_of_heq hSA; cases hO₂; cases eq_of_heq hSB; cases eq_of_heq hcm₂
    cases eqv.toFun with
    | mk mapK hetM =>
      cases eqv.invFun with
      | mk mapKInv hetMInv =>
        have hEdge1 (o : O₁) : Hyperedge.unary o (mapO₁ o) = Hyperedge.unary (mapK o) (mapO₂ (mapK o)) := by
          have hE := PolyArrowMap.edge_eq (hetM o)
          change Hyperedge.map _root_.id _root_.id (companionArrow mapO₁ sub₁ o).edge =
            (companionArrow mapO₂ sub₂ (mapK o)).edge at hE
          rw [companionArrow_edge mapO₁ sub₁ o, companionArrow_edge mapO₂ sub₂ (mapK o)] at hE
          exact hE
        have hMapO : mapO₁ = mapO₂ := funext fun o => by
          obtain ⟨ho, hmo⟩ := hyperedge_unary_inj (hEdge1 o); rw [← ho] at hmo; exact hmo
        cases hMapO
        have hSub : sub₁ = sub₂ := funext fun o => by
          have hK1 : mapK o = o := (hyperedge_unary_inj (hEdge1 o)).1.symm
          have hK2 : mapKInv o = o := by
            have hE := PolyArrowMap.edge_eq (hetMInv o)
            change Hyperedge.map _root_.id _root_.id (companionArrow mapO₁ sub₂ o).edge =
              (companionArrow mapO₁ sub₁ (mapKInv o)).edge at hE
            rw [companionArrow_edge mapO₁ sub₂ o, companionArrow_edge mapO₁ sub₁ (mapKInv o)] at hE
            exact (hyperedge_unary_inj hE).1.symm
          rcases colorMap_cases (sub₁ o) with ⟨_, _, _, _, ht₁', ht₂', hcm₁'⟩ | ⟨_, _, _, _, _, _, ht₁', _, _⟩
          · rcases colorMap_cases (sub₂ o) with ⟨_, _, _, _, ht₁'', ht₂'', hcm₂'⟩ | ⟨_, _, _, _, _, _, ht₁'', _, _⟩
            · obtain ⟨hα₁, hx⟩ := point_inj (ht₁'.symm.trans ht₁'')
              obtain ⟨hβ₁, hy⟩ := point_inj (ht₂'.symm.trans ht₂'')
              cases hα₁; cases eq_of_heq hx; cases hβ₁; cases eq_of_heq hy
              exact eq_of_heq (hcm₁'.trans hcm₂'.symm)
            · rw [ht₁'] at ht₁''; exact Bool.noConfusion (congrArg ColorTree.isColor ht₁'')
          · have hPt1 : (sub₁ o).isPoint = false := (isPoint_eq_not_isColor (sub₁ o)).1.trans (by rw [ht₁']; rfl)
            have hPt2 : (sub₂ o).isPoint = false := (isPoint_eq_not_isColor (sub₂ o)).1.trans (by rw [ht₁']; rfl)
            have am1 := hetM o; rw [hK1] at am1
            have am2 := hetMInv o; rw [hK2] at am2
            have hArr1 : PolyArrow.lifted (Hyperedge.unary o (mapO₁ o)) (unitPushProf (companion (sub₁ o))) =
                companionArrow mapO₁ sub₁ o := by dsimp only [companionArrow]; rw [hPt1]
            have hArr2 : PolyArrow.lifted (Hyperedge.unary o (mapO₁ o)) (unitPushProf (companion (sub₂ o))) =
                companionArrow mapO₁ sub₂ o := by dsimp only [companionArrow]; rw [hPt2]
            have pm1 := extractLiftedProfMap (Hyperedge.unary o (mapO₁ o))
              (unitPushProf (companion (sub₁ o))) (unitPushProf (companion (sub₂ o))) am1 hArr1 hArr2
            have pm2 := extractLiftedProfMap (Hyperedge.unary o (mapO₁ o))
              (unitPushProf (companion (sub₂ o))) (unitPushProf (companion (sub₁ o))) am2 hArr2 hArr1
            exact subIh o
              ⟨unitUnpushProfMap (companion (sub₁ o)) (companion (sub₂ o)) pm1,
               unitUnpushProfMap (companion (sub₂ o)) (companion (sub₁ o)) pm2⟩
        cases hSub; rfl

private theorem companionEqStepPoint.{u, w} {α β : Type u} (x : α) (y : β)
    {cm₂ : ColorMap (ColorTree.point.{u, w} x) (ColorTree.point.{u, w} y)} : ColorMap.point x y = cm₂ := by
  rcases colorMap_cases cm₂ with ⟨_, _, _, _, ht₁, ht₂, hcm₂⟩ | ⟨_, _, _, _, _, _, ht₁, _, _⟩
  · obtain ⟨hα, hx⟩ := point_inj ht₁; obtain ⟨hβ, hy⟩ := point_inj ht₂
    cases hα; cases eq_of_heq hx; cases hβ; cases eq_of_heq hy
    exact (eq_of_heq hcm₂).symm
  · exact Bool.noConfusion (congrArg ColorTree.isColor ht₁)

theorem companionEqOfProEquiv.{u, w} {c₁ c₂ : ColorTree.{u, w}} (cm₁ : ColorMap c₁ c₂) :
    ∀ {cm₂ : ColorMap c₁ c₂}, ProEquiv (companion cm₁) (companion cm₂) → cm₁ = cm₂ :=
  match c₁, c₂, cm₁ with
  | _, _, .point x y => fun _ => companionEqStepPoint x y
  | _, _, .color mapO₁ sub₁ => fun eqv =>
      companionEqStepColor mapO₁ sub₁ (fun o {_} eqvSub => companionEqOfProEquiv (sub₁ o) eqvSub) eqv
termination_by structural cm₁

def functorSquareOfColorMapEq.{u, w} {c_A c_B c_C c_D : ColorTree.{u, w}}
    {A : ColoredPolycategory.{u, w} c_A} {B : ColoredPolycategory.{u, w} c_B}
    {C : ColoredPolycategory.{u, w} c_C} {D : ColoredPolycategory.{u, w} c_D}
    {cm_u : ColorMap c_A c_B} {cm_v : ColorMap c_C c_D}
    {cm_f : ColorMap c_A c_C} {cm_g : ColorMap c_B c_D}
    (u : ColorFunctor cm_u A B) (v : ColorFunctor cm_v C D)
    (f : ColorFunctor cm_f A C) (g : ColorFunctor cm_g B D)
    (hEq : cm_g.comp cm_u = cm_v.comp cm_f) : FunctorSquareCommutes u v f g :=
  (companionCompEquiv cm_u cm_g).trans (hEq ▸ (companionCompEquiv cm_f cm_v).symm)

theorem colorMapEqOfFunctorSquare.{u, w} {c_A c_B c_C c_D : ColorTree.{u, w}}
    {A : ColoredPolycategory.{u, w} c_A} {B : ColoredPolycategory.{u, w} c_B}
    {C : ColoredPolycategory.{u, w} c_C} {D : ColoredPolycategory.{u, w} c_D}
    {cm_u : ColorMap c_A c_B} {cm_v : ColorMap c_C c_D}
    {cm_f : ColorMap c_A c_C} {cm_g : ColorMap c_B c_D}
    {u : ColorFunctor cm_u A B} {v : ColorFunctor cm_v C D}
    {f : ColorFunctor cm_f A C} {g : ColorFunctor cm_g B D}
    (sq : FunctorSquareCommutes u v f g) : cm_g.comp cm_u = cm_v.comp cm_f :=
  companionEqOfProEquiv _ (((companionCompEquiv cm_u cm_g).symm.trans sq).trans (companionCompEquiv cm_f cm_v))

def square_vpaste.{u, w} {cA₂ cB₂ cA₁ cB₁ cA₀ cB₀ : ColorTree.{u, w}}
    {A₂ : ColoredPolycategory.{u, w} cA₂} {B₂ : ColoredPolycategory.{u, w} cB₂}
    {A₁ : ColoredPolycategory.{u, w} cA₁} {B₁ : ColoredPolycategory.{u, w} cB₁}
    {A₀ : ColoredPolycategory.{u, w} cA₀} {B₀ : ColoredPolycategory.{u, w} cB₀}
    {u₂ : BundledColorFunctor A₂ B₂} {u₁ : BundledColorFunctor A₁ B₁} {u₀ : BundledColorFunctor A₀ B₀}
    {p₂ : BundledColorFunctor A₂ A₁} {q₂ : BundledColorFunctor B₂ B₁}
    {p₁ : BundledColorFunctor A₁ A₀} {q₁ : BundledColorFunctor B₁ B₀}
    (sqTop : FunctorSquareCommutes u₂.functor u₁.functor p₂.functor q₂.functor)
    (sqBot : FunctorSquareCommutes u₁.functor u₀.functor p₁.functor q₁.functor) :
    FunctorSquareCommutes u₂.functor u₀.functor (p₁.comp p₂).functor (q₁.comp q₂).functor :=
  functorSquareOfColorMapEq _ _ _ _ <| by
    dsimp only [BundledColorFunctor.comp]
    rw [colorMap_comp_assoc, colorMapEqOfFunctorSquare sqTop, ← colorMap_comp_assoc,
        colorMapEqOfFunctorSquare sqBot, colorMap_comp_assoc]

def square_hpaste.{u, w} {cA cB cC cA' cB' cC' : ColorTree.{u, w}}
    {A : ColoredPolycategory.{u, w} cA} {B : ColoredPolycategory.{u, w} cB} {C : ColoredPolycategory.{u, w} cC}
    {A' : ColoredPolycategory.{u, w} cA'} {B' : ColoredPolycategory.{u, w} cB'} {C' : ColoredPolycategory.{u, w} cC'}
    {u₁ : BundledColorFunctor A B} {u₂ : BundledColorFunctor B C}
    {v₁ : BundledColorFunctor A' B'} {v₂ : BundledColorFunctor B' C'}
    {pA : BundledColorFunctor A A'} {pB : BundledColorFunctor B B'} {pC : BundledColorFunctor C C'}
    (sqL : FunctorSquareCommutes u₁.functor v₁.functor pA.functor pB.functor)
    (sqR : FunctorSquareCommutes u₂.functor v₂.functor pB.functor pC.functor) :
    FunctorSquareCommutes (u₂.comp u₁).functor (v₂.comp v₁).functor pA.functor pC.functor :=
  functorSquareOfColorMapEq _ _ _ _ <| by
    dsimp only [BundledColorFunctor.comp]
    rw [← colorMap_comp_assoc, colorMapEqOfFunctorSquare sqR, colorMap_comp_assoc,
        colorMapEqOfFunctorSquare sqL, ← colorMap_comp_assoc]

end LojitaKernel.EquipmentProofs
