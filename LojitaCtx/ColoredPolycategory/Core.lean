/-
# Lojita System 基础底座（核心层）：有色复范畴与提升 `lift`

1. **索引多态边界与有向超边**（`Boundary`, `Hyperedge`）：
   单点无内部结构，多箭头由依赖和二元组 `(Σ, Σ)` 刻画，对索引类型 `I` 完全多态（`Fin n`、`Nat` 及任意序数）；
   接线律归于具体多箭头构造子，不入基础结构。
2. **颜色树、有色复范畴与提升**（`ColorTree`, `PolyArrow`, `PolyProfunctor`, `ColoredPolycategory`, `lift`）：
   全系统统一使用 `ColoredPolycategory`（单色复范畴即其 1 层纯单点特例 `ColoredPolycategory.mono`），
   支持任意次嵌套提升（“色里又有色”）与 Displayed 底投影 `baseProjection`。
-/

namespace LojitaCtx.ColoredPolycategory

universe u w v t t₁ t₂

/-! ## 1. 索引多态边界 `(Σ)` 与有向超边 `(Σ, Σ)` -/

/-- 对索引类型 `I` 多态的对象族：标准依赖和 `(I : Type v) × (I → X)`。 -/
abbrev Boundary (X : Type t) : Type (max t (v + 1)) :=
  (I : Type v) × (I → X)

/-- 依赖和二元组 `(Σ, Σ)`：由源类型 `Src` 与目标类型 `Tgt` 诱导的有向超边边界。 -/
abbrev Hyperedge (Src : Type t₁) (Tgt : Type t₂) : Type (max (max t₁ t₂) (v + 1)) :=
  Boundary.{v, t₁} Src × Boundary.{v, t₂} Tgt

namespace Boundary

def empty {X : Type t} : Boundary.{v, t} X := ⟨PEmpty.{v + 1}, PEmpty.elim⟩
def unit {X : Type t} (x : X) : Boundary.{v, t} X := ⟨PUnit.{v + 1}, fun _ => x⟩
def pair {X : Type t} (x y : X) : Boundary.{v, t} X := ⟨ULift.{v} Bool, fun b => if b.down then y else x⟩
def ofList {X : Type t} (xs : List X) : Boundary.{v, t} X := ⟨ULift.{v} (Fin xs.length), fun i => xs[i.down]⟩
def omega {X : Type t} (f : Nat → X) : Boundary.{v, t} X := ⟨ULift.{v} Nat, fun n => f n.down⟩
def map {X Y : Type t} (f : X → Y) (b : Boundary.{v, t} X) : Boundary.{v, t} Y := ⟨b.1, fun i => f (b.2 i)⟩

end Boundary

namespace Hyperedge

def unary {Src : Type t₁} {Tgt : Type t₂} (x : Src) (y : Tgt) : Hyperedge.{v, t₁, t₂} Src Tgt :=
  (Boundary.unit x, Boundary.unit y)

def binary {Src : Type t₁} {Tgt : Type t₂} (x y : Src) (z : Tgt) : Hyperedge.{v, t₁, t₂} Src Tgt :=
  (Boundary.pair x y, Boundary.unit z)

def ofLists {Src : Type t₁} {Tgt : Type t₂} (xs : List Src) (ys : List Tgt) : Hyperedge.{v, t₁, t₂} Src Tgt :=
  (Boundary.ofList xs, Boundary.ofList ys)

def map {S₁ S₂ T₁ T₂ : Type t} (f : S₁ → S₂) (g : T₁ → T₂)
    (e : Hyperedge.{v, t, t} S₁ T₁) : Hyperedge.{v, t, t} S₂ T₂ :=
  (Boundary.map f e.1, Boundary.map g e.2)

end Hyperedge

/-! ## 2. 颜色树、`PolyArrow`、`PolyProfunctor` 与 `ColoredPolycategory` -/

/-- 颜色树（嵌套色块骨架）：`point` 为单点值，`color` 为 `O` 索引的拼接色块（支持任意层嵌套）。 -/
inductive ColorTree : Type (max (u + 1) (w + 1)) where
  | point {α : Type u} (val : α) : ColorTree
  | color (O : Type w) (sub : O → ColorTree) : ColorTree

/-- 判别是否为色块（兼容 `-DgenCtorIdx=false`） -/
def ColorTree.isColor : ColorTree.{u, w} → Bool
  | .point _ => false
  | .color _ _ => true

/-- 单色块颜色树简写（全部子对象为类型 `α` 的单点） -/
def ColorTree.mono {α : Type u} (O : Type w) (pt : O → α) : ColorTree.{u, w} :=
  .color O (fun o => .point (pt o))

/-- 提取直接内部对象索引类型：单点为 `PUnit`，色块为 `O` -/
def ColorTree.Obj : ColorTree.{u, w} → Type w
  | .point _ => PUnit.{w + 1}
  | .color O _ => O

/-- 提取直接内部对象的下一层颜色树 -/
def ColorTree.subColor : (c : ColorTree.{u, w}) → c.Obj → ColorTree.{u, w}
  | .point val, _ => .point val
  | .color _ sub, o => sub o

theorem ColorTree.color_inj {O₁ O₂ : Type w} {sub₁ : O₁ → ColorTree.{u, w}} {sub₂ : O₂ → ColorTree.{u, w}}
    (h : ColorTree.color O₁ sub₁ = ColorTree.color O₂ sub₂) :
    O₁ = O₂ ∧ HEq sub₁ sub₂ := by
  refine ⟨congrArg ColorTree.Obj h, ?_⟩
  cases h; exact HEq.rfl

/-- 展开外层边界 `b` 上各端口色块所得的纤维对象类型 -/
abbrev FiberObj {X : Type w} (c : X → ColorTree.{u, w}) (b : Boundary.{w, w} X) : Type w :=
  (i : b.1) × (c (b.2 i)).Obj

/-- 展开后每个纤维对象对应的下一层颜色 -/
def fiberColor {X : Type w} (c : X → ColorTree.{u, w}) (b : Boundary.{w, w} X) :
    FiberObj c b → ColorTree.{u, w} :=
  fun ⟨i, x⟩ => (c (b.2 i)).subColor x

mutual
  /-- 多箭头：`base` 为单点间 `(Σ, Σ)` 超边，`lifted` 为色块间携带 `PolyProfunctor` 的提升箭头 -/
  inductive PolyArrow :
      {Src Tgt : Type w} → (Src → ColorTree.{u, w}) → (Tgt → ColorTree.{u, w}) →
      Type (max (u + 1) (w + 1)) where
    | base {Src Tgt : Type w} {inC : Src → ColorTree.{u, w}} {outC : Tgt → ColorTree.{u, w}}
        (edge : Hyperedge.{w, w, w} Src Tgt) :
        PolyArrow inC outC
    | lifted {Src Tgt : Type w} {inC : Src → ColorTree.{u, w}} {outC : Tgt → ColorTree.{u, w}}
        (edge : Hyperedge.{w, w, w} Src Tgt)
        (prof : PolyProfunctor (fiberColor inC edge.1) (fiberColor outC edge.2)) :
        PolyArrow inC outC

  /-- 保色 `PolyProfunctor`（集体概念）：按输入/输出颜色族严格索引的一族跨块多箭头 -/
  inductive PolyProfunctor :
      {Src Tgt : Type w} → (Src → ColorTree.{u, w}) → (Tgt → ColorTree.{u, w}) →
      Type (max (u + 1) (w + 1)) where
    | mk {Src Tgt : Type w} {inC : Src → ColorTree.{u, w}} {outC : Tgt → ColorTree.{u, w}}
        (K : Type w) (het : K → PolyArrow inC outC) :
        PolyProfunctor inC outC
end

def PolyArrow.edge {Src Tgt : Type w} {inC : Src → ColorTree.{u, w}} {outC : Tgt → ColorTree.{u, w}} :
    PolyArrow inC outC → Hyperedge.{w, w, w} Src Tgt
  | .base e => e
  | .lifted e _ => e

def PolyArrow.isLifted {Src Tgt : Type w} {inC : Src → ColorTree.{u, w}} {outC : Tgt → ColorTree.{u, w}} :
    PolyArrow inC outC → Bool
  | .base _ => false
  | .lifted _ _ => true

theorem PolyArrow.lifted_inj {Src Tgt : Type w} {inC : Src → ColorTree.{u, w}} {outC : Tgt → ColorTree.{u, w}}
    {e₁ e₂ : Hyperedge.{w, w, w} Src Tgt}
    {p₁ : PolyProfunctor (fiberColor inC e₁.1) (fiberColor outC e₁.2)}
    {p₂ : PolyProfunctor (fiberColor inC e₂.1) (fiberColor outC e₂.2)}
    (h : PolyArrow.lifted e₁ p₁ = PolyArrow.lifted e₂ p₂) :
    e₁ = e₂ ∧ HEq p₁ p₂ := by
  refine ⟨congrArg PolyArrow.edge h, ?_⟩
  cases h; exact HEq.rfl

def pushArrow {S₁ S₂ T₁ T₂ : Type w} {inC₂ : S₂ → ColorTree.{u, w}} {outC₂ : T₂ → ColorTree.{u, w}}
    (rS : S₁ → S₂) (rT : T₁ → T₂) :
    PolyArrow (fun s => inC₂ (rS s)) (fun t => outC₂ (rT t)) → PolyArrow inC₂ outC₂
  | .base edge => .base (Hyperedge.map rS rT edge)
  | .lifted edge prof => .lifted (Hyperedge.map rS rT edge) prof

def pushProf {S₁ S₂ T₁ T₂ : Type w} {inC₂ : S₂ → ColorTree.{u, w}} {outC₂ : T₂ → ColorTree.{u, w}}
    (rS : S₁ → S₂) (rT : T₁ → T₂) :
    PolyProfunctor (fun s => inC₂ (rS s)) (fun t => outC₂ (rT t)) → PolyProfunctor inC₂ outC₂
  | .mk K het => .mk K (fun k => pushArrow rS rT (het k))

/-- 按颜色树 `c` 索引的有色复范畴（唯一复范畴基础类型）：
    - `point`：单点对象（零层退化块）
    - `color`：各子颜色纤维上的有色复范畴 `fibers` 与本层多箭头族 `(A, arrow)` 的拼接 -/
inductive ColoredPolycategory : ColorTree.{u, w} → Type (max (u + 1) (w + 1)) where
  | point {α : Type u} (val : α) :
      ColoredPolycategory (.point val)
  | color {O : Type w} {sub : O → ColorTree.{u, w}}
      (fibers : (o : O) → ColoredPolycategory (sub o))
      (A : Type w)
      (arrow : A → PolyArrow sub sub) :
      ColoredPolycategory (.color O sub)

/-- 打包颜色树签名的有色复范畴 -/
structure AnyColoredPolycategory where
  colorTree : ColorTree.{u, w}
  category  : ColoredPolycategory.{u, w} colorTree

namespace ColoredPolycategory

/-- 单色（纯单点）有色复范畴构造器：对象全为 `α` 的单点，多箭头全为 `.base` 超边（接线律仅存于 `A`） -/
def mono {α : Type u} (O : Type w) (pt : O → α) (A : Type w)
    (arrow : A → Hyperedge.{w, w, w} O O) :
    ColoredPolycategory.{u, w} (ColorTree.mono O pt) :=
  .color (fun o => .point (pt o)) A (fun a => .base (arrow a))

/-- 直接以类型 `α` 自身作为点集的单色有色复范畴构造器 -/
def ofType (α : Type w) (A : Type w) (arrow : A → Hyperedge.{w, w, w} α α) :
    ColoredPolycategory.{w, w} (ColorTree.mono α id) :=
  mono α id A arrow

/-- 单点的平凡色块提升（单对象离散块，用于跨深度对齐） -/
def trivialLift {α : Type u} (val : α) :
    ColoredPolycategory.{u, w} (.color PUnit.{w + 1} (fun _ => .point val)) :=
  .color (fun _ => .point val) PEmpty.{w + 1} PEmpty.elim

/-- 提取本层对象索引类型 -/
abbrev Obj {c : ColorTree.{u, w}} (_ : ColoredPolycategory.{u, w} c) : Type w := c.Obj

/-- 提取本层多箭头索引类型 -/
def ArrowIdx : {c : ColorTree.{u, w}} → ColoredPolycategory.{u, w} c → Type w
  | _, .point _ => PEmpty.{w + 1}
  | _, .color _ A _ => A

/-- 提取本层对象对应的子有色复范畴 -/
def subFiber : {c : ColorTree.{u, w}} → ColoredPolycategory.{u, w} c →
    (x : c.Obj) → ColoredPolycategory.{u, w} (c.subColor x)
  | _, .point val, _ => .point val
  | _, .color fib _ _, x => fib x

/-- 提取本层某条多箭头 -/
def arrowAt : {c : ColorTree.{u, w}} → (E : ColoredPolycategory.{u, w} c) →
    E.ArrowIdx → PolyArrow c.subColor c.subColor
  | _, .point _, a => PEmpty.elim a
  | _, .color _ _ arr, a => arr a

/-- 提取本层每条多箭头的底超边边界 -/
def arrowEdge : {c : ColorTree.{u, w}} → (E : ColoredPolycategory.{u, w} c) →
    E.ArrowIdx → Hyperedge.{w, w, w} c.Obj c.Obj
  | _, .point _, a => PEmpty.elim a
  | _, .color _ _ arrow, a => (arrow a).edge

/-- Displayed 顶层底空间投影 `p : E → B`：遗忘内部结构，压回本层对象索引上的纯单点 `ColoredPolycategory` -/
def baseProjection : {c : ColorTree.{u, w}} → ColoredPolycategory.{u, w} c →
    ColoredPolycategory.{w, w} (ColorTree.mono c.Obj id)
  | _, .point _ => mono PUnit.{w + 1} id PEmpty.{w + 1} PEmpty.elim
  | _, .color (O := O) _ A arrow => mono O id A (fun a => (arrow a).edge)

end ColoredPolycategory

/-- `Lift` 规约：给定任意底空间 `B : ColoredPolycategory c`，将本层对象提升为子有色复范畴，
    将本层每条多箭头 `a` 提升为 `L a` 索引的一族 `PolyProfunctor` -/
structure LiftSpec {c : ColorTree.{u, w}} (B : ColoredPolycategory.{u, w} c) :
    Type (max (u + 1) (w + 1)) where
  subColor  : c.Obj → ColorTree.{u, w}
  objCat    : (o : c.Obj) → ColoredPolycategory.{u, w} (subColor o)
  L         : B.ArrowIdx → Type w
  arrowProf :
    (a : B.ArrowIdx) → L a →
      PolyProfunctor
        (fiberColor subColor (B.arrowEdge a).1)
        (fiberColor subColor (B.arrowEdge a).2)

/-- `lift`：根据底空间 `B : ColoredPolycategory c` 与提升规约 `spec` 求出拼接全空间 `E`（支持任意层迭代提升） -/
def ColoredPolycategory.lift {c : ColorTree.{u, w}} (B : ColoredPolycategory.{u, w} c)
    (spec : LiftSpec.{u, w} B) :
    ColoredPolycategory.{u, w} (.color c.Obj spec.subColor) :=
  .color
    spec.objCat
    ((a : B.ArrowIdx) × spec.L a)
    (fun ⟨a, l⟩ => .lifted (B.arrowEdge a) (spec.arrowProf a l))

/-! ## 3. 按 `ColorTree` 路径精准压平：`flattenOnceAt`（压平一层）与 `flattenAllAt`（全压平） -/

/-- 按 `ColorTree` 索引的定位路径：精准指向树中任意深度的一束纤维 -/
inductive ColorPath : ColorTree.{u, w} → Type (max (u + 1) (w + 1)) where
  | here {c : ColorTree.{u, w}} : ColorPath c
  | step {O : Type w} [DecidableEq O] {sub : O → ColorTree.{u, w}}
      (o : O) (rest : ColorPath (sub o)) :
      ColorPath (.color O sub)

def ColorPath.depth : {c : ColorTree.{u, w}} → ColorPath.{u, w} c → Nat
  | _, .here => 0
  | _, @ColorPath.step _ _ _ _ rest => rest.depth + 1

/-- 将颜色树顶层压平一层（类比 `{{1, 2}, {{a, b}, c}} ↦ {1, 2, {a, b}, c}`） -/
def ColorTree.flatten : ColorTree.{u, w} → ColorTree.{u, w}
  | .point val => .point val
  | .color O sub => .color ((o : O) × (sub o).Obj) (fun ⟨o, x⟩ => (sub o).subColor x)

/-- 递归收集颜色树全部底层单点的叶索引类型 -/
def ColorTree.LeafIdx : ColorTree.{u, w} → Type w
  | .point _ => PUnit.{w + 1}
  | .color O sub => (o : O) × (sub o).LeafIdx

/-- 每个叶索引对应的底层 `.point` 颜色树 -/
def ColorTree.leafTree : (c : ColorTree.{u, w}) → c.LeafIdx → ColorTree.{u, w}
  | .point val, _ => .point val
  | .color _ sub, ⟨o, leaf⟩ => (sub o).leafTree leaf

/-- 将整棵颜色树彻底压平为单层单点（类比 `{{1, 2}, {{a, b}, c}} ↦ {1, 2, a, b, c}`） -/
def ColorTree.flattenAll : ColorTree.{u, w} → ColorTree.{u, w}
  | .point val => .point val
  | .color O sub => .color ((o : O) × (sub o).LeafIdx) (fun ⟨o, leaf⟩ => (sub o).leafTree leaf)

/-- 沿 `ColorPath` 在指定位置压平一层，其余位置不动 -/
def ColorPath.flattenOnce : {c : ColorTree.{u, w}} → ColorPath.{u, w} c → ColorTree.{u, w}
  | c, .here => c.flatten
  | _, @ColorPath.step O dec sub o₀ rest =>
      letI : DecidableEq O := dec
      .color O (fun o => if o = o₀ then rest.flattenOnce else sub o)

/-- 沿 `ColorPath` 在指定位置彻底全压平，其余位置不动 -/
def ColorPath.flattenAll : {c : ColorTree.{u, w}} → ColorPath.{u, w} c → ColorTree.{u, w}
  | c, .here => c.flattenAll
  | _, @ColorPath.step O dec sub o₀ rest =>
      letI : DecidableEq O := dec
      .color O (fun o => if o = o₀ then rest.flattenAll else sub o)

def ColorTree.flattenObjMap : (c : ColorTree.{u, w}) → (x : c.Obj) → (c.subColor x).Obj → c.flatten.Obj
  | .point _, _, _ => PUnit.unit
  | .color _ _, x, y => ⟨x, y⟩

theorem ColorTree.flatten_subColor_eq :
    (c : ColorTree.{u, w}) → (x : c.Obj) → (y : (c.subColor x).Obj) →
    c.flatten.subColor (c.flattenObjMap x y) = (c.subColor x).subColor y
  | .point _, _, _ => rfl
  | .color _ _, _, _ => rfl

def ColorTree.packLeaf : (c : ColorTree.{u, w}) → (x : c.Obj) → (c.subColor x).LeafIdx → c.LeafIdx
  | .point _, _, _ => PUnit.unit
  | .color _ _, x, l => ⟨x, l⟩

theorem ColorTree.flattenAll_obj : (c : ColorTree.{u, w}) → c.flattenAll.Obj = c.LeafIdx
  | .point _ => rfl
  | .color _ _ => rfl

theorem ColorTree.leafTree_packLeaf :
    (c : ColorTree.{u, w}) → (x : c.Obj) → (l : (c.subColor x).LeafIdx) →
    c.leafTree (c.packLeaf x l) = (c.subColor x).leafTree l
  | .point _, _, _ => rfl
  | .color _ _, _, _ => rfl

/-! ### 3.1 根节点单步压平 `flatten` 与根节点全压平 `flattenAll` -/

abbrev FlatObj {X : Type w} (c : X → ColorTree.{u, w}) : Type w :=
  (x : X) × (c x).Obj

def flatColor {X : Type w} (c : X → ColorTree.{u, w}) : FlatObj c → ColorTree.{u, w} :=
  fun ⟨x, y⟩ => (c x).subColor y

def FlattenArrowIdx {Src Tgt : Type w} {inC : Src → ColorTree.{u, w}} {outC : Tgt → ColorTree.{u, w}} :
    PolyArrow inC outC → Type w
  | .base edge =>
      ((i : edge.1.1) → (inC (edge.1.2 i)).Obj) × ((j : edge.2.1) → (outC (edge.2.2 j)).Obj)
  | .lifted _ prof => match prof with | .mk K _ => K

def flattenArrowAt {Src Tgt : Type w} {inC : Src → ColorTree.{u, w}} {outC : Tgt → ColorTree.{u, w}} :
    (a : PolyArrow inC outC) → FlattenArrowIdx a → PolyArrow (flatColor inC) (flatColor outC)
  | .base (⟨I, f⟩, ⟨J, g⟩), (s, t) =>
      .base (⟨I, fun i => ⟨f i, s i⟩⟩, ⟨J, fun j => ⟨g j, t j⟩⟩)
  | .lifted edge (.mk _ het), k =>
      pushArrow
        (fun (p : FiberObj inC edge.1) => (⟨edge.1.2 p.1, p.2⟩ : FlatObj inC))
        (fun (q : FiberObj outC edge.2) => (⟨edge.2.2 q.1, q.2⟩ : FlatObj outC))
        (het k)

/-- 根节点单步压平（将顶两层合并为一层） -/
def ColoredPolycategory.flatten : {c : ColorTree.{u, w}} →
    ColoredPolycategory.{u, w} c → ColoredPolycategory.{u, w} c.flatten
  | _, .point val => .point val
  | _, .color (O := O) fibers A arrow =>
      .color
        (fun ⟨o, x⟩ => (fibers o).subFiber x)
        (Sum ((o : O) × (fibers o).ArrowIdx) ((a : A) × FlattenArrowIdx (arrow a)))
        (fun
          | .inl ⟨o, aIn⟩ => pushArrow (fun x => ⟨o, x⟩) (fun x => ⟨o, x⟩) ((fibers o).arrowAt aIn)
          | .inr ⟨a, idx⟩ => flattenArrowAt (arrow a) idx)

abbrev LeafObj {X : Type w} (c : X → ColorTree.{u, w}) : Type w :=
  (x : X) × (c x).LeafIdx

def ColoredPolycategory.leafFiber : {c : ColorTree.{u, w}} →
    ColoredPolycategory.{u, w} c → (l : c.LeafIdx) → ColoredPolycategory.{u, w} (c.leafTree l)
  | _, .point val, _ => .point val
  | _, .color fibers _ _, ⟨o, leaf⟩ => (fibers o).leafFiber leaf

mutual
  def FlattenAllIdx {Src Tgt : Type w} {inC : Src → ColorTree.{u, w}} {outC : Tgt → ColorTree.{u, w}} :
      PolyArrow inC outC → Type w
    | .base edge =>
        ((i : edge.1.1) → (inC (edge.1.2 i)).LeafIdx) ×
        ((j : edge.2.1) → (outC (edge.2.2 j)).LeafIdx)
    | .lifted _ prof => FlattenAllProfIdx prof

  def FlattenAllProfIdx {Src Tgt : Type w} {inC : Src → ColorTree.{u, w}} {outC : Tgt → ColorTree.{u, w}} :
      PolyProfunctor inC outC → Type w
    | .mk K het => (k : K) × FlattenAllIdx (het k)
end

mutual
  def flattenAllEdge {Src Tgt : Type w} {inC : Src → ColorTree.{u, w}} {outC : Tgt → ColorTree.{u, w}} :
      (a : PolyArrow inC outC) → FlattenAllIdx a → Hyperedge.{w, w, w} (LeafObj inC) (LeafObj outC)
    | .base (⟨I, f⟩, ⟨J, g⟩), (s, t) =>
        (⟨I, fun i => ⟨f i, s i⟩⟩, ⟨J, fun j => ⟨g j, t j⟩⟩)
    | .lifted edge prof, idx =>
        Hyperedge.map
          (fun ⟨⟨i, x⟩, l⟩ => ⟨edge.1.2 i, (inC (edge.1.2 i)).packLeaf x l⟩)
          (fun ⟨⟨j, y⟩, l⟩ => ⟨edge.2.2 j, (outC (edge.2.2 j)).packLeaf y l⟩)
          (flattenAllProfEdge prof idx)

  def flattenAllProfEdge {Src Tgt : Type w} {inC : Src → ColorTree.{u, w}} {outC : Tgt → ColorTree.{u, w}} :
      (P : PolyProfunctor inC outC) → FlattenAllProfIdx P →
      Hyperedge.{w, w, w} (LeafObj inC) (LeafObj outC)
    | .mk _ het => fun ⟨k, idx⟩ => flattenAllEdge (het k) idx
end

def FlattenAllCatIdx : {c : ColorTree.{u, w}} → ColoredPolycategory.{u, w} c → Type w
  | _, .point _ => PEmpty.{w + 1}
  | _, .color (O := O) fibers A arrow =>
      Sum ((o : O) × FlattenAllCatIdx (fibers o)) ((a : A) × FlattenAllIdx (arrow a))

def flattenAllCatEdge : {c : ColorTree.{u, w}} → (E : ColoredPolycategory.{u, w} c) →
    FlattenAllCatIdx E → Hyperedge.{w, w, w} c.LeafIdx c.LeafIdx
  | _, .point _ => fun a => PEmpty.elim a
  | _, .color fibers _ arrow => fun
      | .inl ⟨o, aIn⟩ =>
          Hyperedge.map (fun l => ⟨o, l⟩) (fun l => ⟨o, l⟩) (flattenAllCatEdge (fibers o) aIn)
      | .inr ⟨a, idx⟩ =>
          flattenAllEdge (arrow a) idx

/-- 根节点全压平（无论嵌套多深，全部压成单层单点） -/
def ColoredPolycategory.flattenAll : {c : ColorTree.{u, w}} →
    ColoredPolycategory.{u, w} c → ColoredPolycategory.{u, w} c.flattenAll
  | _, .point val => .point val
  | _, .color (O := O) (sub := sub) fibers A arrow =>
      let E : ColoredPolycategory.{u, w} (.color O sub) := .color fibers A arrow
      .color (fun l => E.leafFiber l) (FlattenAllCatIdx E)
        (fun a => .base (flattenAllCatEdge E a))

/-! ### 3.2 任意步错层队列 `DelayChain` / `DelayPort`（保护未压平兄弟分支的跨束箭头） -/

/-- 未变动兄弟端口上的 FIFO 错层坐标队列（落到 `.point` 时自动吸收） -/
inductive DelayChain : ColorTree.{u, w} → ColorTree.{u, w} → Type (max (u + 1) (w + 1)) where
  | nil  {c : ColorTree.{u, w}} : DelayChain c c
  | cons {c cEnd : ColorTree.{u, w}} (step : c.Obj) (tail : DelayChain (c.subColor step) cEnd) :
      DelayChain c cEnd

private def DelayChain.snoc {c₁ c₂ : ColorTree.{u, w}} :
    DelayChain c₁ c₂ → (y : c₂.Obj) → DelayChain c₁ (c₂.subColor y)
  | @DelayChain.nil c, y =>
      if h : c.isColor then
        .cons y .nil
      else
        have hSub : c = c.subColor y := by
          cases c with
          | point _ => rfl
          | color _ _ => exact False.elim (h rfl)
        hSub ▸ .nil
  | .cons step tail, y => .cons step (tail.snoc y)

structure DelayPort {SrcNew : Type w} (inCNew : SrcNew → ColorTree.{u, w}) (c : ColorTree.{u, w}) :
    Type (max (u + 1) (w + 1)) where
  target : SrcNew
  chain  : DelayChain (inCNew target) c

private def DelayPort.mkEq {SrcNew : Type w} {inCNew : SrcNew → ColorTree.{u, w}}
    (s : SrcNew) {c : ColorTree.{u, w}} (hc : inCNew s = c) : DelayPort inCNew c := by
  cases hc; exact ⟨s, .nil⟩

private def DelayPort.mkSnocEq {SrcNew : Type w} {inCNew : SrcNew → ColorTree.{u, w}}
    (s : SrcNew) {c : ColorTree.{u, w}} (hc : inCNew s = c) (y : c.Obj) :
    DelayPort inCNew (c.subColor y) := by
  cases hc; exact ⟨s, DelayChain.nil.snoc y⟩

private def DelayPort.stepFiber {SrcOld SrcNew : Type w}
    {inCOld : SrcOld → ColorTree.{u, w}} {inCNew : SrcNew → ColorTree.{u, w}}
    (sh : (s : SrcOld) → DelayPort inCNew (inCOld s)) (b : Boundary.{w, w} SrcOld) :
    (p : FiberObj inCOld b) →
      DelayPort (fiberColor inCNew (Boundary.map (fun s => (sh s).target) b)) (fiberColor inCOld b p)
  | ⟨i, y⟩ =>
      let rec go {I : Type w} {g : I → SrcNew} (idx : I) {c : ColorTree.{u, w}}
          (dp : DelayPort inCNew c) (hEq : dp.target = g idx) (v : c.Obj) :
          DelayPort (fiberColor inCNew ⟨I, g⟩) (c.subColor v) := by
        cases dp with
        | mk s ch =>
            cases hEq
            cases ch with
            | nil => exact ⟨⟨idx, v⟩, .nil⟩
            | cons step tail => exact ⟨⟨idx, step⟩, tail.snoc v⟩
      go i (sh (b.2 i)) rfl y

/-- 叶端待释放的未索引延迟链 -/
private inductive Pending : ColorTree.{u, w} → Type (max (u + 1) (w + 1)) where
  | done {c : ColorTree.{u, w}} : Pending c
  | more {c : ColorTree.{u, w}} (step : c.Obj) (rest : Pending (c.subColor step)) : Pending c

private def DelayChain.toPending {c₁ c₂ : ColorTree.{u, w}} : DelayChain c₁ c₂ → Pending c₁
  | .nil => .done
  | .cons step tail => .more step tail.toPending

private def Pending.Choice {c : ColorTree.{u, w}} : Pending c → Type w
  | .done => c.Obj
  | .more _ _ => PUnit.{w + 1}

private def Pending.pick {c : ColorTree.{u, w}} : (p : Pending c) → p.Choice → c.Obj
  | .done, y => y
  | .more step _, _ => step

private def Pending.next {c : ColorTree.{u, w}} : (p : Pending c) → (ch : p.Choice) → Pending (c.subColor (p.pick ch))
  | .done, _ => .done
  | .more _ rest, _ => rest

/-- 在到达 `.base` 时按 `steps` 逐层释放剩余的 `Pending` 延迟坐标 -/
private def flushPending {Src Tgt : Type w}
    {inC : Src → ColorTree.{u, w}} {outC : Tgt → ColorTree.{u, w}} :
    (steps : Nat) → (edge : Hyperedge.{w, w, w} Src Tgt) →
    ((i : edge.1.1) → Pending (inC (edge.1.2 i))) →
    ((j : edge.2.1) → Pending (outC (edge.2.2 j))) →
    PolyArrow inC outC
  | 0, edge, _, _ => .base edge
  | n + 1, edge, pS, pT =>
      .lifted edge
        (.mk
          (((i : edge.1.1) → (pS i).Choice) × ((j : edge.2.1) → (pT j).Choice))
          (fun (chS, chT) =>
            flushPending n
              (⟨edge.1.1, fun i => ⟨i, (pS i).pick (chS i)⟩⟩,
               ⟨edge.2.1, fun j => ⟨j, (pT j).pick (chT j)⟩⟩)
              (fun i => (pS i).next (chS i))
              (fun j => (pT j).next (chT j))))

mutual
  private def shiftArrow (flushSteps : Nat) {SrcOld SrcNew TgtOld TgtNew : Type w}
      {inCOld : SrcOld → ColorTree.{u, w}} {inCNew : SrcNew → ColorTree.{u, w}}
      {outCOld : TgtOld → ColorTree.{u, w}} {outCNew : TgtNew → ColorTree.{u, w}}
      (shS : (s : SrcOld) → DelayPort inCNew (inCOld s))
      (shT : (t : TgtOld) → DelayPort outCNew (outCOld t))
      (a : PolyArrow inCOld outCOld) :
      PolyArrow inCNew outCNew :=
    match a with
    | .base edge =>
        flushPending flushSteps
          (Hyperedge.map (fun s => (shS s).target) (fun t => (shT t).target) edge)
          (fun i => (shS (edge.1.2 i)).chain.toPending)
          (fun j => (shT (edge.2.2 j)).chain.toPending)
    | .lifted edge prof =>
        .lifted
          (Hyperedge.map (fun s => (shS s).target) (fun t => (shT t).target) edge)
          (shiftProf flushSteps (DelayPort.stepFiber shS edge.1) (DelayPort.stepFiber shT edge.2) prof)
  termination_by structural a

  private def shiftProf (flushSteps : Nat) {SrcOld SrcNew TgtOld TgtNew : Type w}
      {inCOld : SrcOld → ColorTree.{u, w}} {inCNew : SrcNew → ColorTree.{u, w}}
      {outCOld : TgtOld → ColorTree.{u, w}} {outCNew : TgtNew → ColorTree.{u, w}}
      (shS : (s : SrcOld) → DelayPort inCNew (inCOld s))
      (shT : (t : TgtOld) → DelayPort outCNew (outCOld t))
      (P : PolyProfunctor inCOld outCOld) :
      PolyProfunctor inCNew outCNew :=
    match P with
    | .mk K het => .mk K (fun k => shiftArrow flushSteps shS shT (het k))
  termination_by structural P
end

/-! ### 3.3 深度索引定位辅助 `PathAt` -/

/-- 深度精确为 `d` 的定位节点（`none` 不动，`here` 命中 `d = 0`，`step` 深入 `d + 1`） -/
private inductive PathAt : Nat → ColorTree.{u, w} → Type (max (u + 1) (w + 1)) where
  | none {d : Nat} {c : ColorTree.{u, w}} : PathAt d c
  | here {c : ColorTree.{u, w}} : PathAt 0 c
  | step {d : Nat} {O : Type w} {sub : O → ColorTree.{u, w}}
      (o : O) (dec : DecidableEq O) (rest : PathAt d (sub o)) :
      PathAt (d + 1) (.color O sub)

private def ColorPath.toPathAt : {c : ColorTree.{u, w}} → (p : ColorPath.{u, w} c) → PathAt p.depth c
  | _, .here => .here
  | _, @ColorPath.step _ dec _ o rest => .step o dec rest.toPathAt

private def PathAt.flattenOnce : {d : Nat} → {c : ColorTree.{u, w}} → PathAt d c → ColorTree.{u, w}
  | _, c, .none => c
  | _, c, .here => c.flatten
  | _, _, .step (O := O) (sub := sub) o₀ dec rest =>
      letI : DecidableEq O := dec
      .color O (fun o => if o = o₀ then rest.flattenOnce else sub o)

private def PathAt.flattenAll : {d : Nat} → {c : ColorTree.{u, w}} → PathAt d c → ColorTree.{u, w}
  | _, c, .none => c
  | _, c, .here => c.flattenAll
  | _, _, .step (O := O) (sub := sub) o₀ dec rest =>
      letI : DecidableEq O := dec
      .color O (fun o => if o = o₀ then rest.flattenAll else sub o)

private theorem ColorPath.toPathAt_flattenOnce :
    {c : ColorTree.{u, w}} → (p : ColorPath.{u, w} c) → p.toPathAt.flattenOnce = p.flattenOnce
  | _, .here => rfl
  | _, @ColorPath.step _ _ _ _ rest => by
      dsimp only [ColorPath.toPathAt, PathAt.flattenOnce, ColorPath.flattenOnce]
      rw [rest.toPathAt_flattenOnce]

private theorem ColorPath.toPathAt_flattenAll :
    {c : ColorTree.{u, w}} → (p : ColorPath.{u, w} c) → p.toPathAt.flattenAll = p.flattenAll
  | _, .here => rfl
  | _, @ColorPath.step _ _ _ _ rest => by
      dsimp only [ColorPath.toPathAt, PathAt.flattenAll, ColorPath.flattenAll]
      rw [rest.toPathAt_flattenAll]

private def PathAt.stepNext : {m : Nat} → {c : ColorTree.{u, w}} → (pa : PathAt (m + 1) c) →
    (x : c.Obj) → PathAt m (c.subColor x)
  | _, _, .none, _ => .none
  | _, _, .step o₀ dec rest, x =>
      letI : Decidable (x = o₀) := dec x o₀
      if h : x = o₀ then h ▸ rest else .none

private def PathAt.stepOnceObj : {m : Nat} → {c : ColorTree.{u, w}} → (pa : PathAt (m + 1) c) →
    c.Obj → pa.flattenOnce.Obj
  | _, _, .none => id
  | _, _, .step _ _ _ => id

private def PathAt.stepAllObj : {m : Nat} → {c : ColorTree.{u, w}} → (pa : PathAt (m + 1) c) →
    c.Obj → pa.flattenAll.Obj
  | _, _, .none => id
  | _, _, .step _ _ _ => id

private theorem PathAt.stepOnce_subColor :
    {m : Nat} → {c : ColorTree.{u, w}} → (pa : PathAt (m + 1) c) → (x : c.Obj) →
    pa.flattenOnce.subColor (pa.stepOnceObj x) = (pa.stepNext x).flattenOnce
  | _, _, .none, _ => rfl
  | _, _, .step o₀ dec rest, x => by
      letI : Decidable (x = o₀) := dec x o₀
      change (if x = o₀ then rest.flattenOnce else _) =
        (if h : x = o₀ then h ▸ rest else PathAt.none).flattenOnce
      split
      · rename_i h; cases h; rfl
      · rfl

private theorem PathAt.stepAll_subColor :
    {m : Nat} → {c : ColorTree.{u, w}} → (pa : PathAt (m + 1) c) → (x : c.Obj) →
    pa.flattenAll.subColor (pa.stepAllObj x) = (pa.stepNext x).flattenAll
  | _, _, .none, _ => rfl
  | _, _, .step o₀ dec rest, x => by
      letI : Decidable (x = o₀) := dec x o₀
      change (if x = o₀ then rest.flattenAll else _) =
        (if h : x = o₀ then h ▸ rest else PathAt.none).flattenAll
      split
      · rename_i h; cases h; rfl
      · rfl

private def objCast {t₁ t₂ : ColorTree.{u, w}} (h : t₁ = t₂) (x : t₁.Obj) : t₂.Obj := by
  cases h; exact x

private theorem subColor_objCast {t₁ t₂ : ColorTree.{u, w}} (h : t₁ = t₂) (x : t₁.Obj) :
    t₂.subColor (objCast h x) = t₁.subColor x := by
  cases h; rfl

private def castArrowColors {S T : Type w}
    {inC₁ inC₂ : S → ColorTree.{u, w}} {outC₁ outC₂ : T → ColorTree.{u, w}}
    (hIn : inC₁ = inC₂) (hOut : outC₁ = outC₂) :
    PolyArrow inC₁ outC₁ → PolyArrow inC₂ outC₂ := by
  cases hIn; cases hOut; exact id

private def castProfColors {S T : Type w}
    {inC₁ inC₂ : S → ColorTree.{u, w}} {outC₁ outC₂ : T → ColorTree.{u, w}}
    (hIn : inC₁ = inC₂) (hOut : outC₁ = outC₂) :
    PolyProfunctor inC₁ outC₁ → PolyProfunctor inC₂ outC₂ := by
  cases hIn; cases hOut; exact id

/-! ### 3.4 函数 1：`ColoredPolycategory.flattenOnceAt`（指定位置压平一层） -/

private def onceZeroChoice : {c : ColorTree.{u, w}} → PathAt 0 c → c.Obj → Type w
  | _, .none, _ => PUnit.{w + 1}
  | c, .here, x => (c.subColor x).Obj

private def onceZeroMap : {c : ColorTree.{u, w}} → (pa : PathAt 0 c) → (x : c.Obj) →
    onceZeroChoice pa x → pa.flattenOnce.Obj
  | _, .none, x, _ => x
  | c, .here, x, y => c.flattenObjMap x y

private def onceZeroShiftAt {X : Type w} {c : X → ColorTree.{u, w}}
    (pa : (s : X) → PathAt 0 (c s)) (b : Boundary.{w, w} X) (i : b.1)
    (pt : PathAt 0 (c (b.2 i))) (hEq : pt.flattenOnce = (pa (b.2 i)).flattenOnce)
    (x : (c (b.2 i)).Obj) (y : ((c (b.2 i)).subColor x).Obj) :
    DelayPort (fiberColor (fun s => (pa s).flattenOnce) b) (((c (b.2 i)).subColor x).subColor y) :=
  match pt, hEq with
  | .none, hEq =>
      DelayPort.mkSnocEq (inCNew := fiberColor (fun s => (pa s).flattenOnce) b)
        ⟨i, objCast hEq x⟩ (subColor_objCast hEq x) y
  | .here, hEq =>
      DelayPort.mkEq (inCNew := fiberColor (fun s => (pa s).flattenOnce) b)
        ⟨i, objCast hEq ((c (b.2 i)).flattenObjMap x y)⟩
        ((subColor_objCast hEq ((c (b.2 i)).flattenObjMap x y)).trans (ColorTree.flatten_subColor_eq (c (b.2 i)) x y))

private def onceZeroShift {X : Type w} {c : X → ColorTree.{u, w}}
    (pa : (s : X) → PathAt 0 (c s)) (b : Boundary.{w, w} X) (b₂ : Boundary.{w, w} (FiberObj c b)) :
    (p : FiberObj (fiberColor c b) b₂) →
      DelayPort (fiberColor (fun s => (pa s).flattenOnce) b) (fiberColor (fiberColor c b) b₂ p)
  | ⟨q, y⟩ =>
      onceZeroShiftAt pa b (b₂.2 q).1 (pa (b.2 (b₂.2 q).1)) rfl (b₂.2 q).2 y

private def OnceZeroIdx {Src Tgt : Type w} {inC : Src → ColorTree.{u, w}} {outC : Tgt → ColorTree.{u, w}}
    (paS : (s : Src) → PathAt 0 (inC s)) (paT : (t : Tgt) → PathAt 0 (outC t))
    (edge : Hyperedge.{w, w, w} Src Tgt) :
    PolyArrow (fiberColor inC edge.1) (fiberColor outC edge.2) → Type w
  | .base edge₂ =>
      ((p : edge₂.1.1) → onceZeroChoice (paS (edge.1.2 (edge₂.1.2 p).1)) (edge₂.1.2 p).2) ×
      ((q : edge₂.2.1) → onceZeroChoice (paT (edge.2.2 (edge₂.2.2 q).1)) (edge₂.2.2 q).2)
  | .lifted _ prof₂ => match prof₂ with | .mk K₂ _ => K₂

private def onceZeroInner {Src Tgt : Type w} {inC : Src → ColorTree.{u, w}} {outC : Tgt → ColorTree.{u, w}}
    (flushDelay : Bool)
    (paS : (s : Src) → PathAt 0 (inC s)) (paT : (t : Tgt) → PathAt 0 (outC t))
    (edge : Hyperedge.{w, w, w} Src Tgt) :
    (a : PolyArrow (fiberColor inC edge.1) (fiberColor outC edge.2)) →
    OnceZeroIdx paS paT edge a →
    PolyArrow (fiberColor (fun s => (paS s).flattenOnce) edge.1)
              (fiberColor (fun t => (paT t).flattenOnce) edge.2)
  | .base (⟨I₂, f₂⟩, ⟨J₂, g₂⟩), (s, t) =>
      .base
        (⟨I₂, fun p => ⟨(f₂ p).1, onceZeroMap (paS (edge.1.2 (f₂ p).1)) (f₂ p).2 (s p)⟩⟩,
         ⟨J₂, fun q => ⟨(g₂ q).1, onceZeroMap (paT (edge.2.2 (g₂ q).1)) (g₂ q).2 (t q)⟩⟩)
  | .lifted edge₂ (.mk _ het₂), k₂ =>
      shiftArrow (if flushDelay then 1 else 0)
        (onceZeroShift paS edge.1 edge₂.1) (onceZeroShift paT edge.2 edge₂.2) (het₂ k₂)

mutual
  private def rewriteArrowOnce (flushDelay : Bool)
      {d : Nat} {Src Tgt : Type w} {inC : Src → ColorTree.{u, w}} {outC : Tgt → ColorTree.{u, w}}
      (paS : (s : Src) → PathAt d (inC s)) (paT : (t : Tgt) → PathAt d (outC t))
      (a : PolyArrow inC outC) :
      PolyArrow (fun s => (paS s).flattenOnce) (fun t => (paT t).flattenOnce) :=
    match a with
    | .base edge => .base edge
    | .lifted edge prof =>
        match d, paS, paT with
        | 0, paS, paT =>
            match prof with
            | .mk K het =>
                .lifted edge
                  (.mk ((k : K) × OnceZeroIdx paS paT edge (het k))
                    (fun ⟨k, idx⟩ => onceZeroInner flushDelay paS paT edge (het k) idx))
        | _ + 1, paS, paT =>
            let rS : FiberObj inC edge.1 → FiberObj (fun s => (paS s).flattenOnce) edge.1 :=
              fun ⟨i, x⟩ => ⟨i, (paS (edge.1.2 i)).stepOnceObj x⟩
            let rT : FiberObj outC edge.2 → FiberObj (fun t => (paT t).flattenOnce) edge.2 :=
              fun ⟨j, y⟩ => ⟨j, (paT (edge.2.2 j)).stepOnceObj y⟩
            let subS : (p : FiberObj inC edge.1) → PathAt _ (fiberColor inC edge.1 p) :=
              fun ⟨i, x⟩ => (paS (edge.1.2 i)).stepNext x
            let subT : (q : FiberObj outC edge.2) → PathAt _ (fiberColor outC edge.2 q) :=
              fun ⟨j, y⟩ => (paT (edge.2.2 j)).stepNext y
            .lifted edge
              (pushProf rS rT
                (castProfColors
                  (funext fun ⟨i, x⟩ => ((paS (edge.1.2 i)).stepOnce_subColor x).symm)
                  (funext fun ⟨j, y⟩ => ((paT (edge.2.2 j)).stepOnce_subColor y).symm)
                  (rewriteProfOnce flushDelay subS subT prof)))
  termination_by structural a

  private def rewriteProfOnce (flushDelay : Bool)
      {d : Nat} {Src Tgt : Type w} {inC : Src → ColorTree.{u, w}} {outC : Tgt → ColorTree.{u, w}}
      (paS : (s : Src) → PathAt d (inC s)) (paT : (t : Tgt) → PathAt d (outC t))
      (P : PolyProfunctor inC outC) :
      PolyProfunctor (fun s => (paS s).flattenOnce) (fun t => (paT t).flattenOnce) :=
    match P with
    | .mk K het => .mk K (fun k => rewriteArrowOnce flushDelay paS paT (het k))
  termination_by structural P
end

/-- **函数 1：按 `ColorTree` 路径在指定位置压平一层**（如 `{{1, 2}, {{a, b}, c}} ↦ {1, 2, {a, b}, c}`，其余位置不动） -/
def ColoredPolycategory.flattenOnceAt : {c : ColorTree.{u, w}} →
    (path : ColorPath.{u, w} c) → ColoredPolycategory.{u, w} c →
    (flushDelay : Bool := true) → ColoredPolycategory.{u, w} path.flattenOnce
  | _, .here, E, _ => E.flatten
  | _, @ColorPath.step O dec sub o₀ rest, E, flushDelay =>
      letI : DecidableEq O := dec
      let pa : (o : O) → PathAt rest.depth (sub o) := fun o =>
        if h : o = o₀ then h ▸ rest.toPathAt else .none
      have hColor : (fun o => (pa o).flattenOnce) = (fun o => if o = o₀ then rest.flattenOnce else sub o) :=
        funext fun o => by
          dsimp only [pa]
          by_cases h : o = o₀
          · simp only [h, ↓reduceDIte, ↓reduceIte]; cases h; exact rest.toPathAt_flattenOnce
          · simp only [h, ↓reduceDIte, ↓reduceIte]; rfl
      .color
        (fun o =>
          if h : o = o₀ then
            (by simp only [h, ↓reduceIte] :
              rest.flattenOnce = (if o = o₀ then rest.flattenOnce else sub o)) ▸
              ((E.subFiber o₀).flattenOnceAt rest flushDelay)
          else
            (by simp only [h, ↓reduceIte] :
              sub o = (if o = o₀ then rest.flattenOnce else sub o)) ▸
              (E.subFiber o))
        E.ArrowIdx
        (fun a => castArrowColors hColor hColor (rewriteArrowOnce flushDelay pa pa (E.arrowAt a)))

/-! ### 3.5 函数 2：`ColoredPolycategory.flattenAllAt`（指定位置彻底全压平） -/

/-- 全压平目标层端口状态：`leaf` 累积目标子树叶坐标，`kept` 用 `DelayPort` 无损暂存兄弟分支错层坐标 -/
private inductive AllPort {SrcNew : Type w} (inCNew : SrcNew → ColorTree.{u, w}) :
    ColorTree.{u, w} → Type (max (u + 1) (w + 1)) where
  | leaf {c : ColorTree.{u, w}} (build : c.LeafIdx → SrcNew) : AllPort inCNew c
  | kept {c : ColorTree.{u, w}} (dp : DelayPort inCNew c) : AllPort inCNew c

private def allPortStepAt {SrcNew : Type w} {inCNew : SrcNew → ColorTree.{u, w}}
    {c : ColorTree.{u, w}} : AllPort inCNew c → (x : c.Obj) → AllPort inCNew (c.subColor x)
  | .leaf build, x => .leaf (fun l => build (c.packLeaf x l))
  | .kept ⟨s, ch⟩, x => .kept ⟨s, ch.snoc x⟩

private def AllPort.step {SrcOld SrcNew : Type w}
    {inCOld : SrcOld → ColorTree.{u, w}} {inCNew : SrcNew → ColorTree.{u, w}}
    (ap : (s : SrcOld) → AllPort inCNew (inCOld s)) (b : Boundary.{w, w} SrcOld) :
    (p : FiberObj inCOld b) → AllPort inCNew (fiberColor inCOld b p)
  | ⟨i, x⟩ => allPortStepAt (ap (b.2 i)) x

private def AllPort.LeafChoice {SrcNew : Type w} {inCNew : SrcNew → ColorTree.{u, w}}
    {c : ColorTree.{u, w}} : AllPort inCNew c → Type w
  | .leaf _ => c.LeafIdx
  | .kept _ => PUnit.{w + 1}

private def AllPort.pickTarget {SrcNew : Type w} {inCNew : SrcNew → ColorTree.{u, w}}
    {c : ColorTree.{u, w}} : (ap : AllPort inCNew c) → ap.LeafChoice → SrcNew
  | .leaf build, l => build l
  | .kept dp, _ => dp.target

private def AllPort.pending {SrcNew : Type w} {inCNew : SrcNew → ColorTree.{u, w}}
    {c : ColorTree.{u, w}} : (ap : AllPort inCNew c) → (ch : ap.LeafChoice) → Pending (inCNew (ap.pickTarget ch))
  | .leaf _, _ => .done
  | .kept dp, _ => dp.chain.toPending

mutual
  private def AllZeroIdx {SrcOld SrcNew TgtOld TgtNew : Type w}
      {inCOld : SrcOld → ColorTree.{u, w}} {inCNew : SrcNew → ColorTree.{u, w}}
      {outCOld : TgtOld → ColorTree.{u, w}} {outCNew : TgtNew → ColorTree.{u, w}}
      (apS : (s : SrcOld) → AllPort inCNew (inCOld s))
      (apT : (t : TgtOld) → AllPort outCNew (outCOld t)) :
      PolyArrow inCOld outCOld → Type w
    | .base edge =>
        ((i : edge.1.1) → (apS (edge.1.2 i)).LeafChoice) ×
        ((j : edge.2.1) → (apT (edge.2.2 j)).LeafChoice)
    | .lifted edge prof =>
        AllZeroProfIdx (AllPort.step apS edge.1) (AllPort.step apT edge.2) prof

  private def AllZeroProfIdx {SrcOld SrcNew TgtOld TgtNew : Type w}
      {inCOld : SrcOld → ColorTree.{u, w}} {inCNew : SrcNew → ColorTree.{u, w}}
      {outCOld : TgtOld → ColorTree.{u, w}} {outCNew : TgtNew → ColorTree.{u, w}}
      (apS : (s : SrcOld) → AllPort inCNew (inCOld s))
      (apT : (t : TgtOld) → AllPort outCNew (outCOld t)) :
      PolyProfunctor inCOld outCOld → Type w
    | .mk K het => (k : K) × AllZeroIdx apS apT (het k)
end

mutual
  private def allZeroArrow (flushDelay : Bool) (depthSoFar : Nat)
      {SrcOld SrcNew TgtOld TgtNew : Type w}
      {inCOld : SrcOld → ColorTree.{u, w}} {inCNew : SrcNew → ColorTree.{u, w}}
      {outCOld : TgtOld → ColorTree.{u, w}} {outCNew : TgtNew → ColorTree.{u, w}}
      (apS : (s : SrcOld) → AllPort inCNew (inCOld s))
      (apT : (t : TgtOld) → AllPort outCNew (outCOld t)) :
      (a : PolyArrow inCOld outCOld) → AllZeroIdx apS apT a → PolyArrow inCNew outCNew
    | .base edge => fun (chS, chT) =>
        flushPending (if flushDelay then depthSoFar else 0)
          (⟨edge.1.1, fun i => (apS (edge.1.2 i)).pickTarget (chS i)⟩,
           ⟨edge.2.1, fun j => (apT (edge.2.2 j)).pickTarget (chT j)⟩)
          (fun i => (apS (edge.1.2 i)).pending (chS i))
          (fun j => (apT (edge.2.2 j)).pending (chT j))
    | .lifted edge prof => fun idx =>
        allZeroProf flushDelay (depthSoFar + 1) (AllPort.step apS edge.1) (AllPort.step apT edge.2) prof idx

  private def allZeroProf (flushDelay : Bool) (depthSoFar : Nat)
      {SrcOld SrcNew TgtOld TgtNew : Type w}
      {inCOld : SrcOld → ColorTree.{u, w}} {inCNew : SrcNew → ColorTree.{u, w}}
      {outCOld : TgtOld → ColorTree.{u, w}} {outCNew : TgtNew → ColorTree.{u, w}}
      (apS : (s : SrcOld) → AllPort inCNew (inCOld s))
      (apT : (t : TgtOld) → AllPort outCNew (outCOld t)) :
      (P : PolyProfunctor inCOld outCOld) → AllZeroProfIdx apS apT P → PolyArrow inCNew outCNew
    | .mk _ het => fun ⟨k, idx'⟩ => allZeroArrow flushDelay depthSoFar apS apT (het k) idx'
end

private def initAllPortAt {X : Type w} {c : X → ColorTree.{u, w}}
    (pa : (s : X) → PathAt 0 (c s)) (b : Boundary.{w, w} X) (i : b.1)
    (pt : PathAt 0 (c (b.2 i))) (hEq : pt.flattenAll = (pa (b.2 i)).flattenAll)
    (x : (c (b.2 i)).Obj) :
    AllPort (fiberColor (fun s => (pa s).flattenAll) b) ((c (b.2 i)).subColor x) :=
  match pt, hEq with
  | .none, hEq =>
      .kept (DelayPort.mkEq (inCNew := fiberColor (fun s => (pa s).flattenAll) b)
        ⟨i, objCast hEq x⟩ (subColor_objCast hEq x))
  | .here, hEq =>
      .leaf fun l =>
        ⟨i, objCast hEq (cast (ColorTree.flattenAll_obj (c (b.2 i))).symm ((c (b.2 i)).packLeaf x l))⟩

private def initAllPort {X : Type w} {c : X → ColorTree.{u, w}}
    (pa : (s : X) → PathAt 0 (c s)) (b : Boundary.{w, w} X) :
    (p : FiberObj c b) →
      AllPort (fiberColor (fun s => (pa s).flattenAll) b) (fiberColor c b p)
  | ⟨i, x⟩ => initAllPortAt pa b i (pa (b.2 i)) rfl x

mutual
  private def rewriteArrowAll (flushDelay : Bool)
      {d : Nat} {Src Tgt : Type w} {inC : Src → ColorTree.{u, w}} {outC : Tgt → ColorTree.{u, w}}
      (paS : (s : Src) → PathAt d (inC s)) (paT : (t : Tgt) → PathAt d (outC t))
      (a : PolyArrow inC outC) :
      PolyArrow (fun s => (paS s).flattenAll) (fun t => (paT t).flattenAll) :=
    match a with
    | .base edge => .base edge
    | .lifted edge prof =>
        match d, paS, paT with
        | 0, paS, paT =>
            let apS := initAllPort paS edge.1
            let apT := initAllPort paT edge.2
            .lifted edge
              (.mk (AllZeroProfIdx apS apT prof)
                (fun idx => allZeroProf flushDelay 0 apS apT prof idx))
        | _ + 1, paS, paT =>
            let rS : FiberObj inC edge.1 → FiberObj (fun s => (paS s).flattenAll) edge.1 :=
              fun ⟨i, x⟩ => ⟨i, (paS (edge.1.2 i)).stepAllObj x⟩
            let rT : FiberObj outC edge.2 → FiberObj (fun t => (paT t).flattenAll) edge.2 :=
              fun ⟨j, y⟩ => ⟨j, (paT (edge.2.2 j)).stepAllObj y⟩
            let subS : (p : FiberObj inC edge.1) → PathAt _ (fiberColor inC edge.1 p) :=
              fun ⟨i, x⟩ => (paS (edge.1.2 i)).stepNext x
            let subT : (q : FiberObj outC edge.2) → PathAt _ (fiberColor outC edge.2 q) :=
              fun ⟨j, y⟩ => (paT (edge.2.2 j)).stepNext y
            .lifted edge
              (pushProf rS rT
                (castProfColors
                  (funext fun ⟨i, x⟩ => ((paS (edge.1.2 i)).stepAll_subColor x).symm)
                  (funext fun ⟨j, y⟩ => ((paT (edge.2.2 j)).stepAll_subColor y).symm)
                  (rewriteProfAll flushDelay subS subT prof)))
  termination_by structural a

  private def rewriteProfAll (flushDelay : Bool)
      {d : Nat} {Src Tgt : Type w} {inC : Src → ColorTree.{u, w}} {outC : Tgt → ColorTree.{u, w}}
      (paS : (s : Src) → PathAt d (inC s)) (paT : (t : Tgt) → PathAt d (outC t))
      (P : PolyProfunctor inC outC) :
      PolyProfunctor (fun s => (paS s).flattenAll) (fun t => (paT t).flattenAll) :=
    match P with
    | .mk K het => .mk K (fun k => rewriteArrowAll flushDelay paS paT (het k))
  termination_by structural P
end

/-- **函数 2：按 `ColorTree` 路径在指定位置彻底全压平**（不管该束内部多复杂全压成单层单点，其余位置完全不动） -/
def ColoredPolycategory.flattenAllAt : {c : ColorTree.{u, w}} →
    (path : ColorPath.{u, w} c) → ColoredPolycategory.{u, w} c →
    (flushDelay : Bool := true) → ColoredPolycategory.{u, w} path.flattenAll
  | _, .here, E, _ => E.flattenAll
  | _, @ColorPath.step O dec sub o₀ rest, E, flushDelay =>
      letI : DecidableEq O := dec
      let pa : (o : O) → PathAt rest.depth (sub o) := fun o =>
        if h : o = o₀ then h ▸ rest.toPathAt else .none
      have hColor : (fun o => (pa o).flattenAll) = (fun o => if o = o₀ then rest.flattenAll else sub o) :=
        funext fun o => by
          dsimp only [pa]
          by_cases h : o = o₀
          · simp only [h, ↓reduceDIte, ↓reduceIte]; cases h; exact rest.toPathAt_flattenAll
          · simp only [h, ↓reduceDIte, ↓reduceIte]; rfl
      .color
        (fun o =>
          if h : o = o₀ then
            (by simp only [h, ↓reduceIte] :
              rest.flattenAll = (if o = o₀ then rest.flattenAll else sub o)) ▸
              ((E.subFiber o₀).flattenAllAt rest flushDelay)
          else
            (by simp only [h, ↓reduceIte] :
              sub o = (if o = o₀ then rest.flattenAll else sub o)) ▸
              (E.subFiber o))
        E.ArrowIdx
        (fun a => castArrowColors hColor hColor (rewriteArrowAll flushDelay pa pa (E.arrowAt a)))

end LojitaCtx.ColoredPolycategory
