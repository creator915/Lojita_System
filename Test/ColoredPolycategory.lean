import LojitaCtx.ColoredPolycategory

/-!
# `LojitaCtx.ColoredPolycategory` 端到端构造与反例验证

检验以下五项核心性质：
1. **单点无内部信息**：`2 + 2` 与 `2 * 2` 的超边定义相等（`rfl`），无需额外交换公理；
2. **提升产生区分度（`ColoredPolycategory.lift`）**：将单点 `N` 提升为自然数集后，`^2` 与 `^3` 成为可严格区分的不同 `PolyProfunctor`；
3. **多层嵌套提升（“色里又有色”）与保色函子复合**：两层嵌套色块上的 `ColorFunctor.id` / `ColorFunctor.comp`；
4. **虚装备与统一交换图判定**：同时跑通图 1（`FunctorSquareCommutes`）、图 2（`ProarrowSquareCommutes`）、有向 2-胞腔（`VirtualCell`）与笛卡尔拉回（`restrictCartCell`、`CartesianSquare`）；
5. **非交换反例证伪（`: False`）**：`(· + 1)` 与 `(· * 2)` 在 `SquareCommutes` 下不可交换，证明判定具有真实区分度。
-/

namespace Test.ColoredPolycategory

open LojitaCtx.ColoredPolycategory

/-! ## 1. 单点层：`2 + 2 = 2 * 2` 定义相等（无公理负担） -/

theorem point_add_mul_rfl :
    Hyperedge.binary.{0, 0, 0} (2 : Nat) 2 (2 + 2) =
    Hyperedge.binary.{0, 0, 0} (2 : Nat) 2 (2 * 2) :=
  rfl

/-! ## 2. `ColoredPolycategory.lift`：单点 `N` 提升为自然数复范畴，`^2` 与 `^3` 严格可区分 -/

/-- 底空间 `B`：仅含单个对象 `N` 与一条自箭头 `N → N` 的有色复范畴 -/
def baseN : ColoredPolycategory.{0, 0} (ColorTree.mono PUnit (fun _ => "N")) :=
  ColoredPolycategory.mono PUnit (fun _ => "N") PUnit (fun _ => Hyperedge.unary PUnit.unit PUnit.unit)

abbrev natTree : ColorTree.{0, 0} := ColorTree.mono Nat id
abbrev natCat : ColoredPolycategory.{0, 0} natTree :=
  ColoredPolycategory.ofType Nat PEmpty PEmpty.elim

abbrev natMap (fn : Nat → Nat) : ColorMap natTree natTree :=
  .color fn (fun n => .point n (fn n))

def natEndo (fn : Nat → Nat) : ColorFunctor (natMap fn) natCat natCat :=
  .color (fun n => .point n (fn n)) PEmpty.elim (fun a => PEmpty.elim a)

abbrev sqMap   : ColorMap natTree natTree := natMap (fun n => n ^ 2)
abbrev cubeMap : ColorMap natTree natTree := natMap (fun n => n ^ 3)
abbrev incMap  : ColorMap natTree natTree := natMap (fun n => n + 1)
abbrev dblMap  : ColorMap natTree natTree := natMap (fun n => n * 2)

def sqFunctor   : ColorFunctor sqMap   natCat natCat := natEndo (fun n => n ^ 2)
def cubeFunctor : ColorFunctor cubeMap natCat natCat := natEndo (fun n => n ^ 3)
def incFunctor  : ColorFunctor incMap  natCat natCat := natEndo (fun n => n + 1)
def dblFunctor  : ColorFunctor dblMap  natCat natCat := natEndo (fun n => n * 2)

/-- 通过 `ColoredPolycategory.lift` 把 `baseN` 提升为包含 `^2` 与 `^3` 两条不同跨块 `PolyProfunctor` 的有色复范畴 -/
def liftedNSpec : LiftSpec.{0, 0} baseN where
  subColor := fun _ => natTree
  objCat := fun _ => natCat
  L := fun _ => Bool
  arrowProf := fun _ b =>
    let fn : Nat → Nat := if b then (fun n => n ^ 2) else (fun n => n ^ 3)
    .mk Nat (fun n => .base (Hyperedge.unary ⟨PUnit.unit, n⟩ ⟨PUnit.unit, fn n⟩))

def liftedNCat : ColoredPolycategory.{0, 0} (.color PUnit (fun _ => natTree)) :=
  baseN.lift liftedNSpec

/-- 在提升后的 `liftedNCat` 中，`^2`（`true`）包含 `(2) -> (4)` 而 `^3`（`false`）不含，故二者严格不同 -/
theorem sq_ne_cube_lifted :
    liftedNSpec.arrowProf PUnit.unit true ≠ liftedNSpec.arrowProf PUnit.unit false := by
  intro h
  have hEx :
      (match liftedNSpec.arrowProf PUnit.unit true with
       | .mk _ het => ∃ k, (het k).edge = Hyperedge.unary ⟨PUnit.unit, (2 : Nat)⟩ ⟨PUnit.unit, (4 : Nat)⟩) :=
    ⟨2, rfl⟩
  rw [h] at hEx
  rcases hEx with ⟨n, hn⟩
  dsimp only [liftedNSpec, PolyArrow.edge, Hyperedge.unary, Boundary.unit] at hn
  have h1 := congrArg Prod.fst hn
  have h2 := congrArg Prod.snd hn
  injection h1 with _ hf1
  injection h2 with _ hf2
  have hnEq : n = 2 := congrArg Sigma.snd (congrFun hf1 PUnit.unit)
  have hOut : n ^ 3 = 4 := congrArg Sigma.snd (congrFun hf2 PUnit.unit)
  subst hnEq
  exact absurd hOut (by decide)

/-! ## 3. 两层嵌套提升（“色里又有色”）与保色函子复合 -/

def nestedTree : ColorTree.{0, 0} := .color PUnit (fun _ => natTree)

def nestedFunctor : ColorFunctor (.color _root_.id (fun _ => sqMap)) liftedNCat liftedNCat :=
  .color (fun _ => sqFunctor) _root_.id (fun
    | ⟨PUnit.unit, true⟩ =>
        .lifted _ _ (Hyperedge.unary PUnit.unit PUnit.unit)
          (.mk (fun n => n ^ 2) (fun n =>
            .baseOfEq _ _ (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (funext fun _ =>
              Sigma.ext rfl (heq_of_eq (rfl : (n ^ 2) ^ 2 = (n ^ 2) ^ 2))))))))
    | ⟨PUnit.unit, false⟩ =>
        .lifted _ _ (Hyperedge.unary PUnit.unit PUnit.unit)
          (.mk (fun n => n ^ 2) (fun n => by
            have heq : (n ^ 3) ^ 2 = (n ^ 2) ^ 3 := by
              simp only [← Nat.pow_mul, Nat.mul_comm]
            exact .baseOfEq _ _ (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (funext fun _ =>
              Sigma.ext rfl (heq_of_eq heq))))))))

def nestedComp : BundledColorFunctor liftedNCat liftedNCat :=
  BundledColorFunctor.comp ⟨_, nestedFunctor⟩ (BundledColorFunctor.id liftedNCat)

/-! ## 4. 虚装备：图 1、图 2、有向 2-胞腔、笛卡尔拉回与 `ProEquiv` 等价律 -/

/-- 图 2 有向 2-胞腔 `VirtualCell`：`sq_*` 沿 `(·)^3` 推下仍落在 `sq_*` 中 -/
def diag2Cell : VirtualCell cubeMap cubeMap (.single (companion sqMap)) (companion sqMap) :=
  .mk (fun n => n ^ 3) (fun n => by
    have heq : (n ^ 2) ^ 3 = (n ^ 3) ^ 2 := by simp only [← Nat.pow_mul, Nat.mul_comm]
    exact .baseOfEq _ _ (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (funext fun _ => heq)))))

/-- 图 1 交换图：`sq` 与 `cube` 构成可交换保色函子方块 -/
def diag1Commutes : FunctorSquareCommutes sqFunctor sqFunctor cubeFunctor cubeFunctor where
  toFun := .mk
    (fun ⟨n, _, _⟩ => ⟨n, n ^ 3, ⟨⟨⟨rfl, rfl⟩⟩⟩⟩)
    (fun ⟨n, k₂, ⟨⟨⟨_, hMid⟩⟩⟩⟩ => by
      dsimp only [ColorMap.isPoint, PolyArrow.edge, Hyperedge.unary, Boundary.unit] at hMid
      injection hMid with _ hf
      cases congrFun hf PUnit.unit
      have heq : (n ^ 2) ^ 3 = (n ^ 3) ^ 2 := by simp only [← Nat.pow_mul, Nat.mul_comm]
      exact .baseOfEq _ _ (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (funext fun _ => heq)))))
  invFun := .mk
    (fun ⟨n, _, _⟩ => ⟨n, n ^ 2, ⟨⟨⟨rfl, rfl⟩⟩⟩⟩)
    (fun ⟨n, k₂, ⟨⟨⟨_, hMid⟩⟩⟩⟩ => by
      dsimp only [ColorMap.isPoint, PolyArrow.edge, Hyperedge.unary, Boundary.unit] at hMid
      injection hMid with _ hf
      cases congrFun hf PUnit.unit
      have heq : (n ^ 3) ^ 2 = (n ^ 2) ^ 3 := by simp only [← Nat.pow_mul, Nat.mul_comm]
      exact .baseOfEq _ _ (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (funext fun _ => heq)))))

/-- 图 2 路径交换（直接复用统一 `ProarrowSquareCommutes`） -/
def diag2Commutes :
    ProarrowSquareCommutes (companion sqMap) (companion sqMap) cubeFunctor cubeFunctor :=
  diag1Commutes

/-- `ProEquiv` 等价律检验 -/
def diag1ReflTrans :
    ProEquiv (evalChain ((ProChain.single (companion sqMap)).snoc (companion cubeMap)))
      (evalChain (.cons (companion cubeMap) (.single (companion sqMap)))) :=
  (ProEquiv.refl _).trans diag1Commutes

/-- 笛卡尔拉回限制 `restrict` 及其典范笛卡尔 2-胞腔 `restrictCartCell` -/
def sqRestricted : Proarrow natTree natTree :=
  restrict cubeMap cubeMap (companion sqMap)

def sqRestrictCell : VirtualCell cubeMap cubeMap (.single sqRestricted) (companion sqMap) :=
  restrictCartCell cubeMap cubeMap (companion sqMap)

def sqRestrictCartesian : CartesianSquare cubeMap cubeMap sqRestricted (companion sqMap) :=
  ProEquiv.refl sqRestricted

/-! ## 5. 非交换反例证伪：`inc(n) = n + 1` 与 `dbl(n) = n * 2` 不可交换 -/

theorem inc_dbl_not_commutes :
    FunctorSquareCommutes incFunctor incFunctor dblFunctor dblFunctor → False := by
  intro hComm
  cases hComm.toFun with
  | mk mapK hetM =>
      -- 取顶-右路径中从 0 出发的一步：`0 --(+1)--> 1 --(*2)--> 2`
      let k0 : (k₁ : Nat) × (k₂ : Nat) ×
          Composable
            (PolyArrow.base (inC := natTree.subColor) (outC := natTree.subColor) (Hyperedge.unary k₁ (k₁ + 1)))
            (PolyArrow.base (inC := natTree.subColor) (outC := natTree.subColor) (Hyperedge.unary k₂ (k₂ * 2))) :=
        ⟨0, 1, ⟨⟨⟨rfl, rfl⟩⟩⟩⟩
      have hEdge := PolyArrowMap.edge_eq (hetM k0)
      rcases hK : mapK k0 with ⟨a, b, ⟨⟨⟨_, hMid⟩⟩⟩⟩
      rw [hK] at hEdge
      dsimp only [ColorMap.isPoint, ColorMap.id, ColorMap.mapObj, PolyArrow.edge,
        Hyperedge.map, Boundary.map, Hyperedge.unary, Boundary.unit, composeArrow] at hEdge hMid
      have h1 : (⟨PUnit, fun _ => (0 : Nat)⟩ : Boundary.{0, 0} Nat) = ⟨PUnit, fun _ => a⟩ :=
        congrArg Prod.fst hEdge
      have h2 : (⟨PUnit, fun _ => (1 * 2 : Nat)⟩ : Boundary.{0, 0} Nat) = ⟨PUnit, fun _ => b + 1⟩ :=
        congrArg Prod.snd hEdge
      injection h1 with _ hf1
      injection h2 with _ hf2
      injection hMid with _ hfMid
      have ha : (0 : Nat) = a := congrFun hf1 PUnit.unit
      have hb : (1 * 2 : Nat) = b + 1 := congrFun hf2 PUnit.unit
      have hab : a * 2 = b := congrFun hfMid PUnit.unit
      subst ha
      subst hab
      exact absurd hb (by decide)

/-! ## 6. 按 `ColorTree` 路径精准压平：`flattenOnceAt`（压平一层）与 `flattenAllAt`（全压平） -/

/-- 2 层示例 `parityCat`：按奇偶（`Bool`）分色的自然数复范畴，同时含块内垂直箭头（`+2`）与跨块水平箭头（`+1`） -/
def parityFiber : Bool → ColoredPolycategory.{0, 0} natTree :=
  fun _ => ColoredPolycategory.ofType Nat Nat (fun k => Hyperedge.unary k (k + 1))

def parityCat : ColoredPolycategory.{0, 0} (.color Bool (fun _ => natTree)) :=
  .color parityFiber Bool (fun
    | false =>
        .lifted (Hyperedge.unary false true)
          (.mk Nat (fun k => .base (Hyperedge.unary ⟨PUnit.unit, k⟩ ⟨PUnit.unit, k⟩)))
    | true =>
        .lifted (Hyperedge.unary true false)
          (.mk Nat (fun k => .base (Hyperedge.unary ⟨PUnit.unit, k⟩ ⟨PUnit.unit, k + 1⟩))))

/-- 根节点压平一层 `parityCat.flattenOnceAt .here`：合并块内（`.inl`）与跨块（`.inr`）多箭头 -/
def parityFlat : ColoredPolycategory.{0, 0} (ColorPath.here (c := .color Bool (fun _ => natTree))).flattenOnce :=
  parityCat.flattenOnceAt .here

theorem parityFlat_vertical_edge (k : Nat) :
    (parityFlat.arrowAt (.inl ⟨false, k⟩)).edge =
    Hyperedge.unary (⟨false, k⟩ : (_ : Bool) × Nat) ⟨false, k + 1⟩ :=
  rfl

theorem parityFlat_horizontal_edge (k : Nat) :
    (parityFlat.arrowAt (.inr ⟨false, k⟩)).edge =
    Hyperedge.unary (⟨false, k⟩ : (_ : Bool) × Nat) ⟨true, k⟩ :=
  rfl

/-- 1 层自然数步进复范畴（含 `+2` 与 `+1` 两种超边），彻底脱离原 `Bool` 奇偶纤维化 -/
def natStepCat : ColoredPolycategory.{0, 0} natTree :=
  ColoredPolycategory.ofType Nat (Bool × Nat) (fun
    | (false, n) => Hyperedge.unary n (n + 2)
    | (true, n)  => Hyperedge.unary n (n + 1))

def parityDecode : ((_ : Bool) × Nat) → Nat
  | ⟨false, k⟩ => 2 * k
  | ⟨true, k⟩  => 2 * k + 1

/-- 压平后可自由构造保色函子 `parityFlat → natStepCat`，将原块内 `+2` 与原跨块 `+1` 统一映入同一层 -/
def parityFlatToNat :
    ColorFunctor
      (.color parityDecode (fun ⟨b, k⟩ => .point k (parityDecode ⟨b, k⟩)))
      parityFlat natStepCat :=
  .color (fun ⟨b, k⟩ => .point k (parityDecode ⟨b, k⟩))
    (fun
      | .inl ⟨false, (k : Nat)⟩ => (false, 2 * k)
      | .inl ⟨true, (k : Nat)⟩  => (false, 2 * k + 1)
      | .inr ⟨false, (k : Nat)⟩ => (true, 2 * k)
      | .inr ⟨true, (k : Nat)⟩  => (true, 2 * k + 1))
    (fun
      | .inl ⟨false, (k : Nat)⟩ =>
          .baseOfEq _ _ (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (funext fun _ => by
            dsimp only [Hyperedge.map, Boundary.map, Hyperedge.unary, Boundary.unit, parityDecode]; omega))))
      | .inl ⟨true, (k : Nat)⟩ =>
          .baseOfEq _ _ (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (funext fun _ => by
            dsimp only [Hyperedge.map, Boundary.map, Hyperedge.unary, Boundary.unit, parityDecode]; omega))))
      | .inr ⟨false, (k : Nat)⟩ =>
          .baseOfEq _ _ (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (funext fun _ => rfl))))
      | .inr ⟨true, (k : Nat)⟩ =>
          .baseOfEq _ _ (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (funext fun _ => by
            dsimp only [Hyperedge.map, Boundary.map, Hyperedge.unary, Boundary.unit, parityDecode]; omega)))))

/-- 集合类比测试 `{{1, 2}, {{a, b}, c}}`：验证 `flattenOnceAt` 与 `flattenAllAt` 的精确区别 -/
def abTree : ColorTree.{0, 0} :=
  ColorTree.mono Bool (fun b => if b then "b" else "a")

def abCat : ColoredPolycategory.{0, 0} abTree :=
  ColoredPolycategory.mono Bool (fun b => if b then "b" else "a") PEmpty PEmpty.elim

def nestedRightSub : Bool → ColorTree.{0, 0}
  | false => abTree        -- `{a, b}`
  | true  => .point "c"    -- `c`

def nestedRightCat : ColoredPolycategory.{0, 0} (.color Bool nestedRightSub) :=
  .color (fun | false => abCat | true => .point "c") PEmpty PEmpty.elim

def set12Tree : ColorTree.{0, 0} :=
  ColorTree.mono Bool (fun b => if b then "2" else "1")

def set12Cat : ColoredPolycategory.{0, 0} set12Tree :=
  ColoredPolycategory.mono Bool (fun b => if b then "2" else "1") PEmpty PEmpty.elim

def nestedSetSub : Bool → ColorTree.{0, 0}
  | false => set12Tree                   -- `{1, 2}`
  | true  => .color Bool nestedRightSub  -- `{{a, b}, c}`

def nestedSetTree : ColorTree.{0, 0} := .color Bool nestedSetSub

def nestedSetCat : ColoredPolycategory.{0, 0} nestedSetTree :=
  .color (fun | false => set12Cat | true => nestedRightCat) PEmpty PEmpty.elim

/-- `flattenOnceAt .here`：`{{1, 2}, {{a, b}, c}} ↦ {1, 2, {a, b}, c}`（`{a, b}` 仍保持为色块！） -/
def nestedSetOnceRoot :=
  nestedSetCat.flattenOnceAt .here

theorem nestedSetOnceRoot_1_is_point :
    (ColorPath.here (c := nestedSetTree)).flattenOnce.subColor ⟨false, false⟩ = .point "1" :=
  rfl

theorem nestedSetOnceRoot_ab_still_color :
    (ColorPath.here (c := nestedSetTree)).flattenOnce.subColor ⟨true, false⟩ = abTree :=
  rfl

theorem nestedSetOnceRoot_c_is_point :
    (ColorPath.here (c := nestedSetTree)).flattenOnce.subColor ⟨true, true⟩ = .point "c" :=
  rfl

/-- `flattenAllAt .here`：`{{1, 2}, {{a, b}, c}} ↦ {1, 2, a, b, c}`（所有叶节点全落为单点） -/
def nestedSetAllRoot :=
  nestedSetCat.flattenAllAt .here

theorem nestedSetAllRoot_every_leaf_is_point (l : nestedSetAllRoot.Obj) :
    ((ColorPath.here (c := nestedSetTree)).flattenAll.subColor l).isColor = false := by
  rcases l with ⟨b, l⟩
  cases b with
  | false => rcases l with ⟨b1, _⟩; cases b1 <;> rfl
  | true =>
      rcases l with ⟨b2, l2⟩
      cases b2 with
      | false => rcases l2 with ⟨b3, _⟩; cases b3 <;> rfl
      | true => rfl

/-- `flattenOnceAt (.step true .here)`：`{{1, 2}, {{a, b}, c}} ↦ {{1, 2}, {a, b, c}}`（只压平右束，左束不动） -/
def nestedSetOnceRight :=
  nestedSetCat.flattenOnceAt (.step true .here)

theorem nestedSetOnceRight_left_untouched :
    (ColorPath.step (sub := nestedSetSub) true .here).flattenOnce.subColor false = set12Tree :=
  rfl

theorem nestedSetOnceRight_right_flattened :
    (nestedSetOnceRight.subFiber true).Obj = ((b : Bool) × (nestedRightSub b).Obj) :=
  rfl

/-- 4 层深树测试（`Bool → Bool → Bool → Nat → point`，含跨束箭头）：
    验证 `flattenOnceAt` 深路径点射与 `flattenAllAt` 局部整束全压平（其他兄弟整棵子树完全不动） -/
def deep2Sub : Bool → ColorTree.{0, 0} := fun _ => .color Bool (fun _ => natTree)
def deep2Cat : ColoredPolycategory.{0, 0} (.color Bool deep2Sub) :=
  .color (fun _ => parityCat) PUnit (fun _ =>
    .lifted (Hyperedge.unary false true)
      (.mk Bool (fun b =>
        .lifted (Hyperedge.unary ⟨PUnit.unit, b⟩ ⟨PUnit.unit, !b⟩)
          (.mk Nat (fun k => .base (Hyperedge.unary ⟨PUnit.unit, k⟩ ⟨PUnit.unit, k⟩))))))

def deep3Sub : Bool → ColorTree.{0, 0} := fun _ => .color Bool deep2Sub
def deep3Tree : ColorTree.{0, 0} := .color Bool deep3Sub
def deep3Cat : ColoredPolycategory.{0, 0} deep3Tree :=
  .color (fun _ => deep2Cat) PUnit (fun _ =>
    .lifted (Hyperedge.unary false true)
      (.mk Bool (fun b1 =>
        .lifted (Hyperedge.unary ⟨PUnit.unit, b1⟩ ⟨PUnit.unit, b1⟩)
          (.mk Bool (fun b2 =>
            .lifted (Hyperedge.unary ⟨PUnit.unit, b2⟩ ⟨PUnit.unit, !b2⟩)
              (.mk Nat (fun k => .base (Hyperedge.unary ⟨PUnit.unit, k⟩ ⟨PUnit.unit, k⟩))))))))

/-- 深路径 `false → true` 精准压平一层，其余分支（`false → false` 与整棵 `true` 子树）不动 -/
def deepPath : ColorPath.{0, 0} deep3Tree :=
  .step false (.step true .here)

def deepOnceAtPath :=
  deep3Cat.flattenOnceAt deepPath

theorem deepOnceAtPath_target_flattened :
    ((deepOnceAtPath.subFiber false).subFiber true).Obj = ((_ : Bool) × Nat) :=
  rfl

theorem deepOnceAtPath_sibling_in_false_untouched :
    ((deepOnceAtPath.subFiber false).subFiber false).Obj = Bool :=
  rfl

theorem deepOnceAtPath_true_branch_untouched :
    (deepOnceAtPath.subFiber true).Obj = Bool :=
  rfl

/-- 局部全压平 `deep3Cat.flattenAllAt (.step false .here)`：
    `false` 下 3 层结构一次性全压成单层单点，`true` 下 3 层结构完全不动 -/
def deepAllFalse :=
  deep3Cat.flattenAllAt (.step false .here)

theorem deepAllFalse_false_is_single_layer_points
    (l : (deepAllFalse.subFiber false).Obj) :
    (((ColorPath.step (sub := deep3Sub) false .here).flattenAll.subColor false).subColor l).isColor = false := by
  rcases l with ⟨b1, b2, n, _⟩
  cases b1 <;> cases b2 <;> rfl

theorem deepAllFalse_true_still_3_layers :
    (ColorPath.step (sub := deep3Sub) false .here).flattenAll.subColor true = .color Bool deep2Sub :=
  rfl

end Test.ColoredPolycategory
