import LojitaSys.Component.Spec
import LojitaSys.Component.Profile

namespace LojitaSys.Component.PromptMonoid
open LojitaSys.Component.Spec LojitaSys.Component.Profile

/-- Single immutable section of a deterministically assembled prompt document. -/
structure PromptFragment where
  heading : String
  body    : String
  deriving Repr, DecidableEq, Inhabited

/-- Compositional prompt document forming a strict free monoid under `empty` and `append`. -/
structure PromptDoc where
  fragments : List PromptFragment
  deriving Repr, DecidableEq, Inhabited

/-- Monoid identity: empty prompt document. -/
def empty : PromptDoc := ⟨[]⟩

/-- Construct a single-section prompt document. -/
def singleton (heading body : String) : PromptDoc :=
  ⟨[{ heading := heading, body := body }]⟩

/-- Monoid multiplication: deterministic ordered concatenation of prompt documents. -/
def append (a b : PromptDoc) : PromptDoc :=
  ⟨a.fragments ++ b.fragments⟩

/-- Fold a list of prompt documents left-to-right under the prompt monoid. -/
def concat : List PromptDoc → PromptDoc
  | []      => empty
  | d :: ds => append d (concat ds)

theorem empty_append (d : PromptDoc) : append empty d = d := by
  cases d
  rfl

theorem append_empty (d : PromptDoc) : append d empty = d := by
  cases d with
  | mk fs =>
    dsimp only [append, empty]
    rw [List.append_nil]

theorem append_assoc (a b c : PromptDoc) :
    append (append a b) c = append a (append b c) := by
  cases a; cases b; cases c
  dsimp only [append]
  rw [List.append_assoc]

theorem concat_nil : concat [] = empty := rfl

theorem concat_cons (d : PromptDoc) (ds : List PromptDoc) :
    concat (d :: ds) = append d (concat ds) := rfl

theorem concat_append (xs ys : List PromptDoc) :
    concat (xs ++ ys) = append (concat xs) (concat ys) := by
  induction xs with
  | nil =>
    rw [List.nil_append, concat_nil, empty_append]
  | cons d ds ih =>
    rw [List.cons_append, concat_cons, concat_cons, ih, append_assoc]

/-- Reflected declaration signature and docstring harvested by `LojitaAssembler`. -/
structure ReflectedDeclDoc where
  declName : String
  typeSig  : String
  doc      : String := ""
  deriving Repr, DecidableEq, Inhabited

/-- Reflected field schema of a tool's `Args` structure. -/
structure ReflectedFieldDoc where
  fieldName  : String
  jsonType   : String
  required   : Bool := true
  defaultVal : Option String := none
  doc        : String := ""
  deriving Repr, DecidableEq, Inhabited

/-- Reflected summary of a mounted `NativeToolDef` or `ExternalCliToolDef`. -/
structure ReflectedToolDoc where
  toolName   : String
  scopeKind  : ToolScopeKind
  doc        : String := ""
  fields     : List ReflectedFieldDoc := []
  isExternal : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Reflected mathematical system metadata harvested from `MathSysPkg.mathSystemDecl`. -/
structure ReflectedMathSysDoc where
  pkg              : MathSysPkg
  doc              : String := ""
  stmtTypePretty   : String := ""
  pointsTypePretty : String := ""
  highlighted      : List ReflectedDeclDoc := []
  deriving Repr, DecidableEq, Inhabited

private def strStartsWith (pre s : String) : Bool :=
  (s.toUTF8.data.toList.take pre.toUTF8.data.toList.length) == pre.toUTF8.data.toList

private def roleNeedsPosixNotes (r : RoleSpec) : Bool :=
  r.allowedScopeKinds.contains .metaWorkbench ||
  r.allowedScopeKinds.contains .metaDeliverable ||
  r.objectEnv.deliverableHasMain ||
  r.objectEnv.mathSys.allowedObjImports.any (fun p =>
    strStartsWith "LojitaCtx.Posix" p || strStartsWith "Ownership" p || p == "LojitaCtx")

/-- Render a single `PromptFragment` into canonical GitHub-flavored Markdown. -/
def renderFragmentMd (f : PromptFragment) : String :=
  if f.heading.isEmpty then f.body
  else if f.body.isEmpty then "## " ++ f.heading
  else "## " ++ f.heading ++ "\n\n" ++ f.body

/-- Deterministically render a `PromptDoc` into canonical Markdown text. -/
def PromptDoc.renderMd (d : PromptDoc) : String :=
  let rendered := d.fragments.filterMap fun f =>
    if f.heading.isEmpty && f.body.isEmpty then none
    else some (renderFragmentMd f)
  String.intercalate "\n\n" rendered

/- ## 1. Core Categorical Programming Reference (§1–§3 + `lojita-kerneld` Tips) -/

private def coreIntroAndSec1 : String := String.intercalate "\n" [
  "You are a categorical programming and formal verification engineer operating inside the closed Lean 4 world of the **Lojita System**.",
  "In Lojita, a category is a local system (modality/world) with explicit object boundaries and structural laws, and external POSIX system calls are brought into this same closed world through a formalized narrow waist. Built on `LojitaCtx.ColoredPolycategory` (`Core` / `Functor` / `Equipment`) and `LojitaKernel`, the system unifies **multi-input multi-output Colored Polycategories**, **blueprint-based Iterated Displayed Fibrations**, and **Cruttwell-Shulman Virtual Equipments**, making software architecture, algorithmic recursion, cross-presentation transport, system I/O protocols, and mathematical proof/refutation different facets of a single categorical calculus.",
  "",
  "### 1. Colored Polycategories (`Boundary`, `Hyperedge`, `ColoredPolycategory.mono`) - Carrying Computation and Explicit Structural Laws with `n -> m` Multi-Arrows",
  "",
  "1-categories are restricted to `1 -> 1` single-input single-output morphisms (forcing multiple inputs and branches into internal products `x` and coproducts `+`, which both erases individual module boundaries and introduces heavy monoidal coherence diagrams), while Operads (`n -> 1`) and Cooperads (`1 -> m`) split algebraic construction and coalgebraic destruction into two asymmetric structures.",
  "",
  "`LojitaCtx.ColoredPolycategory.Core` defines port boundaries `Boundary` and directed hyperedges `Hyperedge` directly via universe-polymorphic dependent sums, presenting base colored polycategories through the 1-layer pure point constructors `ColoredPolycategory.mono` / `ofType`:",
  "",
  "```lean",
  "-- Port-index universe v is decoupled from object universe t: arities can be 0, 1, 2, Fin n, or countably infinite Nat",
  "abbrev Boundary.{v, t} (X : Type t) : Type (max t (v + 1)) :=",
  "  (I : Type v) × (I → X)",
  "",
  "abbrev Hyperedge.{v, t₁, t₂} (Src : Type t₁) (Tgt : Type t₂) : Type (max (max t₁ t₂) (v + 1)) :=",
  "  Boundary.{v, t₁} Src × Boundary.{v, t₂} Tgt",
  "",
  "-- Common boundary and hyperedge constructors:",
  "-- Boundary.empty (PEmpty), Boundary.unit x (PUnit), Boundary.pair x y (ULift Bool),",
  "-- Boundary.ofList xs (ULift (Fin xs.length)), Boundary.omega f (ULift Nat), Boundary.map f b",
  "-- Hyperedge.unary x y, Hyperedge.binary x y z, Hyperedge.ofLists xs ys, Hyperedge.map f g e",
  "",
  "-- 1-layer pure point colored polycategory (each object's interior is an unstructured .point, imposing zero extra exchange-axiom burden)",
  "def ColoredPolycategory.mono {α : Type u} (O : Type w) (pt : O → α) (A : Type w)",
  "    (arrow : A → Hyperedge.{w, w, w} O O) : ColoredPolycategory.{u, w} (ColorTree.mono O pt)",
  "",
  "def ColoredPolycategory.ofType (α : Type w) (A : Type w) (arrow : A → Hyperedge.{w, w, w} α α) :",
  "    ColoredPolycategory.{w, w} (ColorTree.mono α id)",
  "```",
  "",
  "This foundational presentation entails three core properties:",
  "1. **Multi-arrows are neutral syntax capable of carrying diverse categorical semantics and wiring disciplines**:",
  "   At the syntactic level, `Boundary` and `Hyperedge` merely declare a family of left input ports `(I → Src)` and a family of right output ports `(J → Tgt)`. The base layer does not hardcode a single semantics; different categories interpret them differently:",
  "   - **Linear disjoint & singly-wired acyclic semantics (`⊗ → ⅋`)**: In classical polycategory and sequent semantics, multiple inputs represent `⊗` (multiple worldlines converging, all required), while multiple outputs represent `⅋` (one worldline splitting into candidate branches: all branches coexist prior to observation, and once one branch is chosen, branches never re-merge). Coalgebras operate precisely this way: **the `Cofree` comonad interprets the `Free` monad** - a coalgebra unfolds all candidate branches before observation, and at each step the `Free` monad selects one branch to advance while discarding the rest.",
  "   - **Compact-closed & multi-wire coincidence semantics (`⅋ = ⊗`)**: In compact-closed categories (such as relations, matrix algebras, or concurrent resource nets), `⅋` and `⊗` coincide, allowing multiple output wires produced upstream to plug simultaneously into a multi-input hyperedge downstream (`vcompProf` in §3 natively supports multi-wire pairing across an entire intermediate boundary).",
  "   - **Hybrid wiring & traced feedback semantics (Trace)**: A single system may combine singly-wired and multiply-wired ports, or thread external environment ports straight through while looping an internal state port back to itself to form traced feedback (such as a local self-looping service `s → s`).",
  "2. **Determinism of the closed world**: In the closed constructive Lean 4 world, **there is no such thing as an indeterminate function that randomly picks a value.** To model nondeterministic transitions or branching systems, construct a **polycategory or coalgebraic tree containing all legal states and branching hyperedges**, while every Lean 4 term itself remains completely deterministic.",
  "3. **No implicit duplication/discarding laws or pre-quotiented composition**: The base layer does not build in contraction (`1 → 2`), weakening (`1 → 0`), or exchange laws, nor does it quotient free compositions in the base polygraph (composition is handled uniformly by the virtual equipment in §3). Whether a color can be duplicated or discarded depends entirely on whether the category explicitly includes the corresponding generator hyperedges. Build directly on `LojitaCtx.ColoredPolycategory` rather than defining ad-hoc flat `List Color` polycategories.",
  "",
  "#### Example 1A: Writing structure-preserving computations directly as `n → m` base blueprints",
  "Inductive constructors (`n → 1`), coinductive destructors (`1 → m`), interactive steps (`2 → 2`), GADTs (taking `O` as an infinite index type such as `Option Nat`, e.g., `vcons n : (Elem, Vec n) → Vec (n + 1)`), and countably infinitely branching W-types (`Boundary.omega` inputs) are all instances of `ColoredPolycategory.ofType`:",
  "",
  "```lean",
  "-- Inductive list signature ListBase: nil is 0 → 1, cons is 2 → 1 (reversing to obs : stream → (elem, stream) yields the 1 → 2 coinductive stream signature)",
  "inductive ListSort | elem | list",
  "inductive ListOp   | nil  | cons",
  "",
  "def ListOp.edge : ListOp → Hyperedge.{0, 0, 0} ListSort ListSort",
  "  | .nil  => (Boundary.empty, Boundary.unit .list)",
  "  | .cons => (Boundary.pair .elem .list, Boundary.unit .list)",
  "",
  "def ListBase : ColoredPolycategory.{0, 0} (ColorTree.mono ListSort id) :=",
  "  ColoredPolycategory.ofType ListSort ListOp ListOp.edge",
  "```",
  "",
  "#### Example 1B: Distinguishing Cartesian resources from strictly linear resources via explicit generator hyperedges",
  "In the 4-port base blueprint `ServiceBase` for persistent services, the shared client handle `.srv` is explicitly equipped with duplication `forkSrv` (`1 → 2`) and disconnection `dropSrv` (`1 → 0`), whereas lifecycle control `.ctrl` participates in neither (`Ownership` follows the exact same principle: pure data `.dat` and `.sharedSrv` carry `fork`/`drop`, while static directory trees `.res` and process controls `.ctrl` have neither):",
  "",
  "```lean",
  "inductive Port | ctrl | srv | req | resp",
  "inductive Op   | step | forkSrv | dropSrv",
  "",
  "def isCtrl : Port → Bool | .ctrl => true | _ => false",
  "",
  "def Op.edge : Op → Hyperedge.{0, 0, 0} Port Port",
  "  | .step    => (Boundary.pair .srv .req, Boundary.pair .resp .srv) -- 2 → 2 interactive step",
  "  | .forkSrv => (Boundary.unit .srv,      Boundary.pair .srv .srv)  -- 1 → 2 duplicate shared handle",
  "  | .dropSrv => (Boundary.unit .srv,      Boundary.empty)           -- 1 → 0 close client handle",
  "",
  "abbrev ServiceTree : ColorTree.{0, 0} := ColorTree.mono Port id",
  "def ServiceBase : ColoredPolycategory.{0, 0} ServiceTree :=",
  "  ColoredPolycategory.ofType Port Op Op.edge",
  "```"
]

private def coreSec2 : String := String.intercalate "\n" [
  "### 2. Blueprint-Based Iterated Fibrations and Color-Preserving Functors (`ColorTree`, `lift`, `flattenOnceAt`, `ColorFunctor`)",
  "",
  "In intensional dependent type theory, defining a Grothendieck fibration via an ordinary functor `p : E → B` plus object equalities `p(x) = b` causes pervasive `cast` pollution. `Core.lean` instead adopts an **iterated Displayed construction**: `ColorTree` captures fibration skeletons of arbitrary depth, while `LiftSpec B` and `B.lift spec` grow the total space `E` fiberwise directly over base blueprint `B`:",
  "",
  "```lean",
  "-- Fibration skeleton: .point is a 0-layer degenerate point; .color O sub is an O-indexed family of sub-fibers (arbitrary nesting and heterogeneous depths)",
  "inductive ColorTree.{u, w} : Type (max (u + 1) (w + 1)) where",
  "  | point {α : Type u} (val : α) : ColorTree",
  "  | color (O : Type w) (sub : O → ColorTree) : ColorTree",
  "",
  "abbrev FiberObj {X : Type w} (c : X → ColorTree.{u, w}) (b : Boundary.{w, w} X) : Type w :=",
  "  (i : b.1) × (c (b.2 i)).Obj",
  "",
  "def fiberColor {X : Type w} (c : X → ColorTree.{u, w}) (b : Boundary.{w, w} X) :",
  "    FiberObj c b → ColorTree.{u, w} :=",
  "  fun ⟨i, x⟩ => (c (b.2 i)).subColor x",
  "",
  "mutual",
  "  inductive PolyArrow {Src Tgt : Type w} (inC : Src → ColorTree.{u, w}) (outC : Tgt → ColorTree.{u, w}) where",
  "    | base   (edge : Hyperedge.{w, w, w} Src Tgt)",
  "    | lifted (edge : Hyperedge.{w, w, w} Src Tgt)",
  "             (prof : PolyProfunctor (fiberColor inC edge.1) (fiberColor outC edge.2))",
  "",
  "  inductive PolyProfunctor {Src Tgt : Type w} (inC : Src → ColorTree.{u, w}) (outC : Tgt → ColorTree.{u, w}) where",
  "    | mk (K : Type w) (het : K → PolyArrow inC outC)",
  "end",
  "",
  "inductive ColoredPolycategory : ColorTree.{u, w} → Type (max (u + 1) (w + 1)) where",
  "  | point {α : Type u} (val : α) : ColoredPolycategory (.point val)",
  "  | color {O : Type w} {sub : O → ColorTree.{u, w}}",
  "      (fibers : (o : O) → ColoredPolycategory (sub o))",
  "      (A : Type w) (arrow : A → PolyArrow sub sub) :",
  "      ColoredPolycategory (.color O sub)",
  "",
  "structure LiftSpec {c : ColorTree.{u, w}} (B : ColoredPolycategory.{u, w} c) where",
  "  subColor  : c.Obj → ColorTree.{u, w}",
  "  objCat    : (o : c.Obj) → ColoredPolycategory.{u, w} (subColor o)   -- Vertical fiber polycategory E_o over base color o",
  "  L         : B.ArrowIdx → Type w                                     -- Horizontal lift index over base hyperedge a",
  "  arrowProf : (a : B.ArrowIdx) → L a →                                -- Cross-fiber poly-profunctor",
  "    PolyProfunctor (fiberColor subColor (B.arrowEdge a).1) (fiberColor subColor (B.arrowEdge a).2)",
  "",
  "def ColoredPolycategory.lift (B : ColoredPolycategory.{u, w} c) (spec : LiftSpec.{u, w} B) :",
  "    ColoredPolycategory.{u, w} (.color c.Obj spec.subColor) :=",
  "  .color spec.objCat ((a : B.ArrowIdx) × spec.L a)",
  "    (fun ⟨a, l⟩ => .lifted (B.arrowEdge a) (spec.arrowProf a l))",
  "",
  "def ColoredPolycategory.baseProjection (E : ColoredPolycategory.{u, w} c) :",
  "    ColoredPolycategory.{w, w} (ColorTree.mono c.Obj id)",
  "```",
  "",
  "**Why use nested `ColorTree` (colors inside colors) rather than flattening prematurely?**",
  "1. **Definitional boundary inheritance**: In `E := B.lift spec`, arrow indices are `(a : B.ArrowIdx) × spec.L a` and `E.arrowEdge ⟨a, l⟩` is **definitionally equal (`rfl`)** to `B.arrowEdge a`, so lower base blueprints act directly as formal architectural constraints on upper implementations.",
  "2. **Heterogeneous depths and multi-stage refinement towers**: `LiftSpec.subColor` allows different base colors of the same blueprint to take different depths (some staying `.point`, others expanding into sub-polycategories), iterating into `E_k → ... → E_1 → B_0`.",
  "3. **Preserving fiber boundaries vs. on-demand local Grothendieck flattening (`flattenOnceAt`)**: Retaining `ColorTree` makes layer-by-layer functors natural, while `E.flattenOnceAt path` (`path : ColorPath c`) or `flattenAllAt` locally constructs the Grothendieck total category `∫_B E` (objects `(o : O) × (sub o).Obj`, merging vertical `Sum.inl` and cross-fiber `Sum.inr` arrows, synchronizing unflattened sibling depths via `DelayChain`).",
  "",
  "In `Functor.lean`, **tight fibered functors** `ColorFunctor` preserve fiber partitions and multi-arrow structure layer by layer along a `ColorMap`:",
  "",
  "```lean",
  "inductive ColorMap : ColorTree.{u, w} → ColorTree.{u, w} → Type (max (u + 1) (w + 1)) where",
  "  | point {α β : Type u} (x : α) (y : β) : ColorMap (.point x) (.point y)",
  "  | color (mapO : O₁ → O₂) (subMap : (o : O₁) → ColorMap (sub₁ o) (sub₂ (mapO o))) :",
  "      ColorMap (.color O₁ sub₁) (.color O₂ sub₂)",
  "",
  "-- PolyArrowMap.base cmIn cmOut edge | PolyArrowMap.baseOfEq cmIn cmOut hEq | PolyArrowMap.lifted cmIn cmOut edge pm",
  "-- PolyProfunctorMap.mk (mapK : K₁ → K₂) (hetMap : (k : K₁) → PolyArrowMap cmIn cmOut (het₁ k) (het₂ (mapK k)))",
  "theorem PolyArrowMap.edge_eq : PolyArrowMap cmIn cmOut a₁ a₂ → Hyperedge.map f g a₁.edge = a₂.edge",
  "",
  "inductive ColorFunctor : ColorMap c₁ c₂ → ColoredPolycategory c₁ → ColoredPolycategory c₂ → Type _ where",
  "  | point (x : α) (y : β) : ColorFunctor (.point x y) (.point x) (.point y)",
  "  | color (fibFunctor : (o : O₁) → ColorFunctor (subMap o) (fib₁ o) (fib₂ (mapO o)))",
  "          (mapA : A₁ → A₂)",
  "          (arrMap : (a : A₁) → PolyArrowMap subMap subMap (arr₁ a) (arr₂ (mapA a))) :",
  "          ColorFunctor (.color mapO subMap) (.color fib₁ A₁ arr₁) (.color fib₂ A₂ arr₂)",
  "",
  "structure BundledColorFunctor (E₁ : ColoredPolycategory c₁) (E₂ : ColoredPolycategory c₂) where",
  "  colorMap : ColorMap c₁ c₂",
  "  functor  : ColorFunctor colorMap E₁ E₂",
  "```",
  "",
  "#### Example 2A: Vertical conservation inheritance and heterogeneous-depth lifting (`ServiceBase`)",
  "Once proved on `ServiceBase` that every base hyperedge avoids `.ctrl`, **any upper fibered total space `ServiceBase.lift spec` inherits this law in a single line**:",
  "",
  "```lean",
  "def NoCtrl (b : Boundary.{0, 0} Port) : Prop := ∀ i : b.1, isCtrl (b.2 i) = false",
  "",
  "theorem Op.edge_noCtrl : (op : Op) → NoCtrl op.edge.1 ∧ NoCtrl op.edge.2",
  "  | .step    => ⟨fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl, fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl⟩",
  "  | .forkSrv => ⟨fun _ => rfl, fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl⟩",
  "  | .dropSrv => ⟨fun _ => rfl, fun i => PEmpty.elim i⟩",
  "",
  "theorem lift_inherits_noCtrl (spec : LiftSpec.{0, 0} ServiceBase)",
  "    (a : (ServiceBase.lift spec).ArrowIdx) :",
  "    NoCtrl ((ServiceBase.lift spec).arrowEdge a).1 ∧",
  "    NoCtrl ((ServiceBase.lift spec).arrowEdge a).2 :=",
  "  Op.edge_noCtrl a.1",
  "```",
  "",
  "In `LojitaCtx.Oracle.Coalg`, `ServiceBase.lift` keeps `.ctrl` as a 0-layer `.point` while `.srv`, `.req`, and `.resp` inflate into state `S`, request `E.Op`, and reply `Sigma E.Ret` - hosting both the zero-`fuel` final coalgebra `Server E` (`replyAt : List E.Op → (q : E.Op) → E.Ret q`, physically lacking `stop`) and `Ownership`'s self-looping `LoopServer` (`s → s`).",
  "",
  "#### Example 2B: Vertical `ColorFunctor` (`mapO = id`) as structural recursion, interpreters, and homomorphisms (`ListBase`)",
  "Different `LiftSpec`s over the same base blueprint are different algebras, coalgebras, or interpreters, and a vertical `ColorFunctor` with identity base-color map is an operation-preserving homomorphism:",
  "",
  "```lean",
  "def algSub (X : Type) : ListSort → ColorTree.{0, 0}",
  "  | .elem => ColorTree.mono Nat id",
  "  | .list => ColorTree.mono X id",
  "",
  "def consIn {X : Type} (a : Nat) (x : X) :",
  "    Boundary.{0, 0} (FiberObj (algSub X) (Boundary.pair .elem .list)) :=",
  "  ⟨ULift.{0} Bool, fun | ⟨false⟩ => ⟨⟨false⟩, a⟩ | ⟨true⟩ => ⟨⟨true⟩, x⟩⟩",
  "",
  "def algLift (X : Type) (z : X) (op : Nat → X → X) : LiftSpec.{0, 0} ListBase where",
  "  subColor := algSub X",
  "  objCat   := fun | .elem => ColoredPolycategory.ofType Nat PEmpty PEmpty.elim",
  "                  | .list => ColoredPolycategory.ofType X PEmpty PEmpty.elim",
  "  L        := fun _ => PUnit",
  "  arrowProf := fun",
  "    | .nil,  _ => .mk PUnit (fun _ => .base (Boundary.empty, Boundary.unit ⟨.unit, z⟩))",
  "    | .cons, _ => .mk (Nat × X) (fun ⟨a, x⟩ =>",
  "        .base (consIn a x, Boundary.unit ⟨.unit, op a x⟩))",
  "",
  "def listInit := ListBase.lift (algLift (List Nat) [] (· :: ·)) -- Initial free-term fiber E_μ",
  "def listSum  := ListBase.lift (algLift Nat 0 (· + ·))          -- Summation algebra fiber E_Sum",
  "",
  "def listCm (f : List Nat → Nat) :",
  "    ColorMap.{0, 0} (.color ListSort (algSub (List Nat))) (.color ListSort (algSub Nat)) :=",
  "  .color id fun",
  "    | .elem => ColorMap.id (ColorTree.mono Nat id)",
  "    | .list => .color f (fun xs => .point xs (f xs))",
  "",
  "def foldSum : List Nat → Nat | [] => 0 | a :: xs => a + foldSum xs",
  "",
  "-- foldr (cata) is a vertical ColorFunctor from listInit to listSum; PolyArrowMap.edge_eq recovers the recursion equations",
  "def sumFoldFunctor : ColorFunctor (listCm foldSum) listInit listSum :=",
  "  .color",
  "    (fun | .elem => ColorFunctor.id _",
  "         | .list => .color (fun xs => .point xs (foldSum xs)) PEmpty.elim (fun a => PEmpty.elim a))",
  "    id",
  "    fun",
  "    | ⟨.nil, .unit⟩ =>",
  "        .lifted _ _ ListOp.nil.edge (.mk id fun _ =>",
  "          .baseOfEq _ _ (Prod.ext (Sigma.ext rfl (heq_of_eq (funext fun i => PEmpty.elim i))) rfl))",
  "    | ⟨.cons, .unit⟩ =>",
  "        .lifted _ _ ListOp.cons.edge (.mk (fun ⟨a, xs⟩ => ⟨a, foldSum xs⟩) fun ⟨a, xs⟩ =>",
  "          .baseOfEq _ _ (Prod.ext",
  "            (Sigma.ext rfl (heq_of_eq (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl)))",
  "            rfl))",
  "```",
  "",
  "This exact same pattern directly encompasses:",
  "- **Coinductive `unfold` and congruence/bisimulation**: Over a `1 → m` or `2 → 2` base blueprint, a vertical `ColorFunctor` from a concrete coalgebra fiber into the final coalgebra fiber is a zero-`fuel` `unfold` (`ana`). Bisimulation between two internal implementations is expressed either by agreement of their tight-functor unfoldings into the final coalgebra (`E₁ → E_ν ← E₂`) or by a span of tight functors `E₁ ← E_R → E₂` from a relational carrier fiber.",
  "- **Tagless Final and Algebraic Effects**: Mounting multiple `LiftSpec`s over the same DSL base blueprint yields Tagless Final multi-interpreters; the free lift of an effect signature is the `Free` effect tree, and any vertical `ColorFunctor` out of it is a Deep Effect Handler.",
  "- **Two-layer nested `lift` and explicit wiring costs**: Course-of-values dynamic programming (`histo`) or Scoped Effects apply a second nested `lift` over the target fiber (into a `Cofree` structure carrying lower history subtrees) with a two-layer nested `ColorFunctor`. Conversely, paramorphisms (`para`, such as `tails`) inspect both original input and recursive answer `(orig, ans)`, exposing a `1 → 2` duplication of the input that is unconstructible over linear base blueprints lacking duplication hyperedges."
]

private def coreSec3AndTips : String := String.intercalate "\n" [
  "### 3. Virtual Equipment, Quotient-Free Cut-Elimination, and Morita Bimodule Transport (`Proarrow`, `Equipment.lean`)",
  "",
  "Composing bimodules (profunctors) `A ↛ B ↛ C` via a coend quotient `(Σ b ∈ B, P₁(a, b) × P₂(b, c)) / ~` triggers quotient-degeneracy pain and universe blowups in constructive type theory. `Equipment.lean` eliminates this via a **Cruttwell-Shulman Virtual Equipment**: poly-profunctors form loose 1-cells `Proarrow`, while multi-ary 2-cells `VirtualCell` place a chain of input proarrows `ProChain` on top, a single output proarrow `Q` on the bottom, and tight vertical maps `cm_f, cm_g` on the sides, realizing quotient-free virtual composition via dependent fiber-product pairing `evalChain` (`vcompProf`):",
  "",
  "```lean",
  "abbrev Proarrow (c₁ c₂ : ColorTree.{u, w}) := PolyProfunctor c₁.subColor c₂.subColor",
  "abbrev ColorPolyProfunctor (E₁ : ColoredPolycategory c₁) (E₂ : ColoredPolycategory c₂) := Proarrow c₁ c₂",
  "",
  "-- 1. Covariant companion (f_* : c₁ ↛ c₂) and contravariant conjoint (f^* : c₂ ↛ c₁)",
  "def companion (cm : ColorMap c₁ c₂) : Proarrow c₁ c₂",
  "def conjoint  (cm : ColorMap c₁ c₂) : Proarrow c₂ c₁",
  "",
  "-- 2. Cartesian restriction Q(f, g) : c_A ↛ c_B and canonical Cartesian 2-cell Q(f, g) ⇒ Q",
  "def restrict (cm_f : ColorMap c_A c_C) (cm_g : ColorMap c_B c_D) (Q : Proarrow c_C c_D) : Proarrow c_A c_B",
  "",
  "-- 3. Top proarrow chain ProChain and quotient-free virtual composition evalChain (vcompProf pairs exact intermediate boundaries a₁.edge.2 = a₂.edge.1)",
  "inductive ProChain : ColorTree.{u, w} → ColorTree.{u, w} → Type (max (u + 1) (w + 1)) where",
  "  | nil  (c : ColorTree.{u, w}) : ProChain c c",
  "  | cons (P : Proarrow c₁ c₂) (rest : ProChain c₂ c₃) : ProChain c₁ c₃",
  "",
  "def evalChain : ProChain c₁ c₂ → Proarrow c₁ c₂",
  "",
  "-- 4. Multi-ary directed 2-cell VirtualCell, mutual refinement ProEquiv, and commuting squares",
  "abbrev VirtualCell (cm_f : ColorMap c_A c_C) (cm_g : ColorMap c_B c_D)",
  "    (top : ProChain c_A c_B) (Q : Proarrow c_C c_D) :=",
  "  PolyProfunctorMap cm_f.sub cm_g.sub (evalChain top) Q",
  "",
  "def restrictCartCell (cm_f : ColorMap c_A c_C) (cm_g : ColorMap c_B c_D) (Q : Proarrow c_C c_D) :",
  "    VirtualCell cm_f cm_g (.single (restrict cm_f cm_g Q)) Q",
  "",
  "structure ProEquiv (P Q : Proarrow c₁ c₂) where",
  "  toFun  : PolyProfunctorMap (ColorMap.id c₁).sub (ColorMap.id c₂).sub P Q",
  "  invFun : PolyProfunctorMap (ColorMap.id c₁).sub (ColorMap.id c₂).sub Q P",
  "",
  "abbrev SquareCommutes (cm_f : ColorMap c_A c_C) (cm_g : ColorMap c_B c_D)",
  "    (top : ProChain c_A c_B) (bot : ProChain c_C c_D) :=",
  "  ProEquiv (evalChain (top.snoc (companion cm_g))) (evalChain (.cons (companion cm_f) bot))",
  "",
  "abbrev FunctorSquareCommutes (u : ColorFunctor cm_u A B) (v : ColorFunctor cm_v C D)",
  "    (_f : ColorFunctor cm_f A C) (_g : ColorFunctor cm_g B D) :=",
  "  SquareCommutes cm_f cm_g (.single u.companion) (.single v.companion)",
  "",
  "abbrev ProarrowSquareCommutes (P : ColorPolyProfunctor A B) (Q : ColorPolyProfunctor C D)",
  "    (_f : ColorFunctor cm_f A C) (_g : ColorFunctor cm_g B D) :=",
  "  SquareCommutes cm_f cm_g (.single P) (.single Q)",
  "",
  "abbrev CartesianSquare (cm_f : ColorMap c_A c_C) (cm_g : ColorMap c_B c_D)",
  "    (P : Proarrow c_A c_B) (Q : Proarrow c_C c_D) :=",
  "  ProEquiv P (restrict cm_f cm_g Q)",
  "```",
  "",
  "`FunctorSquareCommutes` and `ProarrowSquareCommutes` capture two distinct classes of 2D commuting diagrams (vertical projections between upper and lower spaces are always tight functors):",
  "",
  "```text",
  "  (A) FunctorSquareCommutes u v p₁ p₂             (B) ProarrowSquareCommutes P P₀ p₁ p₂",
  "      [Vertical Lift / Semantics-Preserving Fusion]   [Morita Cross-Presentation Bimodule Transport]",
  "",
  "             u (total-space tight functor)                   P (total-space bimodule)",
  "       E₁ ————————————————————————→ E₂                 E₁ —————————————↛————————————— E₂",
  "       │                            │                  │                              │",
  "    p₁ │ (tight projections)        │ p₂            p₁ │ (tight projections)          │ p₂",
  "       ↓                            ↓                  ↓                              ↓",
  "       B₁ ————————————————————————→ B₂                 B₁ —————————————↛————————————— B₂",
  "             v (base tight functor)                          P₀ (base bimodule)",
  "```",
  "",
  "#### Example 3A: Multi-cell cut-elimination (`evalChain`), abstract interpretation `VirtualCell`, and `: False` refutations",
  "- **Deforestation and pipeline cut-elimination**: Placing split/recurse/merge (`hylo`) or wire stages `[encodeStepPro, wireStepPro, decodeStepPro]` into a `ProChain` lets `evalChain` pair intermediate ports without materializing intermediate trees or byte frames.",
  "- **Abstract interpretation and safety refutation**: Projecting `ServiceBase` onto `BoolTree` along `projCtrl`, a positive `VirtualCell` proves every valid operation chain stays inside `safeImage`, while `PolyArrowMap.edge_eq` directly refutes illegal transitions (such as dropping `.ctrl`) with `: False`:",
  "",
  "```lean",
  "abbrev BoolTree : ColorTree.{0, 0} := ColorTree.mono Bool id",
  "def projCtrl : ColorMap ServiceTree BoolTree := .color isCtrl (fun p => .point p (isCtrl p))",
  "",
  "inductive Arity | zero | one | two",
  "def Arity.Idx : Arity → Type | .zero => PEmpty | .one => PUnit | .two => ULift.{0} Bool",
  "",
  "def safeImage : Proarrow.{0, 0} BoolTree BoolTree :=",
  "  .mk (Arity × Arity) fun ⟨a, b⟩ => .base (⟨a.Idx, fun _ => false⟩, ⟨b.Idx, fun _ => false⟩)",
  "",
  "def servicePro : Proarrow.{0, 0} ServiceTree ServiceTree := .mk Op (fun op => .base op.edge)",
  "",
  "def service_sound : VirtualCell projCtrl projCtrl (.single servicePro) safeImage :=",
  "  .mk (fun | .step => (.two, .two) | .forkSrv => (.one, .two) | .dropSrv => (.one, .zero)) fun",
  "    | .step => .baseOfEq _ _ (Prod.ext",
  "        (Sigma.ext rfl (heq_of_eq (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl)))",
  "        (Sigma.ext rfl (heq_of_eq (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl))))",
  "    | .forkSrv => .baseOfEq _ _ (Prod.ext rfl",
  "        (Sigma.ext rfl (heq_of_eq (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl))))",
  "    | .dropSrv => .baseOfEq _ _ (Prod.ext rfl",
  "        (Sigma.ext rfl (heq_of_eq (funext fun i => PEmpty.elim i))))",
  "",
  "def dropCtrlPro : Proarrow.{0, 0} ServiceTree ServiceTree :=",
  "  .mk PUnit (fun _ => .base (Boundary.unit .ctrl, Boundary.empty))",
  "",
  "def HasTrue (b : Boundary.{0, 0} BoolTree.Obj) : Prop := ∃ i : b.1, b.2 i = true",
  "",
  "theorem refute_drop_ctrl :",
  "    VirtualCell projCtrl projCtrl (.single dropCtrlPro) safeImage → False := by",
  "  intro ⟨mapK, hetM⟩",
  "  have hIn := congrArg Prod.fst (PolyArrowMap.edge_eq (hetM .unit))",
  "  have hHas : HasTrue ((match mapK .unit with",
  "      | (a, b) => PolyArrow.base (inC := BoolTree.subColor) (outC := BoolTree.subColor)",
  "          (⟨a.Idx, fun _ => false⟩, ⟨b.Idx, fun _ => false⟩)).edge).1 :=",
  "    hIn ▸ ⟨PUnit.unit, rfl⟩",
  "  rcases mapK .unit with ⟨a, b⟩",
  "  rcases hHas with ⟨_, hBad⟩",
  "  exact Bool.noConfusion hBad",
  "```",
  "",
  "#### Example 3B: Poly-adjunctions `L ⊣ R` via `restrict` and Conjugate Hylomorphisms",
  "Equipping two polycategories with hom-proarrows `Hom_C` and `Hom_D`, a poly-adjunction `Hom_D(L x⃗; y⃗) ≃ Hom_C(x⃗; R y⃗)` is written directly as `ProEquiv (restrict L (ColorMap.id c_D) Hom_D) (restrict (ColorMap.id c_C) R Hom_C)`. Varying `L ⊣ R` and transposing conjugate distributive-law 2-cells (mate `VirtualCell`s `σ : L F ⇒ G L ↔ τ : F R ⇒ R G`, `⌊ ⟦ φ, σ ∘ L ψ ⟧_G ⌋ = ⟦ R φ ∘ τ, ψ ⟧_F`) systematically derives families of structured recursion schemes:",
  "- **Currying adjunction `(- × S) ⊣ (S → -)` (accumulators, continuation speedup, and defunctionalization)**: Forward transposition converts a right-adjoint higher-order fold `List A → (S → S)` or `O(n²)` binary-tree list concatenation into a left-adjoint first-order tail-recursive accumulator `foldl : List A × S → S` or `O(n)` difference-list composition. **Reverse transposition is Reynolds Defunctionalization** - reifying finitely many continuation-closure shapes in a CPS evaluator back into first-order base-signature constructors mechanically collapses a higher-order evaluator into a first-order explicit-stack state machine.",
  "- **Forgetful-Cofree comonad adjunction `U ⊣ Cofree_F` (mechanically deriving dynamic programming `histo` / `dyna`)**: For recurrences inspecting multiple layers of subproblem history (such as minimum coin change or edit distance `dp(n) = 1 + min_c dp(n - c)`), left adjoint `U` extracts the root answer `head : Cofree F B → B` while right adjoint `Cofree_F` attaches the memoization tree `Cofree F B` (the 2-layer nested `lift` fiber in §2), transposing exponential recursion into single-pass linear-time dynamic programming (`dyna = histo ∘ ana`). Dually, switching to **`Free_F ⊣ U`** generalizes unfolding into multi-layer emission `futu` and short-circuiting `elgot`.",
  "",
  "#### Example 3C: Morita contexts and cross-presentation bimodule transport (`ProarrowSquareCommutes`)",
  "When two categories `B₁, B₂` present the same system at different object granularities (like a ring `R` vs. `M₂(R)`, or single-object vs. split presentation), no isomorphic tight functor exists between them, yet opposing bimodules `P₀ : B₁ ↛ B₂`, `Q₀ : B₂ ↛ B₁` form a Morita context transporting total spaces `E₁, E₂` along `(p₁, p₂)`:",
  "",
  "```lean",
  "import LojitaCtx.ColoredPolycategory",
  "",
  "namespace Demo.MoritaTransport",
  "open LojitaCtx.ColoredPolycategory",
  "",
  "inductive Axis | x | y",
  "abbrev B₁Tree : ColorTree.{0, 0} := ColorTree.mono PUnit id",
  "abbrev B₂Tree : ColorTree.{0, 0} := ColorTree.mono Axis id",
  "",
  "def P₀ : Proarrow.{0, 0} B₁Tree B₂Tree := .mk Axis (fun ax => .base (Hyperedge.unary PUnit.unit ax))",
  "def Q₀ : Proarrow.{0, 0} B₂Tree B₁Tree := .mk Axis (fun ax => .base (Hyperedge.unary ax PUnit.unit))",
  "",
  "def moritaLeft : ProEquiv (evalChain (.cons P₀ (.single Q₀))) (companion (ColorMap.id B₁Tree)) where",
  "  toFun  := .mk (fun _ => PUnit.unit) (fun _ => .baseOfEq _ _ rfl)",
  "  invFun := .mk (fun _ => ⟨.x, .x, ⟨⟨⟨rfl, rfl⟩⟩⟩⟩) (fun _ => .baseOfEq _ _ rfl)",
  "",
  "def moritaRightUnit : VirtualCell (ColorMap.id B₂Tree) (ColorMap.id B₂Tree)",
  "    (.nil B₂Tree) (evalChain (.cons Q₀ (.single P₀))) :=",
  "  .mk (fun ax => ⟨ax, ax, ⟨⟨⟨rfl, rfl⟩⟩⟩⟩) (fun _ => .baseOfEq _ _ rfl)",
  "",
  "abbrev E₁Tree : ColorTree.{0, 0} := ColorTree.mono (Nat × Nat) id",
  "abbrev E₂Tree : ColorTree.{0, 0} := ColorTree.mono (Axis × Nat) id",
  "def cm₁ : ColorMap E₁Tree B₁Tree := .color (fun _ => PUnit.unit) (fun v => .point v PUnit.unit)",
  "def cm₂ : ColorMap E₂Tree B₂Tree := .color Prod.fst (fun p => .point p p.1)",
  "",
  "def pulledBimodule : Proarrow.{0, 0} E₁Tree E₂Tree := restrict cm₁ cm₂ P₀",
  "def upperBimodule : Proarrow.{0, 0} E₁Tree E₂Tree :=",
  "  .mk ((Nat × Nat) × Axis) fun",
  "    | ((vx, vy), .x) => .base (Hyperedge.unary (vx, vy) (.x, vx))",
  "    | ((vx, vy), .y) => .base (Hyperedge.unary (vx, vy) (.y, vy))",
  "",
  "def E₁Cat := ColoredPolycategory.ofType (Nat × Nat) PEmpty PEmpty.elim",
  "def E₂Cat := ColoredPolycategory.ofType (Axis × Nat) PEmpty PEmpty.elim",
  "def B₁Cat := ColoredPolycategory.ofType PUnit PEmpty PEmpty.elim",
  "def B₂Cat := ColoredPolycategory.ofType Axis PEmpty PEmpty.elim",
  "def p₁Functor : ColorFunctor cm₁ E₁Cat B₁Cat := .color (fun v => .point v PUnit.unit) PEmpty.elim (fun a => PEmpty.elim a)",
  "def p₂Functor : ColorFunctor cm₂ E₂Cat B₂Cat := .color (fun p => .point p p.1) PEmpty.elim (fun a => PEmpty.elim a)",
  "",
  "def moritaTransportSquare : ProarrowSquareCommutes upperBimodule P₀ p₁Functor p₂Functor where",
  "  toFun := .mk",
  "    (fun ⟨(v, ax), _, _⟩ => ⟨v, ax, ⟨⟨⟨rfl, rfl⟩⟩⟩⟩)",
  "    (fun ⟨(v, ax), _, ⟨⟨⟨_, hMid⟩⟩⟩⟩ => by",
  "      cases ax <;> (injection hMid with _ hf; cases congrFun hf PUnit.unit; exact .baseOfEq _ _ rfl))",
  "  invFun := .mk",
  "    (fun",
  "      | ⟨(vx, vy), .x, _⟩ => ⟨((vx, vy), .x), (.x, vx), ⟨⟨⟨rfl, rfl⟩⟩⟩⟩",
  "      | ⟨(vx, vy), .y, _⟩ => ⟨((vx, vy), .y), (.y, vy), ⟨⟨⟨rfl, rfl⟩⟩⟩⟩)",
  "    (fun",
  "      | ⟨(_, _), .x, _⟩ => .baseOfEq _ _ rfl",
  "      | ⟨(_, _), .y, _⟩ => .baseOfEq _ _ rfl)",
  "",
  "end Demo.MoritaTransport",
  "```",
  "",
  "### 4. Practical `lojita-kerneld` Compilation Tips",
  "- **Module envelope**: Begin every `.lean` file with `import ...` lines followed immediately by `namespace <ModName>` and end with `end <ModName>` (using ordinary root namespaces rather than reserved `Lojita`/`Lean`/`Lake`/`System`/`Std`/`IO`/`Test`/`Main`; avoid doc comments before `namespace` and avoid `/-! ... -/` module-doc blocks).",
  "- **Direct-import closure (`UNDECLARED_IMPORT`)**: Explicitly `import` every concrete module whose types or constructors you reference directly rather than relying on transitive imports; import concrete `Mathlib.<Sub>.*` submodules instead of bare `import Mathlib`.",
  "- **Inline `deriving` & `-DgenCtorIdx=false`**: Attach `deriving Repr, DecidableEq, Inhabited` inline on `inductive`/`structure` declarations (`≤ 64` constructors / match arms). Because `LojitaCtx` is compiled with `-DgenCtorIdx=false`, use explicit Boolean discriminators for enums (such as `isCtrl`), and reuse `ColorTree.isColor`/`color_inj` and `PolyArrow.isLifted`/`lifted_inj` when destructuring at concrete indices.",
  "- **Closed-world purity**: Keep modules total and constructive (zero `sorry`, `admit`, `partial`, `unsafe`, `noncomputable`, `IO.*`, `#eval`/`#check`, macros, or `by decide` on `String`/`Bytes`/`Array`)."
]

/- ## 2. Frozen POSIX Narrow Waist, `Ownership` Prog / Server & `lojita-kerneld` (§5–§6) -/

private def posixOwnershipDoc : String := String.intercalate "\n" [
  "Whenever an object-layer program reads/writes files, scans directories, invokes external programs like `git`, communicates over sockets, or polls with timeouts, Lojita brings those operations into the same closed Lean 4 world as purely constructive state machines over **`LojitaCtx.Posix` (`PolyOp`) + `LojitaCtx.Io` + `Ownership`**, statically compiled by resident `lojita-kerneld` into standalone Linux ELFs (`ExeSeal`).",
  "",
  "### 1. Four Key Differences from Standard Lean 4 `IO`",
  "1. **Byte representation and tri-state `Ret α`**: Paths, arguments, and buffers use `Bytes := List UInt8` (`s.toUTF8.data.toList`, `bs.toByteArray`, `ba.data.toList`). Calls never throw exceptions; every call returns `Ret α` (`.ok val | .err errno | .wouldBlock waitFor`).",
  "2. **Explicit `CoreCaps` capability witnesses and 7-class `PolyOp`**:",
  "   ```lean",
  "   def CoreCaps : List Cap := [.fdIoCap, .fsPathCap, .ttyCap, .netCap, .clockCap, .envCap, .procCap]",
  "   -- Positional witnesses (.head _ / .tail _): hIo, hFs, hTty, hNet, hClock, hEnv, hProc",
  "   ```",
  "   Single-step operations are grouped into 7 `PolyOp` classes (`acquire | release | observe | mutate | getAttr | setAttr | await`) and invoked inside finite `FreeSys CoreCaps A` (`LawfulMonad` supporting `do`) via `let r ← FreeSys.call (PolyOp.<class> <ctor>).toSys <capWitness>`.",
  "3. **Coalgebraic `PosixMachine Δ S A` instead of `partial` loops (mind state-space `S` joins)**:",
  "   - Let Lean infer state `S` (`def app := ...`) or name an explicit `abbrev`; avoid `_` in top-level signatures like `def app : PosixMachine CoreCaps _ UInt32`, since header holes elaborate before the body.",
  "   - Sequence with `.bind` / `.map`, lift finite trees with `PosixMachine.ofFree`, iterate with `PosixMachine.loop init body`, join a pure value against a machine with `PosixMachine.doneOr (.inl a | .inr m)`, and join **two distinct state types `S₁ ≠ S₂`** via `eitherMachine : PosixMachine Δ S₁ A ⊕ PosixMachine Δ S₂ A → PosixMachine Δ (S₁ ⊕ S₂) A` (see `Ownership/WorkerMain.lean`).",
  "4. **Direct-import discipline**: Explicitly `import` concrete `LojitaCtx.Posix.*`, `LojitaCtx.Io.*`, and `Ownership.*` modules referenced.",
  "",
  "### 2. Common Real-World Operations → Lojita Idiom Cheat Sheet",
  "Prefer high-level `LojitaCtx.Io` buffered machines first (they handle partial reads/writes, `EINTR` retries, and descriptor closure via `withFd`), dropping to raw `PolyOp` for fine-grained control:",
  "",
  "| Real-World Operation | Recommended Lojita Idiom (Module / Primitive & Capability) |",
  "| :--- | :--- |",
  "| **Read whole file / truncate-write / atomic write** | `FsLib.readFileAll hIo hFs path`, `FsLib.writeFileTrunc hIo hFs path data mode`, `FsLib.writeFileAtomic hIo hFs path data mode` (`LojitaCtx.Io.FsLib`; exclusive temp sibling + `rename`) |",
  "| **List directory entries (auto-filters `.`/`..`)** | `FsLib.readDir hIo hFs path` → `Ret (List DirEntry)` (`ino`, `kind`, `name : Bytes`) |",
  "| **Exact / full / line-by-line streaming on an `Fd`** | `readExact hIo { fd } n`, `readAll hIo { fd }`, `readLines hIo { fd }`, `writeAll hIo { fd, remaining := bs }` (`LojitaCtx.Io.Buf`) |",
  "| **Mkdir, unlink/rmdir, rename, symlink, `stat`** | `PolyOp.mutate (.graph (.mkdir dir path 0o755))`, `.unlink dir path removedir`, `.rename d₁ p₁ d₂ p₂ false false`, `.symlink tgt dir path` `[hFs]`; `PolyOp.getAttr (.stat (.atPath none path true))` `[hFs]` |",
  "| **CLI args, env vars, `cwd`, monotonic clock & entropy** | `PolyOp.getAttr .args` / `.environ` / `.sysInfo` `[hEnv]`; `PolyOp.getAttr .cwd` `[hFs]`; `PolyOp.getAttr (.clock false)` (monotonic ns) and `PolyOp.observe (.entropy n)` (random key bytes) `[hClock]` |",
  "| **Spawn external CLI (e.g. `git`) or child process** | `PolyOp.acquire (.socketPair false false true)` `[hNet]` + `PolyOp.acquire (.spawnChild { program, argv, cwd, fdMap := [(nullFd, 0), (cFd, 1), (cFd, 2)], newProcessGroup := true })` `[hProc]` (direct `execve`) |",
  "| **Reap child / kill entire process group** | `PolyOp.observe (.childReap cfd nohang)` `[hProc]`; `PolyOp.mutate (.signalChild cfd 9 true)` `[hProc]` (`-SIGKILL` to process group) + `PolyOp.release (.fd cfd)` `[hIo]` |",
  "| **Unix / TCP sockets & `ppoll` timeout waiting** | `PolyOp.acquire (.socket .unix .stream false true)` → `PolyOp.setAttr (.sockBind / .sockListen / .sockConnect ...)` → `PolyOp.acquire (.accept lfd false true)` `[hNet]`; `PolyOp.await (.poll [{ fd, events := 1 }] (some timeoutMs) false)` `[hIo]` |",
  "",
  "### 3. Minimal Verifiable Executable Skeleton (Spawning `git status`, entry `PosixMachine CoreCaps S UInt32`)",
  "",
  "```lean",
  "import LojitaCtx.Posix.Types",
  "import LojitaCtx.Posix.Program",
  "import LojitaCtx.Posix.PolyOp",
  "import LojitaCtx.Io.Buf",
  "import LojitaCtx.Io.FsLib",
  "import LojitaCtx.Oracle.PosixFunctor",
  "",
  "namespace Demo.GitStatusTool",
  "open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle",
  "",
  "def hIo   : .fdIoCap   ∈ CoreCaps := .head _",
  "def hFs   : .fsPathCap ∈ CoreCaps := .tail _ (.head _)",
  "def hNet  : .netCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))",
  "def hProc : .procCap   ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))",
  "def b (s : String) : Bytes := s.toUTF8.data.toList",
  "",
  "def spawnGitFree : FreeSys CoreCaps (Option (Fd × Fd)) := do",
  "  let .ok (pFd, cFd) ← FreeSys.call (PolyOp.acquire (.socketPair false false true)).toSys hNet",
  "    | return none",
  "  let .ok nullFd ← FreeSys.call",
  "      (PolyOp.acquire (.openFile none (b \"/dev/null\") { access := .readOnly, cloexec := true } 0)).toSys hFs",
  "    | let _ ← FreeSys.call (PolyOp.release (.fd pFd)).toSys hIo",
  "      let _ ← FreeSys.call (PolyOp.release (.fd cFd)).toSys hIo",
  "      return none",
  "  let spec : SpawnSpec := {",
  "    program         := b \"/usr/bin/git\"",
  "    argv            := [b \"git\", b \"status\", b \"--short\"]",
  "    fdMap           := [(nullFd, 0), (cFd, 1), (cFd, 2)]",
  "    newProcessGroup := true",
  "  }",
  "  let chRes ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc",
  "  let _ ← FreeSys.call (PolyOp.release (.fd nullFd)).toSys hIo",
  "  let _ ← FreeSys.call (PolyOp.release (.fd cFd)).toSys hIo",
  "  match chRes with",
  "  | .ok cfd => return some (cfd, pFd)",
  "  | _       =>",
  "    let _ ← FreeSys.call (PolyOp.release (.fd pFd)).toSys hIo",
  "    return none",
  "",
  "def app :=",
  "  (PosixMachine.ofFree spawnGitFree).bind fun",
  "    | none => PosixMachine.doneOr (.inl (1 : UInt32))",
  "    | some (cfd, pFd) =>",
  "      PosixMachine.doneOr <| .inr <|",
  "        (readAll hIo { fd := pFd }).bind fun (rRes, _) =>",
  "          let out := match rRes with | .ok bs => bs | _ => []",
  "          (writeAll hIo { fd := 1, remaining := out }).bind fun _ =>",
  "            PosixMachine.ofFree (A := UInt32) do",
  "              let reap ← FreeSys.call (PolyOp.observe (.childReap cfd false)).toSys hProc",
  "              let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIo",
  "              let _ ← FreeSys.call (PolyOp.release (.fd pFd)).toSys hIo",
  "              match reap with",
  "              | .ok (some { status := .exited c, .. }) => return UInt32.ofNat c",
  "              | _                                      => return 1",
  "",
  "end Demo.GitStatusTool",
  "```",
  "",
  "### 4. On-Demand Source Lookup Index",
  "- **Full 7-class `PolyOp` signatures and parameter structs** (`ptyPair`/`ttyAttr`, `flock`, `xattr`, `inotify`, `passFds`, `Errno`): `LojitaCtx/Posix/{PolyOp,Types,ExtTypes,Tty}.lean`.",
  "- **State-machine combinators, pure `runPrefix` simulator & buffered streams**: `LojitaCtx/Posix/Program.lean`, `LojitaCtx/Io/{Buf,FsLib}.lean`.",
  "- **Formal POSIX kernel models and frame/invariance theorems**: `LojitaCtx/Posix/{PolyMeta,PolyHandleLaws}.lean`, `LojitaCtx/Posix/Kernel/*`, `LojitaCtx/Posix/Vfs/*`, `LojitaCtx/Io/*Refinement.lean`.",
  "",
  "### 5. `Ownership` Scripts, Local `LoopServer`s, and Resident `lojita-kerneld`",
  "1. **Finite concurrent scripts `Prog Ψ Θ s₁ s₂ A` (`s₁ → s₂`) & child orchestration** (`Ownership/{Base,Spec,Prog,PosixFunctor,ShowcaseMain,WorkerMain}.lean`):",
  "   - Single-owned static directory trees `ResSt` (`.file (ty : ValTy) | .dir entries` with prefix-free `encodeVal`/`decodeVal` round-trip theorems) split across parallel branches via `SplitCtx` (`Prog.par`).",
  "   - POSIX child lifecycles: `spawnIslandFree` (exclusive `cwd`, framed IPC `fd = 3`, isolated process group); `posixPollAny hIo workers (some timeoutMs)` (**returns `.ok none` on timeout while leaving every active child handle alive and undisturbed**); `awaitWorkerMachine` (reads result frame & reaps); `posixAbortMany` (batch `-SIGKILL` + `childReap`, zero orphans).",
  "2. **Self-looping local services `LoopServer s sig` (`s → s`), `.dat` credential gating & externalized lazy activation**:",
  "   - `Prog.withLocalServer` locks exclusive subtree `s`, exposes a freely shareable `.sharedSrv` endpoint in `Θ : SharedCtx` (`Cmd.callShared` / `callUnixSharedEndpoint`), and returns `s` on scope exit.",
  "   - **`.dat` credential gating (`ValTy.credReq`)**: Enforce per-role read/write/audit permissions inside `WireSig` via `.dat` keys (e.g. `credDbCoalg` in `Ownership/Spec.lean`; invalid keys return a domain error sum without lifecycle faults).",
  "   - **Externalized activation (`<id>=alwaysOn | lazy | lazy:<idleTimeoutMs>`, `loadActivationConfigMachine`)**: Under `lazy:<ms>`, `mountLocalServerFree` pre-binds only the `AF_UNIX` listening socket (**0 child processes, 0 RAM**), `lazyActivateOnIncomingMachine` + `serveOneWithIdleTimeoutMachine` wake on traffic and flush/exit back to 0 RAM on idle - proven equivalent to `alwaysOn` by `lazy_alwaysOn_equiv`.",
  "3. **Resident `lojita-kerneld` 4-instruction protocol (`.lojita/kerneld.sock`, `LojitaCtx/Oracle/Spec.lean`)**:",
  "   ```lean",
  "   inductive ModRef where | inline (src : Bytes) | casBlob (sha256 : Bytes)",
  "   inductive KernelOp where",
  "     | checkModule   (deps : List ModRef) (mod : ModRef)                   -- Elaborate + zero sorry/partial/unsafe audit → Except Bytes ModSeal",
  "     | buildExe      (deps : List ModRef) (entry : Bytes)                  -- Compile PosixMachine entry to static ELF in TreeCAS → Except Bytes ExeSeal",
  "     | verifyExeSeal (exe : ExeSeal)                                       -- Verify binary seal against monotonic SealLedger → Except Bytes Bool",
  "     | evalFast      (deps : List ModRef) (mod : ModRef) (declName : Bytes)-- TCB-isolated fast closed-term evaluation → Except Bytes FastEvalResult",
  "   ```",
  "   - **Ambient imports omit `deps`**: `LojitaCtx.*`, `Mathlib.<Sub>.*`, `Std.*`, and `Batteries.*` resolve/cache automatically; pass **only workspace/node object-layer `.lean` dependencies in topological order** in `deps` (keep executable `PosixMachine` entry modules free of `Mathlib.*` so `canSlimLink` links `~7 MB` static ELFs).",
  "   - **In-program self-hosting**: Object-layer `Ownership` / `PosixMachine` executables can connect directly to `.lojita/kerneld.sock` at runtime via `LojitaCtx.Oracle.PosixFunctor.runOverUnixOracle`."
]

/-- Section 1: Full categorical programming calculus (§1–§3 + `lojita-kerneld` tips) and conditional POSIX/`Ownership` guide (§5–§6). -/
def renderCoreSection (r : RoleSpec) : PromptDoc :=
  let coreDoc := singleton "Core Categorical Calculus & Verification Guide"
    (coreIntroAndSec1 ++ "\n\n" ++ coreSec2 ++ "\n\n" ++ coreSec3AndTips)
  if roleNeedsPosixNotes r then
    append coreDoc (singleton "Frozen POSIX Narrow Waist, `Ownership` Prog / Server & Resident `lojita-kerneld`" posixOwnershipDoc)
  else
    coreDoc

/-- Section 2 (Pluggable for programming profiles; unloaded in pure math theorem proving):
    Guides active pre-spec observation, distinguishing-example interaction, and inter-layer (`T_i → T_{i+1}`)
    fiber-targeted adversarial testing while mentioning ONLY tools within `r.allowedScopeKinds`. -/
def renderObservationSection (prof : SystemProfile) (r : RoleSpec) : PromptDoc :=
  if !prof.enableEmpiricalObservation then
    empty
  else
    let hasWb := r.allowedScopeKinds.contains .metaWorkbench
    let hasDeliv := r.allowedScopeKinds.contains .metaDeliverable
    let hasOrch := r.allowedScopeKinds.contains .metaOrch
    let probeChannels :=
      "evaluate tricky boundary inputs, fragmented `LojitaCtx.Posix.runPrefix` traces, or side-by-side alternative candidate functors (`F_i x*` vs. `F_i_alt x*`) via `lojita_eval_closed`" ++
      (if hasWb then "; run finite-domain enumerators or adversarial sweeps via `lojita_workbench_run`" else "") ++
      (if hasDeliv then "; exercise compiled binaries on malformed/boundary inputs via `lojita_test_sealed_exe`" else "") ++
      (if hasOrch then "; or launch a lightweight child probe focused on finding a counterexample or exhibiting two non-bisimilar implementations satisfying `Spec_i`" else "") ++
      "."
    let reviseHint :=
      if hasOrch then
        "When delegating revisions to a persistent child node, remember `.node/ledger` is monotonic: use a fresh versioned `taskKey` (such as `t_i_v2`) together with `sessionMode = \"resume\"` so the child runs under the tightened spec and preserves intact fibers via `Transport`."
      else
        "Tighten the specification/lemmas on that weak fiber and re-verify before building higher layers on top."
    let body := String.intercalate "\n\n" [
      "In software engineering - unlike proving a fixed theorem inside an immutable mathematical theory - specifications themselves are authored artifacts that can be under-constrained or misaligned with real-world edge cases. Passing `lojita_verify_mod` confirms `Points(Spec)` is inhabited, and `lojita_verify_refute` catches impossible/contradictory specs (`Points(Spec) → False`), but **neither compiler check alerts you when a specification is too loose** and admits unintended or degenerate implementations alongside the intended one.",
      "- **Observe and align before freezing specifications**: Before locking down base blueprints or `spec/` contracts, inspect existing ambient modules, data formats, and boundary conventions directly with your perception and closed-evaluation tools rather than guessing from memory. When working interactively with a user and an external requirement has genuine ambiguity on edge cases (error recovery, tie-breaking, empty or nested boundaries, truncation, resource limits) that cannot be deduced from the workspace, surface a **concrete distinguishing input `x*`** (*\"On input `x*`, interpretation A yields `y_A` while interpretation B yields `y_B` - which is desired?\"*) rather than silently baking an unverified guess into the base layer. Also sanity-check that implication preconditions are satisfiable so theorems do not hold vacuously.",
      "- **Probe high-slack fibers after finishing layer `T_i` and before writing `T_{i+1}`**: Layered systems grow upward (`T_0 ← ... ← T_i ← T_{i+1}`), where each `T_i` program is a color-preserving functor (`ColorFunctor` / lifted machine) factored across base object fibers (`fibFunctor o`) and operation multi-arrow fibers (`arrMap a`). Once `T_i` verifies with `OK_MOD`, pause before lifting to `T_{i+1}` and scan `T_i`'s fibers:\n  - **Spot weak fibers**: Look for fibers where `Spec_i` has few equational laws or test cases and **many non-equivalent candidate implementations could still pass** (for instance, fibers constrained only by outer port colors `PolyArrowMap.edge_eq` or one-sided safety `VirtualCell`s, or error / short-read / `EINTR` / empty-boundary / self-loop `s → s → s` branches where a constant fallback or mutant functor would also pass).\n  - **Concentrate adversarial & differential tests there**: Focus testing directly on those high-slack fibers - " ++ probeChannels ++ "\n  - **Tighten and revise before moving up**: If probing exposes wrong edge behavior or dangerous spec slack on `T_i`, tighten `Spec_i` to rule out the bad candidates and revise `T_i` first before writing `T_{i+1}`. " ++ reviseHint
    ]
    singleton "Empirical Observation, Interactive Alignment & Inter-Layer Fiber Testing" body

/-- Section 3: Soft workspace orientation (object code vs. mounted tools; zero dogmatic role preaching). -/
def renderScopeSection (r : RoleSpec) : PromptDoc :=
  let childLine :=
    if r.allowedChildRoles.isEmpty then []
    else ["- Available child configurations for delegation: `" ++ String.intercalate "`, `" r.allowedChildRoles ++ "`."]
  let orchLines :=
    if !r.allowedScopeKinds.contains .metaOrch then []
    else [
      "- **Asynchronous Concurrency, Soft Check-Ins & Flexible Observability (`lojita_node_spawn` / `poll` / `wait` / `audit` / `abort`)**:",
      "  - Prefer `lojita_node_spawn` (returns `jobId` immediately without blocking the MCP channel) over blocking `lojita_node_wake` whenever delegating independent modules or continuing local verification/probing while children run.",
      "  - **Check in on schedule, do not kill by default**: Omit `timeoutMs` (or leave it `0`) on `lojita_node_spawn` / `lojita_node_wake` / `lojita_node_race` so children run without an automatic hard-kill deadline; only set a positive `timeoutMs` when an explicit outer hard safety cap is specifically desired. Use bounded `lojita_node_wait(waitMode=\"any\", timeoutMs=...)` or periodic `lojita_node_poll` as **non-destructive check-in timers** — wait expiry never kills running children.",
      "  - **Flexible pull & push progress inspection (do not hardcode a single mechanism)**:",
      "    - *Pull*: Inspect running children via `lojita_node_poll` / `lojita_node_wait` telemetry (`elapsedMs`, `srcFiles`, `ledgerBytes`, `eventsBytes`, latest event tail), or call `lojita_node_audit` (directly on `nodeRel`, or by dispatching a lightweight auditor agent holding only the read-only `(checkpointSock, auditKey)` pair surfaced by `spawn`/`poll`/`wait`) to review `.node/ledger`, session state, and live checkpoint trails without disturbing active worker sandboxes.",
      "    - *Push*: Each spawned child receives a worker-scoped append-only `reportKey` (`LOJITA_CHECKPOINT_SOCK` + `LOJITA_CHECKPOINT_REPORT_KEY`) and can proactively push milestone summaries and verified intermediate `ModSeal`s via `lojita_report_checkpoint` (alongside verified modules in `src/` and `.node/ledger`), keeping long-running convergence observable without interruption.",
      "  - **Act on evidence rather than killing blindly**:",
      "    - Steady convergence -> let the child continue (and optionally harvest verified intermediate modules/`ModSeal`s early).",
      "    - Spinning on a dubious subgoal or stalled approach -> keep it alive and call `lojita_node_spawn` on the **same `taskKey`** with `branchMode=\"refute\"` or an alternative strategy (`kind=\"empty\"` or a disjoint `nodeRel`); the first branch verified by `lojita-kerneld` seals `taskKey` and automatically `-SIGKILL`-preempts losing same-`taskKey` siblings.",
      "    - Deadlocked or needs mid-course redirection -> explicitly call `lojita_node_abort` to reclaim cleanly and salvage verified ledger entries, then re-dispatch on a fresh versioned `taskKey` (optionally with `sessionMode=\"resume\"`).",
      "  - Before emitting `LOJITA_RESULT_BEGIN`, ensure every spawned async job has finished (`lojita_node_wait`) or been explicitly terminated (`lojita_node_abort`)."
    ]
  let objLine :=
    if r.objectEnv.objServiceSpecs.isEmpty then
      ["- Object-layer deliverables: pure closed-world Lean 4 modules under `src/` (`ModRef`), verified via `lojita_verify_mod` and simulated in memory via `lojita_eval_closed`."]
    else
      ["- Object-layer service interfaces visible for `import` in `src/*.lean`: `" ++
       String.intercalate "`, `" r.objectEnv.objServiceSpecs ++ "`."]
  let body := String.intercalate "\n" (
    [ "- Workspace view: read-only `spec/` and ambient libraries (`LojitaCtx/`, `Ownership/`, `LojitaKernel/`, `LojitaSys/`, `.lake/packages/mathlib/`); mutable source tree strictly under `$LOJITA_NODE_DIR/src/`."
    , "- Mounted operational surface: all live I/O, verification, and orchestration run through the `lojita_sys` MCP tools documented below." ] ++
    childLine ++
    orchLines ++
    objLine
  )
  singleton "Workspace View & Object vs. Operational Layers" body

private def renderHighlightedDecl (d : ReflectedDeclDoc) : String :=
  let docLine := if d.doc.isEmpty then "" else "\n  " ++ d.doc
  "- `" ++ d.declName ++ " : " ++ d.typeSig ++ "`" ++ docLine

/-- Section 4: Mounted `MathSysPkg` world specification, proof/refutation semantics, and highlighted types. -/
def renderMathSysSection (m : ReflectedMathSysDoc) : PromptDoc :=
  let headerLines := [
    "- Mathematical system ID: `" ++ m.pkg.sysId ++ "`.",
    "- Canonical `MathSystem` declaration: `" ++ m.pkg.mathSystemDecl.declName ++ "` (module `" ++ m.pkg.mathSystemDecl.moduleName ++ "`).",
    "- Allowed object-layer import prefixes: `" ++ String.intercalate "`, `" m.pkg.allowedObjImports ++ "`.",
    "- World prelude dependencies (auto-prepended): `" ++ String.intercalate "`, `" m.pkg.worldPreludeFiles ++ "`."
  ]
  let docPart := if m.doc.isEmpty then [] else ["", m.doc]
  let tyPart :=
    (if m.stmtTypePretty.isEmpty then [] else ["- `Stmt`: `" ++ m.stmtTypePretty ++ "`"]) ++
    (if m.pointsTypePretty.isEmpty then [] else ["- `Points` (`Prove`): `" ++ m.pointsTypePretty ++ "` (and `Refute s := Points s -> False`)."])
  let hlPart :=
    if m.highlighted.isEmpty then []
    else ["", "### Highlighted World Declarations"] ++ m.highlighted.map renderHighlightedDecl
  singleton ("Mounted Formal World: `" ++ m.pkg.sysId ++ "`")
    (String.intercalate "\n" (headerLines ++ docPart ++ tyPart ++ hlPart))

private def renderFieldRow (f : ReflectedFieldDoc) : String :=
  let reqTxt :=
    if f.required then "yes"
    else match f.defaultVal with
      | some dv => "no (default `" ++ dv ++ "`)"
      | none    => "no"
  let desc := if f.doc.isEmpty then "-" else f.doc
  "| `" ++ f.fieldName ++ "` | `" ++ f.jsonType ++ "` | " ++ reqTxt ++ " | " ++ desc ++ " |"

/-- Section 5 (per mounted tool): Exact reflected tool documentation and parameter table. -/
def renderToolSection (t : ReflectedToolDoc) : PromptDoc :=
  let kindNote := if t.isExternal then "external pinned CLI" else "native frozen-IO"
  let header :=
    "Kind: " ++ kindNote ++
    (if t.doc.isEmpty then "" else "\n\n" ++ t.doc)
  let table :=
    if t.fields.isEmpty then "\n\n_Takes no parameters._"
    else
      "\n\n| Parameter | JSON Type | Required | Description |\n" ++
      "| :--- | :--- | :---: | :--- |\n" ++
      String.intercalate "\n" (t.fields.map renderFieldRow)
  singleton ("Tool: `" ++ t.toolName ++ "`") (header ++ table)

/-- Section 6: `functions.exec` anti-truncation pragma & standardized structured completion receipt. -/
def renderReceiptSection (r : RoleSpec) : PromptDoc :=
  let body := String.intercalate "\n" [
    "### Avoiding `functions.exec` Early Yield or Output Truncation",
    "`tool_output_token_limit` is raised to `200000` tokens and MCP `tool_timeout_sec` is `7200` s. When invoking `lojita_sys` MCP tools inside a `functions.exec` JavaScript block that may return large output (>10k tokens) or await a long verification/delegation call (>30 s), place this pragma on the first line of the script:",
    "```js",
    "// @exec: {\"yield_time_ms\": 180000, \"max_output_tokens\": 100000}",
    "```",
    "",
    "### Milestone Checkpoints & Progress Visibility",
    "For long-running proofs or multi-module constructions, keep intermediate progress observable rather than staying silent until the very end:",
    "- Verify stable sub-modules and lemmas incrementally with `lojita_verify_mod` (and keep `src/` clean) so intermediate verified `ModSeal`s and artifacts can be inspected or salvaged at any time.",
    "- When a checkpoint report channel (`LOJITA_CHECKPOINT_SOCK` + worker-scoped `reportKey`) is mounted in your environment, proactively call `lojita_report_checkpoint` to push concise milestone updates and verified intermediate `ModSeal`s (holding `reportKey` grants append-only reporting without exposing parent `auditKey` logs).",
    "",
    "### Completion Receipt",
    "After verifying your final deliverable with `lojita_verify_mod` (`ROLE=solve`) or `lojita_verify_refute` (`ROLE=refute`), conclude your final message with:",
    "```text",
    "LOJITA_RESULT_BEGIN",
    "STATUS=OK",
    "ROLE=solve",
    "NODE_ROLE=" ++ r.roleId,
    "FILE=src/Solution.lean",
    "WITNESS=<FullyQualifiedDeclName>",
    "LOJITA_RESULT_END",
    "```",
    "For refutation tasks, set `ROLE=refute` and set `WITNESS` to the verified `Refute` theorem. Add one `DEP=<path>` line per extra local dependency not already passed in `LOJITA_DEPS`."
  ]
  singleton "Runtime Execution & Completion Receipt" body

private def renderSkillToolLine (t : ReflectedToolDoc) : String :=
  let reqFields := t.fields.filterMap fun f => if f.required then some f.fieldName else none
  let optFields := t.fields.filterMap fun f => if !f.required then some (f.fieldName ++ "?") else none
  let sig := String.intercalate ", " (reqFields ++ optFields)
  "- `tools.mcp__lojita_sys__" ++ t.toolName ++ "({ " ++ sig ++ " })`"

/-- Deterministically assemble `(systemPromptMd, skillMd)` for a role with zero drift
    and zero mention of unmounted tools. `SKILL.md` stays compact (anti-truncation pragma +
    exact mounted tool index) so user-turn injection never duplicates the full parameter tables. -/
def assembleRolePrompts (prof : SystemProfile) (role : RoleSpec)
    (mathDoc : ReflectedMathSysDoc) (toolDocs : List ReflectedToolDoc) :
    String × String :=
  let customDocs :=
    if prof.customGlobalPrompt.isEmpty then []
    else [singleton "Profile Notes" prof.customGlobalPrompt]
  let obsDocs :=
    let obs := renderObservationSection prof role
    if obs.fragments.isEmpty then [] else [obs]
  let toolSections := toolDocs.map renderToolSection
  let systemDoc := concat (
    [ renderCoreSection role ] ++
    obsDocs ++
    [ renderScopeSection role
    , renderMathSysSection mathDoc ] ++
    toolSections ++
    [ renderReceiptSection role ] ++
    customDocs
  )
  let skillBody := String.intercalate "\n" ([
    "Profile: `" ++ prof.profileName ++ "` | World: `" ++ mathDoc.pkg.sysId ++ "` | Mounted `lojita_sys` MCP tools (" ++ toString toolDocs.length ++ "):",
    ""
  ] ++ toolDocs.map renderSkillToolLine ++ [
    "",
    "Tip for `functions.exec`: start long-running or large-output scripts with `// @exec: {\"yield_time_ms\": 180000, \"max_output_tokens\": 100000}` so output is never truncated or yielded prematurely."
  ])
  let skillDoc := singleton ("Mounted `lojita_sys` MCP Quick Reference (`" ++ role.roleId ++ "`)") skillBody
  (systemDoc.renderMd, skillDoc.renderMd)

end LojitaSys.Component.PromptMonoid
