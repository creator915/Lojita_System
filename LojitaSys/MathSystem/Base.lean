import LojitaCtx.ColoredPolycategory
import LojitaCtx.Oracle.Base
import LojitaKernel.Kernel

namespace LojitaSys.MathSystem.Base
open LojitaCtx.ColoredPolycategory LojitaCtx.Oracle LojitaKernel.Kernel

/- ## 1. Canonical 2-Layer Fibration Interface (`MathSystem`) -/

/-- Canonical presentation of any mathematical or computational system as a 2-layer fibration:
    - `Stmt`: syntactic points (propositions or hyperedge boundaries that can be written down);
    - `Points s`: witness fiber above `s` (proofs or constructions inhabiting `s`). -/
structure MathSystem.{u, v} : Type (max (u + 1) (v + 1)) where
  Stmt   : Type u
  Points : Stmt → Type v

/-- Canonical 2-layer `ColorTree` induced by a `MathSystem`: floor = `Stmt`, fibers = `Points s`. -/
def MathSystem.toColorTree.{v} (M : MathSystem.{v, v}) : ColorTree.{v, v} :=
  .color M.Stmt (fun s => ColorTree.mono (M.Points s) _root_.id)

/-- Embed any `MathSystem` statement into `LojitaKernel.Kernel.Task` so `evalChain` cut-elimination applies uniformly. -/
def MathSystem.toTask.{v} (M : MathSystem.{v, v}) (s : M.Stmt) : Task.{v} where
  Carrier := M.Points s
  Adm     := fun _ => True
  Spec    := fun _ => True

/-- Proof obligation for statement `s` in mathematical system `M`: finding a point in the witness fiber `M.Points s`. -/
abbrev MathSystem.Prove.{u, v} (M : MathSystem.{u, v}) (s : M.Stmt) : Type v :=
  M.Points s

/-- Refutation obligation for statement `s` in mathematical system `M`: proving the witness fiber `M.Points s` is empty. -/
abbrev MathSystem.Refute.{u, v} (M : MathSystem.{u, v}) (s : M.Stmt) : Prop :=
  M.Points s → False

/-- Zero-axiom soundness cut: a statement cannot admit both a proof point and a refutation. -/
theorem MathSystem.no_contradiction.{u, v} (M : MathSystem.{u, v}) (s : M.Stmt)
    (w : M.Prove s) (r : M.Refute s) : False :=
  r w

/- ## 2. Composable `MathSystem` Homomorphisms & Algebraic Combinators -/

/-- Structure-preserving translation between two mathematical systems (maps statements and proof points). -/
structure MathSystemHom.{u₁, v₁, u₂, v₂}
    (M₁ : MathSystem.{u₁, v₁}) (M₂ : MathSystem.{u₂, v₂}) : Type (max u₁ v₁ u₂ v₂) where
  mapStmt  : M₁.Stmt → M₂.Stmt
  mapPoint : (s : M₁.Stmt) → M₁.Points s → M₂.Points (mapStmt s)

/-- Identity homomorphism on a `MathSystem`. -/
def MathSystemHom.id.{u, v} (M : MathSystem.{u, v}) : MathSystemHom M M where
  mapStmt  := _root_.id
  mapPoint := fun _ w => w

/-- Sequential composition of `MathSystem` homomorphisms. -/
def MathSystemHom.comp.{u₁, v₁, u₂, v₂, u₃, v₃}
    {M₁ : MathSystem.{u₁, v₁}} {M₂ : MathSystem.{u₂, v₂}} {M₃ : MathSystem.{u₃, v₃}}
    (g : MathSystemHom M₂ M₃) (f : MathSystemHom M₁ M₂) : MathSystemHom M₁ M₃ where
  mapStmt  := fun s => g.mapStmt (f.mapStmt s)
  mapPoint := fun s w => g.mapPoint (f.mapStmt s) (f.mapPoint s w)

/-- Pull back a `MathSystem` along a syntactic statement translation `f : S' → M.Stmt`. -/
def MathSystem.pullback.{u₁, u₂, v} (M : MathSystem.{u₂, v}) {S' : Type u₁}
    (f : S' → M.Stmt) : MathSystem.{u₁, v} where
  Stmt   := S'
  Points := fun s => M.Points (f s)

/-- Canonical homomorphism from `M.pullback f` back into `M`. -/
def MathSystem.pullbackHom.{u₁, u₂, v} (M : MathSystem.{u₂, v}) {S' : Type u₁}
    (f : S' → M.Stmt) : MathSystemHom (M.pullback f) M where
  mapStmt  := f
  mapPoint := fun _ w => w

/-- Carve out an admissible sub-system by imposing a witness predicate `P` on each fiber. -/
def MathSystem.restrict.{u, v} (M : MathSystem.{u, v})
    (P : (s : M.Stmt) → M.Points s → Prop) : MathSystem.{u, v} where
  Stmt   := M.Stmt
  Points := fun s => { w : M.Points s // P s w }

/-- Forgetful inclusion homomorphism from a restricted sub-system `M.restrict P` into `M`. -/
def MathSystem.restrictHom.{u, v} (M : MathSystem.{u, v})
    (P : (s : M.Stmt) → M.Points s → Prop) : MathSystemHom (M.restrict P) M where
  mapStmt  := _root_.id
  mapPoint := fun _ w => w.1

/-- Cartesian product of two mathematical systems (conjunction of statements and paired witnesses). -/
def MathSystem.prod.{u₁, v₁, u₂, v₂}
    (M₁ : MathSystem.{u₁, v₁}) (M₂ : MathSystem.{u₂, v₂}) :
    MathSystem.{max u₁ u₂, max v₁ v₂} where
  Stmt   := M₁.Stmt × M₂.Stmt
  Points := fun p => M₁.Points p.1 × M₂.Points p.2

/-- First projection homomorphism from `M₁.prod M₂` to `M₁`. -/
def MathSystem.prodFst.{u₁, v₁, u₂, v₂}
    (M₁ : MathSystem.{u₁, v₁}) (M₂ : MathSystem.{u₂, v₂}) :
    MathSystemHom (M₁.prod M₂) M₁ where
  mapStmt  := Prod.fst
  mapPoint := fun _ p => p.1

/-- Second projection homomorphism from `M₁.prod M₂` to `M₂`. -/
def MathSystem.prodSnd.{u₁, v₁, u₂, v₂}
    (M₁ : MathSystem.{u₁, v₁}) (M₂ : MathSystem.{u₂, v₂}) :
    MathSystemHom (M₁.prod M₂) M₂ where
  mapStmt  := Prod.snd
  mapPoint := fun _ p => p.2

/-- Disjoint union (coproduct) of an `I`-indexed family of mathematical systems. -/
def MathSystem.indexed.{ι, u, v} (I : Type ι) (fam : I → MathSystem.{u, v}) :
    MathSystem.{max ι u, v} where
  Stmt   := (i : I) × (fam i).Stmt
  Points := fun p => (fam p.1).Points p.2

/-- Canonical injection homomorphism of component `i` into an indexed family `MathSystem.indexed`. -/
def MathSystem.indexedIn.{ι, u, v} {I : Type ι} (fam : I → MathSystem.{u, v}) (i : I) :
    MathSystemHom (fam i) (MathSystem.indexed I fam) where
  mapStmt  := fun s => ⟨i, s⟩
  mapPoint := fun _ w => w

/- ## 3. Source 1: Deeply-Embedded General `ColoredPolycategory` Deduction Systems -/

/-- Explicit wiring discipline over a generator `ColoredPolycategory`:
    selects which `ProChain` steps are legal inference derivations in this mathematical system. -/
structure PolyDeductionSystem.{u, w} where
  tree         : ColorTree.{u, w}
  generators   : ColoredPolycategory.{u, w} tree
  ValidWiring  : ProChain.{u, w} tree tree → Prop
  valid_nil    : ValidWiring (.nil tree)
  valid_append : ∀ {c₁ c₂}, ValidWiring c₁ → ValidWiring c₂ → ValidWiring (c₁.append c₂)

/-- Syntactic statements of a `PolyDeductionSystem` are target multi-arrow boundaries `(Γ, Δ)`. -/
abbrev PolyStmt.{u, w} (D : PolyDeductionSystem.{u, w}) : Type (w + 1) :=
  Hyperedge.{w, w, w} D.tree.Obj D.tree.Obj

/-- Global-point (`0 → 1`) statement specialization `(Boundary.empty, Boundary.unit p)`. -/
def PolyDeductionSystem.globalStmt.{u, w} (D : PolyDeductionSystem.{u, w})
    (p : D.tree.Obj) : PolyStmt D :=
  (Boundary.empty, Boundary.unit p)

/-- Witness points over boundary `b`: indices in `P` whose arrow has exact boundary `b`. -/
def PolyChainReaches.{u, w} {c : ColorTree.{u, w}}
    (P : Proarrow.{u, w} c c) (b : Hyperedge.{w, w, w} c.Obj c.Obj) : Type w :=
  match P with
  | .mk K het => { k : K // (het k).edge = b }

/-- A formal derivation of boundary `b` in `D`: a valid `ProChain` whose cut-eliminated `evalChain` reaches `b`. -/
structure PolyDerivation.{u, w} (D : PolyDeductionSystem.{u, w}) (b : PolyStmt D) :
    Type (max (u + 1) (w + 1)) where
  chain   : ProChain.{u, w} D.tree D.tree
  isValid : D.ValidWiring chain
  hit     : PolyChainReaches (evalChain chain) b

/-- Canonical lowering of any `PolyDeductionSystem` into the unified `MathSystem` interface. -/
def PolyDeductionSystem.toMathSystem.{u, w} (D : PolyDeductionSystem.{u, w}) :
    MathSystem.{w + 1, max (u + 1) (w + 1)} where
  Stmt   := PolyStmt D
  Points := PolyDerivation D

/- ## 4. Source 2: Shallowly-Embedded Subcategories of Lean 4 (`Task` / `Sol`) -/

/-- Canonical `MathSystem` for shallowly-embedded Lean 4 `Task` specifications and `Sol` witnesses. -/
def taskMathSystem.{v} : MathSystem.{v + 1, v} where
  Stmt   := Task.{v}
  Points := Sol.{v}

end LojitaSys.MathSystem.Base
