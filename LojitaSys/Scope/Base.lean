import LojitaCtx.ColoredPolycategory
import LojitaCtx.Oracle.Base

namespace LojitaSys.Scope.Base
open LojitaCtx.ColoredPolycategory LojitaCtx.Oracle

/-- Five fundamental capability colors in a single fractal node's execution boundary. -/
inductive ScopeColor where
  | specRo      -- Read-only parent-assigned specification (`spec/*.lean`)
  | objSrc      -- Mutable object-layer source files (`src/*.lean`, passive `ModRef` data)
  | objSealed   -- Kernel-verified object deliverable (`ModSeal`, proven against `specRo`)
  | metaWb      -- Scoped meta-workbench handle (`src/` + `.node/scratch/`, isolated from `specRo`)
  | parentExec  -- Parent-owned `WorldRunner` deployment authority
  deriving Repr, DecidableEq, Inhabited

/-- Legal intra-node and parent-handoff generator hyperedges.
    Physically absent:
    1. No arrow mutates/consumes `specRo` without returning `specRo` intact;
    2. No arrow takes unsealed `objSrc` directly into `parentExec` / `WorldRunner`;
    3. Only `checkAgainstSpec : (specRo, objSrc) → (specRo, objSealed)` mints `objSealed`,
       and only `parentDeploy : (parentExec, objSealed) → (parentExec)` deploys a deliverable. -/
inductive ScopeOp where
  | inspectSpec      -- (specRo)                → (specRo)
  | editObjSrc       -- (objSrc)                → (objSrc)
  | runWorkbench     -- (metaWb, objSrc)        → (metaWb, objSrc)
  | checkAgainstSpec -- (specRo, objSrc)        → (specRo, objSealed)
  | forkSealed       -- (objSealed)             → (objSealed, objSealed)
  | dropSealed       -- (objSealed)             → ()
  | parentDeploy     -- (parentExec, objSealed) → (parentExec)
  deriving Repr, DecidableEq, Inhabited

def ScopeOp.edge : ScopeOp → Hyperedge.{0, 0, 0} ScopeColor ScopeColor
  | .inspectSpec      => (Boundary.unit .specRo,                  Boundary.unit .specRo)
  | .editObjSrc       => (Boundary.unit .objSrc,                  Boundary.unit .objSrc)
  | .runWorkbench     => (Boundary.pair .metaWb .objSrc,          Boundary.pair .metaWb .objSrc)
  | .checkAgainstSpec => (Boundary.pair .specRo .objSrc,          Boundary.pair .specRo .objSealed)
  | .forkSealed       => (Boundary.unit .objSealed,               Boundary.pair .objSealed .objSealed)
  | .dropSealed       => (Boundary.unit .objSealed,               Boundary.empty)
  | .parentDeploy     => (Boundary.pair .parentExec .objSealed,   Boundary.unit .parentExec)

abbrev ScopeTree : ColorTree.{0, 0} := ColorTree.mono ScopeColor _root_.id

def ScopeBase : ColoredPolycategory.{0, 0} ScopeTree :=
  ColoredPolycategory.ofType ScopeColor ScopeOp ScopeOp.edge

/-- Proarrow of all base scope generators. -/
def scopeBasePro : Proarrow.{0, 0} ScopeTree ScopeTree :=
  .mk ScopeBase.ArrowIdx (fun a => .base (ScopeBase.arrowEdge a))

/-- Singleton proarrow isolating the `parentDeploy` host deployment action. -/
def deployPro : Proarrow.{0, 0} ScopeTree ScopeTree :=
  .mk PUnit (fun _ => .base ScopeOp.parentDeploy.edge)

/-- Left framing tensor (`Tambara` passthrough context `ctx`) on 1-layer `ScopeTree` proarrows. -/
def scopeFramePro (ctx : Boundary.{0, 0} ScopeColor) :
    Proarrow.{0, 0} ScopeTree ScopeTree → Proarrow.{0, 0} ScopeTree ScopeTree
  | .mk K het =>
      .mk K (fun k => .base (parallelBoundary ctx (het k).edge.1, parallelBoundary ctx (het k).edge.2))

/-- Port-reindexing proarrow between color-isomorphic boundaries. -/
def scopeReindexPro (b₁ b₂ : Boundary.{0, 0} ScopeColor) : Proarrow.{0, 0} ScopeTree ScopeTree :=
  .mk PUnit (fun _ => .base (b₁, b₂))

/-- Color-preserving boundary isomorphism witness (zero-Mathlib, reusing `LojitaCtx.Oracle.Bij`). -/
structure ScopePortIso (b₁ b₂ : Boundary.{0, 0} ScopeColor) where
  bij   : Bij b₁.1 b₂.1
  ports : ∀ i, b₁.2 i = b₂.2 (bij i)

/-- Single legal step generated from `ScopeBase`, identity, port isomorphism, or framing. -/
inductive ScopeValidStep : Proarrow.{0, 0} ScopeTree ScopeTree → Prop where
  | base    : ScopeValidStep scopeBasePro
  | id      : ScopeValidStep (companion (ColorMap.id ScopeTree))
  | reindex {b₁ b₂ : Boundary.{0, 0} ScopeColor} (iso : ScopePortIso b₁ b₂) :
      ScopeValidStep (scopeReindexPro b₁ b₂)
  | frame   (ctx : Boundary.{0, 0} ScopeColor) {P : Proarrow.{0, 0} ScopeTree ScopeTree} :
      ScopeValidStep P → ScopeValidStep (scopeFramePro ctx P)

/-- Valid multi-step `ProChain` built exclusively out of `ScopeValidStep`s. -/
inductive ScopeValidChain : ProChain.{0, 0} ScopeTree ScopeTree → Prop where
  | nil  : ScopeValidChain (.nil ScopeTree)
  | cons {P : Proarrow.{0, 0} ScopeTree ScopeTree}
         {rest : ProChain.{0, 0} ScopeTree ScopeTree} :
         ScopeValidStep P → ScopeValidChain rest → ScopeValidChain (.cons P rest)

/-- Realizability of a concrete boundary `(src, tgt)` by a proarrow `P`. -/
def ScopeRealizesEdge (P : Proarrow.{0, 0} ScopeTree ScopeTree)
    (src tgt : Boundary.{0, 0} ScopeColor) : Prop :=
  match P with
  | .mk K het => ∃ k : K, (het k).edge = (src, tgt)

/- ## Port Classifications & Abstract Interpretation Projections onto `BoolTree` -/

def isSpecRo : ScopeColor → Bool
  | .specRo => true
  | _       => false

def hasSealAuth : ScopeColor → Bool
  | .specRo    => true
  | .objSealed => true
  | _          => false

def isParentExec : ScopeColor → Bool
  | .parentExec => true
  | _           => false

abbrev SpecPorts (b : Boundary.{0, 0} ScopeColor) : Type :=
  { i : b.1 // isSpecRo (b.2 i) = true }

abbrev SealAuthPorts (b : Boundary.{0, 0} ScopeColor) : Type :=
  { i : b.1 // hasSealAuth (b.2 i) = true }

abbrev ParentExecPorts (b : Boundary.{0, 0} ScopeColor) : Type :=
  { i : b.1 // isParentExec (b.2 i) = true }

def NoSpec (b : Boundary.{0, 0} ScopeColor) : Prop :=
  ∀ i : b.1, isSpecRo (b.2 i) = false

def NoSealAuth (b : Boundary.{0, 0} ScopeColor) : Prop :=
  ∀ i : b.1, hasSealAuth (b.2 i) = false

def NoParentExec (b : Boundary.{0, 0} ScopeColor) : Prop :=
  ∀ i : b.1, isParentExec (b.2 i) = false

def projSpecRo : ColorMap.{0, 0} ScopeTree BoolTree :=
  .color isSpecRo (fun c => .point c (isSpecRo c))

def projSealAuth : ColorMap.{0, 0} ScopeTree BoolTree :=
  .color hasSealAuth (fun c => .point c (hasSealAuth c))

def projParentExec : ColorMap.{0, 0} ScopeTree BoolTree :=
  .color isParentExec (fun c => .point c (isParentExec c))

def ArrowConservesSpec (a : PolyArrow ScopeTree.subColor ScopeTree.subColor) : Prop :=
  Nonempty (Bij (SpecPorts a.edge.1) (SpecPorts a.edge.2))

def ArrowNoMintSealed (a : PolyArrow ScopeTree.subColor ScopeTree.subColor) : Prop :=
  Nonempty (SealAuthPorts a.edge.2) → Nonempty (SealAuthPorts a.edge.1)

def ArrowConservesParentExec (a : PolyArrow ScopeTree.subColor ScopeTree.subColor) : Prop :=
  Nonempty (Bij (ParentExecPorts a.edge.1) (ParentExecPorts a.edge.2))

def specConservingImage : Proarrow.{0, 0} ScopeTree ScopeTree → Proarrow.{0, 0} BoolTree BoolTree
  | .mk K het =>
      .mk { k : K // ArrowConservesSpec (het k) }
          (fun ⟨k, _⟩ => .base (Hyperedge.map isSpecRo isSpecRo (het k).edge))

def sealAuthMonotoneImage : Proarrow.{0, 0} ScopeTree ScopeTree → Proarrow.{0, 0} BoolTree BoolTree
  | .mk K het =>
      .mk { k : K // ArrowNoMintSealed (het k) }
          (fun ⟨k, _⟩ => .base (Hyperedge.map hasSealAuth hasSealAuth (het k).edge))

def parentExecConservingImage : Proarrow.{0, 0} ScopeTree ScopeTree → Proarrow.{0, 0} BoolTree BoolTree
  | .mk K het =>
      .mk { k : K // ArrowConservesParentExec (het k) }
          (fun ⟨k, _⟩ => .base (Hyperedge.map isParentExec isParentExec (het k).edge))

end LojitaSys.Scope.Base
