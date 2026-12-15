import LojitaCtx.Posix.Types
import LojitaCtx.Oracle.Spec
import Ownership.Spec
import LojitaSys.Component.Spec
import LojitaSys.Component.Profile

namespace LojitaSys.Component.PkgSpec
open LojitaCtx.Posix LojitaCtx.Oracle Ownership.Spec
open LojitaSys.Component.Spec LojitaSys.Component.Profile

/-
# Irreducible Component Tuple & Downstream Prompt Slot Primitives (`LojitaSys.Component.PkgSpec`)

Contains ONLY irreducible leaf descriptors lifted into the `CompBase` polycategory
(`LojitaSys.Component.RecipeSpec`):
1. `PromptSource` / `VerifiedExampleRef` / `PromptSlot`: fill-in-the-blank downstream Prompt slots
   supporting external `.md` files (zero Lean string escaping), auto-reflected `DeclRef`s, and
   `lojita-kerneld`-checked positive/refutation `.lean` examples;
2. `PurePkg` (2-tuple = `(PromptSlot, Lean4 code/world/tool)`) and `ExtPkg`
   (3-tuple = `(PromptSlot, Lean4 formal model, external endpoint)`), keeping all upstream
   `*Spec.lean` and `*Proofs.lean` modules 100% free of Prompt strings;
3. `PromptCodeIface` / `PkgCodeIface`: prose-erased projections enabling 0-recompilation NixOS
   Early Cutoff via `LojitaKernel.Recipe.liftEarlyCutoff`.
-/

/-- Source of human/architect-authored conceptual prose for a `PromptSlot`.
    `LojitaAssembler` hashes `.mdFile` bytes directly into `drvKey` and `FastWitness` while keeping
    role `mcp-server` ELF `mcpCacheKey` completely independent of prose edits. -/
inductive PromptSource where
  | empty
  | inline (markdown : String)
  | mdFile (workspaceRelPath : String)
  deriving Repr, DecidableEq, Inhabited

/-- Verification gate mode for a component's real `.lean` example module. -/
inductive ExampleGateMode where
  | prove
  | refute
  deriving Repr, DecidableEq, Inhabited

/-- Real compilable positive or `: False` anti-pattern example module bound to a `PromptSlot`.
    Verified by `lojita-kerneld` during `LojitaAssembler` closure derivation before embedding. -/
structure VerifiedExampleRef where
  title       : String
  leanFile    : String
  witnessDecl : String := ""
  expectMode  : ExampleGateMode := .prove
  deriving Repr, DecidableEq, Inhabited

/-- Unified downstream prompt slot for atomic packages and top-level shared system prompts. -/
structure PromptSlot where
  slotId           : String
  heading          : String
  prose            : PromptSource := .empty
  exportedDecls    : List DeclRef := []
  verifiedExamples : List VerifiedExampleRef := []
  deriving Repr, DecidableEq, Inhabited

/-- Prose-erased code interface of a `PromptSlot` (invariant under `.md` prose edits by `rfl`). -/
structure PromptCodeIface where
  slotId           : String
  exportedDecls    : List DeclRef
  verifiedExamples : List VerifiedExampleRef
  deriving Repr, DecidableEq, Inhabited

def PromptSlot.codeIface (s : PromptSlot) : PromptCodeIface where
  slotId           := s.slotId
  exportedDecls    := s.exportedDecls
  verifiedExamples := s.verifiedExamples

/-- Typed tool binding pairing MCP `toolName` and `scopeKind` with its `DeclRef`
    (cross-checked both in pure `CompPatchAtlas` `StackCompat` and in `ReflectMeta`). -/
structure MountedToolBinding where
  toolName  : String
  scopeKind : ToolScopeKind
  decl      : DeclRef
  deriving Repr, DecidableEq, Inhabited

/-- Endogenous component 2-tuple: `(PromptSlot, Lean 4 world / mechanism / native tool refs)`. -/
structure PurePkg where
  pkgId              : String
  prompt             : PromptSlot
  mathSys?           : Option MathSysPkg := none
  allowedObjImports  : List String := []
  worldPreludeFiles  : List String := []
  deliverableHasMain : Bool := false
  requiredScopes     : List ToolScopeKind := []
  nativeTools        : List MountedToolBinding := []
  serviceActivations : List ServiceActivationEntry := []
  compileTimeGates   : List DeclRef := []
  deriving Repr, DecidableEq, Inhabited

/-- External daemon socket or pinned binary contract for an `ExtPkg` 3-tuple. -/
inductive ExternalEndpoint where
  | unixDaemon (sockEnvKey : String) (defaultRelSock : String) (configGenHash : String := "")
  | pinnedBin  (binPathOrCas : String) (expectedSeal : Option ExeSeal := none)
  deriving Repr, DecidableEq, Inhabited

/-- External component 3-tuple: `(PromptSlot, Lean 4 formal model refs, ExternalEndpoint)`. -/
structure ExtPkg where
  pkgId            : String
  prompt           : PromptSlot
  modelDecls       : List DeclRef
  requiredScopes   : List ToolScopeKind := []
  extTools         : List MountedToolBinding := []
  endpoint         : ExternalEndpoint
  compileTimeGates : List DeclRef := []
  deriving Repr, DecidableEq, Inhabited

/-- Unified sum of endogenous 2-tuples and external 3-tuples. -/
inductive CompPkg where
  | pure (pkg : PurePkg)
  | ext  (pkg : ExtPkg)
  deriving Repr, DecidableEq, Inhabited

def CompPkg.pkgId : CompPkg → String
  | .pure p => p.pkgId
  | .ext  p => p.pkgId

def CompPkg.prompt : CompPkg → PromptSlot
  | .pure p => p.prompt
  | .ext  p => p.prompt

def CompPkg.mathSys? : CompPkg → Option MathSysPkg
  | .pure p => p.mathSys?
  | .ext  _ => none

def CompPkg.toolBindings : CompPkg → List MountedToolBinding
  | .pure p => p.nativeTools
  | .ext  p => p.extTools

def CompPkg.effectiveScopes (c : CompPkg) : List ToolScopeKind :=
  let explicit := match c with | .pure p => p.requiredScopes | .ext p => p.requiredScopes
  let fromTools := c.toolBindings.map (·.scopeKind)
  explicit ++ fromTools.filter (fun sk => !explicit.contains sk)

def CompPkg.compileTimeGates : CompPkg → List DeclRef
  | .pure p => p.compileTimeGates
  | .ext  p => p.compileTimeGates

def CompPkg.modelDecls : CompPkg → List DeclRef
  | .pure _ => []
  | .ext  p => p.modelDecls

def CompPkg.endpoint? : CompPkg → Option ExternalEndpoint
  | .pure _ => none
  | .ext  p => some p.endpoint

/-- Prose-erased binary/type interface of a `CompPkg` (used as the base fiber in `RoleIfaceCat`). -/
structure PkgCodeIface where
  pkgId            : String
  promptCode       : PromptCodeIface
  mathSys?         : Option MathSysPkg
  effectiveScopes  : List ToolScopeKind
  toolBindings     : List MountedToolBinding
  modelDecls       : List DeclRef
  endpoint?        : Option ExternalEndpoint
  compileTimeGates : List DeclRef
  deriving Repr, DecidableEq, Inhabited

def CompPkg.codeIface (c : CompPkg) : PkgCodeIface where
  pkgId            := c.pkgId
  promptCode       := c.prompt.codeIface
  mathSys?         := c.mathSys?
  effectiveScopes  := c.effectiveScopes
  toolBindings     := c.toolBindings
  modelDecls       := c.modelDecls
  endpoint?        := c.endpoint?
  compileTimeGates := c.compileTimeGates

/-- Lowered concrete role image extracted from a kernel-sealed `DerivedFunctor` in `RecipeSpec`. -/
structure AssembledRole where
  roleId             : String
  ceilingScopes      : List ToolScopeKind
  mountedPkgs        : List CompPkg
  commonSystemPrompt : PromptSlot
  allowedChildRoles  : List String := []
  defaultBackend     : String := "agy"
  defaultTimeoutMs   : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- Lowered concrete system image extracted from a kernel-sealed `DerivedFunctor` in `RecipeSpec`
    (zero `customGlobalPrompt` — all prompts flow strictly from `PromptSlot` sinks). -/
structure AssembledSystem where
  systemName      : String
  roles           : List AssembledRole
  rootRole        : String
  defaultLeafRole : String
  maxConcurrency  : Nat := 4
  deriving Repr, DecidableEq, Inhabited

end LojitaSys.Component.PkgSpec
