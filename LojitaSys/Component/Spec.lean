import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.PolyMeta
import LojitaCtx.Oracle.Spec
import Ownership.Base
import Ownership.Spec
import LojitaSys.MathSystem.Base
import LojitaSys.Scope.Base

namespace LojitaSys.Component.Spec
open LojitaCtx.Posix LojitaCtx.Oracle Ownership.Spec LojitaSys.Scope.Base

/-- Runtime environment context bound at MCP process startup (and overlaid per-session when
    multiplexed under a shared `codex app-server` via host-injected `params._meta.threadId`). -/
structure NodeRuntimeCtx where
  nodeDir             : Bytes
  workspaceDir        : Bytes
  kernelSock          : Bytes
  casDir              : Bytes
  closureTreeHash     : Bytes
  currentRole         : Bytes
  orchBinPath         : Bytes
  assemblerBinPath    : Bytes
  sessionRegistryDir  : Bytes := []
  taskKey             : Bytes := []
  checkpointSock      : Bytes := []
  checkpointReportKey : Bytes := []
  taskImage           : Bytes := []
  refOracleBin        : Bytes := []
  deriving Repr, DecidableEq, Inhabited

private def decodeUtf8LossySpec (ba : ByteArray) : String :=
  match String.fromUTF8? ba with
  | some s => s
  | none =>
    let rec go (i : Nat) (acc : ByteArray) : ByteArray :=
      if h : i < ba.size then
        let b := ba[i]
        let safe := if b < 128 then b else 63
        go (i + 1) (acc.push safe)
      else acc
    termination_by ba.size - i
    (String.fromUTF8? (go 0 (ByteArray.emptyWithCapacity ba.size))).getD ""

/-- Structured MCP tool outcome (`isError = true` surfaces domain error text cleanly to the agent).
    `fastStr?` stores compact contiguous UTF-8 (`String` / `ByteArray`) without allocating `List UInt8`. -/
structure ToolOutcome where
  isError  : Bool
  text     : Bytes := []
  fastStr? : Option String := none
  deriving Repr, DecidableEq, Inhabited

def ToolOutcome.ok (text : Bytes) : ToolOutcome := { isError := false, text := text }
def ToolOutcome.err (text : Bytes) : ToolOutcome := { isError := true, text := text }
def ToolOutcome.okStr (s : String) : ToolOutcome := { isError := false, fastStr? := some s }
def ToolOutcome.errStr (s : String) : ToolOutcome := { isError := true, fastStr? := some s }
def ToolOutcome.okBA (ba : ByteArray) : ToolOutcome :=
  { isError := false, fastStr? := some (decodeUtf8LossySpec ba) }
def ToolOutcome.errBA (ba : ByteArray) : ToolOutcome :=
  { isError := true, fastStr? := some (decodeUtf8LossySpec ba) }

def ToolOutcome.toByteArray (o : ToolOutcome) : ByteArray :=
  match o.fastStr? with
  | some s => s.toUTF8
  | none   => o.text.toByteArray

def ToolOutcome.textBytes (o : ToolOutcome) : Bytes :=
  match o.fastStr? with
  | some s => s.toUTF8.data.toList
  | none   => o.text

/-- Lexical scope classification of a pluggable `ToolPkg`. -/
inductive ToolScopeKind where
  | metaPerception   -- Read-only inspection (`OpClass ⊆ [.acquire(RO), .getAttr, .observe, .release]`)
  | metaSrcEdit      -- Mutations strictly confined to `$LOJITA_NODE_DIR/src/`
  | metaReferee      -- Pure closed-world `lojita-kerneld` queries (`checkModule`, `evalFast`)
  | metaWorkbench    -- `ScopedWorkspace`-enveloped local script compilation & execution
  | metaDeliverable  -- Sealed child deliverable integration & binary testbed (`parentExec`)
  | metaOrch         -- Fractal child delegation (`wake`, `race`, `audit`, `assemble_subsystem`)
  deriving Repr, DecidableEq, Inhabited

/-- Canonical ASCII tag for `ToolScopeKind` (used in `role.manifest` and `--ceiling-scopes`). -/
def ToolScopeKind.toTag : ToolScopeKind → String
  | .metaPerception  => "metaPerception"
  | .metaSrcEdit     => "metaSrcEdit"
  | .metaReferee     => "metaReferee"
  | .metaWorkbench   => "metaWorkbench"
  | .metaDeliverable => "metaDeliverable"
  | .metaOrch        => "metaOrch"

def ToolScopeKind.toTagBytes (k : ToolScopeKind) : Bytes :=
  k.toTag.toUTF8.data.toList

/-- Total parser for canonical `ToolScopeKind` tags. -/
def ToolScopeKind.ofTag : String → Option ToolScopeKind
  | "metaPerception"  => some .metaPerception
  | "metaSrcEdit"     => some .metaSrcEdit
  | "metaReferee"     => some .metaReferee
  | "metaWorkbench"   => some .metaWorkbench
  | "metaDeliverable" => some .metaDeliverable
  | "metaOrch"        => some .metaOrch
  | _                 => none

theorem ToolScopeKind.ofTag_toTag (k : ToolScopeKind) :
    ToolScopeKind.ofTag k.toTag = some k := by
  cases k <;> rfl

/-- Canonical `ScopeColor` capability anchored by each tool scope kind. -/
def ToolScopeKind.requiredScopeColor : ToolScopeKind → ScopeColor
  | .metaPerception  => .specRo
  | .metaSrcEdit     => .objSrc
  | .metaReferee     => .objSealed
  | .metaWorkbench   => .metaWb
  | .metaDeliverable => .parentExec
  | .metaOrch        => .parentExec

/-- Formal POSIX / Ownership behavioral contract declared by every tool component. -/
structure ToolFormalFootprint where
  opClasses          : List OpClass
  mutatesOutsideSrc  : Bool := false
  spawnsProcesses    : Bool := false
  requiresParentAuth : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Conservative upper-bound composition of two tool footprints. -/
def ToolFormalFootprint.merge (a b : ToolFormalFootprint) : ToolFormalFootprint where
  opClasses          := a.opClasses ++ b.opClasses.filter (fun c => !a.opClasses.contains c)
  mutatesOutsideSrc  := a.mutatesOutsideSrc || b.mutatesOutsideSrc
  spawnsProcesses    := a.spawnsProcesses || b.spawnsProcesses
  requiresParentAuth := a.requiresParentAuth || b.requiresParentAuth

/-- Read-only POSIX operation classes (excluding `.mutate` and `.setAttr`). -/
def isReadOnlyOpClass : OpClass → Bool
  | .acquire | .observe | .getAttr | .release | .await => true
  | .mutate  | .setAttr => false

/-- Audit predicate checking that a native tool's declared footprint obeys its `ToolScopeKind` (§6.3). -/
def footprintMatchesScope : ToolScopeKind → ToolFormalFootprint → Bool
  | .metaPerception,  fp => fp.opClasses.all isReadOnlyOpClass && !fp.mutatesOutsideSrc &&
                            !fp.spawnsProcesses && !fp.requiresParentAuth
  | .metaSrcEdit,     fp => !fp.mutatesOutsideSrc && !fp.spawnsProcesses && !fp.requiresParentAuth
  | .metaReferee,     fp => !fp.mutatesOutsideSrc && !fp.spawnsProcesses && !fp.requiresParentAuth
  | .metaWorkbench,   fp => !fp.mutatesOutsideSrc && !fp.requiresParentAuth
  | .metaDeliverable, fp => fp.requiresParentAuth
  | .metaOrch,        _  => true

/-- Audit predicate for `ExternalCliToolDef`: allows read-only `spawnChild` under `.metaPerception`. -/
def externalFootprintMatchesScope : ToolScopeKind → ToolFormalFootprint → Bool
  | .metaPerception, fp => fp.opClasses.all isReadOnlyOpClass &&
                           !fp.mutatesOutsideSrc && !fp.requiresParentAuth
  | sk,              fp => footprintMatchesScope sk fp

/-- First-class native Lean 4 frozen-IO tool component parameterized by a natural Lean `structure Args`.
    `LojitaAssembler` introspects `Args` via `Lean.Meta.getStructureInfo?` + `Lean.findDocString?`
    to synthesize MCP JSON Schema, total JSON decoders, and `SKILL.md` tables. -/
structure NativeToolDef (Args : Type) (S : Type) where
  toolName  : String
  scopeKind : ToolScopeKind
  footprint : ToolFormalFootprint
  run       : NodeRuntimeCtx → Args → PosixMachine CoreCaps S ToolOutcome

/-- Contravariantly adapt a native tool's argument schema. -/
def NativeToolDef.mapArgs {Args₁ Args₂ S : Type} (t : NativeToolDef Args₁ S)
    (f : Args₂ → Args₁) : NativeToolDef Args₂ S :=
  { toolName := t.toolName, scopeKind := t.scopeKind, footprint := t.footprint
    run := fun ctx args => t.run ctx (f args) }

/-- Transform a native tool's output while preserving its scope and footprint. -/
def NativeToolDef.mapOutcome {Args S : Type} (t : NativeToolDef Args S)
    (g : ToolOutcome → ToolOutcome) : NativeToolDef Args S :=
  { toolName := t.toolName, scopeKind := t.scopeKind, footprint := t.footprint
    run := fun ctx args => (t.run ctx args).map g }

/-- Compose a post-execution frozen-IO audit hook onto a native tool (zero `fuel`). -/
def NativeToolDef.withAuditHook {Args S S_hook : Type} (t : NativeToolDef Args S)
    (hookFootprint : ToolFormalFootprint)
    (hook : NodeRuntimeCtx → Args → ToolOutcome → PosixMachine CoreCaps S_hook ToolOutcome) :
    NativeToolDef Args (S ⊕ (ToolOutcome × S_hook)) :=
  { toolName := t.toolName, scopeKind := t.scopeKind
    footprint := t.footprint.merge hookFootprint
    run := fun ctx args => (t.run ctx args).bind (fun out => hook ctx args out) }

/-- First-class wrapper for a pinned external CLI binary executed strictly via `spawnChild` (zero shell). -/
structure ExternalCliToolDef (Args : Type) where
  toolName     : String
  scopeKind    : ToolScopeKind
  footprint    : ToolFormalFootprint
  pinnedBin    : Bytes
  expectedSeal : Option ExeSeal
  buildArgv    : NodeRuntimeCtx → Args → Except Bytes (List Bytes × Option Bytes)
  formatOutput : UInt32 → Bytes → ToolOutcome

/-- Contravariantly adapt an external CLI tool's argument schema. -/
def ExternalCliToolDef.mapArgs {Args₁ Args₂ : Type} (t : ExternalCliToolDef Args₁)
    (f : Args₂ → Args₁) : ExternalCliToolDef Args₂ :=
  { toolName := t.toolName, scopeKind := t.scopeKind, footprint := t.footprint
    pinnedBin := t.pinnedBin, expectedSeal := t.expectedSeal
    buildArgv := fun ctx args => t.buildArgv ctx (f args), formatOutput := t.formatOutput }

end LojitaSys.Component.Spec
