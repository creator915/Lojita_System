import LojitaCtx.ColoredPolycategory
import LojitaCtx.Oracle.Base
import LojitaKernel.Kernel
import LojitaKernel.EquipmentProofs
import LojitaKernel.Recipe
import LojitaSys.Component.Spec
import LojitaSys.Component.Profile
import LojitaSys.Component.PkgSpec
import LojitaSys.Component.RecipeSpec

namespace LojitaSys.Component.RecipeProofs
open LojitaCtx.ColoredPolycategory LojitaCtx.Oracle LojitaKernel.Kernel LojitaKernel.EquipmentProofs LojitaKernel.Recipe
open LojitaSys.Component.Spec LojitaSys.Component.Profile LojitaSys.Component.PkgSpec LojitaSys.Component.RecipeSpec

/- ## 1. Strict Downstream Prompt Sink Law & Virtual Equipment Refutation -/

/-- Iterated fibration inheritance: every `CompBase.lift spec` inherits the strict downstream
    prompt sink law from `CompBase`. -/
theorem compLift_prompt_strict_sink (spec : LiftSpec.{0, 0} CompBase)
    (a : (CompBase.lift spec).ArrowIdx) :
    HasUpstreamCodePort ((CompBase.lift spec).arrowEdge a).2 →
      NoPromptPort ((CompBase.lift spec).arrowEdge a).1 :=
  compBase_prompt_strict_sink a.1

/-- Base projection inheritance of the strict downstream prompt sink law. -/
theorem compLift_baseProjection_prompt_strict_sink (spec : LiftSpec.{0, 0} CompBase)
    (a : (CompBase.lift spec).baseProjection.ArrowIdx) :
    HasUpstreamCodePort ((CompBase.lift spec).baseProjection.arrowEdge a).2 →
      NoPromptPort ((CompBase.lift spec).baseProjection.arrowEdge a).1 :=
  compBase_prompt_strict_sink a.1

/-- Abstract interpretation map on `CompPort`: `.promptSink ↦ false`, all upstream ports `↦ true`. -/
def isUpstreamPort : CompPort → Bool
  | .promptSink => false
  | .objWorld   => true
  | .metaCap    => true
  | .deleg      => true

abbrev CompBoolTree : ColorTree.{0, 0} := ColorTree.mono Bool _root_.id

/-- Color-preserving projection from `CompBaseTree` onto the 2-point boolean domain. -/
def projUpstreamBool : ColorMap.{0, 0} CompBaseTree CompBoolTree :=
  .color isUpstreamPort (fun c => .point c (isUpstreamPort c))

/-- Small universe-0 boundary shape index closed under `empty`, `unit`, `pair`, and `parallelBoundary`. -/
inductive BoolBndTag where
  | empty
  | unit (b : Bool)
  | pair (b₁ b₂ : Bool)
  | par (t₁ t₂ : BoolBndTag)
  deriving Repr, DecidableEq, Inhabited

def BoolBndTag.toBoundary : BoolBndTag → Boundary.{0, 0} Bool
  | .empty      => Boundary.empty
  | .unit b     => Boundary.unit b
  | .pair b₁ b₂ => Boundary.pair b₁ b₂
  | .par t₁ t₂  => parallelBoundary t₁.toBoundary t₂.toBoundary

def HasTrue (b : Boundary.{0, 0} Bool) : Prop :=
  ∃ j : b.1, b.2 j = true

def AllTrue (b : Boundary.{0, 0} Bool) : Prop :=
  ∀ i : b.1, b.2 i = true

/-- Virtual Equipment safety proarrow on `CompBoolTree`: admits only edges where any `true`
    output port requires all input ports to be `true` (`HasTrue out → AllTrue in`). -/
def noFalseToTruePro : Proarrow.{0, 0} CompBoolTree CompBoolTree :=
  .mk { p : BoolBndTag × BoolBndTag // HasTrue p.2.toBoundary → AllTrue p.1.toBoundary }
    (fun ⟨⟨s, t⟩, _⟩ => .base (s.toBoundary, t.toBoundary))

/-- Valid pre-sealing upstream and prompt-assembly operations of `CompBase`. -/
inductive UpstreamCompOp where
  | emitObjPrompt
  | emitMetaPrompt
  | unitPrompt
  | joinPrompt
  deriving Repr, DecidableEq, Inhabited

def UpstreamCompOp.toCompOp : UpstreamCompOp → CompOp
  | .emitObjPrompt  => .emitObjPrompt
  | .emitMetaPrompt => .emitMetaPrompt
  | .unitPrompt     => .unitPrompt
  | .joinPrompt     => .joinPrompt

def validUpstreamPro : Proarrow.{0, 0} CompBaseTree CompBaseTree :=
  .mk UpstreamCompOp (fun op => .base op.toCompOp.edge)

/-- Positive `VirtualCell` witnessing that every valid upstream/prompt operation of `CompBase`
    projects along `projUpstreamBool` into `noFalseToTruePro`. -/
def validUpstreamCell :
    VirtualCell projUpstreamBool projUpstreamBool (.single validUpstreamPro) noFalseToTruePro :=
  .mk
    (fun
      | .emitObjPrompt  => ⟨(.unit true, .pair true false), fun _ _ => rfl⟩
      | .emitMetaPrompt => ⟨(.unit true, .pair true false), fun _ _ => rfl⟩
      | .unitPrompt     => ⟨(.empty, .unit false), fun _ e => PEmpty.elim e⟩
      | .joinPrompt     => ⟨(.pair false false, .unit false), fun ⟨_, h⟩ => Bool.noConfusion h⟩)
    (fun
      | .emitObjPrompt =>
          PolyArrowMap.baseOfEq _ _
            (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl))))
      | .emitMetaPrompt =>
          PolyArrowMap.baseOfEq _ _
            (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl))))
      | .unitPrompt =>
          PolyArrowMap.baseOfEq _ _
            (Prod.ext (Sigma.ext rfl (heq_of_eq (funext fun e => PEmpty.elim e))) rfl)
      | .joinPrompt =>
          PolyArrowMap.baseOfEq _ _
            (Prod.ext (Sigma.ext rfl (heq_of_eq (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl))) rfl))

/-- Singleton proarrow for an arbitrary candidate edge on `CompBaseTree`. -/
def singletonCompEdgePro (e : Hyperedge.{0, 0, 0} CompPort CompPort) :
    Proarrow.{0, 0} CompBaseTree CompBaseTree :=
  .mk PUnit (fun _ => .base e)

/-- Universal Virtual Equipment refutation: any edge projecting to `(¬ AllTrue in, HasTrue out)`
    cannot inhabit `VirtualCell projUpstreamBool projUpstreamBool (.single ...) noFalseToTruePro`. -/
theorem refute_noFalseToTrue_edge (e : Hyperedge.{0, 0, 0} CompPort CompPort)
    (hOutTrue : HasTrue (Boundary.map isUpstreamPort e.2))
    (hInFalse : ¬ AllTrue (Boundary.map isUpstreamPort e.1)) :
    VirtualCell projUpstreamBool projUpstreamBool (.single (singletonCompEdgePro e)) noFalseToTruePro → False := by
  intro cell
  cases cell with
  | mk mapK hetM =>
    have hEdge := PolyArrowMap.edge_eq (hetM PUnit.unit)
    rcases hK : mapK PUnit.unit with ⟨⟨s, t⟩, hSafe⟩
    rw [hK] at hEdge
    have hIn : Boundary.map isUpstreamPort e.1 = s.toBoundary := congrArg Prod.fst hEdge
    have hOut : Boundary.map isUpstreamPort e.2 = t.toBoundary := congrArg Prod.snd hEdge
    rw [← hIn, ← hOut] at hSafe
    exact hInFalse (hSafe hOutTrue)

/-- Forbidden prompt-to-object-world pollution edge `(.promptSink) → (.objWorld)`. -/
def promptToObjWorldPro : Proarrow.{0, 0} CompBaseTree CompBaseTree :=
  singletonCompEdgePro (Hyperedge.unary .promptSink .objWorld)

/-- Virtual Equipment Sink Refutation: `(.promptSink) → (.objWorld)` is statically impossible
    under `projUpstreamBool` / `noFalseToTruePro`. -/
theorem refute_prompt_pollutes_objWorld :
    VirtualCell projUpstreamBool projUpstreamBool (.single promptToObjWorldPro) noFalseToTruePro → False :=
  refute_noFalseToTrue_edge (Hyperedge.unary .promptSink .objWorld)
    ⟨PUnit.unit, rfl⟩
    (fun hAll => Bool.noConfusion (hAll PUnit.unit))

/-- Corollary: `(.promptSink) → (.metaCap)` is likewise statically refuted. -/
theorem refute_prompt_pollutes_metaCap :
    VirtualCell projUpstreamBool projUpstreamBool
      (.single (singletonCompEdgePro (Hyperedge.unary .promptSink .metaCap))) noFalseToTruePro → False :=
  refute_noFalseToTrue_edge (Hyperedge.unary .promptSink .metaCap)
    ⟨PUnit.unit, rfl⟩
    (fun hAll => Bool.noConfusion (hAll PUnit.unit))

/- ## 2. Mechanism 1 (`CompBase.lift`): `forgetProseFunctor`, `hydrateRoleProse` & Prose Early Cutoff -/

/-- `firstMathSysIface?` commutes with prose erasure `List.map CompPkg.codeIface`. -/
theorem firstMathSysIface_map (pkgs : List CompPkg) :
    firstMathSysIface? (pkgs.map CompPkg.codeIface) = firstMathSys? pkgs := by
  induction pkgs with
  | nil => rfl
  | cons p ps ih =>
    dsimp only [firstMathSysIface?, firstMathSys?, List.map, List.findSome?, CompPkg.codeIface]
    cases p.mathSys? with
    | none => exact ih
    | some _ => rfl

private theorem map_promptCode_eq (pkgs : List CompPkg) :
    (pkgs.map CompPkg.prompt).map PromptSlot.codeIface =
      (pkgs.map CompPkg.codeIface).map (·.promptCode) := by
  induction pkgs with
  | nil => rfl
  | cons _ _ ih =>
    dsimp only [List.map, CompPkg.codeIface]
    exact congrArg (List.cons _) ih

/-- Genuine forgetful functor `RoleFullCat ⟶ RoleIfaceCat` over `forgetProseColorMap`,
    explicitly mapping all 5 `CompOp` `.lifted` multi-arrows. -/
def forgetProseFunctor : BundledColorFunctor RoleFullCat RoleIfaceCat :=
  ⟨forgetProseColorMap,
   .color
     (fun
       | .objWorld   => .color (fun x => .point x x) PEmpty.elim (fun e => PEmpty.elim e)
       | .metaCap    => .color (fun xs => .point xs (xs.map CompPkg.codeIface)) PEmpty.elim (fun e => PEmpty.elim e)
       | .deleg      => .color (fun r => .point r (roleCodeIface r)) PEmpty.elim (fun e => PEmpty.elim e)
       | .promptSink => .color (fun xs => .point xs (xs.map PromptSlot.codeIface)) PEmpty.elim (fun e => PEmpty.elim e))
     _root_.id
     (fun
       | ⟨.emitObjPrompt, _⟩ =>
           PolyArrowMap.lifted (f := _root_.id) (g := _root_.id)
             forgetProseColorMap.sub forgetProseColorMap.sub CompOp.emitObjPrompt.edge
             (.mk (fun p => (p.1, p.2.codeIface)) fun ⟨_, _⟩ =>
               PolyArrowMap.baseOfEq _ _
                 (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl)))))
       | ⟨.emitMetaPrompt, _⟩ =>
           PolyArrowMap.lifted (f := _root_.id) (g := _root_.id)
             forgetProseColorMap.sub forgetProseColorMap.sub CompOp.emitMetaPrompt.edge
             (.mk CompPkg.codeIface fun _ =>
               PolyArrowMap.baseOfEq _ _
                 (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl)))))
       | ⟨.unitPrompt, _⟩ =>
           PolyArrowMap.lifted (f := _root_.id) (g := _root_.id)
             forgetProseColorMap.sub forgetProseColorMap.sub CompOp.unitPrompt.edge
             (.mk _root_.id fun _ =>
               PolyArrowMap.baseOfEq _ _
                 (Prod.ext (Sigma.ext rfl (heq_of_eq (funext fun e => PEmpty.elim e))) rfl))
       | ⟨.joinPrompt, _⟩ =>
           PolyArrowMap.lifted (f := _root_.id) (g := _root_.id)
             forgetProseColorMap.sub forgetProseColorMap.sub CompOp.joinPrompt.edge
             (.mk (fun p => (p.1.map PromptSlot.codeIface, p.2.map PromptSlot.codeIface)) fun ⟨xs, ys⟩ =>
               PolyArrowMap.baseOfEq _ _
                 (Prod.ext
                   (Sigma.ext rfl (heq_of_eq (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl)))
                   (congrArg (compUnitFib (sub := roleIfaceSub) .promptSink)
                     (@List.map_append _ _ PromptSlot.codeIface xs ys))))
       | ⟨.sealRoleSink, _⟩ =>
           PolyArrowMap.lifted (f := _root_.id) (g := _root_.id)
             forgetProseColorMap.sub forgetProseColorMap.sub CompOp.sealRoleSink.edge
             (.mk roleCodeIface fun r =>
               PolyArrowMap.baseOfEq _ _
                 (Prod.ext
                   (Sigma.ext rfl (heq_of_eq (funext fun
                     | .inl ⟨false⟩    => Sigma.ext rfl (heq_of_eq (firstMathSysIface_map r.mountedPkgs).symm)
                     | .inl ⟨true⟩     => rfl
                     | .inr PUnit.unit =>
                         Sigma.ext rfl (heq_of_eq
                           (congrArg (List.cons r.commonSystemPrompt.codeIface) (map_promptCode_eq r.mountedPkgs))))))
                   rfl)))⟩

private theorem find?_eq_some_pred {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (h : xs.find? p = some x) : p x = true := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    dsimp only [List.find?] at h
    cases hp : p y with
    | true =>
      rw [hp] at h
      injection h with hEq
      rw [← hEq]
      exact hp
    | false =>
      rw [hp] at h
      exact ih h

/-- Hydrate a `PromptSlot` with the matching-`codeIface` prose slot from `r` while keeping
    its `PromptCodeIface` strictly invariant. -/
def hydrateSlot (r : AssembledRole) (s : PromptSlot) : PromptSlot :=
  match (r.commonSystemPrompt :: r.mountedPkgs.map CompPkg.prompt).find?
      (fun t => t.codeIface == s.codeIface) with
  | some t => t
  | none   => s

theorem hydrateSlot_codeIface (r : AssembledRole) (s : PromptSlot) :
    (hydrateSlot r s).codeIface = s.codeIface := by
  dsimp only [hydrateSlot]
  cases hFind : (r.commonSystemPrompt :: r.mountedPkgs.map CompPkg.prompt).find?
      (fun t => t.codeIface == s.codeIface) with
  | none => rfl
  | some t =>
    dsimp only
    have hPred : (t.codeIface == s.codeIface) = true :=
      find?_eq_some_pred (p := fun (u : PromptSlot) => u.codeIface == s.codeIface) hFind
    exact eq_of_beq hPred

theorem hydrateSlot_common_eq (r sRole : AssembledRole)
    (h : r.commonSystemPrompt.codeIface = sRole.commonSystemPrompt.codeIface) :
    hydrateSlot r sRole.commonSystemPrompt = r.commonSystemPrompt := by
  dsimp only [hydrateSlot, List.find?]
  have hBeq : (r.commonSystemPrompt.codeIface == sRole.commonSystemPrompt.codeIface) = true := by
    rw [h]; exact beq_self_eq_true _
  rw [hBeq]

/-- Hydrate a `CompPkg`'s downstream `PromptSlot` via `hydrateSlot r` while leaving all code,
    scope, world, and tool bindings untouched. -/
def hydratePkg (r : AssembledRole) : CompPkg → CompPkg
  | .pure p => .pure { p with prompt := hydrateSlot r p.prompt }
  | .ext  p => .ext  { p with prompt := hydrateSlot r p.prompt }

theorem hydratePkg_prompt (r : AssembledRole) (pkg : CompPkg) :
    (hydratePkg r pkg).prompt = hydrateSlot r pkg.prompt := by
  cases pkg <;> rfl

theorem hydratePkg_mathSys (r : AssembledRole) (pkg : CompPkg) :
    (hydratePkg r pkg).mathSys? = pkg.mathSys? := by
  cases pkg <;> rfl

theorem hydratePkg_codeIface (r : AssembledRole) (pkg : CompPkg) :
    (hydratePkg r pkg).codeIface = pkg.codeIface := by
  cases pkg with
  | pure p =>
    dsimp only [hydratePkg, CompPkg.codeIface, CompPkg.pkgId, CompPkg.prompt, CompPkg.mathSys?,
      CompPkg.effectiveScopes, CompPkg.toolBindings, CompPkg.modelDecls, CompPkg.endpoint?,
      CompPkg.compileTimeGates]
    rw [hydrateSlot_codeIface r p.prompt]
  | ext p =>
    dsimp only [hydratePkg, CompPkg.codeIface, CompPkg.pkgId, CompPkg.prompt, CompPkg.mathSys?,
      CompPkg.effectiveScopes, CompPkg.toolBindings, CompPkg.modelDecls, CompPkg.endpoint?,
      CompPkg.compileTimeGates]
    rw [hydrateSlot_codeIface r p.prompt]

/-- Hydrate an `AssembledRole`'s downstream prose slots from `r` while preserving `roleCodeIface`. -/
def hydrateRole (r r₀ : AssembledRole) : AssembledRole :=
  { r₀ with
    mountedPkgs        := r₀.mountedPkgs.map (hydratePkg r)
    commonSystemPrompt := hydrateSlot r r₀.commonSystemPrompt }

private theorem map_hydrateSlot_codeIface (r : AssembledRole) (xs : List PromptSlot) :
    (xs.map (hydrateSlot r)).map PromptSlot.codeIface = xs.map PromptSlot.codeIface := by
  induction xs with
  | nil => rfl
  | cons s ss ih =>
    dsimp only [List.map]
    rw [hydrateSlot_codeIface r s, ih]

private theorem map_hydratePkg_codeIface (r : AssembledRole) (pkgs : List CompPkg) :
    (pkgs.map (hydratePkg r)).map CompPkg.codeIface = pkgs.map CompPkg.codeIface := by
  induction pkgs with
  | nil => rfl
  | cons p ps ih =>
    dsimp only [List.map]
    rw [hydratePkg_codeIface r p, ih]

private theorem map_hydratePkg_prompt (r : AssembledRole) (pkgs : List CompPkg) :
    (pkgs.map CompPkg.prompt).map (hydrateSlot r) = (pkgs.map (hydratePkg r)).map CompPkg.prompt := by
  induction pkgs with
  | nil => rfl
  | cons p ps ih =>
    dsimp only [List.map]
    rw [hydratePkg_prompt r p, ih]

private theorem firstMathSys_map_hydratePkg (r : AssembledRole) (pkgs : List CompPkg) :
    firstMathSys? (pkgs.map (hydratePkg r)) = firstMathSys? pkgs := by
  induction pkgs with
  | nil => rfl
  | cons p ps ih =>
    dsimp only [firstMathSys?, List.map, List.findSome?]
    rw [hydratePkg_mathSys r p]
    cases p.mathSys? with
    | none => exact ih
    | some _ => rfl

theorem hydrateRole_codeIface (r r₀ : AssembledRole) :
    roleCodeIface (hydrateRole r r₀) = roleCodeIface r₀ := by
  dsimp only [roleCodeIface, hydrateRole]
  rw [map_hydratePkg_codeIface r r₀.mountedPkgs, hydrateSlot_codeIface r r₀.commonSystemPrompt]

def hydrateRoleProseColorMap (r : AssembledRole) : ColorMap.{0, 0} RoleFullTree RoleFullTree :=
  .color _root_.id fun
    | .objWorld   => .color _root_.id (fun x => .point x x)
    | .metaCap    => .color (List.map (hydratePkg r)) (fun xs => .point xs (xs.map (hydratePkg r)))
    | .deleg      => .color (hydrateRole r) (fun r₀ => .point r₀ (hydrateRole r r₀))
    | .promptSink => .color (List.map (hydrateSlot r)) (fun xs => .point xs (xs.map (hydrateSlot r)))

/-- Prose-hydration endofunctor on `RoleFullCat`: replaces matching-`codeIface` `PromptSlot`s with
    `r`'s prose while mapping all 5 `CompOp` arrows and preserving `forgetProseFunctor`. -/
def hydrateRoleProse (r : AssembledRole) : BundledColorFunctor RoleFullCat RoleFullCat :=
  ⟨hydrateRoleProseColorMap r,
   .color
     (fun
       | .objWorld   => .color (fun x => .point x x) PEmpty.elim (fun e => PEmpty.elim e)
       | .metaCap    => .color (fun xs => .point xs (xs.map (hydratePkg r))) PEmpty.elim (fun e => PEmpty.elim e)
       | .deleg      => .color (fun r₀ => .point r₀ (hydrateRole r r₀)) PEmpty.elim (fun e => PEmpty.elim e)
       | .promptSink => .color (fun xs => .point xs (xs.map (hydrateSlot r))) PEmpty.elim (fun e => PEmpty.elim e))
     _root_.id
     (fun
       | ⟨.emitObjPrompt, _⟩ =>
           PolyArrowMap.lifted (f := _root_.id) (g := _root_.id)
             (hydrateRoleProseColorMap r).sub (hydrateRoleProseColorMap r).sub CompOp.emitObjPrompt.edge
             (.mk (fun p => (p.1, hydrateSlot r p.2)) fun ⟨_, _⟩ =>
               PolyArrowMap.baseOfEq _ _
                 (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl)))))
       | ⟨.emitMetaPrompt, _⟩ =>
           PolyArrowMap.lifted (f := _root_.id) (g := _root_.id)
             (hydrateRoleProseColorMap r).sub (hydrateRoleProseColorMap r).sub CompOp.emitMetaPrompt.edge
             (.mk (hydratePkg r) fun pkg =>
               PolyArrowMap.baseOfEq _ _
                 (Prod.ext rfl
                   (Sigma.ext rfl (heq_of_eq (funext fun
                     | ⟨false⟩ => rfl
                     | ⟨true⟩  => Sigma.ext rfl (heq_of_eq (congrArg (fun s => [s]) (hydratePkg_prompt r pkg).symm)))))))
       | ⟨.unitPrompt, _⟩ =>
           PolyArrowMap.lifted (f := _root_.id) (g := _root_.id)
             (hydrateRoleProseColorMap r).sub (hydrateRoleProseColorMap r).sub CompOp.unitPrompt.edge
             (.mk _root_.id fun _ =>
               PolyArrowMap.baseOfEq _ _
                 (Prod.ext (Sigma.ext rfl (heq_of_eq (funext fun e => PEmpty.elim e))) rfl))
       | ⟨.joinPrompt, _⟩ =>
           PolyArrowMap.lifted (f := _root_.id) (g := _root_.id)
             (hydrateRoleProseColorMap r).sub (hydrateRoleProseColorMap r).sub CompOp.joinPrompt.edge
             (.mk (fun p => (p.1.map (hydrateSlot r), p.2.map (hydrateSlot r))) fun ⟨xs, ys⟩ =>
               PolyArrowMap.baseOfEq _ _
                 (Prod.ext
                   (Sigma.ext rfl (heq_of_eq (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl)))
                   (congrArg (compUnitFib (sub := roleFullSub) .promptSink)
                     (@List.map_append _ _ (hydrateSlot r) xs ys))))
       | ⟨.sealRoleSink, _⟩ =>
           PolyArrowMap.lifted (f := _root_.id) (g := _root_.id)
             (hydrateRoleProseColorMap r).sub (hydrateRoleProseColorMap r).sub CompOp.sealRoleSink.edge
             (.mk (hydrateRole r) fun r₀ =>
               PolyArrowMap.baseOfEq _ _
                 (Prod.ext
                   (Sigma.ext rfl (heq_of_eq (funext fun
                     | .inl ⟨false⟩    => Sigma.ext rfl (heq_of_eq (firstMathSys_map_hydratePkg r r₀.mountedPkgs).symm)
                     | .inl ⟨true⟩     => rfl
                     | .inr PUnit.unit =>
                         Sigma.ext rfl (heq_of_eq
                           (congrArg (List.cons (hydrateSlot r r₀.commonSystemPrompt))
                             (map_hydratePkg_prompt r r₀.mountedPkgs))))))
                   rfl)))⟩

private theorem colorMap_mono_ext {α β : Type} {f g : α → β} (h : f = g) :
    (ColorMap.color (sub₁ := fun x => ColorTree.point.{0, 0} x)
      (sub₂ := fun y => ColorTree.point.{0, 0} y) f (fun x => .point x (f x))) =
    (ColorMap.color (sub₁ := fun x => ColorTree.point.{0, 0} x)
      (sub₂ := fun y => ColorTree.point.{0, 0} y) g (fun x => .point x (g x))) := by
  cases h; rfl

theorem forgetProse_comp_hydrateRoleProse (r : AssembledRole) :
    forgetProseFunctor.colorMap.comp (hydrateRoleProse r).colorMap =
      (BundledColorFunctor.id RoleIfaceCat).colorMap.comp forgetProseFunctor.colorMap := by
  rw [BundledColorFunctor.id, ColorMap.id_comp]
  change ColorMap.color _root_.id
      (fun c => (forgetProseColorMap.sub c).comp ((hydrateRoleProseColorMap r).sub c)) =
    forgetProseColorMap
  apply congrArg (ColorMap.color _root_.id)
  funext c
  cases c with
  | objWorld => rfl
  | metaCap =>
      exact colorMap_mono_ext (funext fun xs => map_hydratePkg_codeIface r xs)
  | deleg =>
      exact colorMap_mono_ext (funext fun r₀ => hydrateRole_codeIface r r₀)
  | promptSink =>
      exact colorMap_mono_ext (funext fun xs => map_hydrateSlot_codeIface r xs)

/-- 1-line `FunctorSquareCommutes` witness via `functorSquareOfColorMapEq`. -/
def hydrateRoleProseSquare (r : AssembledRole) :
    FunctorSquareCommutes (hydrateRoleProse r).functor (BundledColorFunctor.id RoleIfaceCat).functor
      forgetProseFunctor.functor forgetProseFunctor.functor :=
  functorSquareOfColorMapEq _ _ _ _ (forgetProse_comp_hydrateRoleProse r)

/-- Mechanism 1 `DerivedFunctor.ofLift` lifting `.id RoleIfaceCat` to `hydrateRoleProse r`. -/
def mkRoleProseLiftDerived (r : AssembledRole) : DerivedFunctor RoleFullCat RoleFullCat :=
  DerivedFunctor.ofLift forgetProseFunctor forgetProseFunctor
    (DerivedFunctor.id RoleIfaceCat) (hydrateRoleProse r) (hydrateRoleProseSquare r)

/-- Zero-recompilation Prose Early Cutoff `TransportPlan.liftCutoff`: for any prose edit `r₁ ⇝ r₂`,
    reuses `(DerivedFunctor.id RoleIfaceCat).recipe` with ZERO base recomputation. -/
def proseEarlyCutoffPlan (r₁ r₂ : AssembledRole) :
    TransportPlan (mkRoleProseLiftDerived r₁).recipe RoleFullCat RoleFullCat
      (hydrateRoleProse r₂).colorMap :=
  TransportPlan.liftCutoff
    (DerivedFunctor.id RoleIfaceCat).recipe
    (hydrateRoleProseSquare r₁)
    (hydrateRoleProse r₂)
    ((forgetProse_comp_hydrateRoleProse r₂).trans (forgetProse_comp_hydrateRoleProse r₁).symm)

def proseEarlyCutoffDerived (r₁ r₂ : AssembledRole) : DerivedFunctor RoleFullCat RoleFullCat :=
  (proseEarlyCutoffPlan r₁ r₂).apply

theorem proseEarlyCutoff_eq_liftEarlyCutoff (r₁ r₂ : AssembledRole) :
    proseEarlyCutoffDerived r₁ r₂ =
      liftEarlyCutoff forgetProseFunctor forgetProseFunctor
        (DerivedFunctor.id RoleIfaceCat) (hydrateRoleProseSquare r₁)
        (hydrateRoleProse r₂)
        ((forgetProse_comp_hydrateRoleProse r₂).trans (forgetProse_comp_hydrateRoleProse r₁).symm) :=
  rfl

/- ## 3. Mechanism 2 (`Atlas` + `StackCompat`): Component Patch & System Role Gluing -/

def mkPkgPatchColorMap (ceiling : List ToolScopeKind) (pkg : CompPkg) :
    ColorMap.{0, 0} (PkgPatchTree pkg) CompCheckTree :=
  .color _root_.id fun
    | .toolOwner _ => .color (fun _ => pkg.pkgId) (fun b => .point b pkg.pkgId)
    | .scopeAuth sk =>
        let f : Bool × PLift (sk ∈ pkg.effectiveScopes) → Bool :=
          fun p => if p.1 then true else ceiling.contains sk
        .color f (fun p => .point p (f p))
    | .mathWorld => .color (fun m => m.1.sysId) (fun m => .point m m.1.sysId)
    | .roleSlot  => ColorMap.id RoleFullTree

/-- Genuine local patch functor `pkgPatchCat pkg ⟶ CompCheckCat` checking tool ownership,
    role scope ceiling, `MathSysPkg.sysId`, and `RoleFullCat`. -/
def mkPkgPatchFunctor (ceiling : List ToolScopeKind) (pkg : CompPkg) :
    BundledColorFunctor (pkgPatchCat pkg) CompCheckCat :=
  ⟨mkPkgPatchColorMap ceiling pkg,
   .color
     (fun
       | .toolOwner _ => .color (fun b => .point b pkg.pkgId) PEmpty.elim (fun e => PEmpty.elim e)
       | .scopeAuth sk =>
           let f : Bool × PLift (sk ∈ pkg.effectiveScopes) → Bool :=
             fun p => if p.1 then true else ceiling.contains sk
           .color (fun p => .point p (f p)) PEmpty.elim (fun e => PEmpty.elim e)
       | .mathWorld => .color (fun m => .point m m.1.sysId) PEmpty.elim (fun e => PEmpty.elim e)
       | .roleSlot  => ColorFunctor.id RoleFullCat)
     PEmpty.elim
     (fun e => PEmpty.elim e)⟩

/-- Construct `StackCompat` on `compPatchAtlas` when mounted packages have unique tool owners,
    stay within `ceiling`, and agree on declared `MathSysPkg.sysId`. -/
def mkCompStackCompat {n : Nat} (ceiling : List ToolScopeKind) (pkgs : Fin n → CompPkg)
    (hTools : ∀ (i₁ i₂ : Fin n) (tName : String) (b₁ b₂ : MountedToolBinding),
      b₁ ∈ (pkgs i₁).toolBindings → b₁.toolName = tName →
      b₂ ∈ (pkgs i₂).toolBindings → b₂.toolName = tName →
      (pkgs i₁).pkgId = (pkgs i₂).pkgId)
    (hScopes : ∀ (i : Fin n) (sk : ToolScopeKind),
      sk ∈ (pkgs i).effectiveScopes → ceiling.contains sk = true)
    (hMath : ∀ (i₁ i₂ : Fin n) (ms₁ ms₂ : MathSysPkg),
      (pkgs i₁).mathSys? = some ms₁ → (pkgs i₂).mathSys? = some ms₂ →
      ms₁.sysId = ms₂.sysId) :
    StackCompat (compPatchAtlas pkgs) CompCheckCat (companion (ColorMap.id CompCheckTree))
      (fun i => mkPkgPatchFunctor ceiling (pkgs i)) := by
  intro ov
  cases ov with
  | toolCollision i₁ i₂ tName b₁ b₂ =>
      refine .lifted _ _ (Hyperedge.unary i₁ i₂)
        (.mk (fun _ => CompAxis.toolOwner tName) fun _ =>
          .lifted _ _ _
            (.mk (fun _ => (pkgs i₁).pkgId) fun _ =>
              .baseOfEq _ _ ?_))
      exact Prod.ext rfl
        (Sigma.ext rfl (heq_of_eq (funext fun _ => Sigma.ext rfl (heq_of_eq
          (hTools i₁ i₂ tName b₁.1 b₂.1 b₁.2.1 b₁.2.2 b₂.2.1 b₂.2.2).symm))))
  | scopeCeiling i sk req =>
      refine .lifted _ _ (Hyperedge.unary i i)
        (.mk (fun _ => CompAxis.scopeAuth sk) fun _ =>
          .lifted _ _ _
            (.mk (fun _ => true) fun _ =>
              .baseOfEq _ _ ?_))
      exact Prod.ext
        (Sigma.ext rfl (heq_of_eq (funext fun _ => Sigma.ext rfl (heq_of_eq (hScopes i sk req.down)))))
        rfl
  | mathSysMatch i₁ i₂ m₁ m₂ =>
      refine .lifted _ _ (Hyperedge.unary i₁ i₂)
        (.mk (fun _ => CompAxis.mathWorld) fun _ =>
          .lifted _ _ _
            (.mk (fun _ => m₁.1.sysId) fun _ =>
              .baseOfEq _ _ ?_))
      exact Prod.ext rfl
        (Sigma.ext rfl (heq_of_eq (funext fun _ => Sigma.ext rfl (heq_of_eq
          (hMath i₁ i₂ m₁.1 m₂.1 m₁.2 m₂.2).symm))))

/-- Assemble a `CertifiedRoleRecipe` combining Mechanism 2 (`DerivedFunctor.ofDescent` over
    `compPatchAtlas`) and Mechanism 1 (`mkRoleProseLiftDerived`). -/
def mkCertifiedRoleRecipe (role : AssembledRole) (patchCount : Nat)
    (patchFn : Fin patchCount → CompPkg)
    (hList : List.ofFn patchFn = role.mountedPkgs)
    (hTools : ∀ (i₁ i₂ : Fin patchCount) (tName : String) (b₁ b₂ : MountedToolBinding),
      b₁ ∈ (patchFn i₁).toolBindings → b₁.toolName = tName →
      b₂ ∈ (patchFn i₂).toolBindings → b₂.toolName = tName →
      (patchFn i₁).pkgId = (patchFn i₂).pkgId)
    (hScopes : ∀ (i : Fin patchCount) (sk : ToolScopeKind),
      sk ∈ (patchFn i).effectiveScopes → role.ceilingScopes.contains sk = true)
    (hMath : ∀ (i₁ i₂ : Fin patchCount) (ms₁ ms₂ : MathSysPkg),
      (patchFn i₁).mathSys? = some ms₁ → (patchFn i₂).mathSys? = some ms₂ →
      ms₁.sysId = ms₂.sysId) :
    CertifiedRoleRecipe where
  role        := role
  patchCount  := patchCount
  patchFn     := patchFn
  patchListEq := hList
  compDerived :=
    DerivedFunctor.ofDescent
      (compPatchAtlas patchFn)
      (companion (ColorMap.id CompCheckTree))
      (DescentCover.unflattened (compPatchAtlas patchFn) CompCheckCat)
      (fun i => DerivedFunctor.ofAtom (mkPkgPatchFunctor role.ceilingScopes (patchFn i)))
      (mkCompStackCompat role.ceilingScopes patchFn hTools hScopes hMath)
  liftDerived := mkRoleProseLiftDerived role

/-- Zero-recompilation Early Cutoff transport of a `CertifiedRoleRecipe` across a prose-only edit:
    reuses `compDerived` untouched and applies `proseEarlyCutoffPlan` (`TransportPlan.liftCutoff`). -/
def transportRoleProseCutoff (rec₁ : CertifiedRoleRecipe) (role₂ : AssembledRole)
    (hPkgs : role₂.mountedPkgs = rec₁.role.mountedPkgs) :
    CertifiedRoleRecipe where
  role        := role₂
  patchCount  := rec₁.patchCount
  patchFn     := rec₁.patchFn
  patchListEq := rec₁.patchListEq.trans hPkgs.symm
  compDerived := rec₁.compDerived
  liftDerived := (proseEarlyCutoffPlan rec₁.role role₂).apply

def mkRoleNodeColorMap (roleLiftCm : ColorMap.{0, 0} RoleFullTree RoleFullTree) :
    ColorMap.{0, 0} RoleNodeTree RoleNodeTree :=
  .color _root_.id fun
    | .inl _ => ColorMap.id (ColorTree.mono Bool _root_.id)
    | .inr _ => roleLiftCm

/-- Local role node functor `RoleNodeCat ⟶ RoleNodeCat` embedding a role's Mechanism 1 functor
    alongside its scope-delegation boolean slots. -/
def mkRoleNodeFunctor (roleLift : BundledColorFunctor RoleFullCat RoleFullCat) :
    BundledColorFunctor RoleNodeCat RoleNodeCat :=
  ⟨mkRoleNodeColorMap roleLift.colorMap,
   .color
     (fun
       | .inl _ => ColorFunctor.id (ColoredPolycategory.ofType Bool PEmpty PEmpty.elim)
       | .inr _ => roleLift.functor)
     PEmpty.elim
     (fun e => PEmpty.elim e)⟩

/-- Construct `StackCompat` on `systemRoleAtlas` when every delegated child role obeys strict
    scope non-escalation (`parentDenies sk → childDenies sk`). -/
def mkSystemStackCompat {m : Nat} (roles : Fin m → AssembledRole)
    (roleLifts : Fin m → BundledColorFunctor RoleFullCat RoleFullCat)
    (hNonEsc : ∀ ov : RoleDelegOverlapIdx roles,
      (roles ov.childIdx).ceilingScopes.contains ov.sk = false) :
    StackCompat (systemRoleAtlas roles) RoleNodeCat (companion (ColorMap.id RoleNodeTree))
      (fun i => mkRoleNodeFunctor (roleLifts i)) := by
  intro ov
  refine .lifted _ _ (Hyperedge.unary ov.parentIdx ov.childIdx)
    (.mk (fun _ => Sum.inl ov.sk) fun _ =>
      .lifted _ _ _
        (.mk (fun _ => false) fun _ =>
          .baseOfEq _ _ ?_))
  exact Prod.ext rfl
    (Sigma.ext rfl (heq_of_eq (funext fun _ => Sigma.ext rfl (heq_of_eq (hNonEsc ov)))))

/-- Assemble a `CertifiedSystemRecipe` gluing per-role `CertifiedRoleRecipe`s across
    `systemRoleAtlas` via `DerivedFunctor.ofDescent`. -/
def mkCertifiedSystemRecipe
    (system : AssembledSystem) (roleCount : Nat)
    (roleRecipes : Fin roleCount → CertifiedRoleRecipe)
    (hRoleList : List.ofFn (fun i => (roleRecipes i).role) = system.roles)
    (hNonEsc : ∀ ov : RoleDelegOverlapIdx (fun i => (roleRecipes i).role),
      ((roleRecipes ov.childIdx).role).ceilingScopes.contains ov.sk = false) :
    CertifiedSystemRecipe where
  system      := system
  roleCount   := roleCount
  roleRecipes := roleRecipes
  roleListEq  := hRoleList
  sysDerived  :=
    DerivedFunctor.ofDescent
      (systemRoleAtlas (fun i => (roleRecipes i).role))
      (companion (ColorMap.id RoleNodeTree))
      (DescentCover.unflattened (systemRoleAtlas (fun i => (roleRecipes i).role)) RoleNodeCat)
      (fun i => DerivedFunctor.ofAtom (mkRoleNodeFunctor (roleRecipes i).liftDerived.eval))
      (mkSystemStackCompat (fun i => (roleRecipes i).role)
        (fun i => (roleRecipes i).liftDerived.eval) hNonEsc)

/- ## 4. 2-Level `unliftArrowMap` Extractors & All Four `: False` Conflict Refutation Gates -/

private def compAxisTag : CompAxis → Nat
  | .toolOwner _ => 0
  | .scopeAuth _ => 1
  | .mathWorld   => 2
  | .roleSlot    => 3

private theorem tag_contradiction {P : Prop} {a b : Nat} (h : a = b) (hne : (a == b) = false) : P := by
  subst h
  exact Bool.noConfusion ((beq_self_eq_true a).symm.trans hne)

private def compAxisToolName? : CompAxis → Option String
  | .toolOwner s => some s
  | _            => none

private def compAxisScope? : CompAxis → Option ToolScopeKind
  | .scopeAuth sk => some sk
  | _             => none

/-- Extractor 1: from `StackCompat` on `compPatchAtlas`, peel 2 `.lifted` layers via `unliftArrowMap`
    to force equal `pkgId` on any shared `toolName`. -/
theorem toolOwner_eq_of_stackCompat {n : Nat} {pkgs : Fin n → CompPkg} {ceiling : List ToolScopeKind}
    (compat : StackCompat (compPatchAtlas pkgs) CompCheckCat (companion (ColorMap.id CompCheckTree))
      (fun i => mkPkgPatchFunctor ceiling (pkgs i)))
    (i₁ i₂ : Fin n) (tName : String)
    (b₁ : { b : MountedToolBinding // b ∈ (pkgs i₁).toolBindings ∧ b.toolName = tName })
    (b₂ : { b : MountedToolBinding // b ∈ (pkgs i₂).toolBindings ∧ b.toolName = tName }) :
    (pkgs i₁).pkgId = (pkgs i₂).pkgId := by
  have pm1 := unliftArrowMap (compat (.toolCollision i₁ i₂ tName b₁ b₂)) rfl rfl
  cases pm1 with
  | mk mapK1 hetM1 =>
    have am1 := hetM1 PUnit.unit
    have hEdge1 := PolyArrowMap.edge_eq am1
    cases hAx : mapK1 PUnit.unit with
    | toolOwner t' =>
        rw [hAx] at hEdge1 am1
        have hU1 : Hyperedge.unary (uIn (CompAxis.toolOwner tName)) (uIn (CompAxis.toolOwner tName)) =
            Hyperedge.unary (uIn (CompAxis.toolOwner t')) (uIn (CompAxis.toolOwner t')) := hEdge1
        have hEqAx : CompAxis.toolOwner tName = CompAxis.toolOwner t' :=
          congrArg Sigma.snd (hyperedge_unary_inj hU1).1
        have hT : tName = t' := Option.some.inj (congrArg compAxisToolName? hEqAx)
        subst hT
        have pm2 := unliftArrowMap am1 rfl rfl
        cases pm2 with
        | mk mapK2 hetM2 =>
          have hEdge2 := PolyArrowMap.edge_eq (hetM2 PUnit.unit)
          have hU2 : Hyperedge.unary (uIn (pkgs i₁).pkgId) (uIn (pkgs i₂).pkgId) =
              Hyperedge.unary (uIn (mapK2 PUnit.unit)) (uIn (mapK2 PUnit.unit)) := hEdge2
          obtain ⟨hL, hR⟩ := hyperedge_unary_inj hU2
          have h1 : (pkgs i₁).pkgId = mapK2 PUnit.unit := congrArg Sigma.snd hL
          have h2 : (pkgs i₂).pkgId = mapK2 PUnit.unit := congrArg Sigma.snd hR
          exact h1.trans h2.symm
    | scopeAuth sk' =>
        rw [hAx] at hEdge1
        have hU1 : Hyperedge.unary (uIn (CompAxis.toolOwner tName)) (uIn (CompAxis.toolOwner tName)) =
            Hyperedge.unary (uIn (CompAxis.scopeAuth sk')) (uIn (CompAxis.scopeAuth sk')) := hEdge1
        have hEqAx : CompAxis.toolOwner tName = CompAxis.scopeAuth sk' :=
          congrArg Sigma.snd (hyperedge_unary_inj hU1).1
        exact tag_contradiction (congrArg compAxisTag hEqAx) rfl
    | mathWorld =>
        rw [hAx] at hEdge1
        have hU1 : Hyperedge.unary (uIn (CompAxis.toolOwner tName)) (uIn (CompAxis.toolOwner tName)) =
            Hyperedge.unary (uIn CompAxis.mathWorld) (uIn CompAxis.mathWorld) := hEdge1
        have hEqAx : CompAxis.toolOwner tName = CompAxis.mathWorld :=
          congrArg Sigma.snd (hyperedge_unary_inj hU1).1
        exact tag_contradiction (congrArg compAxisTag hEqAx) rfl
    | roleSlot =>
        rw [hAx] at hEdge1
        have hU1 : Hyperedge.unary (uIn (CompAxis.toolOwner tName)) (uIn (CompAxis.toolOwner tName)) =
            Hyperedge.unary (uIn CompAxis.roleSlot) (uIn CompAxis.roleSlot) := hEdge1
        have hEqAx : CompAxis.toolOwner tName = CompAxis.roleSlot :=
          congrArg Sigma.snd (hyperedge_unary_inj hU1).1
        exact tag_contradiction (congrArg compAxisTag hEqAx) rfl

/-- Refutation Gate 1: duplicate `toolName` across distinct `pkgId`s refutes `StackCompat`. -/
theorem refute_duplicate_tool_collision {n : Nat} {pkgs : Fin n → CompPkg}
    {ceiling : List ToolScopeKind}
    (i₁ i₂ : Fin n) (tName : String)
    (b₁ : { b : MountedToolBinding // b ∈ (pkgs i₁).toolBindings ∧ b.toolName = tName })
    (b₂ : { b : MountedToolBinding // b ∈ (pkgs i₂).toolBindings ∧ b.toolName = tName })
    (hNe : (pkgs i₁).pkgId ≠ (pkgs i₂).pkgId) :
    StackCompat (compPatchAtlas pkgs) CompCheckCat (companion (ColorMap.id CompCheckTree))
      (fun i => mkPkgPatchFunctor ceiling (pkgs i)) → False :=
  fun compat => hNe (toolOwner_eq_of_stackCompat compat i₁ i₂ tName b₁ b₂)

/-- `SeqPro` witness for Refutation Gate 1 via `refuteGluePro`. -/
def refuteGluePro_duplicate_tool_collision {n : Nat} {pkgs : Fin n → CompPkg}
    {ceiling : List ToolScopeKind}
    (globalTask : Task.{1})
    (hCarrier : globalTask.Carrier =
      BundledColorFunctor (compPatchAtlas pkgs).toCat (codomainEnvelope CompCheckCat))
    (i₁ i₂ : Fin n) (tName : String)
    (b₁ : { b : MountedToolBinding // b ∈ (pkgs i₁).toolBindings ∧ b.toolName = tName })
    (b₂ : { b : MountedToolBinding // b ∈ (pkgs i₂).toolBindings ∧ b.toolName = tName })
    (hNe : (pkgs i₁).pkgId ≠ (pkgs i₂).pkgId) : SeqPro.{1} :=
  refuteGluePro (DescentCover.unflattened (compPatchAtlas pkgs) CompCheckCat)
    globalTask hCarrier (fun i => mkPkgPatchFunctor ceiling (pkgs i))
    (refute_duplicate_tool_collision i₁ i₂ tName b₁ b₂ hNe)

/-- Extractor 2: from `StackCompat` on `compPatchAtlas`, peel 2 `.lifted` layers to force
    `ceiling.contains sk = true` for every required `sk ∈ (pkgs i).effectiveScopes`. -/
theorem scopeCeiling_true_of_stackCompat {n : Nat} {pkgs : Fin n → CompPkg}
    {ceiling : List ToolScopeKind}
    (compat : StackCompat (compPatchAtlas pkgs) CompCheckCat (companion (ColorMap.id CompCheckTree))
      (fun i => mkPkgPatchFunctor ceiling (pkgs i)))
    (i : Fin n) (sk : ToolScopeKind) (req : PLift (sk ∈ (pkgs i).effectiveScopes)) :
    ceiling.contains sk = true := by
  have pm1 := unliftArrowMap (compat (.scopeCeiling i sk req)) rfl rfl
  cases pm1 with
  | mk mapK1 hetM1 =>
    have am1 := hetM1 PUnit.unit
    have hEdge1 := PolyArrowMap.edge_eq am1
    cases hAx : mapK1 PUnit.unit with
    | toolOwner t' =>
        rw [hAx] at hEdge1
        have hU1 : Hyperedge.unary (uIn (CompAxis.scopeAuth sk)) (uIn (CompAxis.scopeAuth sk)) =
            Hyperedge.unary (uIn (CompAxis.toolOwner t')) (uIn (CompAxis.toolOwner t')) := hEdge1
        have hEqAx : CompAxis.scopeAuth sk = CompAxis.toolOwner t' :=
          congrArg Sigma.snd (hyperedge_unary_inj hU1).1
        exact tag_contradiction (congrArg compAxisTag hEqAx) rfl
    | scopeAuth sk' =>
        rw [hAx] at hEdge1 am1
        have hU1 : Hyperedge.unary (uIn (CompAxis.scopeAuth sk)) (uIn (CompAxis.scopeAuth sk)) =
            Hyperedge.unary (uIn (CompAxis.scopeAuth sk')) (uIn (CompAxis.scopeAuth sk')) := hEdge1
        have hEqAx : CompAxis.scopeAuth sk = CompAxis.scopeAuth sk' :=
          congrArg Sigma.snd (hyperedge_unary_inj hU1).1
        have hSk : sk = sk' := Option.some.inj (congrArg compAxisScope? hEqAx)
        subst hSk
        have pm2 := unliftArrowMap am1 rfl rfl
        cases pm2 with
        | mk mapK2 hetM2 =>
          have hEdge2 := PolyArrowMap.edge_eq (hetM2 PUnit.unit)
          have hU2 : Hyperedge.unary (uIn (ceiling.contains sk)) (uIn true) =
              Hyperedge.unary (uIn (mapK2 PUnit.unit)) (uIn (mapK2 PUnit.unit)) := hEdge2
          obtain ⟨hL, hR⟩ := hyperedge_unary_inj hU2
          have h1 : ceiling.contains sk = mapK2 PUnit.unit := congrArg Sigma.snd hL
          have h2 : true = mapK2 PUnit.unit := congrArg Sigma.snd hR
          exact h1.trans h2.symm
    | mathWorld =>
        rw [hAx] at hEdge1
        have hU1 : Hyperedge.unary (uIn (CompAxis.scopeAuth sk)) (uIn (CompAxis.scopeAuth sk)) =
            Hyperedge.unary (uIn CompAxis.mathWorld) (uIn CompAxis.mathWorld) := hEdge1
        have hEqAx : CompAxis.scopeAuth sk = CompAxis.mathWorld :=
          congrArg Sigma.snd (hyperedge_unary_inj hU1).1
        exact tag_contradiction (congrArg compAxisTag hEqAx) rfl
    | roleSlot =>
        rw [hAx] at hEdge1
        have hU1 : Hyperedge.unary (uIn (CompAxis.scopeAuth sk)) (uIn (CompAxis.scopeAuth sk)) =
            Hyperedge.unary (uIn CompAxis.roleSlot) (uIn CompAxis.roleSlot) := hEdge1
        have hEqAx : CompAxis.scopeAuth sk = CompAxis.roleSlot :=
          congrArg Sigma.snd (hyperedge_unary_inj hU1).1
        exact tag_contradiction (congrArg compAxisTag hEqAx) rfl

/-- Refutation Gate 2: requiring `sk ∈ (pkgs i).effectiveScopes` outside `ceiling` refutes `StackCompat`. -/
theorem refute_scope_ceiling_violation {n : Nat} {pkgs : Fin n → CompPkg}
    {ceiling : List ToolScopeKind}
    (i : Fin n) (sk : ToolScopeKind) (req : PLift (sk ∈ (pkgs i).effectiveScopes))
    (hDenied : ceiling.contains sk = false) :
    StackCompat (compPatchAtlas pkgs) CompCheckCat (companion (ColorMap.id CompCheckTree))
      (fun j => mkPkgPatchFunctor ceiling (pkgs j)) → False := fun compat => by
  have hAllowed := scopeCeiling_true_of_stackCompat compat i sk req
  rw [hDenied] at hAllowed
  exact Bool.noConfusion hAllowed

/-- `SeqPro` witness for Refutation Gate 2 via `refuteGluePro`. -/
def refuteGluePro_scope_ceiling_violation {n : Nat} {pkgs : Fin n → CompPkg}
    {ceiling : List ToolScopeKind}
    (globalTask : Task.{1})
    (hCarrier : globalTask.Carrier =
      BundledColorFunctor (compPatchAtlas pkgs).toCat (codomainEnvelope CompCheckCat))
    (i : Fin n) (sk : ToolScopeKind) (req : PLift (sk ∈ (pkgs i).effectiveScopes))
    (hDenied : ceiling.contains sk = false) : SeqPro.{1} :=
  refuteGluePro (DescentCover.unflattened (compPatchAtlas pkgs) CompCheckCat)
    globalTask hCarrier (fun j => mkPkgPatchFunctor ceiling (pkgs j))
    (refute_scope_ceiling_violation i sk req hDenied)

/-- Extractor 3: from `StackCompat` on `compPatchAtlas`, peel 2 `.lifted` layers to force
    matching `MathSysPkg.sysId` across all patches declaring a mathematical world. -/
theorem mathWorld_eq_of_stackCompat {n : Nat} {pkgs : Fin n → CompPkg}
    {ceiling : List ToolScopeKind}
    (compat : StackCompat (compPatchAtlas pkgs) CompCheckCat (companion (ColorMap.id CompCheckTree))
      (fun i => mkPkgPatchFunctor ceiling (pkgs i)))
    (i₁ i₂ : Fin n)
    (m₁ : { ms : MathSysPkg // (pkgs i₁).mathSys? = some ms })
    (m₂ : { ms : MathSysPkg // (pkgs i₂).mathSys? = some ms }) :
    m₁.1.sysId = m₂.1.sysId := by
  have pm1 := unliftArrowMap (compat (.mathSysMatch i₁ i₂ m₁ m₂)) rfl rfl
  cases pm1 with
  | mk mapK1 hetM1 =>
    have am1 := hetM1 PUnit.unit
    have hEdge1 := PolyArrowMap.edge_eq am1
    cases hAx : mapK1 PUnit.unit with
    | toolOwner t' =>
        rw [hAx] at hEdge1
        have hU1 : Hyperedge.unary (uIn CompAxis.mathWorld) (uIn CompAxis.mathWorld) =
            Hyperedge.unary (uIn (CompAxis.toolOwner t')) (uIn (CompAxis.toolOwner t')) := hEdge1
        have hEqAx : CompAxis.mathWorld = CompAxis.toolOwner t' :=
          congrArg Sigma.snd (hyperedge_unary_inj hU1).1
        exact tag_contradiction (congrArg compAxisTag hEqAx) rfl
    | scopeAuth sk' =>
        rw [hAx] at hEdge1
        have hU1 : Hyperedge.unary (uIn CompAxis.mathWorld) (uIn CompAxis.mathWorld) =
            Hyperedge.unary (uIn (CompAxis.scopeAuth sk')) (uIn (CompAxis.scopeAuth sk')) := hEdge1
        have hEqAx : CompAxis.mathWorld = CompAxis.scopeAuth sk' :=
          congrArg Sigma.snd (hyperedge_unary_inj hU1).1
        exact tag_contradiction (congrArg compAxisTag hEqAx) rfl
    | mathWorld =>
        rw [hAx] at am1
        have pm2 := unliftArrowMap am1 rfl rfl
        cases pm2 with
        | mk mapK2 hetM2 =>
          have hEdge2 := PolyArrowMap.edge_eq (hetM2 PUnit.unit)
          have hU2 : Hyperedge.unary (uIn m₁.1.sysId) (uIn m₂.1.sysId) =
              Hyperedge.unary (uIn (mapK2 PUnit.unit)) (uIn (mapK2 PUnit.unit)) := hEdge2
          obtain ⟨hL, hR⟩ := hyperedge_unary_inj hU2
          have h1 : m₁.1.sysId = mapK2 PUnit.unit := congrArg Sigma.snd hL
          have h2 : m₂.1.sysId = mapK2 PUnit.unit := congrArg Sigma.snd hR
          exact h1.trans h2.symm
    | roleSlot =>
        rw [hAx] at hEdge1
        have hU1 : Hyperedge.unary (uIn CompAxis.mathWorld) (uIn CompAxis.mathWorld) =
            Hyperedge.unary (uIn CompAxis.roleSlot) (uIn CompAxis.roleSlot) := hEdge1
        have hEqAx : CompAxis.mathWorld = CompAxis.roleSlot :=
          congrArg Sigma.snd (hyperedge_unary_inj hU1).1
        exact tag_contradiction (congrArg compAxisTag hEqAx) rfl

/-- Refutation Gate 3: mounting two patches declaring distinct `MathSysPkg.sysId`s refutes `StackCompat`. -/
theorem refute_conflicting_math_worlds {n : Nat} {pkgs : Fin n → CompPkg}
    {ceiling : List ToolScopeKind}
    (i₁ i₂ : Fin n)
    (m₁ : { ms : MathSysPkg // (pkgs i₁).mathSys? = some ms })
    (m₂ : { ms : MathSysPkg // (pkgs i₂).mathSys? = some ms })
    (hNe : m₁.1.sysId ≠ m₂.1.sysId) :
    StackCompat (compPatchAtlas pkgs) CompCheckCat (companion (ColorMap.id CompCheckTree))
      (fun i => mkPkgPatchFunctor ceiling (pkgs i)) → False :=
  fun compat => hNe (mathWorld_eq_of_stackCompat compat i₁ i₂ m₁ m₂)

/-- `SeqPro` witness for Refutation Gate 3 via `refuteGluePro`. -/
def refuteGluePro_conflicting_math_worlds {n : Nat} {pkgs : Fin n → CompPkg}
    {ceiling : List ToolScopeKind}
    (globalTask : Task.{1})
    (hCarrier : globalTask.Carrier =
      BundledColorFunctor (compPatchAtlas pkgs).toCat (codomainEnvelope CompCheckCat))
    (i₁ i₂ : Fin n)
    (m₁ : { ms : MathSysPkg // (pkgs i₁).mathSys? = some ms })
    (m₂ : { ms : MathSysPkg // (pkgs i₂).mathSys? = some ms })
    (hNe : m₁.1.sysId ≠ m₂.1.sysId) : SeqPro.{1} :=
  refuteGluePro (DescentCover.unflattened (compPatchAtlas pkgs) CompCheckCat)
    globalTask hCarrier (fun i => mkPkgPatchFunctor ceiling (pkgs i))
    (refute_conflicting_math_worlds i₁ i₂ m₁ m₂ hNe)

/-- Extractor 4: from `StackCompat` on `systemRoleAtlas`, peel 2 `.lifted` layers to force
    non-escalation `(roles ov.childIdx).ceilingScopes.contains ov.sk = false`. -/
theorem childScope_denied_of_stackCompat {m : Nat} {roles : Fin m → AssembledRole}
    {roleLifts : Fin m → BundledColorFunctor RoleFullCat RoleFullCat}
    (compat : StackCompat (systemRoleAtlas roles) RoleNodeCat (companion (ColorMap.id RoleNodeTree))
      (fun i => mkRoleNodeFunctor (roleLifts i)))
    (ov : RoleDelegOverlapIdx roles) :
    (roles ov.childIdx).ceilingScopes.contains ov.sk = false := by
  have pm1 := unliftArrowMap (compat ov) rfl rfl
  cases pm1 with
  | mk mapK1 hetM1 =>
    have am1 := hetM1 PUnit.unit
    have hEdge1 := PolyArrowMap.edge_eq am1
    cases hTag : mapK1 PUnit.unit with
    | inr u =>
        rw [hTag] at hEdge1
        have hU1 : Hyperedge.unary (uIn (Sum.inl ov.sk : ToolScopeKind ⊕ PUnit))
            (uIn (Sum.inl ov.sk : ToolScopeKind ⊕ PUnit)) =
            Hyperedge.unary (uIn (Sum.inr u : ToolScopeKind ⊕ PUnit))
            (uIn (Sum.inr u : ToolScopeKind ⊕ PUnit)) := hEdge1
        have hEq : (Sum.inl ov.sk : ToolScopeKind ⊕ PUnit) = Sum.inr u :=
          congrArg Sigma.snd (hyperedge_unary_inj hU1).1
        exact tag_contradiction (congrArg (fun | Sum.inl _ => 0 | Sum.inr _ => 1) hEq) rfl
    | inl sk' =>
        rw [hTag] at hEdge1 am1
        have hU1 : Hyperedge.unary (uIn (Sum.inl ov.sk : ToolScopeKind ⊕ PUnit))
            (uIn (Sum.inl ov.sk : ToolScopeKind ⊕ PUnit)) =
            Hyperedge.unary (uIn (Sum.inl sk' : ToolScopeKind ⊕ PUnit))
            (uIn (Sum.inl sk' : ToolScopeKind ⊕ PUnit)) := hEdge1
        have hEq : (Sum.inl ov.sk : ToolScopeKind ⊕ PUnit) = Sum.inl sk' :=
          congrArg Sigma.snd (hyperedge_unary_inj hU1).1
        have hSk : ov.sk = sk' :=
          Option.some.inj (congrArg (fun | Sum.inl s => some s | Sum.inr _ => none) hEq)
        subst hSk
        have pm2 := unliftArrowMap am1 rfl rfl
        cases pm2 with
        | mk mapK2 hetM2 =>
          have hEdge2 := PolyArrowMap.edge_eq (hetM2 PUnit.unit)
          have hU2 : Hyperedge.unary (uIn false) (uIn ((roles ov.childIdx).ceilingScopes.contains ov.sk)) =
              Hyperedge.unary (uIn (mapK2 PUnit.unit)) (uIn (mapK2 PUnit.unit)) := hEdge2
          obtain ⟨hL, hR⟩ := hyperedge_unary_inj hU2
          have h1 : false = mapK2 PUnit.unit := congrArg Sigma.snd hL
          have h2 : (roles ov.childIdx).ceilingScopes.contains ov.sk = mapK2 PUnit.unit :=
            congrArg Sigma.snd hR
          exact h2.trans h1.symm

/-- Refutation Gate 4: a parent delegating to a child that escalates a forbidden `ToolScopeKind`
    refutes `StackCompat` on `systemRoleAtlas`. -/
theorem refute_child_scope_escalation {m : Nat} {roles : Fin m → AssembledRole}
    {roleLifts : Fin m → BundledColorFunctor RoleFullCat RoleFullCat}
    (ov : RoleDelegOverlapIdx roles)
    (hChildAllows : (roles ov.childIdx).ceilingScopes.contains ov.sk = true) :
    StackCompat (systemRoleAtlas roles) RoleNodeCat (companion (ColorMap.id RoleNodeTree))
      (fun i => mkRoleNodeFunctor (roleLifts i)) → False := fun compat => by
  have hDenied := childScope_denied_of_stackCompat compat ov
  rw [hChildAllows] at hDenied
  exact Bool.noConfusion hDenied

/-- `SeqPro` witness for Refutation Gate 4 via `refuteGluePro`. -/
def refuteGluePro_child_scope_escalation {m : Nat} {roles : Fin m → AssembledRole}
    {roleLifts : Fin m → BundledColorFunctor RoleFullCat RoleFullCat}
    (globalTask : Task.{1})
    (hCarrier : globalTask.Carrier =
      BundledColorFunctor (systemRoleAtlas roles).toCat (codomainEnvelope RoleNodeCat))
    (ov : RoleDelegOverlapIdx roles)
    (hChildAllows : (roles ov.childIdx).ceilingScopes.contains ov.sk = true) : SeqPro.{1} :=
  refuteGluePro (DescentCover.unflattened (systemRoleAtlas roles) RoleNodeCat)
    globalTask hCarrier (fun i => mkRoleNodeFunctor (roleLifts i))
    (refute_child_scope_escalation ov hChildAllows)

end LojitaSys.Component.RecipeProofs
