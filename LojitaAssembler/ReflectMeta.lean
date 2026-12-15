import Lean
import LojitaSys.MathSystem.Base
import LojitaSys.Component.Spec
import LojitaSys.Component.Profile
import LojitaSys.Component.PkgSpec
import LojitaSys.Component.PromptMonoid
import LojitaSys.Orch.SafetyGate
import LojitaAssembler.EnvLoader

namespace LojitaAssembler.ReflectMeta
open System Lean Meta LojitaCtx.Posix LojitaCtx.Oracle
open LojitaSys.Component.Spec LojitaSys.Component.Profile LojitaSys.Component.PkgSpec
open LojitaSys.Component.PromptMonoid LojitaSys.Orch.SafetyGate
open LojitaAssembler.EnvLoader

mutual
  /-- Reflected recursive type grammar for MCP tool `Args` structures (§6.3). -/
  inductive ReflectedType where
    | str
    | bytes
    | nat
    | uint32
    | int
    | bool
    | opt    (inner : ReflectedType)
    | list   (inner : ReflectedType)
    | enum   (typeName : Name) (ctors : List (String × Name))
    | struct (typeName : Name) (fields : List ReflectedField)
    deriving Repr, Inhabited

  /-- Reflected field metadata of an `Args` structure. -/
  structure ReflectedField where
    fieldName         : String
    projName          : Name
    doc               : String
    fieldType         : ReflectedType
    hasDefault        : Bool
    defaultValPretty? : Option String
    isRequired        : Bool
    deriving Repr, Inhabited
end

/-- Reflected tool kind distinguishing native `PosixMachine` tools from pinned external CLI tools. -/
inductive ReflectedToolKind where
  | native (argsTypeName : Name) (stateTypePretty : String)
  | extCli (argsTypeName : Name) (pinnedBin : String) (expectedSeal : Option (String × String))
  deriving Repr, Inhabited

/-- Fully reflected & scope-audited tool component. -/
structure ReflectedTool where
  declRef    : DeclRef
  toolName   : String
  scopeKind  : ToolScopeKind
  footprint  : ToolFormalFootprint
  doc        : String
  argsType   : Name
  argsFields : List ReflectedField
  kind       : ReflectedToolKind
  deriving Repr, Inhabited

/-- Reflected mathematical system metadata and highlighted declarations. -/
structure ReflectedMathSys where
  pkg              : MathSysPkg
  doc              : String
  stmtTypePretty   : String
  pointsTypePretty : String
  highlighted      : List ReflectedDeclDoc
  deriving Repr, Inhabited

/-- Reflected & audited `PromptSlot` (resolved `.mdFile` prose + auto-reflected `DeclRef`s + verified examples). -/
structure ReflectedPromptSlot where
  slot          : PromptSlot
  resolvedProse : String
  mdFileDep?    : Option FilePath := none
  exportedDocs  : List ReflectedDeclDoc := []
  examples      : List VerifiedExampleRef := []
  deriving Repr, Inhabited

/-- Reflected & audited `CompPkg` tuple (`PurePkg` 2-tuple or `ExtPkg` 3-tuple). -/
structure ReflectedPkg where
  pkg      : CompPkg
  prompt   : ReflectedPromptSlot
  toolDocs : List ReflectedToolDoc := []
  deriving Repr, Inhabited

/-- Reflected & audited role specification. -/
structure ReflectedRole where
  spec           : RoleSpec
  tools          : List ReflectedTool
  mathSys        : ReflectedMathSys
  assembledRole? : Option AssembledRole := none
  commonPrompt?  : Option ReflectedPromptSlot := none
  pkgs           : List ReflectedPkg := []
  deriving Repr, Inhabited

/-- Reflected & audited top-level system profile / recipe. -/
structure ReflectedProfile where
  profile       : SystemProfile
  assembledSys? : Option AssembledSystem := none
  roles         : List ReflectedRole
  deriving Repr, Inhabited

/-- Concise JSON type label used in `SKILL.md` parameter tables. -/
partial def ReflectedType.jsonTypeLabel : ReflectedType → String
  | .str          => "string"
  | .bytes        => "string (utf8)"
  | .nat          => "integer (nat)"
  | .uint32       => "integer (uint32)"
  | .int          => "integer"
  | .bool         => "boolean"
  | .opt t        => s!"{t.jsonTypeLabel} | null"
  | .list t       => s!"array<{t.jsonTypeLabel}>"
  | .enum _ ctors =>
    let names := ctors.map (fun p => s!"\"{p.1}\"")
    "enum(" ++ String.intercalate " | " names ++ ")"
  | .struct nm _  => s!"object({nm.getString!})"

def ReflectedField.toPromptDoc (f : ReflectedField) : ReflectedFieldDoc where
  fieldName  := f.fieldName
  jsonType   := f.fieldType.jsonTypeLabel
  required   := f.isRequired
  defaultVal := f.defaultValPretty?
  doc        := f.doc

def ReflectedTool.toPromptDoc (t : ReflectedTool) : ReflectedToolDoc where
  toolName   := t.toolName
  scopeKind  := t.scopeKind
  doc        := t.doc
  fields     := t.argsFields.map ReflectedField.toPromptDoc
  isExternal := match t.kind with | .extCli .. => true | .native .. => false

def ReflectedMathSys.toPromptDoc (m : ReflectedMathSys) : ReflectedMathSysDoc where
  pkg              := m.pkg
  doc              := m.doc
  stmtTypePretty   := m.stmtTypePretty
  pointsTypePretty := m.pointsTypePretty
  highlighted      := m.highlighted

/- ## 1. Pure `MetaM` Value Decoders -/

private def ppExprClean (e : Expr) : MetaM String := do
  let fmt ← withOptions (fun o => o.setBool `pp.unicode.fun true |>.setBool `pp.proofs false) do
    PrettyPrinter.ppExpr e
  return fmt.pretty.trimAscii.toString

private def decodeCharExpr? (e : Expr) : MetaM (Option Char) := do
  let e ← Meta.whnf e
  if e.isAppOfArity ``Char.ofNat 1 then
    let arg ← Meta.whnf e.appArg!
    if let some n := arg.rawNatLit? then
      return some (Char.ofNat n)
  if e.isAppOfArity ``Char.mk 2 then
    let u ← Meta.whnf (e.getAppArgs[0]!)
    if u.isAppOfArity ``UInt32.ofBitVec 1 || u.isAppOfArity ``UInt32.ofNat 1 then
      let inner ← Meta.whnf u.appArg!
      if let some n := inner.rawNatLit? then
        return some (Char.ofNat n)
  return none

private partial def decodeNatExpr? (e : Expr) : MetaM (Option Nat) := do
  let e ← Meta.whnf e
  if let some n := e.rawNatLit? then return some n
  if e.isConstOf ``Nat.zero then return some 0
  if e.isAppOfArity ``Nat.succ 1 then
    return (← decodeNatExpr? e.appArg!).map (· + 1)
  if e.isAppOfArity ``OfNat.ofNat 3 then
    return ← decodeNatExpr? (e.getAppArgs[1]!)
  return none

private def decodeUInt8Expr? (e : Expr) : MetaM (Option UInt8) := do
  let e ← Meta.whnf e
  if e.isAppOfArity ``OfNat.ofNat 3 then
    if let some n := ← decodeNatExpr? (e.getAppArgs[1]!) then
      return some (UInt8.ofNat n)
  if e.isAppOfArity ``UInt8.ofNat 1 then
    if let some n := ← decodeNatExpr? e.appArg! then
      return some (UInt8.ofNat n)
  if e.isAppOfArity ``UInt8.ofBitVec 1 then
    let bv ← Meta.whnf e.appArg!
    if bv.isAppOfArity ``BitVec.ofNat 2 then
      if let some n := ← decodeNatExpr? (bv.getAppArgs[1]!) then
        return some (UInt8.ofNat n)
  return none

private partial def decodeStringExpr (e : Expr) : MetaM String := do
  let e ← Meta.whnf e
  match e with
  | .lit (.strVal s) => return s
  | _ =>
    if e.isAppOfArity ``String.ofList 1 then
      let mut cur ← Meta.whnf e.appArg!
      let mut cs : List Char := []
      let mut ok := true
      while ok do
        if cur.isAppOfArity ``List.nil 1 then
          break
        else if cur.isAppOfArity ``List.cons 3 then
          let args := cur.getAppArgs
          match ← decodeCharExpr? args[1]! with
          | some c =>
            cs := c :: cs
            cur ← Meta.whnf args[2]!
          | none => ok := false
        else
          ok := false
      if ok then return String.ofList cs.reverse
    unsafe Meta.evalExpr String (mkConst ``String) e

private partial def decodeBytesExpr (e : Expr) : MetaM Bytes := do
  let e ← withTransparency .all (Meta.whnf e)
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``Array.toList && args.size == 2 then
    let baData ← withTransparency .all (Meta.whnf args[1]!)
    if baData.getAppFn.isConstOf ``ByteArray.data && baData.getAppArgs.size == 1 then
      let utf8Call ← withTransparency .all (Meta.whnf baData.appArg!)
      if utf8Call.getAppFn.isConstOf ``String.toUTF8 && utf8Call.getAppArgs.size == 1 then
        let s ← decodeStringExpr utf8Call.appArg!
        return s.toUTF8.data.toList
  if e.isAppOfArity ``List.nil 1 then
    return []
  if e.isAppOfArity ``List.cons 3 then
    let mut cur := e
    let mut out : List UInt8 := []
    let mut ok := true
    while ok do
      if cur.isAppOfArity ``List.nil 1 then
        break
      else if cur.isAppOfArity ``List.cons 3 then
        let cargs := cur.getAppArgs
        match ← decodeUInt8Expr? cargs[1]! with
        | some b =>
          out := b :: out
          cur ← withTransparency .all (Meta.whnf cargs[2]!)
        | none => ok := false
      else
        ok := false
    if ok then return out.reverse
  unsafe Meta.evalExpr Bytes (mkConst ``LojitaCtx.Posix.Bytes) e

private def decodeBoolExpr (e : Expr) : MetaM Bool := do
  let e ← Meta.whnf e
  if e.isConstOf ``Bool.true then return true
  if e.isConstOf ``Bool.false then return false
  throwError "REFLECT_DECODE_BOOL: expected Bool literal, got {e}"

private def decodeScopeKindExpr (e : Expr) : MetaM ToolScopeKind := do
  let e ← Meta.whnf e
  if e.isConstOf ``ToolScopeKind.metaPerception then return .metaPerception
  if e.isConstOf ``ToolScopeKind.metaSrcEdit then return .metaSrcEdit
  if e.isConstOf ``ToolScopeKind.metaReferee then return .metaReferee
  if e.isConstOf ``ToolScopeKind.metaWorkbench then return .metaWorkbench
  if e.isConstOf ``ToolScopeKind.metaDeliverable then return .metaDeliverable
  if e.isConstOf ``ToolScopeKind.metaOrch then return .metaOrch
  throwError "REFLECT_DECODE_SCOPE_KIND: unsupported expression {e}"

private def decodeOpClassExpr (e : Expr) : MetaM OpClass := do
  let e ← Meta.whnf e
  if e.isConstOf ``OpClass.acquire then return .acquire
  if e.isConstOf ``OpClass.release then return .release
  if e.isConstOf ``OpClass.observe then return .observe
  if e.isConstOf ``OpClass.mutate then return .mutate
  if e.isConstOf ``OpClass.getAttr then return .getAttr
  if e.isConstOf ``OpClass.setAttr then return .setAttr
  if e.isConstOf ``OpClass.await then return .await
  throwError "REFLECT_DECODE_OPCLASS: unsupported expression {e}"

private partial def decodeListExpr {α : Type} (dec : Expr → MetaM α) (e : Expr) : MetaM (List α) := do
  let e ← Meta.whnf e
  if e.isAppOfArity ``List.nil 1 then return []
  if e.isAppOfArity ``List.cons 3 then
    let args := e.getAppArgs
    let hd ← dec args[1]!
    let tl ← decodeListExpr dec args[2]!
    return hd :: tl
  throwError "REFLECT_DECODE_LIST: expected List literal, got {e}"

private def decodeFootprintExpr (e : Expr) : MetaM ToolFormalFootprint := do
  let ops ← decodeListExpr decodeOpClassExpr (← Meta.mkAppM ``ToolFormalFootprint.opClasses #[e])
  let mutOut ← decodeBoolExpr (← Meta.mkAppM ``ToolFormalFootprint.mutatesOutsideSrc #[e])
  let spawns ← decodeBoolExpr (← Meta.mkAppM ``ToolFormalFootprint.spawnsProcesses #[e])
  let reqAuth ← decodeBoolExpr (← Meta.mkAppM ``ToolFormalFootprint.requiresParentAuth #[e])
  return {
    opClasses          := ops
    mutatesOutsideSrc  := mutOut
    spawnsProcesses    := spawns
    requiresParentAuth := reqAuth
  }

private def decodeOptionExeSealExpr (e : Expr) : MetaM (Option (String × String)) := do
  let e ← Meta.whnf e
  if e.isAppOfArity ``Option.none 1 then return none
  if e.isAppOfArity ``Option.some 2 then
    let sealExpr := e.appArg!
    let bh ← decodeBytesExpr (← Meta.mkAppM ``ExeSeal.binBlobHash #[sealExpr])
    let ent ← decodeBytesExpr (← Meta.mkAppM ``ExeSeal.entry #[sealExpr])
    return some (String.fromUTF8Lossy bh.toByteArray, String.fromUTF8Lossy ent.toByteArray)
  throwError "REFLECT_DECODE_EXE_SEAL: expected Option ExeSeal, got {e}"

/- ## 2. Recursive `Args` Structure & Type Introspection (`getStructureInfo?`) -/

private def findFieldDefaultFn? (env : Environment) (structName fieldName : Name) : Option Name :=
  match Lean.getDefaultFnForField? env structName fieldName with
  | some fn => some fn
  | none =>
    let cand := structName ++ fieldName ++ `_default
    if env.contains cand then some cand else none

private def prettyDefaultValue? (env : Environment) (defFn : Name) : MetaM (Option String) := do
  let some info := env.find? defFn | return none
  let some val := info.value? | return none
  let body ← Meta.lambdaTelescope val fun _ b => do
    let b' := b.consumeMData
    let unwrapped :=
      if b'.getAppFn.isConstOf ``id && b'.getAppArgs.size >= 2 then
        b'.appArg!
      else
        b'
    ppExprClean unwrapped
  let cleaned := if body.startsWith "id " then (body.drop 3).toString else body
  return some cleaned

mutual
  private partial def reflectType (ty : Expr) (seenStructs : NameSet) : MetaM ReflectedType := do
    let tyClean := ty.consumeMData
    if tyClean.isConstOf ``LojitaCtx.Posix.Bytes then
      return .bytes
    let tyW ← Meta.whnf tyClean
    if tyW.isConstOf ``String then return .str
    if tyW.isConstOf ``Nat then return .nat
    if tyW.isConstOf ``UInt32 then return .uint32
    if tyW.isConstOf ``Int then return .int
    if tyW.isConstOf ``Bool then return .bool
    if tyW.isAppOfArity ``Option 1 then
      let inner ← reflectType tyW.appArg! seenStructs
      return .opt inner
    if tyW.isAppOfArity ``List 1 then
      let elemW ← Meta.whnf tyW.appArg!
      if elemW.isConstOf ``UInt8 then
        return .bytes
      let inner ← reflectType tyW.appArg! seenStructs
      return .list inner
    let fn := tyW.getAppFn
    let args := tyW.getAppArgs
    let some nm := fn.constName?
      | throwError "UNSUPPORTED_ARGS_FIELD_TYPE: non-constant type {tyW}"
    unless args.isEmpty do
      throwError "UNSUPPORTED_ARGS_FIELD_TYPE: polymorphic type application {tyW} is not supported in MCP JSON schema"
    let env ← getEnv
    if let some _ := Lean.getStructureInfo? env nm then
      if seenStructs.contains nm then
        throwError "UNSUPPORTED_RECURSIVE_ARGS_STRUCT: cycle involving {nm}"
      let fields ← reflectStructureFields nm (seenStructs.insert nm)
      return .struct nm fields
    if let some (.inductInfo ind) := env.find? nm then
      if ind.numParams == 0 && ind.numIndices == 0 && !ind.ctors.isEmpty then
        let mut ctors : List (String × Name) := []
        let mut allZeroArg := true
        for ctorName in ind.ctors do
          match env.find? ctorName with
          | some (.ctorInfo ci) =>
            if ci.numFields != 0 then
              allZeroArg := false
            else
              ctors := ctors ++ [(ctorName.getString!, ctorName)]
          | _ => allZeroArg := false
        if allZeroArg then
          return .enum nm ctors
    throwError "UNSUPPORTED_ARGS_FIELD_TYPE: `{nm}` must be String, Bytes, Nat, UInt32, Int, Bool, Option, List, 0-arg enum inductive, or nested structure"

  private partial def reflectStructureFields (structName : Name) (seenStructs : NameSet) :
      MetaM (List ReflectedField) := do
    let env ← getEnv
    let some sInfo := Lean.getStructureInfo? env structName
      | throwError "ARGS_NOT_A_STRUCTURE: `{structName}` is not a Lean structure"
    let mut fields : List ReflectedField := []
    for fi in sInfo.fieldInfo do
      if fi.subobject?.isSome then
        throwError "UNSUPPORTED_ARGS_SUBOBJECT: `{structName}.{fi.fieldName}` uses structure inheritance subobjects"
      let projInfo ← getConstInfo fi.projFn
      let fieldTyExpr ← Meta.forallTelescopeReducing projInfo.type fun _ body => pure body
      let reflectedTy ← reflectType fieldTyExpr seenStructs
      let doc := ((← Lean.findDocString? env fi.projFn).getD "").trimAscii.toString
      let defFn? := findFieldDefaultFn? env structName fi.fieldName
      let hasDefault := defFn?.isSome
      let defaultPretty? ← match defFn? with
        | some fn => prettyDefaultValue? env fn
        | none    => pure none
      let isOpt := match reflectedTy with | .opt _ => true | _ => false
      let isRequired := !hasDefault && !isOpt
      fields := fields ++ [{
        fieldName         := fi.fieldName.toString
        projName          := fi.projFn
        doc               := doc
        fieldType         := reflectedTy
        hasDefault        := hasDefault
        defaultValPretty? := defaultPretty?
        isRequired        := isRequired
      }]
    return fields
end

/- ## 3. Tool, MathSystem, PromptSlot, CompPkg, Role, and System Reflection + Audits -/

private def reflectTool (role : RoleSpec) (ref : DeclRef) : MetaM ReflectedTool := do
  let env ← getEnv
  let declName := parseDotName ref.declName
  let info ← try
      getConstInfo declName
    catch _ =>
      throwError "UNKNOWN_TOOL_DECL: `{ref.declName}` (module `{ref.moduleName}`) not found in environment"
  unless info.levelParams.isEmpty do
    throwError "POLYMORPHIC_TOOL_UNSUPPORTED: `{ref.declName}` must be universe-monomorphic"
  let doc := ((← Lean.findDocString? env declName).getD "").trimAscii.toString
  let cExpr := mkConst declName
  let type0 := mkSort (.succ .zero)

  let argsMVar1 ← Meta.mkFreshExprMVar (some type0)
  let stateMVar1 ← Meta.mkFreshExprMVar (some type0)
  let nativeExpected := mkApp2 (mkConst ``NativeToolDef) argsMVar1 stateMVar1
  if ← Meta.isDefEq info.type nativeExpected then
    let argsTy ← instantiateMVars argsMVar1
    let stateTy ← instantiateMVars stateMVar1
    let some argsStructName := argsTy.getAppFn.constName?
      | throwError "INVALID_TOOL_ARGS_TYPE: `{ref.declName}` has non-structure Args type {argsTy}"
    unless argsTy.getAppArgs.isEmpty do
      throwError "INVALID_TOOL_ARGS_TYPE: `{ref.declName}` Args type {argsTy} must be monomorphic"
    let argsFields ← reflectStructureFields argsStructName (NameSet.empty.insert argsStructName)
    let toolName ← decodeStringExpr (← Meta.mkAppM ``NativeToolDef.toolName #[cExpr])
    let scopeKind ← decodeScopeKindExpr (← Meta.mkAppM ``NativeToolDef.scopeKind #[cExpr])
    let footprint ← decodeFootprintExpr (← Meta.mkAppM ``NativeToolDef.footprint #[cExpr])
    unless role.allowedScopeKinds.contains scopeKind do
      throwError "SCOPE_ESCALATION_ERROR: role `{role.roleId}` mounts native tool `{toolName}` (`{ref.declName}`) with scope `{scopeKind.toTag}`, which is outside allowedScopeKinds"
    unless footprintMatchesScope scopeKind footprint do
      throwError "FOOTPRINT_AUDIT_ERROR: native tool `{toolName}` (`{ref.declName}`) violates footprint contract for scope `{scopeKind.toTag}`"
    let statePretty ← ppExprClean stateTy
    return {
      declRef    := ref
      toolName   := toolName
      scopeKind  := scopeKind
      footprint  := footprint
      doc        := doc
      argsType   := argsStructName
      argsFields := argsFields
      kind       := .native argsStructName statePretty
    }

  let argsMVar2 ← Meta.mkFreshExprMVar (some type0)
  let extExpected := mkApp (mkConst ``ExternalCliToolDef) argsMVar2
  if ← Meta.isDefEq info.type extExpected then
    let argsTy ← instantiateMVars argsMVar2
    let some argsStructName := argsTy.getAppFn.constName?
      | throwError "INVALID_EXT_TOOL_ARGS_TYPE: `{ref.declName}` has non-structure Args type {argsTy}"
    unless argsTy.getAppArgs.isEmpty do
      throwError "INVALID_EXT_TOOL_ARGS_TYPE: `{ref.declName}` Args type {argsTy} must be monomorphic"
    let argsFields ← reflectStructureFields argsStructName (NameSet.empty.insert argsStructName)
    let toolName ← decodeStringExpr (← Meta.mkAppM ``ExternalCliToolDef.toolName #[cExpr])
    let scopeKind ← decodeScopeKindExpr (← Meta.mkAppM ``ExternalCliToolDef.scopeKind #[cExpr])
    let footprint ← decodeFootprintExpr (← Meta.mkAppM ``ExternalCliToolDef.footprint #[cExpr])
    let pinnedBytes ← decodeBytesExpr (← Meta.mkAppM ``ExternalCliToolDef.pinnedBin #[cExpr])
    let expectedSeal ← decodeOptionExeSealExpr (← Meta.mkAppM ``ExternalCliToolDef.expectedSeal #[cExpr])
    unless role.allowedScopeKinds.contains scopeKind do
      throwError "SCOPE_ESCALATION_ERROR: role `{role.roleId}` mounts external tool `{toolName}` (`{ref.declName}`) with scope `{scopeKind.toTag}`, which is outside allowedScopeKinds"
    unless externalFootprintMatchesScope scopeKind footprint do
      throwError "FOOTPRINT_AUDIT_ERROR: external tool `{toolName}` (`{ref.declName}`) violates footprint contract for scope `{scopeKind.toTag}`"
    return {
      declRef    := ref
      toolName   := toolName
      scopeKind  := scopeKind
      footprint  := footprint
      doc        := doc
      argsType   := argsStructName
      argsFields := argsFields
      kind       := .extCli argsStructName (String.fromUTF8Lossy pinnedBytes.toByteArray) expectedSeal
    }

  throwError "INVALID_TOOL_TYPE: `{ref.declName}` has type `{← ppExprClean info.type}`, expected `NativeToolDef ?Args ?S` or `ExternalCliToolDef ?Args`"

private def reflectDeclDoc (d : DeclRef) (errTag : String := "UNKNOWN_EXPORTED_DECL") :
    MetaM ReflectedDeclDoc := do
  let env ← getEnv
  let nm := parseDotName d.declName
  let info ← try
      getConstInfo nm
    catch _ =>
      throwError "{errTag}: `{d.declName}` (module `{d.moduleName}`) not found in environment"
  let doc := ((← Lean.findDocString? env nm).getD "").trimAscii.toString
  let ty ← ppExprClean info.type
  return {
    declName := d.declName
    typeSig  := ty
    doc      := doc
  }

private def reflectMathSys (pkg : MathSysPkg) : MetaM ReflectedMathSys := do
  let env ← getEnv
  let msName := parseDotName pkg.mathSystemDecl.declName
  let msInfo ← try
      getConstInfo msName
    catch _ =>
      throwError "UNKNOWN_MATHSYS_DECL: `{pkg.mathSystemDecl.declName}` (module `{pkg.mathSystemDecl.moduleName}`) not found"
  let instLevels := msInfo.levelParams.map Level.param
  let instType := msInfo.instantiateTypeLevelParams instLevels
  let u ← Meta.mkFreshLevelMVar
  let v ← Meta.mkFreshLevelMVar
  let expected := mkConst ``LojitaSys.MathSystem.Base.MathSystem [u, v]
  unless ← Meta.isDefEq instType expected do
    throwError "INVALID_MATHSYS_TYPE: `{pkg.mathSystemDecl.declName}` has type `{← ppExprClean instType}`, expected `LojitaSys.MathSystem.Base.MathSystem`"
  let msDoc := ((← Lean.findDocString? env msName).getD "").trimAscii.toString
  let msExpr := mkConst msName instLevels
  let stmtExpr ← Meta.whnf (← Meta.mkAppM ``LojitaSys.MathSystem.Base.MathSystem.Stmt #[msExpr])
  let pointsExpr ← Meta.whnf (← Meta.mkAppM ``LojitaSys.MathSystem.Base.MathSystem.Points #[msExpr])
  let stmtPretty ← ppExprClean stmtExpr
  let pointsPretty ← ppExprClean pointsExpr
  let mut highlights : List ReflectedDeclDoc := []
  for hl in pkg.highlightedDecls do
    let hd ← reflectDeclDoc hl "UNKNOWN_HIGHLIGHTED_DECL"
    highlights := highlights ++ [hd]
  return {
    pkg              := pkg
    doc              := msDoc
    stmtTypePretty   := stmtPretty
    pointsTypePretty := pointsPretty
    highlighted      := highlights
  }

private def reflectPromptSlot (ws profileFile : FilePath) (slot : PromptSlot) :
    MetaM ReflectedPromptSlot := do
  let (proseTxt, mdDep?) ←
    match slot.prose with
    | .empty     => pure ("", none)
    | .inline md => pure (md.trimAscii.toString, none)
    | .mdFile rel =>
      match ← liftM (resolveProfileRefPath? ws profileFile rel) with
      | none =>
        throwError "MISSING_PROMPT_MD_FILE: slot `{slot.slotId}` references missing `.md` file `{rel}`"
      | some absPath =>
        let raw ← liftM (IO.FS.readFile absPath)
        pure (raw.trimAscii.toString, some absPath)
  let mut expDocs : List ReflectedDeclDoc := []
  for d in slot.exportedDecls do
    let rd ← reflectDeclDoc d "UNKNOWN_EXPORTED_DECL"
    expDocs := expDocs ++ [rd]
  for ex in slot.verifiedExamples do
    if !ex.witnessDecl.isEmpty then
      let wName := parseDotName ex.witnessDecl
      let wInfo ← try
          getConstInfo wName
        catch _ =>
          throwError "UNKNOWN_EXAMPLE_WITNESS_DECL: example `{ex.title}` (`{ex.leanFile}`) witness `{ex.witnessDecl}` not found"
      if ex.expectMode == .refute then
        let concludesFalse ← Meta.forallTelescopeReducing wInfo.type fun _ body => do
          let b ← Meta.whnf body
          return b.isConstOf ``False
        unless concludesFalse do
          throwError "INVALID_REFUTE_EXAMPLE_WITNESS: `{ex.witnessDecl}` in `{ex.leanFile}` must conclude `False` (got `{← ppExprClean wInfo.type}`)"
    else if ex.expectMode == .refute then
      throwError "MISSING_REFUTE_EXAMPLE_WITNESS: `.refute` example `{ex.title}` (`{ex.leanFile}`) must specify `witnessDecl`"
  return {
    slot          := slot
    resolvedProse := proseTxt
    mdFileDep?    := mdDep?
    exportedDocs  := expDocs
    examples      := slot.verifiedExamples
  }

private def declHasHeadType (d : DeclRef) (expectedHead : Name) : MetaM Bool := do
  let nm := parseDotName d.declName
  let some info := (← getEnv).find? nm | return false
  Meta.forallTelescopeReducing info.type fun _ body => do
    let b ← Meta.whnf body
    return b.getAppFn.isConstOf expectedHead

private def reflectAssembledRole (ws profileFile : FilePath) (roleSpec : RoleSpec)
    (ar : AssembledRole) : MetaM ReflectedRole := do
  let commonPrompt ← reflectPromptSlot ws profileFile ar.commonSystemPrompt
  let mut allTools : List ReflectedTool := []
  let mut seenToolOwners : List (String × String) := []
  let mut seenMathSysId? : Option String := none
  let mut rPkgs : List ReflectedPkg := []

  for pkg in ar.mountedPkgs do
    -- Scope ceiling audit
    for sk in pkg.effectiveScopes do
      unless ar.ceilingScopes.contains sk do
        throwError "PKG_SCOPE_CEILING_VIOLATION: role `{ar.roleId}` package `{pkg.pkgId}` requires scope `{sk.toTag}` outside role ceilingScopes"

    -- MathSystem uniqueness audit
    if let some ms := pkg.mathSys? then
      match seenMathSysId? with
      | none => seenMathSysId? := some ms.sysId
      | some prevId =>
        if prevId != ms.sysId then
          throwError "CONFLICTING_PKG_MATHSYS: role `{ar.roleId}` mounts conflicting MathSystems `{prevId}` and `{ms.sysId}`"

    -- External 3-tuple formal model non-emptiness audit
    match pkg with
    | .ext e =>
      if e.modelDecls.isEmpty then
        throwError "EXT_PKG_MISSING_FORMAL_MODEL: external 3-tuple `{e.pkgId}` must declare non-empty `modelDecls`"
      for m in e.modelDecls do
        let _ ← reflectDeclDoc m "UNKNOWN_EXT_MODEL_DECL"
    | .pure _ => pure ()

    -- Compile-time gate type check (`Bool` constant for `lojita-kerneld evalFast`)
    for g in pkg.compileTimeGates do
      let gName := parseDotName g.declName
      let gInfo ← try
          getConstInfo gName
        catch _ =>
          throwError "UNKNOWN_COMPILE_TIME_GATE: `{g.declName}` (package `{pkg.pkgId}`) not found"
      let gTy ← Meta.whnf gInfo.type
      unless gTy.isConstOf ``Bool do
        throwError "INVALID_COMPILE_TIME_GATE_TYPE: `{g.declName}` must have type `Bool` (got `{← ppExprClean gInfo.type}`)"

    -- Mandatory `OrchSafetyCert` admission gate for pluggable async orchestrator packages
    let isAsyncOrchPkg :=
      pkg.toolBindings.any (fun b => b.scopeKind == .metaOrch && b.toolName.startsWith "orch_")
    if isAsyncOrchPkg then
      if pkg.compileTimeGates.isEmpty then
        throwError "MISSING_ORCH_COMPILE_TIME_GATE: async orchestrator package `{pkg.pkgId}` must provide an `evalFast` model-check gate in `compileTimeGates`"
      let mut hasCert := false
      for d in pkg.prompt.exportedDecls do
        if ← declHasHeadType d ``LojitaSys.Orch.SafetyGate.OrchSafetyCert then
          hasCert := true
      unless hasCert do
        throwError "MISSING_ORCH_SAFETY_CERT: async orchestrator package `{pkg.pkgId}` must export a verified `OrchSafetyCert` declaration in `prompt.exportedDecls`"

    let rSlot ← reflectPromptSlot ws profileFile pkg.prompt
    let mut pkgToolDocs : List ReflectedToolDoc := []
    for tb in pkg.toolBindings do
      if let some (_, prevOwner) := seenToolOwners.find? (fun p => p.1 == tb.toolName) then
        throwError "DUPLICATE_PKG_TOOL_COLLISION: role `{ar.roleId}` mounts duplicate tool `{tb.toolName}` across `{prevOwner}` and `{pkg.pkgId}`"
      seenToolOwners := (tb.toolName, pkg.pkgId) :: seenToolOwners
      let rt ← reflectTool roleSpec tb.decl
      unless rt.toolName == tb.toolName && rt.scopeKind == tb.scopeKind do
        throwError "TOOL_BINDING_MISMATCH: package `{pkg.pkgId}` binding (`{tb.toolName}`, `{tb.scopeKind.toTag}`) disagrees with reflected `{tb.decl.declName}` (`{rt.toolName}`, `{rt.scopeKind.toTag}`)"
      allTools := allTools ++ [rt]
      pkgToolDocs := pkgToolDocs ++ [rt.toPromptDoc]

    rPkgs := rPkgs ++ [{
      pkg      := pkg
      prompt   := rSlot
      toolDocs := pkgToolDocs
    }]

  let ms ← reflectMathSys roleSpec.objectEnv.mathSys
  return {
    spec           := roleSpec
    tools          := allTools
    mathSys        := ms
    assembledRole? := some ar
    commonPrompt?  := some commonPrompt
    pkgs           := rPkgs
  }

private def reflectLegacyRole (role : RoleSpec) : MetaM ReflectedRole := do
  let mut tools : List ReflectedTool := []
  let mut seenNames : List String := []
  for tref in role.metaTools do
    let rt ← reflectTool role tref
    if seenNames.contains rt.toolName then
      throwError "DUPLICATE_TOOL_NAME: role `{role.roleId}` mounts tool `{rt.toolName}` more than once"
    seenNames := rt.toolName :: seenNames
    tools := tools ++ [rt]
  let ms ← reflectMathSys role.objectEnv.mathSys
  return {
    spec    := role
    tools   := tools
    mathSys := ms
  }

/-- Run full `MetaM` reflection and compile-time scope/footprint/`OrchSafetyCert` audits. -/
def reflectSystemProfile (loaded : LoadedProfileEnv)
    (ceilingScopes? : Option (List ToolScopeKind) := none) : IO ReflectedProfile := do
  match loaded.profile.validateStaticContracts with
  | .error e => throw (IO.userError s!"PROFILE_STATIC_CONTRACT_ERROR: {e}")
  | .ok () => pure ()
  if let some ceiling := ceilingScopes? then
    match loaded.profile.checkCeiling ceiling with
    | .error e => throw (IO.userError s!"SCOPE_ESCALATION_ERROR: {e}")
    | .ok () => pure ()
  let task ← IO.asTask (prio := .dedicated) do
    let opts : Options := ({} : Options).set `maxHeartbeats (400000 : Nat)
    let ctx : Core.Context := {
      fileName      := loaded.profileFile.toString
      fileMap       := default
      options       := opts
      maxHeartbeats := Core.getMaxHeartbeats opts
      maxRecDepth   := 4096
    }
    let metaAction : MetaM ReflectedProfile := do
      let mut rRoles : List ReflectedRole := []
      match loaded.assembledSys? with
      | some sys =>
        for rSpec in loaded.profile.roles do
          let some ar := sys.roles.find? (fun x => x.roleId == rSpec.roleId)
            | throwError "INTERNAL_MISSING_ASSEMBLED_ROLE: `{rSpec.roleId}`"
          let rr ← Core.withCurrHeartbeats (reflectAssembledRole loaded.workspace loaded.profileFile rSpec ar)
          rRoles := rRoles ++ [rr]
      | none =>
        for r in loaded.profile.roles do
          let rr ← Core.withCurrHeartbeats (reflectLegacyRole r)
          rRoles := rRoles ++ [rr]
      return {
        profile       := loaded.profile
        assembledSys? := loaded.assembledSys?
        roles         := rRoles
      }
    let (res, _) ← (metaAction.run' {} {}).toIO ctx { env := loaded.env }
    return res
  IO.ofExcept (← IO.wait task)

end LojitaAssembler.ReflectMeta
