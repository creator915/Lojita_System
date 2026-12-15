import Lean
import LojitaSys.Component.Spec
import LojitaSys.Component.Profile
import LojitaSys.Component.PkgSpec
import LojitaSys.Component.PromptMonoid
import LojitaSys.Closure.Spec
import LojitaSys.Closure.CodecImpl
import LojitaSys.Closure.Sha256
import LojitaAssembler.ReflectMeta

namespace LojitaAssembler.CodeSynth
open Lean LojitaCtx.Posix
open LojitaSys.Component.Spec LojitaSys.Component.Profile LojitaSys.Component.PkgSpec
open LojitaSys.Component.PromptMonoid
open LojitaSys.Closure.Spec LojitaSys.Closure.CodecImpl
open LojitaAssembler.ReflectMeta

/- ## 1. JSON Escaping & MCP `inputSchema` Generator -/

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- Escape a UTF-8 `String` as a valid JSON string literal (including surrounding quotes). -/
def jsonQuote (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    match c with
    | '"'  => out := out ++ "\\\""
    | '\\' => out := out ++ "\\\\"
    | '\n' => out := out ++ "\\n"
    | '\r' => out := out ++ "\\r"
    | '\t' => out := out ++ "\\t"
    | _ =>
      let n := c.toNat
      if n < 32 then
        out := out ++ "\\u00" ++ String.ofList [hexDigit (n / 16), hexDigit (n % 16)]
      else
        out := out.push c
  return out ++ "\""

def leanQuote (s : String) : String := jsonQuote s

mutual
  private partial def renderSchemaPairs (t : ReflectedType) (desc : String) : List (String × String) :=
    let descPair := if desc.isEmpty then [] else [("description", jsonQuote desc)]
    match t with
    | .str    => [("type", "\"string\"")] ++ descPair
    | .bytes  => [("type", "\"string\"")] ++ descPair
    | .nat    => [("type", "\"integer\""), ("minimum", "0")] ++ descPair
    | .uint32 => [("type", "\"integer\""), ("minimum", "0"), ("maximum", "4294967295")] ++ descPair
    | .int    => [("type", "\"integer\"")] ++ descPair
    | .bool   => [("type", "\"boolean\"")] ++ descPair
    | .opt inner => renderSchemaPairs inner desc
    | .list inner =>
      [("type", "\"array\""), ("items", renderTypeSchema inner "")] ++ descPair
    | .enum _ ctors =>
      let enumVals := "[" ++ String.intercalate "," (ctors.map (fun p => jsonQuote p.1)) ++ "]"
      [("type", "\"string\""), ("enum", enumVals)] ++ descPair
    | .struct _ fields =>
      let props := fields.map fun f =>
        jsonQuote f.fieldName ++ ":" ++ renderTypeSchema f.fieldType f.doc
      let reqs := fields.filterMap fun f => if f.isRequired then some (jsonQuote f.fieldName) else none
      let base := [("type", "\"object\""), ("properties", "{" ++ String.intercalate "," props ++ "}")]
      let withReq := if reqs.isEmpty then base else base ++ [("required", "[" ++ String.intercalate "," reqs ++ "]")]
      withReq ++ descPair

  private partial def renderTypeSchema (t : ReflectedType) (desc : String) : String :=
    let pairs := renderSchemaPairs t desc
    "{" ++ String.intercalate "," (pairs.map fun (k, v) => jsonQuote k ++ ":" ++ v) ++ "}"
end

def renderToolSchemaJson (t : ReflectedTool) : String :=
  let props := t.argsFields.map fun f =>
    jsonQuote f.fieldName ++ ":" ++ renderTypeSchema f.fieldType f.doc
  let reqs := t.argsFields.filterMap fun f => if f.isRequired then some (jsonQuote f.fieldName) else none
  let reqPart :=
    if reqs.isEmpty then ""
    else ",\"required\":[" ++ String.intercalate "," reqs ++ "]"
  let inputSchema :=
    "{\"type\":\"object\",\"properties\":{" ++ String.intercalate "," props ++ "}" ++ reqPart ++ "}"
  "{\"name\":" ++ jsonQuote t.toolName ++
  ",\"description\":" ++ jsonQuote t.doc ++
  ",\"inputSchema\":" ++ inputSchema ++ "}"

def renderRoleToolsListJson (role : ReflectedRole) : String :=
  "{\"tools\":[" ++ String.intercalate "," (role.tools.map renderToolSchemaJson) ++ "]}"

/- ## 2. Taboo-Safe Pure Lean 4 `<Role>McpMain.lean` Synthesizer -/

def sanitizeIdentSegment (s : String) : String := Id.run do
  let mut out := ""
  for c in s.toList do
    if c.isAlphanum || c == '_' then
      out := out.push c
    else
      out := out.push '_'
  if out.isEmpty then return "Role"
  match out.toList with
  | c :: _ =>
    if c.isAlpha || c == '_' then return out
    else return "R_" ++ out
  | [] => return "Role"

def assembledRoleModName (profileName roleId : String) : String :=
  s!"Assembled.{sanitizeIdentSegment profileName}.{sanitizeIdentSegment roleId}Mcp"

def assembledRoleEntryName (profileName roleId : String) : String :=
  assembledRoleModName profileName roleId ++ ".app"

private structure DecoderGenState where
  nextId    : Nat := 0
  enumFns   : Std.HashMap Name String := {}
  structFns : Std.HashMap Name String := {}
  decls     : Array String := #[]
  extraMods : Array String := #[]

private abbrev GenM := StateM DecoderGenState

private def recordTypeMod (env : Environment) (nm : Name) : GenM Unit := do
  if let some idx := env.getModuleIdxFor? nm then
    if let some md := env.header.modules[idx.toNat]? then
      let mStr := md.module.toString
      let root := md.module.getRoot.toString
      if root != "Init" && root != "Std" && root != "Lean" && root != "Mathlib" &&
         root != "Batteries" && root != "Lake" then
        modify fun st =>
          if st.extraMods.contains mStr then st
          else { st with extraMods := st.extraMods.push mStr }

private def freshGenId : GenM Nat := do
  let st ← get
  set { st with nextId := st.nextId + 1 }
  return st.nextId

mutual
  private partial def genValDecoder (env : Environment) (t : ReflectedType) : GenM String := do
    match t with
    | .str    => return "asStr"
    | .bytes  => return "asBytes"
    | .nat    => return "asNat"
    | .uint32 => return "asUInt32"
    | .int    => return "asInt"
    | .bool   => return "asBool"
    | .opt inner =>
      let innerDec ← genValDecoder env inner
      return s!"(asOpt {innerDec})"
    | .list inner =>
      let innerDec ← genValDecoder env inner
      return s!"(asList {innerDec})"
    | .enum typeName ctors =>
      recordTypeMod env typeName
      if let some fnName := (← get).enumFns[typeName]? then
        return fnName
      let idx ← freshGenId
      let fnName := s!"decodeEnum_{idx}"
      modify fun st => { st with enumFns := st.enumFns.insert typeName fnName }
      let mut branches := ""
      for (ctorShort, ctorFull) in ctors do
        let condPrefix := if branches.isEmpty then "if" else "else if"
        branches := branches ++
          s!"      {condPrefix} s == {leanQuote ctorShort} then Except.ok {ctorFull}\n"
      let decl :=
        s!"private def {fnName} (j : JVal) : Except String {typeName} :=\n" ++
        "  match asStr j with\n" ++
        "  | Except.error e => Except.error e\n" ++
        "  | Except.ok s =>\n" ++
        branches ++
        s!"      else Except.error (\"invalid enum value for {typeName.getString!}: \" ++ s)\n"
      modify fun st => { st with decls := st.decls.push decl }
      return fnName
    | .struct typeName fields =>
      recordTypeMod env typeName
      if let some fnName := (← get).structFns[typeName]? then
        return fnName
      let idx ← freshGenId
      let fnName := s!"decodeStruct_{idx}"
      modify fun st => { st with structFns := st.structFns.insert typeName fnName }
      let decl ← buildStructDecoderDecl env fnName typeName fields false
      modify fun st => { st with decls := st.decls.push decl }
      return fnName

  private partial def buildStructDecoderDecl (env : Environment) (fnName : String)
      (typeName : Name) (fields : List ReflectedField) (allowTopNull : Bool) : GenM String := do
    recordTypeMod env typeName
    let mut lines : Array String := #[]
    lines := lines.push s!"private def {fnName} (j0 : JVal) : Except String {typeName} := do"
    if allowTopNull then
      lines := lines.push "  let j := match j0 with | JVal.null => JVal.obj [] | other => other"
    else
      lines := lines.push "  let j ← asObj j0"
    let mut baseInits : Array String := #[]
    let mut defOverrides : Array (String × String) := #[]
    let mut fIdx : Nat := 0
    for f in fields do
      fIdx := fIdx + 1
      let varName := s!"_f{fIdx}"
      if f.hasDefault then
        let dec ← genValDecoder env f.fieldType
        lines := lines.push s!"  let {varName} ← match jGet j {leanQuote f.fieldName} with"
        lines := lines.push "    | Option.none => Except.ok Option.none"
        lines := lines.push "    | Option.some JVal.null => Except.ok Option.none"
        lines := lines.push s!"    | Option.some v => ({dec} v).map Option.some"
        defOverrides := defOverrides.push (f.fieldName, varName)
      else
        match f.fieldType with
        | .opt inner =>
          let innerDec ← genValDecoder env inner
          lines := lines.push s!"  let {varName} ← getOpt j {leanQuote f.fieldName} {innerDec}"
          baseInits := baseInits.push s!"{f.fieldName} := {varName}"
        | _ =>
          let dec ← genValDecoder env f.fieldType
          lines := lines.push s!"  let {varName} ← getField j {leanQuote f.fieldName} {dec}"
          baseInits := baseInits.push s!"{f.fieldName} := {varName}"
    let baseLiteral :=
      if baseInits.isEmpty then "{}"
      else "{ " ++ String.intercalate ", " baseInits.toList ++ " }"
    lines := lines.push s!"  let _r0 : {typeName} := {baseLiteral}"
    let mut curVar := "_r0"
    let mut oIdx : Nat := 0
    for (fname, optVar) in defOverrides do
      oIdx := oIdx + 1
      let nextVar := s!"_r{oIdx}"
      lines := lines.push s!"  let {nextVar} : {typeName} := match {optVar} with | Option.some v => \{ {curVar} with {fname} := v } | Option.none => {curVar}"
      curVar := nextVar
    lines := lines.push s!"  Except.ok {curVar}"
    return String.intercalate "\n" lines.toList ++ "\n"
end

private partial def buildBalancedDispatchExpr : List String → String
  | []  => "dispatchEmpty"
  | [x] => x
  | xs  =>
    let mid := xs.length / 2
    let l := buildBalancedDispatchExpr (xs.take mid)
    let r := buildBalancedDispatchExpr (xs.drop mid)
    s!"(dispatchPair {l} {r})"

private def dedupAndSortStrings (xs : List String) : List String := Id.run do
  let mut out : List String := []
  for x in xs do
    if !x.isEmpty && !out.contains x then
      out := out ++ [x]
  return out.toArray.qsort (· < ·) |>.toList

/-- Synthesize a 100% pure closed-world `<Role>_<Hash>Mcp.lean` module (`0 import Lean`, `0 import Mathlib`). -/
def synthRoleMcpMain (env : Environment) (_profileName : String) (role : ReflectedRole) :
    String × String × String := Id.run do
  let serverName := s!"lojita-{role.spec.roleId}"

  let action : GenM (List (Nat × ReflectedTool × String)) := do
    let mut out : List (Nat × ReflectedTool × String) := []
    let mut idx : Nat := 0
    for t in role.tools do
      let decFnName := s!"decodeToolArgs_{idx}"
      let decl ← buildStructDecoderDecl env decFnName t.argsType t.argsFields true
      modify fun st => { st with decls := st.decls.push decl }
      out := out ++ [(idx, t, decFnName)]
      idx := idx + 1
    return out

  let (toolDecs, st) := action.run {}

  let baseImports : List String := [
    "LojitaCtx.Posix.Types",
    "LojitaCtx.Posix.Program",
    "LojitaCtx.Posix.PolyOp",
    "LojitaCtx.Oracle.Spec",
    "LojitaCtx.Oracle.PosixFunctor",
    "LojitaSys.Component.Spec",
    "LojitaSys.Chassis.JsonRpc",
    "LojitaSys.Chassis.McpLoop"
  ]
  let toolImports := role.tools.map (·.declRef.moduleName)
  let allImports := dedupAndSortStrings (baseImports ++ toolImports ++ st.extraMods.toList)

  let mut bodySections : Array String := #[]
  let mut schemaNames : List String := []
  let mut sIdx : Nat := 0
  for t in role.tools do
    let sn := s!"toolSchema_{sIdx}"
    schemaNames := schemaNames ++ [sn]
    bodySections := bodySections.push s!"private def {sn} : String :=\n  {leanQuote (renderToolSchemaJson t)}\n"
    sIdx := sIdx + 1

  let schemaListLit := "[" ++ String.intercalate ", " schemaNames ++ "]"
  let toolsPrefix := leanQuote "{\"tools\":["
  let toolsSuffix := leanQuote "]}"
  bodySections := bodySections.push
    s!"private def toolsSchemaJson : Bytes :=\n  utf8Bytes ({toolsPrefix} ++ String.intercalate \",\" {schemaListLit} ++ {toolsSuffix})\n"

  for d in st.decls do
    bodySections := bodySections.push d

  let mut leafNames : List String := []
  for (idx, t, decFnName) in toolDecs do
    let leafName := s!"toolLeaf_{idx}"
    leafNames := leafNames ++ [leafName]
    let dispatchCtor := match t.kind with
      | .native .. => "dispatchNative"
      | .extCli .. => "dispatchExternalCli"
    bodySections := bodySections.push
      s!"private def {leafName} :=\n  {dispatchCtor} {t.declRef.declName} {decFnName}\n"

  let treeExpr := buildBalancedDispatchExpr leafNames
  bodySections := bodySections.push s!"private def rootDispatcher :=\n  {treeExpr}\n"
  bodySections := bodySections.push
    s!"def app :=\n  runAssembledMcpServer {leanQuote serverName} toolsSchemaJson rootDispatcher\n"

  let importsBlock := String.intercalate "\n" (allImports.map fun m => s!"import {m}")
  let bodyBlock := String.intercalate "\n" bodySections.toList
  let contentTag := (LojitaSys.Closure.Sha256.sha256Str (importsBlock ++ "\n" ++ bodyBlock)).take 16
  let modName := s!"Assembled.{sanitizeIdentSegment role.spec.roleId}_{contentTag}Mcp"
  let entryName := modName ++ ".app"

  let fullSrc := String.intercalate "\n" [
    importsBlock,
    s!"\nnamespace {modName}",
    "open LojitaCtx.Posix LojitaCtx.Oracle LojitaSys.Component.Spec LojitaSys.Chassis.JsonRpc LojitaSys.Chassis.McpLoop\n",
    bodyBlock,
    s!"end {modName}\n"
  ]

  return (modName, entryName, fullSrc)

/- ## 3. Downstream Sink `PromptSlot` Projection & Manifest Synthesis -/

private def renderSlotDoc (rSlot : ReflectedPromptSlot)
    (exampleSrcMap : Std.HashMap String String) : PromptDoc :=
  let prosePart := if rSlot.resolvedProse.isEmpty then [] else [rSlot.resolvedProse]
  let expPart :=
    if rSlot.exportedDocs.isEmpty then []
    else ["### Auto-Reflected Lean 4 Signatures"] ++ rSlot.exportedDocs.map renderReflectedDecl
  let exPart := rSlot.examples.filterMap fun ex =>
    let modeTag := match ex.expectMode with | .prove => "prove" | .refute => "refute : False"
    match exampleSrcMap[ex.leanFile]? with
    | some src =>
      some (s!"### Kernel-Verified Example (`{modeTag}`): {ex.title} (`{ex.leanFile}`)\n```lean\n{src.trimAscii.toString}\n```")
    | none => none
  let parts := prosePart ++ expPart ++ exPart
  if parts.isEmpty then empty
  else singleton rSlot.slot.heading (String.intercalate "\n\n" parts)

private def renderEndpointSummary (pkg : CompPkg) : List String :=
  match pkg with
  | .pure _ => []
  | .ext e =>
    let epLine := match e.endpoint with
      | .unixDaemon envK relSock genH =>
        s!"- External daemon endpoint: `{relSock}` (`${envK}`" ++
        (if genH.isEmpty then ")" else s!", generation `{genH}`)")
      | .pinnedBin binP _ =>
        s!"- External pinned binary endpoint: `{binP}`"
    let mdlLine := "- Formal Lean 4 model declarations: `" ++
      String.intercalate "`, `" (e.modelDecls.map (·.declName)) ++ "`"
    [epLine, mdlLine]

private def renderReflectedPkgDocs (rp : ReflectedPkg)
    (exampleSrcMap : Std.HashMap String String) : List PromptDoc :=
  let epLines := renderEndpointSummary rp.pkg
  let slotDoc := renderSlotDoc rp.prompt exampleSrcMap
  let enrichedSlot :=
    if epLines.isEmpty then slotDoc
    else
      let epBlock := String.intercalate "\n" epLines
      match slotDoc.fragments with
      | [] => singleton rp.prompt.slot.heading epBlock
      | f :: fs => ⟨{ f with body := epBlock ++ (if f.body.isEmpty then "" else "\n\n" ++ f.body) } :: fs⟩
  let toolSecs := rp.toolDocs.map renderToolSection
  (if enrichedSlot.fragments.isEmpty then [] else [enrichedSlot]) ++ toolSecs

/-- Deterministically project `(SYSTEM_PROMPT.md, SKILL.md)` at the downstream Sink from
    reflected `PromptSlot`s, live `DeclRef` signatures, and `lojita-kerneld`-sealed examples. -/
def synthRolePrompts (prof : ReflectedProfile) (role : ReflectedRole)
    (exampleSrcMap : Std.HashMap String String := {}) : String × String :=
  match role.assembledRole?, role.commonPrompt? with
  | some ar, some commonSlot =>
    let isCodex := ar.defaultBackend == "codex"
    let scopeTags := String.intercalate "`, `" (ar.ceilingScopes.map ToolScopeKind.toTag)
    let childNote :=
      if ar.allowedChildRoles.isEmpty then ""
      else "\n- Delegable child role IDs: `" ++ String.intercalate "`, `" ar.allowedChildRoles ++ "`."
    let roleHeader := singleton
      ("Role Boundary (`" ++ ar.roleId ++ "`)")
      ("- Authorized scopes: `" ++ scopeTags ++ "`." ++ childNote ++ "\n" ++
       "- Read-only view: `$LOJITA_NODE_DIR/spec/` and workspace ambient libraries (`LojitaCtx/`, `Ownership/`, `LojitaKernel/`, `LojitaSys/`).\n" ++
       "- Mutable object-layer output: `$LOJITA_NODE_DIR/src/`.")
    let pkgDocs := role.pkgs.foldl (fun acc rp => acc ++ renderReflectedPkgDocs rp exampleSrcMap) []
    let sysDoc := concat (
      [ renderSlotDoc commonSlot exampleSrcMap
      , roleHeader
      , renderMathSysSection role.mathSys.toPromptDoc ] ++
      pkgDocs ++
      [ renderReceiptSection ar.roleId ]
    )
    let toolDocs := role.tools.map ReflectedTool.toPromptDoc
    let skillBody := String.intercalate "\n" ([
      "System: `" ++ prof.profile.profileName ++ "` | Role: `" ++ ar.roleId ++
      "` | World: `" ++ role.mathSys.pkg.sysId ++ "` | Mounted tools (" ++ toString toolDocs.length ++ "):",
      ""
    ] ++ toolDocs.map (renderSkillToolLine isCodex))
    let skillDoc := singleton ("Mounted MCP Quick Reference (`" ++ ar.roleId ++ "`)") skillBody
    (sysDoc.renderMd, skillDoc.renderMd)
  | _, _ =>
    assembleRolePrompts
      prof.profile
      role.spec
      role.mathSys.toPromptDoc
      (role.tools.map ReflectedTool.toPromptDoc)

def synthClosureManifest (drvKey : String) (prof : SystemProfile) : ClosureManifest × Bytes × Bytes :=
  let cm : ClosureManifest := {
    drvKey          := drvKey.toUTF8.data.toList
    profileName     := prof.profileName.toUTF8.data.toList
    rootRole        := prof.rootRole.toUTF8.data.toList
    defaultLeafRole := prof.defaultLeafRole.toUTF8.data.toList
    roleIds         := prof.roles.map (fun r => r.roleId.toUTF8.data.toList)
    maxConcurrency  := prof.maxConcurrency
  }
  (cm, encodeClosureManifest cm, formatClosureManifestKv cm)

def synthRoleManifest (role : RoleSpec) : RoleManifest × Bytes × Bytes :=
  let rm := role.toRoleManifest
  (rm, encodeRoleManifest rm, formatRoleManifestKv rm)

def synthActivationConf (prof : SystemProfile) : Bytes :=
  encodeActivationConf prof.toActivationConfTable

end LojitaAssembler.CodeSynth
