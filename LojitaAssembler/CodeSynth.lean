import Lean
import LojitaSys.Component.Spec
import LojitaSys.Component.Profile
import LojitaSys.Component.PromptMonoid
import LojitaSys.Closure.Spec
import LojitaSys.Closure.CodecImpl
import LojitaSys.Closure.Sha256
import LojitaAssembler.ReflectMeta

namespace LojitaAssembler.CodeSynth
open Lean LojitaCtx.Posix
open LojitaSys.Component.Spec LojitaSys.Component.Profile LojitaSys.Component.PromptMonoid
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

/-- Escape a UTF-8 `String` as a valid Lean 4 string literal (including surrounding quotes). -/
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

/-- Render a single tool's MCP descriptor JSON object (`{name, description, inputSchema}`). -/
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

/-- Render the complete MCP `tools/list` response JSON for a role (containing ONLY mounted tools). -/
def renderRoleToolsListJson (role : ReflectedRole) : String :=
  "{\"tools\":[" ++ String.intercalate "," (role.tools.map renderToolSchemaJson) ++ "]}"

/- ## 2. Taboo-Safe Pure Lean 4 `<Role>McpMain.lean` Synthesizer -/

/-- Sanitize an arbitrary identifier string into a valid Lean CamelCase/ASCII namespace segment. -/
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

/-- Canonical module name for an assembled role MCP binary (`Assembled.<Profile>.<Role>Mcp`). -/
def assembledRoleModName (profileName roleId : String) : String :=
  s!"Assembled.{sanitizeIdentSegment profileName}.{sanitizeIdentSegment roleId}Mcp"

/-- Canonical entry point QName (`Assembled.<Profile>.<Role>Mcp.app`). -/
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

/-- Synthesize a 100% pure closed-world `<Role>_<Hash>Mcp.lean` module (`0 import Lean`, `0 import Mathlib`)
    ready for `lojita-kerneld` `checkModule` + `buildExe` (`canSlimLink` ~7 MB static ELF).
    Content-addressed by `(imports + schemas + decoders + dispatch)` (profile-independent) so identical
    role toolsets across profiles share a single compiled & sealed ELF binary in TreeCAS. -/
def synthRoleMcpMain (env : Environment) (_profileName : String) (role : ReflectedRole) :
    String × String × String := Id.run do
  let serverName := s!"lojita-{role.spec.roleId}"

  -- Generate decoders for every tool's Args structure and nested structs/enums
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

  -- Explicit direct import closure (deduplicated, sorted, 0 Lean.*, 0 Mathlib.*)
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

  -- Per-tool MCP schema fragments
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

  -- All generated enum, nested struct, and top-level Args decoders
  for d in st.decls do
    bodySections := bodySections.push d

  -- Per-tool dispatch leaves
  let mut leafNames : List String := []
  for (idx, t, decFnName) in toolDecs do
    let leafName := s!"toolLeaf_{idx}"
    leafNames := leafNames ++ [leafName]
    let dispatchCtor := match t.kind with
      | .native .. => "dispatchNative"
      | .extCli .. => "dispatchExternalCli"
    bodySections := bodySections.push
      s!"private def {leafName} :=\n  {dispatchCtor} {t.declRef.declName} {decFnName}\n"

  -- Balanced binary tree dispatcher (`depth = ceil(log2 N) <= 6`)
  let treeExpr := buildBalancedDispatchExpr leafNames
  bodySections := bodySections.push s!"private def rootDispatcher :=\n  {treeExpr}\n"

  -- Single-line PosixMachine CoreCaps _ UInt32 entry point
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

/- ## 3. Prompt Monoid & Closure/Role Manifest Synthesis -/

/-- Deterministically synthesize `(SYSTEM_PROMPT.md, SKILL.md)` for a reflected role via `PromptMonoid`. -/
def synthRolePrompts (prof : ReflectedProfile) (role : ReflectedRole) : String × String :=
  assembleRolePrompts
    prof.profile
    role.spec
    role.mathSys.toPromptDoc
    (role.tools.map ReflectedTool.toPromptDoc)

/-- Build and encode `closure.manifest` (binary `CodecImpl` + human-readable KV). -/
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

/-- Build and encode `role.manifest` (binary `CodecImpl` + human-readable KV). -/
def synthRoleManifest (role : RoleSpec) : RoleManifest × Bytes × Bytes :=
  let rm := role.toRoleManifest
  (rm, encodeRoleManifest rm, formatRoleManifestKv rm)

/-- Build and encode `activation.conf` matching `Ownership.PosixFunctor.parseActivationConfig`. -/
def synthActivationConf (prof : SystemProfile) : Bytes :=
  encodeActivationConf prof.toActivationConfTable

end LojitaAssembler.CodeSynth
