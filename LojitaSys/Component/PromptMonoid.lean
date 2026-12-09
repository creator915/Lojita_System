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
  r.objectEnv.deliverableHasMain ||
  r.objectEnv.mathSys.allowedObjImports.any (fun p =>
    strStartsWith "LojitaCtx.Posix" p || strStartsWith "Ownership" p)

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

/-- Section 1: Core `ColoredPolycategory` calculus and `lojita-kerneld` module envelope rules. -/
def renderCoreSection (r : RoleSpec) : PromptDoc :=
  let baseRules := String.intercalate "\n" [
    "- Canonical categorical foundation: `LojitaCtx.ColoredPolycategory` (`Core`, `Functor`, `Equipment`: `Boundary`, `Hyperedge`, `ColorTree`, `ColoredPolycategory.lift`, `ColorMap`, `ColorFunctor`, `Proarrow`, `ProChain`, `evalChain`, `VirtualCell`).",
    "- Strict module envelope: every `.lean` module must begin with `import ...` immediately followed by `namespace <ModName>` and end with `end <ModName>` (no doc comment before `namespace`, no `/-! ... -/` module docs).",
    "- Closed-world purity: zero `import Lean`, zero `sorry`/`admit`/`partial`/`unsafe`/`noncomputable`/`IO.*`, inline `deriving Repr, DecidableEq, Inhabited` only, no `by decide` on `String`/`Bytes`/`Array`."
  ]
  let posixExtra :=
    if roleNeedsPosixNotes r then
      "\n- Frozen POSIX & Ownership discipline: express all IO as total `FreeSys CoreCaps` / `PosixMachine CoreCaps` or `Ownership.Prog` / `LoopServer` terms; never invoke bash/shell."
    else ""
  singleton "Core Calculus & Verification Discipline" (baseRules ++ posixExtra)

/-- Section 2: Explicit lexical scope boundaries for role `r` (never names unmounted tools). -/
def renderScopeSection (r : RoleSpec) : PromptDoc :=
  let scopeList := String.intercalate ", " (r.allowedScopeKinds.map ToolScopeKind.toTag)
  let childLine :=
    if r.allowedChildRoles.isEmpty then
      "- Delegation policy: leaf role (no child node delegation permitted)."
    else
      "- Allowed child roles: `" ++ String.intercalate "`, `" r.allowedChildRoles ++ "`."
  let objLine :=
    if r.objectEnv.objServiceSpecs.isEmpty then
      "- Object-layer deliverables: pure closed-world Lean 4 modules under `src/`."
    else
      "- Object-layer service interfaces visible for `import`: `" ++
      String.intercalate "`, `" r.objectEnv.objServiceSpecs ++ "`."
  let body := String.intercalate "\n" [
    "- Active role: `" ++ r.roleId ++ "`.",
    "- Permitted tool scope ceiling: `" ++ scopeList ++ "`.",
    "- Source editing boundary: mutate files strictly under `$LOJITA_NODE_DIR/src/`; treat `spec/` and ambient libraries as read-only.",
    childLine,
    objLine
  ]
  singleton "Role Scope & Isolation Boundaries" body

private def renderHighlightedDecl (d : ReflectedDeclDoc) : String :=
  let docLine := if d.doc.isEmpty then "" else "\n  " ++ d.doc
  "- `" ++ d.declName ++ " : " ++ d.typeSig ++ "`" ++ docLine

/-- Section 3: Mounted `MathSysPkg` world specification, proof/refutation obligations, and highlighted types. -/
def renderMathSysSection (m : ReflectedMathSysDoc) : PromptDoc :=
  let headerLines := [
    "- Mathematical system ID: `" ++ m.pkg.sysId ++ "`.",
    "- Canonical `MathSystem` declaration: `" ++ m.pkg.mathSystemDecl.declName ++ "` (module `" ++ m.pkg.mathSystemDecl.moduleName ++ "`).",
    "- Allowed object-layer import prefixes: `" ++ String.intercalate "`, `" m.pkg.allowedObjImports ++ "`.",
    "- World prelude dependencies: `" ++ String.intercalate "`, `" m.pkg.worldPreludeFiles ++ "`."
  ]
  let docPart := if m.doc.isEmpty then [] else ["", m.doc]
  let tyPart :=
    (if m.stmtTypePretty.isEmpty then [] else ["- `Stmt`: `" ++ m.stmtTypePretty ++ "`"]) ++
    (if m.pointsTypePretty.isEmpty then [] else ["- `Points` (`Prove`): `" ++ m.pointsTypePretty ++ "` (and `Refute s := Points s -> False`)."])
  let hlPart :=
    if m.highlighted.isEmpty then []
    else ["", "### Highlighted World Declarations"] ++ m.highlighted.map renderHighlightedDecl
  singleton ("Mounted Mathematical System: `" ++ m.pkg.sysId ++ "`")
    (String.intercalate "\n" (headerLines ++ docPart ++ tyPart ++ hlPart))

private def renderFieldRow (f : ReflectedFieldDoc) : String :=
  let reqTxt :=
    if f.required then "yes"
    else match f.defaultVal with
      | some dv => "no (default `" ++ dv ++ "`)"
      | none    => "no"
  let desc := if f.doc.isEmpty then "-" else f.doc
  "| `" ++ f.fieldName ++ "` | `" ++ f.jsonType ++ "` | " ++ reqTxt ++ " | " ++ desc ++ " |"

/-- Section 4 (per mounted tool): Exact reflected tool documentation and parameter table. -/
def renderToolSection (t : ReflectedToolDoc) : PromptDoc :=
  let kindNote := if t.isExternal then "external pinned CLI" else "native frozen-IO"
  let header :=
    "Scope: `" ++ t.scopeKind.toTag ++ "` (" ++ kindNote ++ ")" ++
    (if t.doc.isEmpty then "" else "\n\n" ++ t.doc)
  let table :=
    if t.fields.isEmpty then "\n\n_Takes no parameters._"
    else
      "\n\n| Parameter | JSON Type | Required | Description |\n" ++
      "| :--- | :--- | :---: | :--- |\n" ++
      String.intercalate "\n" (t.fields.map renderFieldRow)
  singleton ("Tool: `" ++ t.toolName ++ "`") (header ++ table)

/-- Section 5: Standardized structured receipt protocol emitted upon task completion. -/
def renderReceiptSection (r : RoleSpec) : PromptDoc :=
  let body := String.intercalate "\n" [
    "When finished, emit a structured completion receipt block:",
    "```text",
    "LOJITA_RESULT_BEGIN",
    "STATUS=OK",
    "ROLE=solve",
    "NODE_ROLE=" ++ r.roleId,
    "FILE=src/Solution.lean",
    "WITNESS=<FullyQualifiedDeclName>",
    "LOJITA_RESULT_END",
    "```",
    "For refutation tasks, set `ROLE=refute` and point `WITNESS` to the verified `Refute` theorem."
  ]
  singleton "Structured Completion Receipt" body

/-- Deterministically assemble `(systemPromptMd, skillMd)` for a role with zero drift
    and zero mention of unmounted tools. -/
def assembleRolePrompts (prof : SystemProfile) (role : RoleSpec)
    (mathDoc : ReflectedMathSysDoc) (toolDocs : List ReflectedToolDoc) :
    String × String :=
  let customDocs :=
    if prof.customGlobalPrompt.isEmpty then []
    else [singleton "Profile Architectural Notes" prof.customGlobalPrompt]
  let toolSections := toolDocs.map renderToolSection
  let systemDoc := concat (
    [ renderCoreSection role
    , renderScopeSection role
    , renderMathSysSection mathDoc ] ++
    toolSections ++
    [ renderReceiptSection role ] ++
    customDocs
  )
  let skillHeader := singleton
    ("Role Skill Reference: `" ++ role.roleId ++ "`")
    ("Profile: `" ++ prof.profileName ++ "` | MathSystem: `" ++ mathDoc.pkg.sysId ++ "` | Mounted tools: " ++ toString toolDocs.length)
  let skillDoc := concat (skillHeader :: toolSections)
  (systemDoc.renderMd, skillDoc.renderMd)

end LojitaSys.Component.PromptMonoid
