import LojitaSys.Component.Spec
import LojitaSys.Component.Profile

namespace LojitaSys.Component.PromptMonoid
open LojitaSys.Component.Spec LojitaSys.Component.Profile

/-- Single immutable section of a deterministically assembled downstream sink prompt document. -/
structure PromptFragment where
  heading : String
  body    : String
  deriving Repr, DecidableEq, Inhabited

/-- Compositional prompt document at the downstream Sink (`empty` / `append` monoid). -/
structure PromptDoc where
  fragments : List PromptFragment
  deriving Repr, DecidableEq, Inhabited

def empty : PromptDoc := ⟨[]⟩

def singleton (heading body : String) : PromptDoc :=
  ⟨[{ heading := heading, body := body }]⟩

def append (a b : PromptDoc) : PromptDoc :=
  ⟨a.fragments ++ b.fragments⟩

def concat : List PromptDoc → PromptDoc
  | []      => empty
  | d :: ds => append d (concat ds)

theorem empty_append (d : PromptDoc) : append empty d = d := by
  cases d; rfl

theorem append_empty (d : PromptDoc) : append d empty = d := by
  cases d with
  | mk fs => dsimp only [append, empty]; rw [List.append_nil]

theorem append_assoc (a b c : PromptDoc) :
    append (append a b) c = append a (append b c) := by
  cases a; cases b; cases c
  dsimp only [append]; rw [List.append_assoc]

theorem concat_nil : concat [] = empty := rfl

theorem concat_cons (d : PromptDoc) (ds : List PromptDoc) :
    concat (d :: ds) = append d (concat ds) := rfl

theorem concat_append (xs ys : List PromptDoc) :
    concat (xs ++ ys) = append (concat xs) (concat ys) := by
  induction xs with
  | nil => rw [List.nil_append, concat_nil, empty_append]
  | cons d ds ih => rw [List.cons_append, concat_cons, concat_cons, ih, append_assoc]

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

def renderReflectedDecl (d : ReflectedDeclDoc) : String :=
  let docLine := if d.doc.isEmpty then "" else "\n  " ++ d.doc
  "- `" ++ d.declName ++ " : " ++ d.typeSig ++ "`" ++ docLine

/-- Render a mounted `MathSysPkg` world specification via pure reflection (zero string guessing). -/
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
    else ["", "### Auto-Reflected World Declarations"] ++ m.highlighted.map renderReflectedDecl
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

/-- Render a mounted tool's exact reflected documentation and parameter table. -/
def renderToolSection (t : ReflectedToolDoc) : PromptDoc :=
  let kindNote := if t.isExternal then "external pinned CLI (`ExtPkg`)" else "native frozen-IO (`PurePkg`)"
  let header :=
    "Kind: " ++ kindNote ++ " | Scope: `" ++ t.scopeKind.toTag ++ "`" ++
    (if t.doc.isEmpty then "" else "\n\n" ++ t.doc)
  let table :=
    if t.fields.isEmpty then "\n\n_Takes no parameters._"
    else
      "\n\n| Parameter | JSON Type | Required | Description |\n" ++
      "| :--- | :--- | :---: | :--- |\n" ++
      String.intercalate "\n" (t.fields.map renderFieldRow)
  singleton ("Tool: `" ++ t.toolName ++ "`") (header ++ table)

/-- Standardized deterministic completion receipt section (zero unmounted-tool guessing). -/
def renderReceiptSection (roleId : String) : PromptDoc :=
  let body := String.intercalate "\n" [
    "After verifying your final deliverable with `lojita-kerneld` (`ROLE=solve` or `ROLE=refute`), conclude your final message with:",
    "```text",
    "LOJITA_RESULT_BEGIN",
    "STATUS=OK",
    "ROLE=solve",
    "NODE_ROLE=" ++ roleId,
    "FILE=src/Solution.lean",
    "WITNESS=<FullyQualifiedDeclName>",
    "LOJITA_RESULT_END",
    "```"
  ]
  singleton "Completion Receipt Contract" body

def renderSkillToolLine (isCodex : Bool) (t : ReflectedToolDoc) : String :=
  let reqFields := t.fields.filterMap fun f => if f.required then some f.fieldName else none
  let optFields := t.fields.filterMap fun f => if !f.required then some (f.fieldName ++ "?") else none
  let sig := String.intercalate ", " (reqFields ++ optFields)
  let namePrefix := if isCodex then "tools.mcp__lojita_sys__" else ""
  "- `" ++ namePrefix ++ t.toolName ++ "({ " ++ sig ++ " })`"

/-- Bridge projector for legacy `SystemProfile` roles (zero string-contains tool guessing, zero `Demo.*` wall). -/
def assembleRolePrompts (prof : SystemProfile) (role : RoleSpec)
    (mathDoc : ReflectedMathSysDoc) (toolDocs : List ReflectedToolDoc) :
    String × String :=
  let isCodex := role.defaultBackend == "codex"
  let scopeTags := String.intercalate "`, `" (role.allowedScopeKinds.map ToolScopeKind.toTag)
  let scopeHeader := singleton
    ("Role Boundary (`" ++ role.roleId ++ "`)")
    ("- Authorized scopes: `" ++ scopeTags ++ "`.\n" ++
     "- Read-only view: `$LOJITA_NODE_DIR/spec/` and workspace ambient libraries (`LojitaCtx/`, `Ownership/`, `LojitaKernel/`, `LojitaSys/`).\n" ++
     "- Mutable object-layer output: `$LOJITA_NODE_DIR/src/`.")
  let systemDoc := concat (
    [ scopeHeader, renderMathSysSection mathDoc ] ++
    toolDocs.map renderToolSection ++
    [ renderReceiptSection role.roleId ]
  )
  let skillBody := String.intercalate "\n" ([
    "System: `" ++ prof.profileName ++ "` | Role: `" ++ role.roleId ++ "` | World: `" ++ mathDoc.pkg.sysId ++ "` | Mounted tools (" ++ toString toolDocs.length ++ "):",
    ""
  ] ++ toolDocs.map (renderSkillToolLine isCodex))
  let skillDoc := singleton ("Mounted MCP Quick Reference (`" ++ role.roleId ++ "`)") skillBody
  (systemDoc.renderMd, skillDoc.renderMd)

end LojitaSys.Component.PromptMonoid
