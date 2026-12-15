import Lean
import LojitaCtx.Ambient
import LojitaCtx.CharClass
import LojitaDaemonNext.KernelLimitsNext

namespace LojitaDaemonNext.Kernel
open Lean Lojita.Kernel Parser

structure QName where
  segments : List String
  deriving BEq, Hashable, Inhabited, Repr

def QName.toLeanName (q : QName) : Name :=
  q.segments.foldl Name.str .anonymous

def QName.ofName (n : Name) : QName :=
  ⟨n.components.map fun
    | .str _ s => s
    | .num _ i => toString i
    | .anonymous => ""⟩

def QName.dotName (q : QName) : String := q.toLeanName.toString

instance : ToString QName := ⟨QName.dotName⟩

/-- Reserved root namespaces: host/compiler internals plus prelude primitive roots. -/
def reservedPrefixes : List String := [
  "Lojita", "Lean", "Lake", "System", "Std", "IO", "Test",
  "Verification", "Main", "UI", "Unsafe", "TrustMe",
  "Nat", "String", "Char", "Bool", "Int", "UInt8", "UInt16", "UInt32", "UInt64",
  "USize", "BitVec", "Array", "ByteArray", "List", "Option", "Prod", "Sum", "Quot", "Eq"
]

private def validPart (s : String) : Bool :=
  !s.isEmpty && s != "TrustMe" && s != "Unsafe" && s != "_root_" &&
    s.toList.all fun c => !LojitaCtx.CharClass.space c && c.toNat >= 32 && !['.', '/', '\\'].contains c

def ordinaryPath (q : QName) : Bool :=
  match q.segments with
  | [] => false
  | h :: t => !reservedPrefixes.contains h && h != "Init" &&
    !LojitaCtx.Ambient.isReservedContextRoot h &&
    (h :: t).all validPart

def allowedImport (q : QName) : Bool :=
  (LojitaCtx.Ambient.isContextImport q.segments && q.segments.all validPart) ||
  ordinaryPath q

structure SyntaxViolation where
  isPurity : Bool := true
  code     : String
  offset   : Nat
  line     : Nat := 0
  detail   : String
  deriving Repr, Inhabited

instance : ToString SyntaxViolation where
  toString v :=
    let fault : KernelFault := {
      kind   := if v.isPurity then .purityRejected else .elabError
      stage  := "parse"
      line   := v.line
      offset := v.offset
      detail := s!"{v.code}: {v.detail}"
    }
    toString fault

private def violation (fm : FileMap) (code : String) (stx : Syntax) (detail : String)
    (isPurity : Bool := true) : SyntaxViolation :=
  let pos := stx.getPos?.getD 0
  ⟨isPurity, code, pos.byteIdx, (fm.toPosition pos).line, detail⟩

inductive UnitKind where
  | inductiveDecl | structureDecl | defDecl | abbrevDecl | theoremDecl | mutualDecl | axiomDecl | cbvAttrDecl
  deriving BEq, Hashable, Repr, Inhabited

structure SynUnit where
  uname        : QName
  definedNames : List QName
  kind         : UnitKind
  rawSource    : String
  deriving BEq, Hashable, Repr, Inhabited

structure ImportSpec where
  imod : QName
  deriving BEq, Hashable, Repr, Inhabited

structure LeanMod where
  modName : QName
  imports : List ImportSpec
  opens   : List String
  units   : List SynUnit
  deriving BEq, Hashable, Repr, Inhabited

/-- Build toolchain path resolved at compile time (never shells out). -/
def toolchainRoot : System.FilePath := ⟨by_elab return toExpr (← getBuildDir).toString⟩

private initialize importLock : Std.Mutex Unit ← Std.Mutex.new ()

def withImportLock {α : Type} (action : IO α) : IO α :=
  importLock.atomically do action

private initialize grammarCache : Std.Mutex (Option Environment) ← Std.Mutex.new none

private initialize ambientGrammarResolver : IO.Ref (Option (Array Name → IO (Option Environment))) ← IO.mkRef none

/-- Register a resident ambient-grammar resolver so `parseLeanMod` can parse ambient custom notations
    and macros using the cached `Environment` of the module's declared ambient imports. -/
def setAmbientGrammarResolver (f : Array Name → IO (Option Environment)) : IO Unit :=
  ambientGrammarResolver.set (some f)

private def grammar : IO Environment := grammarCache.atomically do
  if let some env ← get then return env
  initKernelLimits
  let env ← withImportLock do
    let original ← searchPathRef.get
    try
      searchPathRef.set (← getBuiltinSearchPath toolchainRoot)
      unsafe enableInitializersExecution
      importModules #[{ module := `Init }] {} (loadExts := true)
    finally
      searchPathRef.set original
  set (some env)
  return env

private def syntaxError (original : FileMap) (log : MessageLog) : IO SyntaxViolation := do
  let msg := log.toList.head!
  let pos := original.ofPosition msg.pos
  return ⟨false, "parseError", pos.byteIdx, msg.pos.line, ← msg.toString⟩

/-! ### Explicit-Stack Iterative AST Walkers (Zero C++ Call-Stack Recursion) -/

private inductive SpanFrame where
  | enter (s : Syntax)
  | assemble (info : SourceInfo) (kind : SyntaxNodeKind) (arity : Nat)
  deriving Inhabited

/-- Iterative post-order span rewriter for CRLF sources (safe at arbitrary AST depth). -/
def restoreOriginalSpans (normalized original : FileMap) (root : Syntax) : Syntax := Id.run do
  let pos := fun p => original.ofPosition (normalized.toPosition p)
  let sub := fun (v : Substring.Raw) => {
    v with str := original.source, startPos := pos v.startPos, stopPos := pos v.stopPos
  }
  let mapInfo := fun
    | .original l p t e => SourceInfo.original (sub l) (pos p) (sub t) (pos e)
    | .synthetic p e c  => .synthetic (pos p) (pos e) c
    | .none             => .none
  let mut work : Array SpanFrame := #[.enter root]
  let mut out  : Array Syntax := #[]
  while !work.isEmpty do
    let frame := work.back!
    work := work.pop
    match frame with
    | .enter .missing =>
      out := out.push .missing
    | .enter (.ident i raw n pre) =>
      out := out.push (.ident (mapInfo i) (sub raw) n pre)
    | .enter (.atom i a) =>
      out := out.push (.atom (mapInfo i) a)
    | .enter (.node i k args) =>
      work := work.push (.assemble (mapInfo i) k args.size)
      let mut idx := args.size
      while idx > 0 do
        idx := idx - 1
        work := work.push (.enter args[idx]!)
    | .assemble info kind arity =>
      let start := out.size - arity
      let children := out.extract start out.size
      out := (out.shrink start).push (.node info kind children)
  return out[0]?.getD .missing

/-- Iterative left-to-right leaf collector ($O(|AST|)$ time, zero recursion). -/
def leavesIter (roots : Array Syntax) : Array Syntax := Id.run do
  let mut stack : Array Syntax := #[]
  let mut i := roots.size
  while i > 0 do
    i := i - 1
    stack := stack.push roots[i]!
  let mut out : Array Syntax := #[]
  while !stack.isEmpty do
    let s := stack.back!
    stack := stack.pop
    if s.isIdent || s matches .atom .. then
      out := out.push s
    else
      let args := s.getArgs
      let mut j := args.size
      while j > 0 do
        j := j - 1
        stack := stack.push args[j]!
  return out

/-- Iterative left-to-right identifier collector ($O(|AST|)$ time, zero recursion). -/
def identifiersIter (root : Syntax) : List Name := Id.run do
  let mut stack : Array Syntax := #[root]
  let mut out : Array Name := #[]
  while !stack.isEmpty do
    let s := stack.back!
    stack := stack.pop
    if s.isIdent then
      out := out.push s.getId
    else
      let args := s.getArgs
      let mut j := args.size
      while j > 0 do
        j := j - 1
        stack := stack.push args[j]!
  return out.toList

private def kindOf (d : Syntax) : Option UnitKind :=
  match d.getKind with
  | ``Command.inductive                      => some .inductiveDecl
  | ``Command.structure                      => some .structureDecl
  | ``Command.definition                     => some .defDecl
  | ``Command.abbrev                         => some .abbrevDecl
  | ``Command.theorem | ``Command.example    => some .theoremDecl
  | ``Command.axiom                          => some .axiomDecl
  | _                                        => none

/-! ### Minimal Surface Security & Purity Gate (Zero Performance Heuristic Bans) -/

/-- Elaboration-time meta / host-escape / trust-bypass tokens blocked before elaboration runs.
    Note: Performance limits are enforced purely by OS isolation (`cgroup v2`) + standard Lean
    budgets — NO artificial AST depth, match-arm, constructor-count, or container-literal caps. -/
private def metaTokens : List String := [
  "#eval", "#check", "#print", "#reduce", "#synth", "run_cmd",
  "elab", "elab_rules", "macro", "macro_rules", "syntax", "notation", "infix", "infixl",
  "infixr", "prefix", "postfix", "local", "attribute", "set_option", "run_tac", "by_elab",
  "eval%", "meta", "native_decide", "decreasing_by_elab",
  "unlock_limits", "cbv_simproc", "builtin_cbv_simproc", "cbv_simproc_decl", "builtin_cbv_simproc_decl"
]

private def nativeAttrs : List String := [
  "extern", "implemented_by", "csimp", "init", "builtin_init", "Pervasive", "export",
  "cbv_simproc", "builtin_cbv_simproc"
]

/-- Check that a single `Term.attrInstance` is strictly one of the zero-TCB allowlisted
    call-by-value reduction hints (`cbv_opaque` or `cbv_eval [←]`). -/
private def isAllowedCbvAttrInst (stx : Syntax) : Bool :=
  if !stx.isOfKind ``Lean.Parser.Term.attrInstance then false
  else
    let attrKindStx := stx[0]
    let kindLeaves := leavesIter #[attrKindStx]
    if !kindLeaves.isEmpty then false
    else
      let attr := stx[1]
      let ls := leavesIter #[attr]
      match ls[0]? with
      | none => false
      | some first =>
        let head := if first.isIdent then first.getId.toString else first.getAtomVal
        if head == "cbv_opaque" then
          ls.size == 1
        else if head == "cbv_eval" then
          ls.size <= 3 && !ls.any fun leaf =>
            let w := if leaf.isIdent then leaf.getId.toString else leaf.getAtomVal
            w == "cbv_simproc" || w == "builtin_cbv_simproc"
        else
          false

/-- Allow standalone `attribute [cbv_opaque] ...` / `attribute [cbv_eval] ...` commands ONLY when
    EVERY attribute in the bracket is strictly a global `cbv_opaque` or `cbv_eval` (zero-TCB hints). -/
def isAllowedCbvAttrCmd (cmd : Syntax) : Bool :=
  if !cmd.isOfKind ``Parser.Command.attribute then false
  else
    let items := cmd[2].getSepArgs
    !items.isEmpty && items.all isAllowedCbvAttrInst

private def decideHasNativeConfig (decideTacStx : Syntax) : Bool := Id.run do
  for leaf in leavesIter #[decideTacStx] do
    let w := if leaf.isIdent then leaf.getId.toString else leaf.getAtomVal
    if w == "native" then return true
  return false

/-- Iterative single-pass surface security & purity scanner.
    Enforces ONLY trust/purity boundaries (`sorry`, `unsafe`, `partial`, `noncomputable`,
    elaboration-time meta/macros, native overrides, `decide +native`), while allowlisting
    zero-TCB `@[cbv_opaque]` / `@[cbv_eval]` and `attribute [cbv_opaque]` / `attribute [cbv_eval]`. -/
def triageSecurity (fm : FileMap) (root : Syntax) : Except SyntaxViolation Unit := do
  let initStack : Array (Syntax × Bool) :=
    if isAllowedCbvAttrCmd root then
      -- Skip the leading `"attribute"` keyword atom on strictly allowlisted `attribute [cbv_opaque|cbv_eval]`,
      -- while still scanning all attribute and target identifier subtrees!
      #[(root[2], true), (root[4], false)]
    else
      #[(root, false)]
  let mut stack : Array (Syntax × Bool) := initStack
  while !stack.isEmpty do
    let (stx, inAttr) := stack.back!
    stack := stack.pop
    let inAttr := inAttr || stx.isOfKind ``Lean.Parser.Term.attributes
    let kind := stx.getKind

    if stx.isIdent || (stx matches .atom .. && kind != strLitKind && kind != charLitKind &&
        kind != numLitKind && kind != scientificLitKind) then
      let word := if stx.isIdent then stx.getId.toString else stx.getAtomVal
      let code? :=
        if ["sorry", "admit"].contains word then some "hasSorrySyntax"
        else if word == "unsafe" then some "forbiddenUnsafe"
        else if word == "noncomputable" then some "forbiddenNoncomputable"
        else if ["partial", "partial_fixpoint"].contains word then some "forbiddenPartial"
        else if ["initialize", "builtin_initialize"].contains word || (inAttr && nativeAttrs.contains word) then
          some "forbiddenNativeOverride"
        else if metaTokens.contains word then some "forbiddenMetaprogramming"
        else none
      if let some code := code? then
        throw (violation fm code stx word)

    if kind == ``Lean.Parser.Tactic.decide then
      if decideHasNativeConfig stx then
        throw (violation fm "forbiddenMetaprogramming" stx "decide +native")

    let isLeafLitWrapper := kind == strLitKind || kind == charLitKind ||
      kind == numLitKind || kind == scientificLitKind || kind == ``Lean.Parser.Command.docComment
    if !isLeafLitWrapper then
      let args := stx.getArgs
      let mut j := args.size
      while j > 0 do
        j := j - 1
        stack := stack.push (args[j]!, inAttr)

/-! ### Module Envelope Parsing & Rendering -/

private def parseSource (src : String) (env? : Option Environment := none) :
    IO (Except SyntaxViolation (Environment × FileMap × Syntax × Array Syntax)) := do
  recordStageProgress "parse" "" 0
  let input := mkInputContext src "<object>"
  let crlf := src.contains "\r\n"
  let original := if crlf then src.toFileMap else input.fileMap
  let restore := fun s => if crlf then restoreOriginalSpans input.fileMap original s else s
  let (header, initial, errors) ← parseHeader input
  if errors.hasErrors then return .error (← syntaxError original errors)
  let env ← match env? with
    | some e => pure e
    | none =>
      let ambImports := header.raw[2].getArgs.filterMap fun imp =>
        let q := QName.ofName imp[4].getId
        if LojitaCtx.Ambient.isContextImport q.segments && q.segments.all validPart then
          some q.toLeanName
        else
          none
      if !ambImports.isEmpty then
        if let some resolve ← ambientGrammarResolver.get then
          match ← resolve ambImports with
          | some e => pure e
          | none   => grammar
        else
          grammar
      else
        grammar
  let mut parseEnv := env
  let mut openDecls : List OpenDecl := []
  let mut state := initial
  let mut cmds := #[]
  repeat
    let (cmd, next, log) := parseCommand input { env := parseEnv, options := {}, openDecls } state {}
    let cmd := restore cmd
    if let .error v := triageSecurity original cmd then return .error v
    if log.hasErrors then return .error (← syntaxError original log)
    if cmd.isOfKind ``Lean.Parser.Command.eoi then break
    if cmd.isOfKind ``Command.open then
      let body := cmd[1]
      let scopedNss : List Name :=
        if body.isOfKind ``Command.openSimple then
          identifiersIter body[0]
        else if body.isOfKind ``Command.openScoped then
          identifiersIter body[1]
        else if body.isOfKind ``Command.openHiding then
          [body[0].getId]
        else
          []
      if !scopedNss.isEmpty then
        let exts ← Lean.scopedEnvExtensionsRef.get
        for ns in scopedNss do
          for ext in exts do
            parseEnv := ext.activateScoped parseEnv ns
          if body.isOfKind ``Command.openSimple then
            openDecls := .simple ns [] :: openDecls
    cmds := cmds.push cmd
    state := next
  return .ok (env, original, restore header.raw, cmds)

/-- Parse a Lean source string on a dedicated 64 MiB worker thread so deep syntax expressions
    never overflow a small caller stack. -/
private def sourceSyntax (src : String) (env? : Option Environment := none) :
    Except SyntaxViolation (Environment × FileMap × Syntax × Array Syntax) :=
  let runParse : IO (Except SyntaxViolation (Environment × FileMap × Syntax × Array Syntax)) := do
    initKernelLimits
    let t ← IO.asTask (prio := .dedicated) (parseSource src env?)
    match ← IO.wait t with
    | .ok res => return res
    | .error e => return .error ⟨false, "parserEnvironment", 0, 0, toString e⟩
  match unsafe unsafeIO runParse with
  | .ok result => result
  | .error e   => .error ⟨false, "parserEnvironment", 0, 0, toString e⟩

private def slice (src : String) (s : Syntax) : String :=
  let stop := s.getTailInfo.getTrailingTailPos? |>.getD (s.getTailPos?.getD 0)
  ((s.getPos?.getD 0).extract src stop).trimAsciiEnd.copy

private def fieldsOf (s : Syntax) : List Name := Id.run do
  let mut names := #[]
  for parent in s[3][0][1].getArgs do
    if parent.isOfKind ``Command.structParent then
      let id := parent[0][0]
      let ty := parent[1]
      let head := if ty.isOfKind ``Term.app then ty[0] else ty
      if id.isIdent then names := names.push id.getId
      else if head.isIdent then names := names.push (Name.mkSimple ("to" ++ head.getId.getString!))
  for field in s[4][2][0].getArgs do
    if field.isOfKind ``Command.structSimpleBinder then
      names := names.push field[1].getId
    else
      names := names ++ field[2].getArgs.map Syntax.getId
  return names.toList

private def namesOf (d : Syntax) : List Name := Id.run do
  if d.isOfKind ``Command.example then return []
  let n := d[1][0].getId
  let members :=
    if d.isOfKind ``Command.inductive then
      d[4].getArgs.toList.map (fun c => c[3].getId)
    else if d.isOfKind ``Command.structure then
      let ctor := d[4][1][0][1].getId
      (if ctor.isAnonymous then `mk else ctor) :: fieldsOf d
    else []
  return n :: members.map (n ++ ·)

private def unitOf (fm : FileMap) (src : String) (mod : Name) (idx : Nat) (cmd : Syntax) :
    Except SyntaxViolation SynUnit := do
  if isAllowedCbvAttrCmd cmd then
    return ⟨QName.ofName (mod ++ Name.mkSimple s!"_cbvAttr{idx}"), [], .cbvAttrDecl, slice src cmd⟩
  let mutualBlock := cmd.isOfKind ``Command.mutual
  let members := if mutualBlock then cmd[1].getArgs else #[cmd]
  let mut names := #[]
  let mut kind := UnitKind.mutualDecl
  for member in members do
    let d := member[1]
    unless member.isOfKind ``Command.declaration do
      throw (violation fm "unsupportedCommand" member member.getKind.toString)
    let some k := kindOf d | throw (violation fm "unsupportedCommand" d d.getKind.toString)
    if !mutualBlock then kind := k
    let declared := namesOf d
    for n in declared do
      if n.isAnonymous || n.getRoot == `_root_ then
        throw (violation fm "namespaceBoundary" d s!"declaration {n}")
      names := names.push (QName.ofName (mod ++ n))
  let name := names[0]?.getD (QName.ofName (mod ++ Name.mkSimple s!"_example{idx}"))
  return ⟨name, names.toList, kind, slice src cmd⟩

private def isAlias (cmd : Syntax) : Bool :=
  let d := cmd[1]
  cmd.isOfKind ``Command.declaration && d.isOfKind ``Command.abbrev &&
    d[2].getPos?.isNone && d[3][1].isIdent

private def parseEnvelope (src : String) (env? : Option Environment := none) :
    Except SyntaxViolation (LeanMod × Array Syntax) := do
  let (_, fm, hdr, cmds) ← sourceSyntax src env?
  triageSecurity fm hdr
  unless hdr[0].getArgs.isEmpty && hdr[1].getArgs.isEmpty do
    throw (violation fm "unsupportedHeader" hdr "expected ordinary imports")
  let imports ← hdr[2].getArgs.toList.mapM fun imp => do
    let q := QName.ofName imp[4].getId
    unless allowedImport q do
      throw (violation fm "forbiddenImport" imp s!"{q}")
    return { imod := q : ImportSpec }
  let first := cmds[0]?.getD .missing
  let last := cmds.back?.getD .missing
  unless first.isOfKind ``Command.namespace && last.isOfKind ``Command.end do
    throw (violation fm "namespaceEnvelope" first "expected namespace M ... end M" (isPurity := false))
  let name := first[1].getId
  let q := QName.ofName name
  unless ordinaryPath q do
    throw (violation fm "forbiddenNamespace" first s!"{q}")
  unless last[1][0].getId == name do
    throw (violation fm "namespaceEnvelope" last "mismatched end" (isPurity := false))
  let mut units := #[]
  let mut opens := #[]
  for cmd in cmds.extract 1 (cmds.size - 1) do
    if cmd.isOfKind ``Command.open || (units.isEmpty && isAlias cmd) then
      unless units.isEmpty do
        throw (violation fm "namespaceEnvelope" cmd "open after declaration" (isPurity := false))
      opens := opens.push (slice src cmd)
      if isAlias cmd then
        let a := cmd[1][1][0].getId
        if a.getRoot == `_root_ then throw (violation fm "namespaceBoundary" cmd s!"alias {a}")
    else
      units := units.push (← unitOf fm src name units.size cmd)
  return (⟨q, imports, opens.toList, units.toList⟩, cmds)

def readEnvelope (src : String) : Except SyntaxViolation (LeanMod × Array Syntax) :=
  parseEnvelope src

def readEnvelopeWithEnv (env : Environment) (src : String) :
    Except SyntaxViolation (LeanMod × Array Syntax) :=
  parseEnvelope src (some env)

def parseLeanMod (src : String) : Except String LeanMod :=
  ((readEnvelope src).map Prod.fst).mapError toString

def renderLeanMod (m : LeanMod) : String :=
  String.intercalate "\n" ((m.imports.map fun i => s!"import {i.imod}") ++
    [s!"namespace {m.modName}"] ++ m.opens ++ m.units.map (·.rawSource) ++ [s!"end {m.modName}", ""])

end LojitaDaemonNext.Kernel
