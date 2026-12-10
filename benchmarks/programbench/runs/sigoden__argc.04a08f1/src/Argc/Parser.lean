import Argc.Types
import Argc.ParserParam
namespace Argc.Parser

open Argc.Types
open Argc.ParserParam (firstWord unspace trimText hspace nameChar fnChar)

private inductive Annotation where
  | cmd | describe | version
  | aliases (names : List String)
  | metadataEntry (key val : String)
  | param (p : Param) (defaultFn : Option String)
  | unknown

private structure Tag where
  ann : Annotation
  key : String
  value : String
  line : Nat
  revText : List String := []

private inductive Event where
  | tag (t : Tag)
  | func (name : String) (line : Nat)

private def fnName? (s : String) : Option String := do
  let cs := s.toList
  let (w, afterWord) := firstWord cs
  let kw := w == "function" && !afterWord.isEmpty
  let cs := if kw then afterWord else cs
  let name := cs.takeWhile fnChar
  guard (!name.isEmpty)
  if !kw then
    let '(' :: rest := unspace (cs.dropWhile fnChar) | none
    guard ((unspace rest).head? == some ')')
  return String.ofList name

private def location (tag : String) (ln : Nat) := tag ++ "(line " ++ toString ln ++ ")"
private def tagLoc (t : Tag) := location ("@" ++ t.key) t.line
private def syntaxErr (ln : Nat) := "syntax error at line " ++ toString ln

private def aliases : List String → List String
  | [] => []
  | part :: parts =>
    let cs := unspace part.toList
    let name := cs.takeWhile nameChar
    if name.isEmpty then [] else
      String.ofList name :: (if (unspace (cs.dropWhile nameChar)).isEmpty then aliases parts else [])

private def paramPrefix? (k : String) : Option (String × Kind) :=
  if k.startsWith "flag" then some ("flag", .flag)
  else if k.startsWith "option" then some ("option", .option)
  else if k.startsWith "arg" then some ("arg", .arg)
  else if k.startsWith "env" then some ("env", .env)
  else none

-- Syntax is read for the entire file before command-level errors are reported.
private def readTag (chars : List Char) (line : Nat) : Except String (Option Tag) := do
  let key := String.ofList (chars.takeWhile nameChar)
  if key.isEmpty then return none
  let afterKey := chars.dropWhile nameChar
  let hasSpace := afterKey.head?.any hspace
  let value := String.ofList (unspace afterKey)
  let unknown : Tag := { ann := .unknown, key, value := trimText value, line }
  if let some (actual, k) := paramPrefix? key then
    if key != actual || !hasSpace then throw (syntaxErr line)
    let some (p, ref) := Argc.ParserParam.readParam? k value line | throw (syntaxErr line)
    return some { unknown with ann := .param p ref }
  if !afterKey.isEmpty && !hasSpace then return some unknown
  match key with
  | "cmd" => return some { unknown with ann := .cmd }
  | "describe" => return some { unknown with ann := .describe }
  | "version" => return some { unknown with ann := .version }
  | "alias" =>
    let names := aliases (value.splitOn ",")
    return some (if names.isEmpty then unknown else { unknown with ann := .aliases names })
  | "meta" =>
    if !hasSpace then return some unknown
    let (k, v) := firstWord value.toList
    if k.isEmpty || !(k.toList.all nameChar) then throw (syntaxErr line)
    return some { unknown with ann := .metadataEntry k (trimText (String.ofList v)) }
  | _ => return some unknown

private def flush (cur : Option Tag) (es : List Event) := match cur with
  | some t => Event.tag t :: es
  | none => es

private def acceptText : Annotation → Bool
  | .cmd | .describe | .param .. => true
  | _ => false

private def commentText (raw : List Char) : String := Id.run do
  let rest := if raw.head?.any hspace then raw.drop 1 else raw
  if rest.all hspace then return ""
  if let '\\' :: '@' :: cs := rest then return String.ofList ('@' :: cs)
  return String.ofList rest

private def events (line : Nat) (cur : Option Tag) (rev : List Event) :
    List String → Except String (List Event)
  | [] => pure (flush cur rev).reverse
  | row :: rows => do
    let s := (row.dropSuffix "\r").toString
    if let '#' :: chars := s.toList then
      let raw := chars.dropWhile (· == '#')
      if let '@' :: chars := unspace raw then
        let t ← readTag chars line
        return ← events (line+1) t (flush cur rev) rows
      if let some t := cur then
        if acceptText t.ann then
          return ← events (line+1) (some { t with revText := commentText raw :: t.revText }) rev rows
      return ← events (line+1) none (flush cur rev) rows
    let rev := flush cur rev
    let rev := match fnName? s with
      | some f => Event.func f line :: rev
      | none => rev
    events (line+1) none rev rows

private def described (t : Tag) (s : String) := trimText (String.intercalate "\n" (s :: t.revText.reverse))

private def isOpt (p : Param) := p.kind == .flag || p.kind == .option

private def validParam (p : Param) (loc : String) : Except String Unit := do
  let invalid := loc ++ " is invalid, "
  if p.kind == .env && (p.multi || p.terminated) then throw (invalid ++ "can only be a single value")
  if isOpt p then
    if p.notations.length > 1 then
      for (b,k) in [(p.assigned,"assign"), (p.prefixed,"prefix"), (!p.delim.isEmpty,"delmiter")] do
        if b then throw (invalid ++ "cannot combine " ++ k ++ " and multiple notations")
    if p.prefixed && !p.bindEnv.isEmpty then throw (invalid ++ "cannot bind env with prefixed options")

private def optNames (p : Param) := if p.shortName.isEmpty then [p.longName] else [p.longName,p.shortName]

private def addParam (c : Cmd) (t : Tag) (p : Param) : Except String Cmd := do
  let names := if isOpt p then optNames p else [p.id]
  let fail := fun k ln => tagLoc t ++ " has '" ++ k ++ "' already exists at line " ++ toString ln
  for k in names do
    if let some q := c.params.find? (fun q =>
        if isOpt p then isOpt q && (optNames q).contains k else q.kind == p.kind && q.id == k) then
      throw (fail k q.lineNo)
  if !p.shortName.isEmpty && p.shortName == p.longName then throw (fail p.shortName p.lineNo)
  return { c with params := c.params ++ [{ p with desc := described t p.desc }] }

private def setKV (key v : String) : Env → Env
  | [] => [(key,v)]
  | (k,w) :: kvs => if k == key then (key,v) :: kvs else (k,w) :: setKV key v kvs

private def validSymbol (s : String) := Id.run do
  let sg :: cs := s.toList | return false
  if sg != '+' && sg != '@' then return false
  if !(cs.head?.any nameChar) then return false
  let tail := cs.dropWhile nameChar
  if tail.isEmpty then return true
  let '[' :: expr := tail | return false
  return expr.getLast? == some ']' && (Argc.ParserParam.backtickFn? (String.ofList expr.dropLast)).isSome

private structure Draft where
  cmd : Cmd := {}
  aliasLine : Nat := 0
  defaultLine : Option Nat := none
  binName : Option String := none

private def applyTag (d : Draft) (t : Tag) : Except String Draft := do
  let c := d.cmd
  match t.ann with
  | .param p _ => return { d with cmd := ← addParam c t p }
  | .describe => return { d with cmd := { c with desc := described t t.value } }
  | .version => return { d with cmd := { c with version := some t.value } }
  | .aliases names => return { d with cmd := { c with aliases := names }, aliasLine := t.line }
  | .metadataEntry k v =>
    if (k == "version" && v.isEmpty) || (k == "symbol" && !validSymbol v) then
      throw (tagLoc t ++ " invalid " ++ k ++ " value")
    let cmd := { c with metadata := setKV k v c.metadata,
                        version := if k == "version" then some v else c.version }
    let binName := d.binName.orElse (fun _ => if k == "binname" then some v else none)
    let defaultLine := d.defaultLine.orElse (fun _ => if k == "default-subcommand" then some t.line else none)
    return { d with cmd, binName, defaultLine }
  | _ => throw (tagLoc t ++ " is unknown tag")

private structure Reader where
  root : Draft := {}
  pending : Option Draft := none
  revCmds : List Cmd := []
  revFns : List String := []
  -- Exact callable names live at the root. Local aliases use their parent's
  -- namespace; generated display aliases are not explicit declarations.
  names : List ((List String × String) × Nat) := []
  defaults : List (List String × Nat) := []
  refs : List (String × Nat) := []

private def stripTrail (s : String) :=
  String.ofList ((s.toList.reverse.dropWhile (· == '_')).reverse)

private def conflict (key : String) (ln old : Nat) :=
  location key ln ++ " conflicts with cmd or alias at line " ++ toString old

private def declare (st : Reader) (d : Draft) (fn : String) (ln : Nat) : Except String Reader := do
  let parts := fn.splitOn "::"
  let path := parts.map stripTrail
  let parent := path.dropLast
  let parentCmd ← if parent.isEmpty then pure st.root.cmd else
    match st.revCmds.find? (·.path == parent) with
    | none => throw (location fn ln ++ " lack of parent command")
    | some c => pure c
  let leaf := path.getLast?.getD ""
  let mut names := (([], fn), ln) :: st.names
  names := ((parent, parts.getLast?.getD fn), ln) :: names
  for a in d.cmd.aliases do
    if let some old := names.lookup (parent,a) then throw (conflict "@alias" d.aliasLine old)
    names := ((parent,a),d.aliasLine) :: names
  let mut defaults := st.defaults
  if let some line := d.defaultLine then
    if !parentCmd.args.isEmpty then
      throw (location "@meta" line ++ " can't be added since the parent command has positional parameters")
    if let some old := defaults.lookup parent then
      throw (location "@meta" line ++ " conflicts with " ++ toString old)
    defaults := (parent,line) :: defaults
  let dash := leaf.replace "_" "-"
  let as := if leaf.startsWith "_" || dash == leaf then d.cmd.aliases else dash :: d.cmd.aliases
  let c := { d.cmd with path, fn, aliases := as, lineNo := ln }
  return { st with revCmds := c :: st.revCmds, pending := none, names, defaults }

private def consume (st : Reader) : Event → Except String Reader
  | .func f n => do
    if let some old := st.names.lookup ([], f) then throw (conflict f n old)
    let st := { st with revFns := f :: st.revFns }
    if let some d := st.pending then return ← declare st d f n
    return st
  | .tag t => do
    match t.ann with
    | .unknown => throw (tagLoc t ++ " is unknown tag")
    | .cmd =>
      if let some d := st.pending then throw (location "@cmd" d.cmd.lineNo ++ " missing function?")
      return { st with pending := some { cmd := { desc := described t t.value, lineNo := t.line } } }
    | _ =>
      let mut refs := st.refs
      if let .param p df := t.ann then
        validParam p (tagLoc t)
        if !p.choiceFn.isEmpty then refs := (p.choiceFn,t.line) :: refs
        if let some f := df then refs := (f,t.line) :: refs
      if let some d := st.pending then
        return { st with pending := some (← applyTag d t), refs }
      if !st.revFns.isEmpty then throw (tagLoc t ++ " shouldn't be here, @cmd is missing?")
      return { st with root := ← applyTag st.root t, refs }

private def withInherited (parent c : Cmd) (opts : Bool) : Cmd :=
  let borrowed := parent.params.filter fun p =>
    (p.kind == .env || (opts && isOpt p)) && !(c.params.any fun q =>
      p.id == q.id && (p.kind == q.kind || (isOpt p && isOpt q)))
  { c with params := borrowed.map (fun p => { p with inherited := true }) ++ c.params }

private def finish (root : Cmd) (cmds : List Cmd) (fns : List String) : List Cmd := Id.run do
  let opts := (root.getMeta "inherit-flag-options").isSome
  let mut rev : List Cmd := []
  for c in cmds do
    let parent := (rev.find? (·.path == c.path.dropLast)).getD root
    let c := withInherited parent c opts
    let group := cmds.any (fun d => d.path.dropLast == c.path)
    let main := String.intercalate "::" (c.path ++ ["main"])
    let fn := if group then (if fns.contains main then main else "") else c.fn
    rev := { c with fn } :: rev
  return rev.reverse

def parse (file source : String) : Except String Script := do
  let es ← events 1 none [] (source.splitOn "\n")
  let st ← es.foldlM consume {}
  let name := st.root.binName.getD (scriptName file)
  let functions := st.revFns.reverse
  for (f,n) in st.refs.reverse do
    if !functions.contains f then throw (location f n ++ " is missing")
  let cmds := match st.pending with
    | some d => ({ d.cmd with path := [name] } :: st.revCmds).reverse
    | none => st.revCmds.reverse
  let root := { st.root.cmd with fn := if functions.contains "main" then "main" else "" }
  return { file, source, name, root, functions, cmds := finish root cmds functions }

end Argc.Parser
