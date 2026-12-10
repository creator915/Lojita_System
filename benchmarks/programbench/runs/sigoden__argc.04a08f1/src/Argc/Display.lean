import Argc.Types
namespace Argc.Display

open Argc.Types

/-- Canonical spelling of the root command (also when binname was supplied by metadata). -/
def rootName (s : Script) : String := s.name

def commandName (s : Script) (c : Cmd) : String :=
  if c.path.isEmpty then rootName s else c.name

def fullName (s : Script) (c : Cmd) : String :=
  String.intercalate " " (rootName s :: c.path)

def commandAliases (c : Cmd) : List String :=
  let n := c.name
  let dash := n.replace "_" "-"
  if dash != n && !n.startsWith "_" && c.aliases.head? != some dash then
    dash :: c.aliases
  else c.aliases

def isDefault (c : Cmd) : Bool := (c.getMeta "default-subcommand").isSome

def defaultChild (s : Script) (c : Cmd) : Option Cmd := (s.children c).find? isDefault

/-- Defaults (including computed defaults) discharge a required marker. -/
def isRequired (p : Param) : Bool := p.required && p.defaultVal.isNone

/-- Make a default value name like FOO-BAR from fooBar or foo_bar. -/
def normalizeNotation (name : String) : String :=
  let (_, out) := name.toList.foldl (fun (acc : Bool × String) ch =>
    let out := if acc.1 && ch.isUpper then acc.2.push '-' else acc.2
    (ch.isLower, out.push (if ch == '_' then '-' else ch.toUpper))) (false, "")
  out

/-- A primary token can start with several dashes even if its parsed sigil
was just one: e.g. the option `---abc` has ID `--abc`. -/
def hasDoubleDash (p : Param) : Bool :=
  p.longName.startsWith "--" && p.longName != ("-" ++ p.id)

private def defaultNotation (p : Param) : String :=
  let n := if p.longName.isEmpty then p.id else
    (p.longName.drop (if hasDoubleDash p then 2 else 1)).toString
  normalizeNotation n

def positionalName (p : Param) : String :=
  p.notations.head?.map normalizeNotation |>.getD (normalizeNotation p.id)

/-- The unbracketed value names used by JSON, notation formatting and man pages. -/
def optionValueNames (p : Param) : List String :=
  if p.kind == .flag then [] else
    let ns := if p.notations.isEmpty then [defaultNotation p] else p.notations.map normalizeNotation
    if p.terminated then
      ns.modify (ns.length - 1) (fun n => if n.endsWith "~" then n else n ++ "~")
    else ns

def bracket (name : String) (required : Bool) : String :=
  if required then "<" ++ name ++ ">" else "[" ++ name ++ "]"

def argNotation (p : Param) : String :=
  bracket (positionalName p) (isRequired p) ++
    (if p.multi || p.terminated || !p.delim.isEmpty then "..." else "")

def optionValues (p : Param) : String :=
  let ns := optionValueNames p
  match ns with
  | [n] =>
    if p.multi then bracket n (isRequired p) ++ "..." else bracket n true
  | _ => String.intercalate " " (ns.map (bracket · true))

/-- Canonical option spelling for usage and diagnostics: long name, no table indent. -/
def optionNotation (p : Param) : String :=
  p.longName ++
    (if p.kind == .flag then (if p.multi then "..." else "")
     else (if p.assigned then "=" else " ") ++ optionValues p)

/-- Left column in OPTIONS, before the two-space page margin. -/
def optionTitle (p : Param) : String :=
  let op := optionNotation p
  let pad := if hasDoubleDash p then "" else " "
  if !p.shortName.isEmpty then p.shortName ++ ", " ++ pad ++ op
  else if !hasDoubleDash p && p.longName.utf8ByteSize == 2 then op
  else "    " ++ pad ++ op

/-- The reference synthesizes these before merging inherited parameters.
Consequently spelling conflicts and the decision to print descriptions are local. -/
def implicitOptions (c : Cmd) : List Param :=
  let own := c.opts.filter (!·.inherited)
  let hyphens := if own.any (fun p => !hasDoubleDash p) then "-" else "--"
  let descriptions := own.any (fun p => !p.desc.isEmpty)
  let make (id short description : String) : List Param :=
    if own.any (fun p => p.id == id) then [] else
      let taken := own.any (fun p => p.shortName == short || p.longName == short ||
        (p.prefixed && !p.longName.isEmpty && short.startsWith p.longName))
      [{ kind := .flag, id := id, longName := hyphens ++ id,
         shortName := if taken then "" else short,
         desc := if descriptions then description else "" }]
  make "help" "-h" "Print help" ++
    (if c.path.isEmpty || (c.getMeta "version").isSome then make "version" "-V" "Print version"
     else [])

def allOptions (c : Cmd) : List Param := c.opts ++ implicitOptions c

/-- Just the invocation, without a heading or trailing newline. -/
def usage (s : Script) (c : Cmd) : String :=
  let opts := c.opts
  let optional := if opts.any (fun p => !(isRequired p)) then ["[OPTIONS]"] else []
  let required := (opts.filter isRequired).map optionNotation
  let args := if (s.children c).isEmpty then c.args.map argNotation else ["<COMMAND>"]
  String.intercalate " " (fullName s c :: optional ++ required ++ args)

private def spaces (n : Nat) : String := String.ofList (List.replicate n ' ')

def shellQuote (v : String) : String :=
  let special := " \t\n|&;<>($)\u0060\\\"'~*?[#=%"
  if v.isEmpty || v.toList.any (fun ch => special.contains ch) then
    "'" ++ (v.replace "'" "'\\''") ++ "'"
  else v

def defaultFn? (v : String) : Option String :=
  if v.length >= 2 && v.startsWith "\u0060" && v.endsWith "\u0060" then
    some ((v.drop 1).dropEnd 1).toString
  else none

private def appendTag (sep desc tag : String) : String :=
  if desc.isEmpty then tag else desc ++ sep ++ tag

/-- Extra annotations are separate lines for a multiline description. Choice and
default function *names* are machine data, not end-user help text. -/
def paramDescription (p : Param) : String := Id.run do
  let sep := if p.desc.contains '\n' then "\n" else " "
  let choicesShown := !p.choices.isEmpty && p.choices.all (fun v => p.desc.contains v)
  let mut desc := p.desc
  if !choicesShown then
    if !p.choices.isEmpty then
      let values := String.intercalate ", " (p.choices.map shellQuote)
      desc := appendTag sep desc ("[possible values: " ++ values ++ "]")
    if let some v := p.defaultVal then
      if (defaultFn? v).isNone then
        desc := appendTag sep desc ("[default: " ++ shellQuote v ++ "]")
  if !p.bindEnv.isEmpty then
    let envSep := if p.desc.contains p.bindEnv then "" else sep
    desc := appendTag envSep desc ("[env: " ++ p.bindEnv ++ "]")
  return desc

def envTitle (p : Param) : String := p.id ++ (if isRequired p then "*" else "")

def commandSummary (c : Cmd) : String :=
  let desc := (c.desc.splitOn "\n").head?.getD ""
  let aliases := commandAliases c
  let desc := if aliases.isEmpty then desc else
    appendTag " " desc ("[aliases: " ++ String.intercalate ", " aliases ++ "]")
  if isDefault c then appendTag " " desc "[default]" else desc

/-- Ordered map insertion: a duplicate key keeps its first position but gains the
latest value. Used both for the help tables (key = rendered title) and metadata. -/
private def insertOrdered {α : Type} (key : String) (v : α) :
    List (String × α) → List (String × α)
  | [] => [(key,v)]
  | (k,a) :: tail => if k == key then (k,v) :: tail else (k,a) :: insertOrdered key v tail

private def uniqueKeys {α : Type} (pairs : List (String × α)) : List (String × α) :=
  pairs.foldl (fun acc (k,v) => insertOrdered k v acc) []

private def table (title : String) (pairs : List (String × String)) : List String :=
  if pairs.isEmpty then [] else
    let rows := uniqueKeys pairs
    let multi := rows.any (fun row => row.2.contains '\n')
    let width := rows.foldl (fun w row => max w row.1.utf8ByteSize) 0
    let render (row : String × String) : String :=
      let label := "  " ++ row.1
      if row.2.isEmpty then label else
        if multi then
          label ++ "\n" ++ String.intercalate "\n" ((row.2.splitOn "\n").map ("          " ++ ·))
        else label ++ spaces (width + 2 - row.1.utf8ByteSize) ++ row.2
    [title ++ ":\n" ++ String.intercalate (if multi then "\n\n" else "\n") (rows.map render)]

/-- The plain help page. No shell quoting, heredoc, or exit-status trailer. -/
def helpText (s : Script) (c : Cmd) : String :=
  let commands := s.children c
  let involved := c :: (defaultChild s c).toList
  let args := involved.flatMap Cmd.args
  let opts := if involved.any (fun cmd => !cmd.opts.isEmpty) then involved.flatMap allOptions else []
  let envs := involved.flatMap Cmd.envs
  let sections := (if c.desc.isEmpty then [] else [c.desc]) ++ ["USAGE: " ++ usage s c] ++
    table "ARGS" (args.map (fun p => (argNotation p, paramDescription p))) ++
    table "OPTIONS" (opts.map (fun p => (optionTitle p, paramDescription p))) ++
    table "COMMANDS" (commands.map (fun sub => (sub.name, commandSummary sub))) ++
    table "ENVIRONMENTS" (envs.map (fun p => (envTitle p, paramDescription p)))
  ((String.intercalate "\n\n" sections).dropEndWhile (· == '\n')).toString ++ "\n"

/- A small ordered JSON renderer. At each node the indent argument is the width
of its opening line's left margin; children receive exactly two more spaces. -/
private abbrev Doc := Nat → String

private def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 87 + n)

private def jsonQuote (s : String) : String :=
  let out := s.toList.foldl (fun (out : String) ch =>
    match ch with
    | '"' => out ++ "\\\""
    | '\\' => out ++ "\\\\"
    | '\u0008' => out ++ "\\b"
    | '\u000c' => out ++ "\\f"
    | '\n' => out ++ "\\n"
    | '\r' => out ++ "\\r"
    | '\t' => out ++ "\\t"
    | x => if x.toNat < 32 then
        ((out ++ "\\u00").push (hexDigit (x.toNat / 16))).push (hexDigit (x.toNat % 16))
      else out.push x) "\""
  out.push '"'

private def atom (s : String) : Doc := fun _ => s
private def jStr (s : String) : Doc := atom (jsonQuote s)
private def jBool (b : Bool) : Doc := atom (if b then "true" else "false")
private def jNat (n : Nat) : Doc := atom (toString n)
private def jNull : Doc := atom "null"
private def nullable (s : String) : Doc := if s.isEmpty then jNull else jStr s

private def block (l r : String) (items : List Doc) : Doc := fun i =>
  if items.isEmpty then l ++ r else
    let indent := spaces (i+2)
    l ++ "\n" ++ String.intercalate ",\n" (items.map (fun item => indent ++ item (i+2))) ++
      "\n" ++ spaces i ++ r

private def arr (xs : List Doc) : Doc := block "[" "]" xs
private def strings (xs : List String) : Doc := arr (xs.map jStr)
private def obj (xs : List (String × Doc)) : Doc :=
  block "{" "}" (xs.map (fun (k,v) i => jsonQuote k ++ ": " ++ v i))

private def defaultJson (p : Param) : Doc :=
  match p.defaultVal with
  | none => jNull
  | some value =>
    match defaultFn? value with
    | some fn => obj [("type", jStr "Fn"), ("value", jStr fn)]
    | none => obj [("type", jStr "Value"), ("value", jStr value)]

private def choiceJson (p : Param) : Doc :=
  if !p.choiceFn.isEmpty then
    obj [("type", jStr "Fn"), ("data", arr [jStr p.choiceFn, jBool p.validateFn])]
  else if !p.choices.isEmpty then
    obj [("type", jStr "Values"), ("data", strings p.choices)]
  else jNull

private def optionJson (p : Param) : Doc :=
  let names := optionValueNames p
  let arity := ({ p with notations := names } : Param).numArgs
  obj [("id", jStr p.id),
       ("long_name", jStr p.longName),
       ("short_name", nullable p.shortName),
       ("describe", jStr p.desc),
       ("flag", jBool (p.kind == .flag)),
       ("notations", strings names),
       ("required", jBool (isRequired p)),
       ("multiple_values", jBool (p.multi || p.terminated || !p.delim.isEmpty || arity.2 > 1)),
       ("multiple_occurs", jBool p.multi),
       ("num_args", arr [jNat arity.1, jNat arity.2]),
       ("delimiter", nullable p.delim),
       ("terminated", jBool p.terminated),
       ("prefixed", jBool p.prefixed),
       ("assigned", jBool p.assigned),
       ("default", defaultJson p),
       ("choice", choiceJson p),
       ("env", nullable p.bindEnv),
       ("inherited", jBool p.inherited)]

private def positionalJson (p : Param) : Doc :=
  obj [("id", jStr p.id),
       ("describe", jStr p.desc),
       ("notation", jStr (positionalName p)),
       ("required", jBool (isRequired p)),
       ("multiple", jBool (p.multi || p.terminated || !p.delim.isEmpty)),
       ("delimiter", nullable p.delim),
       ("terminated", jBool p.terminated),
       ("default", defaultJson p),
       ("choice", choiceJson p),
       ("env", nullable p.bindEnv)]

private def envJson (p : Param) : Doc :=
  obj [("id", jStr p.id),
       ("describe", jStr p.desc),
       ("required", jBool (isRequired p)),
       ("default", defaultJson p),
       ("choice", choiceJson p),
       ("inherited", jBool p.inherited)]

private def extraFields (s : Script) (c : Cmd) (children : List Cmd) : List (String × Doc) := Id.run do
  let mut fields := []
  if let some v := c.getMeta "require-tools" then
    if !v.isEmpty then fields := fields ++ [("require_tools", strings (v.splitOn ","))]
  if c.path.isEmpty then
    if (c.getMeta "combine-shorts").isSome then
      fields := fields ++ [("combine_shorts", jBool true)]
    if let some v := c.getMeta "dotenv" then
      fields := fields ++ [("dotenv", jStr (if v.isEmpty then ".env" else v))]
    if s.functions.contains "_argc_before" then fields := fields ++ [("before_hook",jStr "_argc_before")]
    if s.functions.contains "_argc_after" then fields := fields ++ [("after_hook",jStr "_argc_after")]
  else
    if let some n := children.findIdx? isDefault then
      fields := fields ++ [("default_subcommand", jNat n)]
  if !c.metadata.isEmpty then
    let entries := (uniqueKeys c.metadata).map (fun (k,v) => (k, nullable v))
    fields := fields ++ [("metadata", obj entries)]
  return fields

private def commandJson (s : Script) (c : Cmd) (children : List Cmd) (subdocs : List Doc) : Doc :=
  obj ([("name", jStr (commandName s c)),
        ("describe", jStr c.desc),
        ("version", (c.getMeta "version").map jStr |>.getD jNull),
        ("aliases", strings (commandAliases c)),
        ("flag_options", arr ((allOptions c).map optionJson)),
        ("positionals", arr (c.args.map positionalJson)),
        ("envs", arr (c.envs.map envJson)),
        ("subcommands", arr subdocs)] ++ extraFields s c children ++ [("command_fn", nullable c.fn)])

/-- Valid paths descend strictly: the number of declarations bounds the depth
even when functions were declared out of tree order. -/
private def exportTree (s : Script) : Nat → Cmd → Doc
  | 0, c => commandJson s c [] []
  | n+1, c =>
    let children := s.children c
    commandJson s c children (children.map (exportTree s n))

/-- Ordered pretty JSON, including data which is hidden in the human help page. -/
def exportText (s : Script) : String :=
  exportTree s s.cmds.length s.root 0 ++ "\n"

end Argc.Display
