import Ag.Types
import Ag.Complete
import Ag.OtherYaml
import Ag.OtherBase
import Ag.OtherNew
import Ag.OtherMatch
import Ag.OtherLsp
import Ag.OtherTest
namespace Ag.Other

open Ag.Types Ag.OtherBase

def badChoice (v key choices : String) (tip := "") : Reply :=
  errorReply 2 ("error: invalid value '" ++ v ++ "' for '" ++ key ++ "'\n  [possible values: " ++ choices ++ "]\n\n" ++
    (if tip == "" then "" else "  tip: a similar value exists: '" ++ tip ++ "'\n\n") ++ "For more information, try '--help'.\n")

def shellName (o : Opts) :=
  let s := o.get "SHELL" (o.get "shell")
  let last := (s.splitOn "/").getLastD ""
  if last == "pwsh" then "powershell" else last

def completions (o : Opts) (fs : List Doc) : Reply := Id.run do
  let shell := o.paths.headD (shellName o)
  let script := Ag.Complete.script shell
  if !o.paths.isEmpty && script.isNone then
    let tip := if (Ag.Complete.script shell.toLower).isSome then shell.toLower else match shell with
      | "pwsh" => "powershell" | "ksh" => "zsh" | "fi" | "fsh" => "fish" | "bas" => "bash" | _ => ""
    return badChoice shell "[SHELL]" "bash, elvish, fish, powershell, zsh" tip
  if let some x := o.paths[1]? then return Ag.OtherNew.unexpected x "completions [OPTIONS] [SHELL]"
  if let .error err := project? o fs then return err
  if let some s := script then return {out := s}
  return fmtError 10 "Can not infer which shell to generate completions."
    "Either specify shell flavor by `sg completions [SHELL]` or set correct `SHELL` environment." "reference/cli.html"

def regexProblem (s : String) : Option (Nat × String) := Id.run do
  let mut openGroup : List Nat := []
  let mut bracket : Option Nat := none
  let mut esc := false
  for (c,i) in s.toList.zipIdx do
    if esc then esc := false; continue
    if c == '\\' then esc := true; continue
    if bracket.isSome then
      if c == ']' then bracket := none
      continue
    if c == '[' then bracket := some i
    else if c == '(' then openGroup := i :: openGroup
    else if c == ')' then
      if openGroup.isEmpty then return some (i,"unopened group")
      openGroup := openGroup.drop 1
    else if i == 0 && ['*','+','?'].contains c then return some (i,"repetition operator missing expression")
  if let some i := bracket then return some (i,"unclosed character class")
  if let some i := openGroup.head? then return some (i,"unclosed group")
  if esc then return some (s.length-1,"incomplete escape sequence, reached end of pattern prematurely")
  return none

def testOptions (o : Opts) : Option Reply := Id.run do
  let col := o.get "color" "auto"
  if !["auto","always","ansi","never"].contains col then
    return some (badChoice col "--color <WHEN>" "auto, always, ansi, never")
  if let some re := o.get? "filter" then
    if let some (i,msg) := regexProblem re then
      return some (errorReply 2 ("error: invalid value '" ++ re ++ "' for '--filter <REGEX>': regex parse error:\n    " ++
        re ++ "\n    " ++ Ag.OtherYaml.spaces i ++ "^\nerror: " ++ msg ++ "\n\nFor more information, try '--help'.\n"))
  if o.has "update-all" && o.has "skip-snapshot-tests" then
    let ks := o.kv.map Prod.fst
    let flags := ks.filter (fun k => k == "update-all" || k == "skip-snapshot-tests")
    let a := flags.headD "update-all"
    let b := if a == "update-all" then "skip-snapshot-tests" else "update-all"
    let usage := String.join (ks.filterMap fun k => match k with
      | "update-all" | "skip-snapshot-tests" => if k == a then some (" --" ++ a) else none
      | "test-dir" => some " --test-dir <TEST_DIR>" | "config" => some " --config <CONFIG_FILE>"
      | "filter" => some " --filter <REGEX>" | "interactive" => some " --interactive"
      | "color" => some " --color <WHEN>" | "snapshot-dir" => some " --snapshot-dir <SNAPSHOT_DIR>"
      | "include-off" => some " --include-off" | _ => none)
    return some (errorReply 2 ("error: the argument '--" ++ a ++ "' cannot be used with '--" ++ b ++ "'\n\nUsage: executable test" ++
      usage ++ "\n\nFor more information, try '--help'.\n"))
  return none

def commandHelp (o : Opts) : Option Reply := do
  let nested := o.cmd == "new" && o.paths.head? == some "help"
  if !(nested || o.has "help" || o.has "h") then none else
    let sub := if nested then o.paths[1]? else o.paths.find? Ag.OtherNew.commands.contains
    let cmd := if o.cmd == "new" then (sub.map ("new " ++ ·)).getD "new" else o.cmd
    let short := o.has "h" || o.get "help" == "-h"
    if let some s := Ag.Complete.help cmd short then return { out := s }
    return errorReply 2 ("error: unrecognized subcommand '" ++ sub.getD "" ++ "'\n\nUsage: executable new [OPTIONS] [NAME] [COMMAND]\n\nFor more information, try '--help'.\n")

/-- A caller with a grammar-aware matcher can reuse the same config, test,
    report and snapshot logic. Arguments to the callback are the rule document
    (one YAML document, not the entire file) and the language-tagged snippet. -/
def otherWith (matchRule : Doc → Doc → List Hit) (o : Opts) (files : List Doc) (stdin : String) : Reply := Id.run do
  if let some help := commandHelp o then return help
  if o.cmd == "completions" then return completions o files
  if o.cmd == "new" then
    if let some lang := o.get? "lang" then
      if (canonicalLang lang).isNone then return badLang lang
    match Ag.OtherNew.parseOperands o.paths with
    | .error e => return e
    | .ok pair =>
      match project? o files with
      | .ok p => return Ag.OtherNew.run o files p pair
      | .error e => return e
  if let some x := o.paths.head? then return Ag.OtherNew.unexpected x (o.cmd ++ " [OPTIONS]")
  if o.cmd == "test" then
    if let some err := testOptions o then return err
  match project? o files with
  | .error err => return err
  | .ok none => return noConfig
  | .ok (some p) =>
    if o.cmd == "lsp" then return Ag.OtherLsp.run stdin
    if o.cmd == "test" then return Ag.OtherTest.run matchRule o files p
    return {}

def other (o : Opts) (files : List Doc) (stdin : String) : Reply :=
  otherWith Ag.OtherMatch.defaultMatcher o files stdin

end Ag.Other
