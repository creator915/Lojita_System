import Rum.Types
import Rum.Assets
import Rum.Catalog
namespace Rum.Args
open Rum.Types Rum.Catalog

structure Cli where
  cmd : String := ""
  args : List String := []
  opts : Options := []
  deriving Inhabited

def Cli.lint (c : Cli) := c.cmd == "check" || c.cmd == "fmt"
def Cli.stdin (c : Cli) := c.lint && (has c.opts "stdin" || c.args == ["-"])
def Cli.arg (c : Cli) := c.args.headD ""

def possible (k : String) :=
  match k with
  | "output-format" => "text, full, concise, grouped, json, json-lines, github, gitlab, pylint, azure, sarif, junit"
  | "color" => "auto, always, never"
  | "flavor" => "standard, mkdocs, mdx, quarto, obsidian"
  | "fail-on" => "any, warning, error, never"
  | "respect-gitignore" => "true, false"
  | "shell" => "bash, elvish, fish, powershell, zsh"
  | _ => ""

def err (msg : String) := failure ("error: " ++ msg ++ "\n\nFor more information, try '--help'.")

def usage (cmd : String) :=
  let s := (((Assets.helpText cmd).splitOn "\n")[2]?).getD ""
  if ["config get","explain","import"].contains cmd then s.replace " [OPTIONS]" "" else s

def desc (k : String) :=
  if k == "shell" then "[SHELL]"
  else if k == "respect-gitignore" then "--respect-gitignore[=<RESPECT_GITIGNORE>]"
  else if ["enable","disable","extend-enable","extend-disable","exclude","include","color","config","output","output-format",
           "flavor","stdin-filename","cache-dir","fail-on","category","format","port"].contains k then
    "--" ++ k ++ " <" ++ k.toUpper.replace "-" "_" ++ ">"
  else "--" ++ k

def takes (k : String) : Bool := (desc k).contains " <"
def badVal (k : String) (val : Option String) :=
  let reason := match val with
    | some v => s!"invalid value '{v}' for '{desc k}'"
    | none => s!"a value is required for '{desc k}' but none was supplied"
  let opts := possible k
  err (reason ++ if opts.isEmpty then "" else s!"\n  [possible values: {opts}]")

def unwrap (cmd a : String) : List String := Id.run do
  if a.startsWith "--" || !a.startsWith "-" || a == "-" then return [a]
  let mut items := []
  let mut tail := ""
  for ch in (cut a 1).toList do
    if !tail.isEmpty then tail := tail.push ch
    else
      let k := match ch with
        | 'V' => "version" | 'h' => "help"
        | 'f' => if cmd == "rule" then "fixable" else "fix"
        | 'q' => "quiet" | 'v' => "verbose" | 's' => "silent"
        | 'l' => if cmd == "completions" then "list" else "list-rules"
        | 'w' => "watch" | 'd' => "disable" | 'e' => "enable"
        | 'c' => if cmd == "server" then "config" else "category"
        | 'o' => if cmd == "rule" then "output-format" else "output"
        | _ => ""
      if k.isEmpty || !(Assets.helpText cmd).contains ("-" ++ String.singleton ch ++ ",") then
        items := ("-" ++ String.singleton ch) :: items
      else
        items := ("--" ++ k) :: items
        if takes k then tail := "="
  return items.reverse ++ (if tail.length > 1 then [cut tail (if tail.startsWith "==" then 2 else 1)] else [])

def unexpected (cmd a : String) : Result :=
  let more := if ["check","fmt","config get","rule","explain","import","completions"].contains cmd && a.startsWith "--" then
    s!"  tip: to pass '{a}' as a value, use '-- {a}'\n\n" else ""
  if a == "--no-respect-gitignore" then
    err s!"unexpected argument '{a}' found\n\n  tip: a similar argument exists: '--respect-gitignore'\n\nUsage: executable {cmd} --respect-gitignore[=<RESPECT_GITIGNORE>] [PATHS]..."
  else err s!"unexpected argument '{a}' found\n\n{more}{usage cmd}"

def parse (argv : List String) : Except Result Cli := do
  let mut cmd := ""
  let mut args := []
  let mut opts : Options := []
  let mut trailing := false
  let mut pending := ""
  let mut showHelp := false
  let mut conflict := ""
  let globals := ["config","isolated","no-config"]
  for raw in argv do
    for a in (if trailing then [raw] else unwrap cmd raw) do
      if !pending.isEmpty then
        if a.startsWith "-" && a != "-" then throw (badVal pending none)
        opts := (pending,a)::opts
        pending := ""
      else if !trailing && a == "--" then trailing := true
      else if !trailing && a.startsWith "-" && a != "-" then
        let parts := a.splitOn "="
        let flag := parts.headD ""
        let k := if flag == "--rules" then "enable" else cut flag 2
        if flag == "--help" then throw (success (Assets.helpText cmd))
        if cmd.isEmpty && flag == "--version" then throw (success "rumdl 0.1.13\n")
        let help := Assets.helpText cmd
        if !flag.startsWith "--" || ![" ","\n","["].any (fun s => help.contains ("--" ++ k ++ s)) then
          throw (unexpected cmd flag)
        if has opts k then throw (err s!"the argument '{desc k}' cannot be used multiple times\n\n{usage cmd}")
        if globals.contains k then
          if let some (old,_) := opts.find? (fun x => globals.contains x.1) then
            conflict := s!"the argument '{desc old}' cannot be used with '{desc k}'\n\n" ++ (usage cmd).replace "[OPTIONS]" (desc old)
        if takes k && parts.length == 1 then pending := k
        else opts := (k, if parts.length == 1 then "true" else String.intercalate "=" parts.tail) :: opts
      else if cmd.isEmpty || cmd == "config" || cmd == "schema" then
        if a == "help" then showHelp := true
        else
          let next := strip (cmd ++ " " ++ a)
          if (Assets.helpText next).isEmpty then throw (err s!"unrecognized subcommand '{a}'\n\n{usage cmd}")
          cmd := next
      else if ["check","fmt"].contains cmd ||
          (args.isEmpty && ["rule","config get","explain","import","completions"].contains cmd) then
        args := a :: args
      else throw (unexpected cmd a)
  if !pending.isEmpty then throw (badVal pending none)
  if showHelp then throw (success (Assets.helpText cmd))
  if cmd.isEmpty || cmd == "schema" then throw { code := 2, err := Assets.helpText cmd }
  if !conflict.isEmpty then throw (err (if args.isEmpty then conflict else conflict.replace "[PATHS]" "<PATHS>"))
  for (k,v) in opts do
    let ps := possible k
    if !(cmd == "rule" && k == "output-format") && !ps.isEmpty && !(csv ps).contains v then throw (badVal k (some v))
  if cmd == "completions" && !args.isEmpty && !(csv (possible "shell")).contains (args.headD "") then
    throw (badVal "shell" args.head?)
  if args.isEmpty && ["import","explain","config get"].contains cmd then
    let arg := if cmd == "import" then "FILE" else if cmd == "explain" then "RULE" else "KEY"
    throw (err s!"the following required arguments were not provided:\n  <{arg}>\n\n{usage cmd}")
  if has opts "fix" && has opts "diff" then
    throw (failure "Error: --diff and --fix cannot be used together\nUse --diff to preview changes, or --fix to apply them")
  if has opts "fix" && has opts "check" then
    throw (failure "Error: --check and --fix cannot be used together\nUse --check to verify formatting without changes, or --fix to apply them")
  return ⟨cmd,args.reverse,opts⟩

end Rum.Args
