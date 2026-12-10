import Argc.Types
import Argc.BuildParam
namespace Argc.BuildCommand
open Argc.Types Argc.BuildParam

def bashFn (base : String) (c : Cmd) : String :=
  String.intercalate "_" (("_argc_" ++ base) :: c.path)

def cliName (s : Script) (c : Cmd) : String :=
  String.intercalate "-" (s.name :: c.path)

def cmdNames (c : Cmd) : List String := c.name :: c.aliases

def hasVersion (c : Cmd) : Bool := c.path.isEmpty || (c.getMeta "version").isSome

def dashArm : Lines := caseArm ["--"]
  ["_argc_dash=\"${#argc__positionals[@]}\"",
   "argc__positionals+=(\"${argc__args[@]:$((_argc_index + 1))}\")",
   "_argc_index=$_argc_len", "break"]

def builtinNames (c : Cmd) (id short : String) : List String :=
  let conflict := c.opts.any (fun p => p.id != id && (optNames p).contains short)
  ["--" ++ id, "-" ++ id] ++ (if conflict then [] else [short])

def builtins (c : Cmd) (subs : List Cmd) : Lines :=
  let delegated := subs.isEmpty && c.opts.isEmpty && c.args.length == 1 && c.args.any (·.terminated)
  (if delegated then [] else caseArm (builtinNames c "help" "-h") [bashFn "usage" c]) ++
  (if hasVersion c then caseArm (builtinNames c "version" "-V") [bashFn "version" c] else []) ++
  (if delegated then [] else dashArm)

def subcommands (subs : List Cmd) : Lines := subs.flatMap fun sub =>
  caseArm (cmdNames sub) [nextIndex, "_argc_action=" ++ bashFn "parse" sub, "break"]

def helpArm (c : Cmd) (subs : List Cmd) : Lines :=
  if subs.isEmpty then [] else
  caseArm ["help"] (
    ["local help_arg=\"${argc__args[$((_argc_index + 1))]:-}\"", "case \"$help_arg\" in"] ++
    subs.flatMap (fun sub => caseArm (cmdNames sub) [bashFn "usage" sub]) ++
    caseArm ["\"\""] [bashFn "usage" c] ++
    caseArm ["*"] ["_argc_die \"error: invalid value \\`$help_arg\\` for \\`<command>\\`\"$'\\n'\"  [possible values: $_argc_subcmds]\""] ++
    ["esac"])

def consumePositional (c : Cmd) : Lines :=
  ["argc__positionals+=(\"$_argc_item\")", nextIndex] ++
    (if (c.args.getLast?.map (·.terminated)).getD false then
       ["if [[ \"${#argc__positionals[@]}\" -ge " ++ toString (c.args.length - 1) ++ " ]]; then",
        "    argc__positionals+=(\"${argc__args[@]:_argc_index}\")",
        "    _argc_index=$_argc_len", "fi"]
     else [])

def otherwiseArm (s : Script) (c : Cmd) (subs : List Cmd) : Lines :=
  let guardOpt := if c.opts.isEmpty then [] else
    ["if _argc_maybe_flag_option " ++ dq (signChars c) ++ " \"$_argc_item\"; then",
     "    _argc_die \"error: unexpected argument \\`$_argc_key\\` found\"", "fi"]
  let accept := if !subs.isEmpty && c.args.isEmpty then
    match subs.find? (fun d => (d.getMeta "default-subcommand").isSome) with
    | some d => ["if [[ \"${#argc__positionals[@]}\" -eq 0 ]]; then",
                  "    _argc_action=" ++ bashFn "parse" d, "    break", "fi"]
    | none => ["_argc_die \"error: \\`" ++ cliName s c ++
               "\\` requires a subcommand but one was not provided\"$'\\n'\"  [subcommands: $_argc_subcmds]\""]
    else consumePositional c
  caseArm ["*"] (guardOpt ++ accept)

def matchLoop (s : Script) (c : Cmd) (subs : List Cmd) : Lines :=
  let arms := builtins c subs ++ c.opts.flatMap (fun p => optionCase p (signChars c)) ++
    subcommands subs ++ helpArm c subs ++ otherwiseArm s c subs
  ["local _argc_key _argc_action",
   "local _argc_subcmds=" ++ dq (String.intercalate ", " (subs.flatMap cmdNames)),
   "while [[ $_argc_index -lt $_argc_len ]]; do"] ++
  pad (["_argc_item=\"${argc__args[_argc_index]}\"", "_argc_key=\"${_argc_item%%=*}\"",
        "case \"$_argc_key\" in"] ++ arms ++ ["esac"]) ++ ["done"]

def finishCommand (c : Cmd) (subs : List Cmd) : Lines :=
  if !subs.isEmpty && c.args.isEmpty && c.fn.isEmpty then [bashFn "usage" c] else
    (if !c.fn.isEmpty then ["argc__fn=" ++ c.fn] else []) ++
    ["if [[ \"${argc__positionals[0]:-}\" == \"help\" ]] && [[ \"${#argc__positionals[@]}\" -eq 1 ]]; then",
     "    " ++ bashFn "usage" c, "fi"] ++
    positionals c.args ++ environments c.envs

def parseFn (s : Script) (c : Cmd) (tools : List String) : String :=
  let subs := s.children c
  let reset := !c.path.isEmpty && (s.root.getMeta "inherit-flag-options").isSome
  let body := matchLoop s c subs ++ c.opts.flatMap bindOption ++ c.opts.flatMap defaultOption ++
    requiredOptions c.opts reset ++
    (if tools.isEmpty then [] else ["_argc_tools=(" ++ words tools ++ ")"]) ++
    ["if [[ -n \"${_argc_action:-}\" ]]; then", "    $_argc_action", "else"] ++
    pad (finishCommand c subs) ++ ["fi"]
  String.intercalate "\n" ([bashFn "parse" c ++ "() {"] ++ pad body ++ ["}"])

def usageFn (c : Cmd) (help : String) : String :=
  bashFn "usage" c ++ "() {\n    cat <<-'EOF'\n" ++ help ++ "EOF\n    exit\n}"

def versionFn (s : Script) (c : Cmd) : String :=
  bashFn "version" c ++ "() {\n    echo " ++ cliName s c ++ " " ++
    (c.getMeta "version").getD "0.0.0" ++ "\n    exit\n}"

def commandFns (s : Script) (c : Cmd) (help : String) (tools : List String) : List String :=
  [usageFn c help] ++ (if hasVersion c then [versionFn s c] else []) ++ [parseFn s c tools]

def toolList (c : Cmd) (inheritedTools : List String) : List String :=
  let localTools := (c.getMeta "require-tools").getD ""
  if localTools.isEmpty then inheritedTools else (inheritedTools ++ localTools.splitOn ",").eraseDups

-- Preorder follows the command hierarchy, even when declarations for siblings and
-- grandchildren are interleaved in the Bash source. Each descent adds a path component.
def commandTree (help : Script → Cmd → String) (s : Script) (depth : Nat) (c : Cmd)
    (inheritedTools : List String) : List String :=
  let tools := toolList c inheritedTools
  let here := commandFns s c (help s c) tools
  match depth with
  | 0 => here
  | n + 1 => here ++ (s.children c).flatMap (fun d => commandTree help s n d tools)

end Argc.BuildCommand
