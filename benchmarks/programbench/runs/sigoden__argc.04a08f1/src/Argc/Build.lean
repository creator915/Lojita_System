import Argc.Types
import Argc.Wrap
import Argc.Display
import Argc.BuildParam
import Argc.BuildTemplates
import Argc.BuildCommand
namespace Argc.Build
open Argc.Types Argc.BuildParam Argc.BuildCommand

def runFn (s : Script) (cmdText : String) : String :=
  let dotenv := (s.root.getMeta "dotenv").toList.map fun file =>
    "    _argc_load_dotenv " ++ word (if file.isEmpty then ".env" else file)
  let conditionalLine := fun (enabled : Bool) (line : String) => if enabled then [line] else []
  String.intercalate "\n" (
    ["_argc_run() {",
     "    if [[ \"${1:-}\" == \"___internal___\" ]]; then",
     "        _argc_die \"error: unsupported ___internal___ command\"",
     "    fi",
     "    if [[ \"${OS:-}\" == \"Windows_NT\" ]] && [[ -n \"${MSYSTEM:-}\" ]]; then",
     "        set -o igncr",
     "    fi",
     "    argc__args=(\"$(basename \"$0\" .sh)\" \"$@\")",
     "    argc__positionals=()", "    _argc_index=1", "    _argc_len=\"${#argc__args[@]}\""] ++
    dotenv ++ ["    _argc_required_flag_options=()", "    _argc_required_envs=()",
               "    _argc_tools=()", "    _argc_parse"] ++
    conditionalLine (cmdText.contains "_argc_required_flag_options")
      "    _argc_require_params \"error: the following required arguments were not provided:\" \"${_argc_required_flag_options[@]}\"" ++
    conditionalLine (cmdText.contains "_argc_required_envs")
      "    _argc_require_params \"error: the following required environments were not provided:\" \"${_argc_required_envs[@]}\"" ++
    conditionalLine (cmdText.contains "_argc_tools") "    _argc_require_tools \"${_argc_tools[@]}\"" ++
    conditionalLine (s.functions.contains "_argc_before") "    _argc_before" ++
    ["    if [ -n \"${argc__fn:-}\" ]; then", "        $argc__fn \"${argc__positionals[@]}\""] ++
    conditionalLine (s.functions.contains "_argc_after") "    _argc_after" ++
    ["    fi", "}"])

def helpers (s : Script) (cmdText : String) : List String := Id.run do
  let used := fun (k : String) => cmdText.contains ("_argc_" ++ k)
  let items := [
    (used "take_args", BuildTemplates.takeArgs),
    (used "match_positionals", BuildTemplates.matchPositionals),
    (used "split_positionals", BuildTemplates.splitPositionals),
    (used "validate_choices", BuildTemplates.validateChoices),
    (used "check_bool", BuildTemplates.checkBool),
    (used "maybe_flag_option" || used "take_args", BuildTemplates.maybeFlagOption),
    ((s.root.getMeta "dotenv").isSome, BuildTemplates.loadDotenv),
    (used "required_flag_options" || used "required_envs", BuildTemplates.requireParams),
    (used "tools", BuildTemplates.requireTools)]
  return (items.filter (·.1)).map Prod.snd ++ [BuildTemplates.die]

def block (help : Script → Cmd → String) (s : Script) : String :=
  let cmdText := String.intercalate "\n\n" (commandTree help s s.cmds.length s.root [])
  String.intercalate "\n\n" ([BuildTemplates.header, runFn s cmdText, cmdText] ++
    helpers s cmdText ++ ["_argc_run \"$@\"", "# ARGC-BUILD }"])

-- Retain verbatim user lines on either side of the insertion point. A new marker
-- supersedes an earlier one; old generated regions are never carried forward.
structure Splice where
  beforeRev : List String := []
  afterRev : List String := []
  marked : Bool := false
  skipping : Bool := false

def trimSpace (c : Char) : Bool :=
  let n := c.toNat
  (9 <= n && n <= 13) || n == 32 || n == 0x85 || n == 0xa0 || n == 0x1680 ||
  (0x2000 <= n && n <= 0x200a) || n == 0x2028 || n == 0x2029 ||
  n == 0x202f || n == 0x205f || n == 0x3000

def evalLine (line : String) : Bool :=
  if !line.contains " --argc-eval " then false else
    let front := line.toList.dropWhile trimSpace
    let trimmed := String.ofList ((front.reverse.dropWhile trimSpace).reverse)
    trimmed.startsWith "eval" && trimmed.contains " --argc-eval "

def spliceLine (acc : Splice) (line : String) : Splice :=
  let opens := line.contains "# ARGC-BUILD {"
  if opens then
    { beforeRev := acc.afterRev ++ acc.beforeRev, afterRev := [], marked := true, skipping := true }
  else if acc.skipping then { acc with skipping := !(line.contains "# ARGC-BUILD }") }
  else if evalLine line then
    { beforeRev := acc.afterRev ++ acc.beforeRev, afterRev := [], marked := true, skipping := false }
  else { acc with afterRev := line :: acc.afterRev }

def embed (source generated : String) : String :=
  let loc := (source.splitOn "\n").foldl spliceLine {}
  if loc.marked then String.intercalate "\n" (loc.beforeRev.reverse ++ [generated] ++ loc.afterRev.reverse)
  else source ++ "\n" ++ generated

def build (s : Script) : String := embed s.source (block Argc.Display.helpText s)

def buildFor (s : Script) (env : Env) := match termWidth? env with
  | some w => embed s.source (block (fun script cmd => Argc.Wrap.helpTextAt script cmd w) s)
  | none => build s

end Argc.Build
