import Argc.Types
import Argc.Completions
import Argc.Actions
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
namespace Argc.Front

open Argc.Types Argc.Actions LojitaCtx.Posix

def cliHelp := "A bash cli framework, also a bash-based command runner - https://github.com/sigoden/argc\n\nUSAGE:\n    argc --argc-eval <FILE> <ARGS~>            Use `eval \"$(argc --argc-eval \"$0\" \"$@\")\"`\n    argc --argc-create <RECIPES~>              Create a boilerplate argcfile\n    argc --argc-run <FILE> <ARGS~>             Run an argc-based script\n    argc --argc-build <FILE> <OUTPATH?>        Generate bashscript without argc dependency\n    argc --argc-mangen <FILE> <OUTDIR>         Generate man pages\n    argc --argc-completions <SHELL> <CMDS>     Generate shell completion scripts\n    argc --argc-compgen <SHELL> <FILE> <ARGS>  Generate completion candidates\n    argc --argc-export <FILE>                  Export command line definitions as json\n    argc --argc-parallel <FILE> <ARGS~>        Run functions in parallel\n    argc --argc-script-path                    Print current argcfile path\n    argc --argc-shell-path                     Print current shell path\n    argc --argc-help                           Print help information\n    argc --argc-version                        Print version information\n\n"

def defaultNames := ["Argcfile.sh","Argcfile","argcfile.sh","argcfile","ARGCFILE.sh","ARGCFILE"]
def runnerNames (e : Env) := (getKV e "ARGC_SCRIPT_NAME").toList ++ defaultNames
def normalizePath (p : String) : String :=
  let parts := (p.splitOn "/").foldl (fun (acc : List String) part =>
    if part.isEmpty || part == "." then acc else if part == ".." then acc.drop 1 else part :: acc) []
  let val := String.intercalate "/" parts.reverse
  if p.startsWith "/" then "/" ++ val else if val.isEmpty then "." else val

def atCwd (cfg : Config) (p : String) := normalizePath (joinPath cfg.cwd p)

def findIn (paths : List String) (k : Option String → Job) : Job :=
  match paths with
  | [] => k none
  | p :: ps => .ask (.stat p) (fun | .ok _ => k (some p) | _ => findIn ps k)

def ancestors (cwd : String) : List String :=
  let pieces := (cwd.splitOn "/").filter (!·.isEmpty)
  (List.range (pieces.length+1)).map fun n => "/" ++ String.intercalate "/" (pieces.take (pieces.length - n))

def findRunner (cfg : Config) (walk : Bool) (k : Option String → Job) : Job :=
  let dirs := if walk then ancestors cfg.cwd else [cfg.cwd]
  findIn (dirs.flatMap (fun d => (runnerNames cfg.env).map (joinPath d))) k

def shellPath (cfg : Config) (k : String → Job) : Job :=
  match getKV cfg.env "ARGC_SHELL_PATH" with
  | some p => .ask (.stat p) (fun | .ok _ => k p | _ => failure ("Invalid ARGC_SHELL_PATH, '" ++ p ++ "' does not exist"))
  | none =>
    let paths := ((getKV cfg.env "PATH").getD "/usr/bin:/bin").splitOn ":"
    findIn (paths.map (fun path => joinPath path "bash")) (fun
      | some p => k p
      | none => failure "Bash not found")

def boilerplate (recipes : List String) : String :=
  "#!/usr/bin/env bash\n\nset -e\n\n" ++ String.join (recipes.map fun x =>
    "# @cmd\n" ++ x ++ "() {\n    echo TODO " ++ x ++ "\n}\n\n") ++
    "# See more details at https://github.com/sigoden/argc\neval \"$(argc --argc-eval \"$0\" \"$@\")\"\n"

def cause (msg reason : String) := msg ++ "\n\nCaused by:\n    " ++ reason

def createFile (cfg : Config) (recipes : List String) : Job :=
  findRunner cfg false fun
    | some p => failure ("Already exist " ++ p)
    | none =>
      let name := (getKV cfg.env "ARGC_SCRIPT_NAME").getD "Argcfile.sh"
      .ask (.writeAs name (boilerplate recipes) 0o644 .exclusive) fun
        | .ok _ => output (name ++ " has been successfully created.\n")
        | .err e => failure (cause ("Failed to create " ++ name) (errDesc e))
        | _ => failure ("Failed to create " ++ name)

def missingMsg (evalMode : Bool) (msg : String) : Job :=
  if evalMode then output ("echo 'Error: " ++ msg.replace "'" "'\\''" ++ "'\nexit 1\n") else failure msg

def readScript (path : String) (evalMode : Bool) (k : String → Job) : Job :=
  let msg := "Failed to load script at '" ++ path ++ "'"
  let bad := fun reason => if evalMode then missingMsg true msg else failure (cause msg reason)
  .ask (.read path) fun
    | .ok bs => match String.fromUTF8? bs.toByteArray with
      | some src => k src
      | none => bad "stream did not contain valid UTF-8"
    | .err e => bad (errDesc e)
    | _ => bad (errDesc .EIO)

def shQuote (s : String) : String :=
  if !s.isEmpty && s.toList.all (fun c => c.toNat > 32 && c.toNat != 127 && !"\"#$%&'()*;<=>?[\\`|~".toList.contains c)
  then s else "'" ++ s.replace "'" "'\\''" ++ "'"

def runnerEvalPrefix (cfg : Config) (path : String) :=
  if (runnerNames cfg.env).contains (baseName path) then
    let d := dirName (atCwd cfg path)
    let orig := (getKV cfg.env "ARGC_PWD").getD cfg.cwd
    (if orig == d then "" else "cd " ++ shQuote d ++ "\n") ++ "export ARGC_PWD=" ++ shQuote orig ++ "\n"
  else ""

abbrev FileDispatch := String → List String → Job
abbrev RunFile := String → List String → Bool → Job

def dispatch (cfg : Config) (mode : FileDispatch) (run : RunFile) : Job :=
  let rest := cfg.args.drop 1
  let key := cfg.args.head?.getD ""
  if key.startsWith "--argc-" then
    match key with
    | "--argc-help" => output cliHelp
    | "--argc-version" => output "argc 1.23.0\n"
    | "--argc-shell-path" => shellPath cfg (fun p => output (p ++ "\n"))
    | "--argc-create" => createFile cfg rest
    | "--argc-script-path" => findRunner cfg true (fun | none => failure "Argcfile not found." | some p => output (p ++ "\n"))
    | "--argc-completions" => match rest with
      | [] => failure "Usage: argc --argc-completions <SHELL> [CMDS]..."
      | sh :: cmds =>
        if sh == "generic" || Argc.Completions.shellNames.contains sh then output (Argc.Completions.textFor sh cmds)
        else failure "The provided shell is either invalid or missing, must be one of bash,elvish,fish,nushell,powershell,xonsh,zsh,tcsh"
    | "--argc-run" => match rest with
      | [] => failure "No script file provided"
      | p :: args => run p args false
    | "--argc-parallel" => if rest.length < 2 then failure "Usage: argc --argc-parallel <SCRIPT> <ARGS>..." else mode key rest
    | "--argc-compgen" => mode key rest
    | "--argc-eval" | "--argc-build" | "--argc-export" | "--argc-mangen" =>
      if rest.isEmpty then missingMsg (key == "--argc-eval") "No script file provided" else mode key rest
    | _ => failure ("Unknown option `" ++ key ++ "`")
  else shellPath cfg fun _ => findRunner cfg true fun
    | none => failure "Argcfile not found, try `argc --argc-help` for help."
    | some p => run p cfg.args true

end Argc.Front
