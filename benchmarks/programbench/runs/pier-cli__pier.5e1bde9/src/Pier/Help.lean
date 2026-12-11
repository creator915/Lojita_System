import Pier.Types
namespace Pier.Help

def commands : List (String × String) :=
  [("add", "Add a new script to config."),
   ("config-init", "alias: init - Add a config file."),
   ("copy", "alias: cp - Copy existing alias to the new one"),
   ("edit", "Edit a script matching alias."),
   ("help", "Prints this message or the help of the given subcommand(s)"),
   ("list", "alias: ls - List scripts"),
   ("move", "alias: mv, rename - Move/rename existing alias to the new one"),
   ("remove", "alias: rm - Remove a script matching alias."),
   ("run", "Run a script matching alias."),
   ("show", "Show a script matching alias.")]

def aliases : List (String × String) :=
  [("init","config-init"), ("cp","copy"), ("ls","list"), ("mv","move"),
   ("rename","move"), ("rm","remove")]

def canonical (s : String) : Option String :=
  if (commands.lookup s).isSome then some s else aliases.lookup s

def version (cmd : String) : String :=
  (if cmd.isEmpty then "pier" else "executable-" ++ cmd) ++
    (if cmd == "help" then " \n" else " 0.1.6\n")

def usage (cmd : String) : String :=
  if cmd == "" then
    "    executable [FLAGS] [OPTIONS] <alias> [args]...\n    executable [FLAGS] [OPTIONS] <SUBCOMMAND>"
  else "    executable " ++ cmd ++ match cmd with
    | "config-init" => ""
    | "help" => " [subcommand]..."
    | "list" => " [FLAGS] [OPTIONS]"
    | "add" => " [FLAGS] [OPTIONS] --alias <alias> [--] [command]"
    | "run" => " <alias> [args]..."
    | "move" => " [FLAGS] <from-alias> <to-alias>"
    | "copy" => " <from-alias> <to-alias>"
    | _ => " <alias>"

def intro (cmd : String) : String :=
  if cmd == "" then "Benjamin Scholtz, Isak Johansson\nA simple script management CLI"
  else ((commands.lookup cmd).getD "") ++
    if cmd == "list" then
      "\n\nDisplay options are determined by priority in this order:\n\n1. List only aliases\n\n2. Show full command\n\n3. Command display with (cli option)\n\n4. Command display with (config option)"
    else ""

def flags (cmd : String) : List (String × String) :=
  let h := ("-h, --help", "Prints help information")
  let v := ("-V, --version", "Prints version information")
  match cmd with
  | "help" => []
  | "" => [h, v, ("-v, --verbose", "The level of verbosity")]
  | "list" => [("-l, --cmd_full", "Display the full command."), h,
      ("-q, --list_aliases", "Only displays aliases of the scripts."), v]
  | "move" | "add" => [("-f, --force", "Allows to overwrite the existing script"), h, v]
  | _ => [h, v]

def configHelp (long : Bool) (env : String) : String :=
  let e := "PIER_CONFIG_PATH=" ++ env ++ "]"
  if long then
    String.intercalate "\n            \n            "
      ["Sets a custom config file.", "DEFAULT PATH is otherwise determined in this order:",
       "- $PIER_CONFIG_PATH (environment variable if set)", "- pier.toml (in the current directory)",
       "- $XDG_CONFIG_HOME/pier/config.toml", "- $XDG_CONFIG_HOME/pier/config",
       "- $XDG_CONFIG_HOME/pier.toml", "- $HOME/.pier.toml", "- $HOME/.pier",
       " [env:" ++ (if e.length + 19 > 120 then "\n            " else " ") ++ e]
  else
    "Sets a custom config file [env:" ++
    (if e.length + 64 > 120 then "\n                                " else " ") ++ e

def options (cmd : String) (long : Bool) (env : String) : List (String × String) :=
  match cmd with
  | "" => [("-c, --config-file <path>", configHelp long env)]
  | "list" => [("-c, --cmd_width <cmd-width>", "The max number of characters to display from the command."),
               ("-t, --tag <tags>...", "Filter based on tags.")]
  | "add" => [("-a, --alias <alias>", "The alias or name for the script."),
              ("-d, --description <description>", "The description for the script."),
              ("-t, --tag <tags>...", "Set which tags the script belongs to.")]
  | _ => []

def positionals (cmd : String) : List (String × String) :=
  let a := ("<alias>", "The alias or name for the script.")
  match cmd with
  | "" | "run" => [a, ("<args>...", "The positional arguments to send to script.")]
  | "edit" | "remove" | "show" => [a]
  | "move" => [("<from-alias>", "The alias of the script that will be moved."),
              ("<to-alias>", "The new alias of the script.")]
  | "copy" => [("<from-alias>", "The alias of the script that will be copied."),
              ("<to-alias>", "The new alias of the copy of the script.")]
  | "help" => [("<subcommand>...", "The subcommand whose help message to display")]
  | "add" => [("<command>", "The command/script content to be executed. If this argument is not found it will open your $EDITOR\n                 for you to enter the script into.")]
  | _ => []

def sectionText (title : String) (long : Bool) (items : List (String × String)) : String :=
  if items.isEmpty then "" else
  let w := items.foldl (fun n p => max n p.1.length) 0
  "\n" ++ title ++ ":\n" ++ String.join (items.map fun (name, desc) =>
    "    " ++ name ++ String.ofList (List.replicate (w - name.length + 4) ' ') ++
    (if long then "\n            " else "") ++ desc ++ (if long && items.length > 1 then "\n\n" else "\n"))

def render (cmd : String) (wantLong : Bool) (env : String) : String :=
  let long := wantLong && (cmd == "" || cmd == "list")
  version cmd ++ intro cmd ++ "\n\nUSAGE:\n" ++ usage cmd ++ "\n" ++
    sectionText "FLAGS" long (flags cmd) ++
    sectionText "OPTIONS" long (options cmd long env) ++
    sectionText "ARGS" long (positionals cmd) ++
    (if cmd == "" then sectionText "SUBCOMMANDS" false commands else "")

end Pier.Help
