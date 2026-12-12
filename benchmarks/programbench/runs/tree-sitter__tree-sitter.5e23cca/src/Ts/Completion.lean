import Ts.Types
import Ts.Commands
namespace Ts.Completion
open Ts.Types Ts.Commands

def names (f : Flag) := (if f.short == "" then [] else ["-" ++ f.short]) ++ ["--" ++ f.key]
def description (f : Flag) := ((f.desc.splitOn " [").headD "").replace "\n" " "
def ordered (cmd : String) :=
  let fs := allFlags cmd
  fs.filter (·.arg != "") ++ fs.filter (·.arg == "")
def byName := commands.mergeSort (· ≤ ·)
def takesFile (k : String) := ["grammar-path","output","libdir","lib-path","paths","config-path","subdir","captures-path","query-paths","export"].contains k

def psEntry (s help : String) (value : Bool) : String :=
  let label := if s.length == 2 && s.toLower != s then s ++ " " else s
  "            [CompletionResult]::new('" ++ s ++ "', '" ++ label ++ "', [CompletionResultType]::Parameter" ++
  (if value then "Value" else "Name") ++ ", '" ++ help ++ "')\n"

def candidates (ps : Bool) (cmd : String) : String := Id.run do
  let key := if cmd.isEmpty then "tree-sitter" else "tree-sitter;" ++ cmd
  let mut out := if ps then "        '" ++ key ++ "' {\n" else "        &'" ++ key ++ "'= {\n"
  let entry := fun s (desc : String) isCmd =>
    let d := desc.replace "'" "''"
    if ps then psEntry s d isCmd else "            cand " ++ s ++ " '" ++ d ++ "'\n"
  for f in ordered cmd do
    for x in names f do out := out ++ entry x (description f) false
  if cmd.isEmpty then
    for x in commands do out := out ++ entry x (summary x) true
  return out ++ (if ps then "            break\n" else "") ++ "        }\n"

def power := "\nusing namespace System.Management.Automation\nusing namespace System.Management.Automation.Language\n\nRegister-ArgumentCompleter -Native -CommandName 'tree-sitter' -ScriptBlock {\n    param($wordToComplete, $commandAst, $cursorPosition)\n\n    $commandElements = $commandAst.CommandElements\n    $command = @(\n        'tree-sitter'\n        for ($i = 1; $i -lt $commandElements.Count; $i++) {\n            $element = $commandElements[$i]\n            if ($element -isnot [StringConstantExpressionAst] -or\n                $element.StringConstantType -ne [StringConstantType]::BareWord -or\n                $element.Value.StartsWith('-') -or\n                $element.Value -eq $wordToComplete) {\n                break\n        }\n        $element.Value\n    }) -join ';'\n\n    $completions = @(switch ($command) {\n" ++
  String.join (("" :: commands).map (candidates true)) ++ "    })\n\n    $completions.Where{ $_.CompletionText -like \"$wordToComplete*\" } |\n        Sort-Object -Property ListItemText\n}\n"
def elvish := "\nuse builtin;\nuse str;\n\nset edit:completion:arg-completer[tree-sitter] = {|@words|\n    fn spaces {|n|\n        builtin:repeat $n ' ' | str:join ''\n    }\n    fn cand {|text desc|\n        edit:complex-candidate $text &display=$text' '(spaces (- 14 (wcswidth $text)))$desc\n    }\n    var command = 'tree-sitter'\n    for word $words[1..-1] {\n        if (str:has-prefix $word '-') {\n            break\n        }\n        set command = $command';'$word\n    }\n    var completions = [\n" ++
  String.join (("" :: commands).map (candidates false)) ++ "    ]\n    $completions[$command]\n}\n"

def fish : String := Id.run do
  let mut out := "# Print an optspec for argparse to handle cmd's options that are independent of any subcommand.\nfunction __fish_tree_sitter_global_optspecs\n\tstring join \\n h/help V/version\nend\n\nfunction __fish_tree_sitter_needs_command\n\t# Figure out if the current invocation already has a command.\n\tset -l cmd (commandline -opc)\n\tset -e cmd[1]\n\targparse -s (__fish_tree_sitter_global_optspecs) -- $cmd 2>/dev/null\n\tor return\n\tif set -q argv[1]\n\t\t# Also print the command, so this can be used to figure out what it is.\n\t\techo $argv[1]\n\t\treturn 1\n\tend\n\treturn 0\nend\n\nfunction __fish_tree_sitter_using_subcommand\n\tset -l cmd (__fish_tree_sitter_needs_command)\n\ttest -z \"$cmd\"\n\tand return 1\n\tcontains -- $cmd[1] $argv\nend\n\n"
  let esc := fun (d : String) => "'" ++ ((d.replace "\\" "\\\\").replace "'" "\\'") ++ "'"
  for cmd in ""::commands do
    let line := "complete -c tree-sitter -n \"__fish_tree_sitter_" ++
      (if cmd.isEmpty then "needs_command" else "using_subcommand " ++ cmd) ++ "\" "
    for f in ordered cmd do
      let short := if f.short.isEmpty then "" else "-s " ++ f.short ++ " "
      out := out ++ line ++ short ++ "-l " ++ f.key ++ " -d " ++ esc (description f)
      if f.arg != "" then
        out := out ++ " -r"
        if takesFile f.key then out := out ++ " -F"
        else if !(values f).isEmpty then
          out := out ++ " -f -a \"" ++ String.intercalate "\n" ((values f).map (· ++ "\\t''")) ++ "\""
      out := out ++ "\n"
    if cmd == "" then
      for x in commands do out := out ++ line ++ "-f -a \"" ++ x ++ "\" -d " ++ esc (summary x) ++ "\n"
  return out

def positionals (cmd : String) : Assoc :=
  let source := ("paths","The source file(s) to use")
  match cmd with
  | "generate" => [("grammar_path","The path to the grammar file")]
  | "build" => [("path","The path to the grammar directory")]
  | "version" => [("version","The version to bump to")]
  | "query" => [("query_path","Path to a file with queries"), source]
  | "parse" | "tags" | "highlight" => [source]
  | _ => []

def nuLine (lhs rhs : String) := "    " ++ lhs ++ indent (max 1 (26-lhs.length)) ++ "# " ++ rhs ++ "\n"
def nu : String := Id.run do
  let mut out := "module completions {\n\n"
  for cmd in ""::commands do
    let title := if cmd.isEmpty then "Generates and tests parsers" else summary cmd
    let target := if cmd.isEmpty then "tree-sitter" else quote ("tree-sitter " ++ cmd)
    let key := fun (f : Flag) => quote ("nu-complete tree-sitter " ++ cmd ++ " " ++ f.key)
    for f in allFlags cmd do
      if !(values f).isEmpty then
        out := out ++ "  def " ++ key f ++ " [] {\n    [ " ++ String.intercalate " " ((values f).map quote) ++ " ]\n  }\n\n"
    out := out ++ "  # " ++ title ++ "\n  export extern " ++ target ++ " [\n"
    for f in allFlags cmd do
      let lhs := "--" ++ f.key ++ if f.short.isEmpty then "" else "(-" ++ f.short ++ ")"
      let ty := if f.arg == "" then "" else if takesFile f.key then ": path"
        else if (values f).isEmpty then ": string" else ": string@" ++ key f
      out := out ++ nuLine (lhs ++ ty) (description f)
    for (k,d) in positionals cmd do
      let lhs := match k with
        | "query_path" => k ++ ": path"
        | "version" => k ++ "?: string"
        | "paths" => "...paths: path"
        | _ => k ++ "?: path"
      out := out ++ nuLine lhs d
    out := out ++ "  ]\n\n"
  return out ++ "}\n\nexport use completions *\n"

def bashId (cmd : String) := "tree__sitter" ++ if cmd == "" then "" else "__" ++ cmd.replace "-" "__"
def bash : String := Id.run do
  let mut out := "_tree-sitter() {\n    local i cur prev opts cmd\n    COMPREPLY=()\n    if [[ \"${BASH_VERSINFO[0]}\" -ge 4 ]]; then\n        cur=\"$2\"\n    else\n        cur=\"${COMP_WORDS[COMP_CWORD]}\"\n    fi\n    prev=\"$3\"\n    cmd=\"\"\n    opts=\"\"\n\n    for i in \"${COMP_WORDS[@]:0:COMP_CWORD}\"\n    do\n        case \"${cmd},${i}\" in\n            \",$1\")\n                cmd=\"tree__sitter\"\n                ;;\n"
  for x in byName do
    out := out ++ "            tree__sitter," ++ x ++ ")\n                cmd=\"" ++ bashId x ++ "\"\n                ;;\n"
  out := out ++ "            *)\n                ;;\n        esac\n    done\n\n    case \"${cmd}\" in\n"
  for cmd in ""::byName do
    let fs := allFlags cmd
    let opts := ((fs.filter (·.short != "")).map ("-" ++ ·.short)) ++ fs.map ("--" ++ ·.key)
    let args := if cmd == "" then commands else (positionals cmd).map fun (k,_) =>
      if k == "query_path" then "<QUERY_PATH>" else "[" ++ k.toUpper ++ "]" ++ if k == "paths" then "..." else ""
    out := out ++ "        " ++ bashId cmd ++ ")\n            opts=\"" ++ String.intercalate " " (opts ++ args) ++
      "\"\n            if [[ ${cur} == -* || ${COMP_CWORD} -eq " ++ (if cmd == "" then "1" else "2") ++
      " ]] ; then\n                COMPREPLY=( $(compgen -W \"${opts}\" -- \"${cur}\") )\n                return 0\n            fi\n            case \"${prev}\" in\n"
    for f in fs do
      if f.arg == "" then continue
      let arg := if (values f).isEmpty then "-f" else "-W \"" ++ String.intercalate " " (values f) ++ "\" --"
      for k in (names f).reverse do
        out := out ++ "                " ++ k ++ ")\n                    COMPREPLY=($(compgen " ++ arg ++ " \"${cur}\"))\n                    return 0\n                    ;;\n"
    out := out ++ "                *)\n                    COMPREPLY=()\n                    ;;\n            esac\n            COMPREPLY=( $(compgen -W \"${opts}\" -- \"${cur}\") )\n            return 0\n            ;;\n"
  return out ++ "    esac\n}\n\nif [[ \"${BASH_VERSINFO[0]}\" -eq 4 && \"${BASH_VERSINFO[1]}\" -ge 4 || \"${BASH_VERSINFO[0]}\" -gt 4 ]]; then\n    complete -F _tree-sitter -o nosort -o bashdefault -o default tree-sitter\nelse\n    complete -F _tree-sitter -o bashdefault -o default tree-sitter\nfi\n"

def zConflict (cmd k : String) :=
  match cmd, k with
  | "generate","report-states-for-rule" => "(--json --json-summary)"
  | "generate","json" => "(--json-summary --report-states-for-rule)"
  | "generate","json-summary" => "(--json --report-states-for-rule)"
  | "parse","stat" => "(--json -j --json-summary)"
  | "parse","json" => "(-j --json-summary -s --stat)"
  | "parse","json-summary" => "(--json -s --stat)"
  | "version","bump" => "()"
  | _,"test-number" => "(--paths)"
  | _,"grammar-path" => if (flags cmd).any (·.key == "rebuild") then "(-r --rebuild)" else ""
  | _,"skip" | "parse","edits" | _,"query-paths" => "*"
  | _,_ => ""

def zEscape (s : String) :=
  let t := ["\\","[","]","`",":"].foldl (fun (t : String) x => t.replace x ("\\" ++ x)) s
  t.replace "'" "'\\''"
def zLine (s : String) := "'" ++ s ++ "' \\\n"
def zsh : String := Id.run do
  let mut out := "#compdef tree-sitter\n\nautoload -U is-at-least\n\n_tree-sitter() {\n    typeset -A opt_args\n    typeset -a _arguments_options\n    local ret=1\n\n    if is-at-least 5.2; then\n        _arguments_options=(-s -S -C)\n    else\n        _arguments_options=(-s -C)\n    fi\n\n    local context curcontext=\"$curcontext\" state line\n    _arguments \"${_arguments_options[@]}\" : \\\n'-h[Print help]' \\\n'--help[Print help]' \\\n'-V[Print version]' \\\n'--version[Print version]' \\\n\":: :_tree-sitter_commands\" \\\n\"*::: :->tree-sitter\" \\\n&& ret=0\n    case $state in\n    (tree-sitter)\n        words=($line[1] \"${words[@]}\")\n        (( CURRENT += 1 ))\n        curcontext=\"${curcontext%:*:*}:tree-sitter-command-$line[1]:\"\n        case $line[1] in\n            "
  for cmd in commands do
    out := out ++ "(" ++ cmd ++ ")\n" ++ "_arguments \"${_arguments_options[@]}\" : \\\n"
    for f in ordered cmd do
      let arg := String.ofList (f.arg.toList.filter fun x => x.isUpper || x == '_')
      let vs := values f
      let completer := if !vs.isEmpty then "(" ++ String.intercalate " " vs ++ ")" else if takesFile f.key then "_files" else "_default"
      let last := if arg == "" then "" else (if f.arg.startsWith "[" then "::" else ":") ++ arg ++ ":" ++ completer
      for x in names f do
        let mark := if arg == "" then "" else if x.startsWith "--" then "=" else "+"
        out := out ++ zLine (zConflict cmd f.key ++ x ++ mark ++ "[" ++ zEscape (description f) ++ "]" ++ last)
    for (x,d) in positionals cmd do
      let mark := if x == "query_path" then ":" else if x == "paths" then "*::" else "::"
      out := out ++ zLine (mark ++ x ++ " -- " ++ d ++ if x == "version" then ":_default" else ":_files")
    out := out ++ "&& ret=0\n;;\n"
  out := out ++ "        esac\n    ;;\nesac\n}\n\n(( $+functions[_tree-sitter_commands] )) ||\n_tree-sitter_commands() {\n    local commands; commands=(\n"
  for x in commands do out := out ++ zLine (x ++ ":" ++ zEscape (summary x))
  out := out ++ "    )\n    _describe -t commands 'tree-sitter commands' commands \"$@\"\n}\n"
  for cmd in byName do
    let name := "_tree-sitter__" ++ cmd ++ "_commands"
    out := out ++ "(( $+functions[" ++ name ++ "] )) ||\n" ++ name ++ "() {\n    local commands; commands=()\n    _describe -t commands 'tree-sitter " ++ cmd ++ " commands' commands \"$@\"\n}\n"
  return out ++ "\nif [ \"$funcstack[1]\" = \"_tree-sitter\" ]; then\n    _tree-sitter \"$@\"\nelse\n    compdef _tree-sitter tree-sitter\nfi\n"
  
def run (c : Ctx) : Out :=
  {stdout := match c.get "shell" with
    | "bash" => bash | "zsh" => zsh | "nushell" => nu | "fish" => fish
    | "power-shell" => power | _ => elvish}

end Ts.Completion
