import Fetch.Types
import Fetch.Cli
namespace Fetch.Manual
open Fetch.Types Fetch.Cli

structure Flag where
  short : String
  key : String
  desc : String
  takes : Bool
  arg : String
  choices : List String

def descriptions : List String := [
  "Allows you to disable FIELD(s) from appearing in the output",
  "Hides the title",
  "Maximum NUM of authors to be shown",
  "Maximum NUM of languages to be shown",
  "Maximum NUM of file churns to be shown",
  "Minimum NUM of commits from HEAD used to compute the churn summary",
  "Ignore all files & directories matching EXCLUDE",
  "Exclude [bot] commits. Use <REGEX> to override the default pattern",
  "Ignores merge commits",
  "Show the email address of each author",
  "Display repository URL as HTTP",
  "Hide token in repository URL",
  "Count hidden files and directories",
  "Filters output by language type",
  "Changes the text colors (X X X...)",
  "Use ISO 8601 formatted timestamps",
  "Which thousands SEPARATOR to use",
  "Turns off bold formatting",
  "Takes a non-empty STRING as input to replace the ASCII logo",
  "Colors (X X X...) to print the ascii art",
  "Which LANGUAGE's ascii art to print",
  "Specify when to use true color",
  "Path to the IMAGE file",
  "Which image PROTOCOL to use",
  "VALUE of color resolution to use with SIXEL backend",
  "Hides the color palette",
  "Hides the ascii art or image if provided",
  "Use Nerd Font icons",
  "Outputs Onefetch in a specific format",
  "If provided, outputs the completion file for given SHELL",
  "Prints out supported languages",
  "Prints out supported package managers",
  "Print help (see more with '--help')",
  "Print version"
]

def flags : List Flag :=
  let entries := (grammar.zip descriptions).map fun (a,d) =>
    let param := if a.param.startsWith "<" then (((a.param.drop 1).toString.splitOn ">").headD "") else ""
    (⟨a.short, a.name, d, !a.param.isEmpty, param, a.choices⟩ : Flag)
  entries.filter (·.takes) ++ entries.filter (!·.takes)

def Flag.names (f : Flag) :=
  (if f.short.isEmpty then [] else ["-" ++ f.short]) ++ ["--" ++ f.key]

def bashCase (f : Flag) (n : String) :=
  let choice := if f.choices.isEmpty then "-f" else "-W \"" ++ String.intercalate " " f.choices ++ "\" --"
  let cmd := if f.key == "image" then "                    local oldifs\n                    if [ -n \"${IFS+x}\" ]; then\n                        oldifs=\"$IFS\"\n                    fi\n                    IFS=$'\\n'\n                    COMPREPLY=($(compgen -f \"${cur}\"))\n                    if [ -n \"${oldifs+x}\" ]; then\n                        IFS=\"$oldifs\"\n                    fi\n                    if [[ \"${BASH_VERSINFO[0]}\" -ge 4 ]]; then\n                        compopt -o filenames\n                    fi\n"
    else "                    COMPREPLY=($(compgen " ++ choice ++ " \"${cur}\"))\n"
  "                " ++ n ++ ")\n" ++ cmd ++ "                    return 0\n                    ;;\n"

def bash : String :=
  let order := grammar.map Arg.name
  let names := grammar.flatMap fun f => if f.short.isEmpty then [] else ["-" ++ f.short]
  let opts := names ++ order.map ("--" ++ ·) ++ ["[INPUT]"]
  "_onefetch() {\n    local i cur prev opts cmd\n    COMPREPLY=()\n    if [[ \"${BASH_VERSINFO[0]}\" -ge 4 ]]; then\n        cur=\"$2\"\n    else\n        cur=\"${COMP_WORDS[COMP_CWORD]}\"\n    fi\n    prev=\"$3\"\n    cmd=\"\"\n    opts=\"\"\n\n    for i in \"${COMP_WORDS[@]:0:COMP_CWORD}\"\n    do\n        case \"${cmd},${i}\" in\n            \",$1\")\n                cmd=\"onefetch\"\n                ;;\n            *)\n                ;;\n        esac\n    done\n\n    case \"${cmd}\" in\n        onefetch)\n            opts=\"" ++
  String.intercalate " " opts ++ "\"\n            if [[ ${cur} == -* || ${COMP_CWORD} -eq 1 ]] ; then\n                COMPREPLY=( $(compgen -W \"${opts}\" -- \"${cur}\") )\n                return 0\n            fi\n            case \"${prev}\" in\n" ++
  String.join ((flags.filter (·.takes)).map fun f => String.join (f.names.reverse.map (bashCase f))) ++
  "                *)\n                    COMPREPLY=()\n                    ;;\n            esac\n            COMPREPLY=( $(compgen -W \"${opts}\" -- \"${cur}\") )\n            return 0\n            ;;\n    esac\n}\n\nif [[ \"${BASH_VERSINFO[0]}\" -eq 4 && \"${BASH_VERSINFO[1]}\" -ge 4 || \"${BASH_VERSINFO[0]}\" -gt 4 ]]; then\n    complete -F _onefetch -o nosort -o bashdefault -o default onefetch\nelse\n    complete -F _onefetch -o bashdefault -o default onefetch\nfi\n"

def fish (f : Flag) :=
  let choices := if f.key == "image" then " -F" else if f.key == "ascii-input" then " -f -a \"(__fish_complete_command)\""
    else if f.choices.isEmpty then "" else " -f -a \"" ++ String.intercalate "\n" (f.choices.map (· ++ "\\t''")) ++ "\""
  "complete -c onefetch " ++ (if f.short.isEmpty then "" else "-s " ++ f.short ++ " ") ++
    "-l " ++ f.key ++ " -d '" ++ f.desc.replace "'" "\\'" ++ "'" ++
    (if f.takes then " -r" else "") ++ choices ++ "\n"

def zshEntry (f : Flag) (n : String) :=
  let many := if ["d","e","c","t","T"].contains f.short then "*" else ""
  let assign := if !f.takes then "" else if n.startsWith "--" then "=" else "+"
  let kind := if f.key == "image" then "_files" else if f.key == "ascii-input" then "_cmdstring"
    else if f.choices.isEmpty then "_default" else "(" ++ String.intercalate " " f.choices ++ ")"
  let values := if f.arg.isEmpty then "" else ":" ++ f.arg ++ ":" ++ kind
  let desc := ((f.desc.replace "'" "'\\''").replace "[" "\\[").replace "]" "\\]"
  "'" ++ many ++ n ++ assign ++ "[" ++ desc ++ "]" ++ values ++ "' \\\n"

def completion (f : Flag → String → String) :=
  String.join (flags.flatMap fun arg => arg.names.map (f arg))

def zsh := "#compdef onefetch\n\nautoload -U is-at-least\n\n_onefetch() {\n    typeset -A opt_args\n    typeset -a _arguments_options\n    local ret=1\n\n    if is-at-least 5.2; then\n        _arguments_options=(-s -S -C)\n    else\n        _arguments_options=(-s -C)\n    fi\n\n    local context curcontext=\"$curcontext\" state line\n    _arguments \"${_arguments_options[@]}\" : \\\n" ++
  completion zshEntry ++ "'::input -- Run as if onefetch was started in <input> instead of the current working directory:_files -/' \\\n&& ret=0\n}\n\n(( $+functions[_onefetch_commands] )) ||\n_onefetch_commands() {\n    local commands; commands=()\n    _describe -t commands 'onefetch commands' commands \"$@\"\n}\n\nif [ \"$funcstack[1]\" = \"_onefetch\" ]; then\n    _onefetch \"$@\"\nelse\n    compdef _onefetch onefetch\nfi\n"

def elvish := "\nuse builtin;\nuse str;\n\nset edit:completion:arg-completer[onefetch] = {|@words|\n    fn spaces {|n|\n        builtin:repeat $n ' ' | str:join ''\n    }\n    fn cand {|text desc|\n        edit:complex-candidate $text &display=$text' '(spaces (- 14 (wcswidth $text)))$desc\n    }\n    var command = 'onefetch'\n    for word $words[1..-1] {\n        if (str:has-prefix $word '-') {\n            break\n        }\n        set command = $command';'$word\n    }\n    var completions = [\n        &'onefetch'= {\n" ++
  completion (fun f n => "            cand " ++ n ++ " '" ++ f.desc.replace "'" "''" ++ "'\n") ++
  "        }\n    ]\n    $completions[$command]\n}\n"

def powershell := "\nusing namespace System.Management.Automation\nusing namespace System.Management.Automation.Language\n\nRegister-ArgumentCompleter -Native -CommandName 'onefetch' -ScriptBlock {\n    param($wordToComplete, $commandAst, $cursorPosition)\n\n    $commandElements = $commandAst.CommandElements\n    $command = @(\n        'onefetch'\n        for ($i = 1; $i -lt $commandElements.Count; $i++) {\n            $element = $commandElements[$i]\n            if ($element -isnot [StringConstantExpressionAst] -or\n                $element.StringConstantType -ne [StringConstantType]::BareWord -or\n                $element.Value.StartsWith('-') -or\n                $element.Value -eq $wordToComplete) {\n                break\n        }\n        $element.Value\n    }) -join ';'\n\n    $completions = @(switch ($command) {\n        'onefetch' {\n" ++
  completion (fun f n => "            [CompletionResult]::new('" ++ n ++ "', '" ++
    n ++ (if n == "-V" || n == "-E" || n == "-T" then " " else "") ++
    "', [CompletionResultType]::ParameterName, '" ++ f.desc.replace "'" "''" ++ "')\n") ++
  "            break\n        }\n    })\n\n    $completions.Where{ $_.CompletionText -like \"$wordToComplete*\" } |\n        Sort-Object -Property ListItemText\n}\n"

def styled (color : Bool) (code s : String) :=
  if color then "\x1b[" ++ code ++ "m" ++ s ++ "\x1b[0m" else s

def flagspec (a : Arg) (color : Bool) (withShort := true) :=
  let green := styled color "32"
  let pre := if !withShort then "" else if a.short.isEmpty then "      " else "  " ++ green ("-" ++ a.short) ++ ", "
  if a.name == "input" then "  " ++ green "[INPUT]" else
  pre ++ green ("--" ++ a.name) ++
    (if a.param.isEmpty then "" else if a.name == "no-bots" then
       green "[=" ++ green "<REGEX>" ++ green "]" else green " " ++ green a.param)

def defaults (k : String) :=
  match k with
  | "number-of-authors" | "number-of-file-churns" => "3"
  | "number-of-languages" => "6"
  | "type" => "programming markup"
  | "true-color" => "auto"
  | "number-separator" => "plain"
  | "color-resolution" => "64"
  | _ => ""

def detail (k : String) :=
  match k with
  | "churn-pool-size" =>
    "By default, the actual value is non-deterministic due to time-based computation and will be displayed under the info title \"Churn (NUM)\""
  | "text-colors" => "Goes in order of title, ~, underline, subtitle, colon, and info\n\nFor example:\n\n'--text-colors 9 10 11 12 13 14'"
  | "ascii-input" => "It is possible to pass a generated STRING by command substitution\n\nFor example:\n\n'--ascii-input \"$(fortune | cowsay -W 25)\"'"
  | "true-color" => "If set to auto: true color will be enabled if supported by the terminal"
  | "nerd-fonts" => "Replaces language chips with Nerd Font icons"
  | _ => ""

def describe (a : Arg) (long : Bool) : String :=
  let desc := if a.name == "input" then "Run as if onefetch was started in <input> instead of the current working directory"
    else if long && a.name == "help" then "Print help (see a summary with '-h')"
    else ((flags.find? (·.key == a.name)).map Flag.desc).getD ""
  let add := if long then detail a.name else ""
  let d := defaults a.name
  let defaultText := if d.isEmpty then "" else "[default: " ++ d ++ "]"
  let values := if a.choices.isEmpty || a.choices.length > 6 then ""
    else "[possible values: " ++ String.intercalate ", " a.choices ++ "]"
  let extra := String.intercalate (if long then "\n" else " ") ([defaultText,values].filter (!·.isEmpty))
  String.intercalate (if long then "\n\n" else " ") ([desc,add,extra].filter (!·.isEmpty))

def wrap (w : Nat) (s : String) : String := Id.run do
  if s.length <= w || w == 0 then return s
  let mut line := ""
  let mut out := ""
  for word in s.splitOn " " do
    if line.isEmpty then line := word
    else if line.length + word.length + 1 > w then
      out := out ++ line ++ "\n"
      line := word
    else line := line ++ " " ++ word
  return out ++ line

def blanks (n : Nat) := String.ofList (List.replicate n ' ')

def sectionText (columns : Nat) (color long : Bool) (title : String) (args : List Arg) : String :=
  let width := (args.map fun a => (flagspec a false).length + 2).foldl max 0
  let stacked := long || (width < columns && width*5 > 2*columns)
  let indent := if stacked then 10 else width
  let rows := args.map fun a =>
    let sep := if stacked then "\n" ++ blanks indent else blanks (width - (flagspec a false).length)
    let lines := ((describe a long).splitOn "\n").map (wrap (columns - indent))
    let desc := (String.intercalate "\n" lines).replace "\n" ("\n" ++ blanks indent)
    flagspec a color ++ sep ++ desc
  styled color "33" (title ++ ":") ++ "\n" ++ String.intercalate (if long then "\n\n" else "\n") rows

def help (columns : Nat) (color long : Bool) :=
  let part := sectionText columns color long
  let blocks := [("Options",32,2),("INFO",0,14),("TEXT FORMATTING",14,4),("ASCII",18,4),
    ("IMAGE",22,3),("VISUALS",25,3),("DEVELOPER",28,2),("OTHER",30,2)]
  let usage := String.intercalate " " (["Usage:", "executable", "[OPTIONS]", "[INPUT]"].map (styled color "32"))
  String.intercalate "\n\n" (["Command-line Git information tool", usage, part "Arguments" [{ name := "input" }]] ++
    blocks.map fun (k,i,n) => part k ((grammar.drop i).take n)) ++ "\n"

def paintDiagnostic (line : String) : String := Id.run do
  let green := styled true "32"
  let yellow := styled true "33"
  if line.startsWith "Usage: executable " then
    let mut words := ((line.drop 18).toString.splitOn " ")
    let mut out := green "Usage:" ++ " " ++ green "executable"
    for _ in words do
      let x::xs := words | break
      words := xs
      let k := (x.splitOn "[").headD ""
      if let some arg := grammar.find? (fun a => k == "--" ++ a.name) then
        out := out ++ " " ++ flagspec arg true false
        if arg.param.startsWith "<" then words := words.drop 1
      else out := out ++ " " ++ green x
    return out
  if line.startsWith "  [possible values: " then
    let vs := (((line.drop 20).dropEnd 1).toString.splitOn ", ")
    return "  [possible values: " ++ String.intercalate ", " (vs.map green) ++ "]"
  if line == "  --image <IMAGE>" then return "  " ++ green "--image <IMAGE>"
  let isError := line.startsWith "error: "
  let isTip := line.startsWith "  tip:"
  let yellowFirst := isError || line.startsWith "  tip: to pass"
  let parts := (line.splitOn "'").zipIdx.map fun (piece,i) =>
    if i%2 == 0 then piece else if i == 1 && yellowFirst then yellow piece else green piece
  let marked := String.intercalate "'" parts
  if isError then return "\x1b[1m" ++ styled true "31" "error:" ++ (marked.drop 6).toString
  if isTip then return "  " ++ green "tip:" ++ (marked.drop 6).toString
  return marked

def output (topic : String) (columns : Nat) (color : Bool) : String :=
  match topic with
  | "help" => help columns color true
  | "short" => help columns color false
  | "version" => "onefetch 2.25.0\n"
  | "languages" => String.join (langNames.map (· ++ "\n"))
  | "package-managers" => "Npm\nCargo\n"
  | "bash" => bash
  | "zsh" => zsh
  | "elvish" => elvish
  | "fish" => String.join (flags.map fish)
  | "powershell" => powershell
  | _ => ""

end Fetch.Manual
