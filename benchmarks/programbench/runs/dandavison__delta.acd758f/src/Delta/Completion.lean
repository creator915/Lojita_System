import Delta.Types
import Delta.Manual
namespace Delta.Completion
open Delta.Types Delta.Manual

-- Printable protocol fragments only; these are never executed.
def preBash := "_delta() {\n    local i cur prev opts cmd\n    COMPREPLY=()\n    cur=\"${COMP_WORDS[COMP_CWORD]}\"\n    prev=\"${COMP_WORDS[COMP_CWORD-1]}\"\n    cmd=\"\"\n    opts=\"\"\n\n    for i in ${COMP_WORDS[@]}\n    do\n        case \"${cmd},${i}\" in\n            \",$1\")\n                cmd=\"delta\"\n                ;;\n            *)\n                ;;\n        esac\n    done\n\n    case \"${cmd}\" in\n        delta)\n            opts=\""
def endBash := "                *)\n                    COMPREPLY=()\n                    ;;\n            esac\n            COMPREPLY=( $(compgen -W \"${opts}\" -- \"${cur}\") )\n            return 0\n            ;;\n    esac\n}\n\nif [[ \"${BASH_VERSINFO[0]}\" -eq 4 && \"${BASH_VERSINFO[1]}\" -ge 4 || \"${BASH_VERSINFO[0]}\" -gt 4 ]]; then\n    complete -F _delta -o nosort -o bashdefault -o default delta\nelse\n    complete -F _delta -o bashdefault -o default delta\nfi\n"

def preZsh := "#compdef delta\n\nautoload -U is-at-least\n\n_delta() {\n    typeset -A opt_args\n    typeset -a _arguments_options\n    local ret=1\n\n    if is-at-least 5.2; then\n        _arguments_options=(-s -S -C)\n    else\n        _arguments_options=(-s -C)\n    fi\n\n    local context curcontext=\"$curcontext\" state line\n    _arguments \"${_arguments_options[@]}\" \\\n"
def endZsh := "'::minus_file -- First file to be compared when delta is being used to diff two files:_files' \\\n'::plus_file -- Second file to be compared when delta is being used to diff two files:_files' \\\n&& ret=0\n}\n\n(( $+functions[_delta_commands] )) ||\n_delta_commands() {\n    local commands; commands=()\n    _describe -t commands 'delta commands' commands \"$@\"\n}\n\nif [ \"$funcstack[1]\" = \"_delta\" ]; then\n    _delta \"$@\"\nelse\n    compdef _delta delta\nfi\n"

def prePs := "\nusing namespace System.Management.Automation\nusing namespace System.Management.Automation.Language\n\nRegister-ArgumentCompleter -Native -CommandName 'delta' -ScriptBlock {\n    param($wordToComplete, $commandAst, $cursorPosition)\n\n    $commandElements = $commandAst.CommandElements\n    $command = @(\n        'delta'\n        for ($i = 1; $i -lt $commandElements.Count; $i++) {\n            $element = $commandElements[$i]\n            if ($element -isnot [StringConstantExpressionAst] -or\n                $element.StringConstantType -ne [StringConstantType]::BareWord -or\n                $element.Value.StartsWith('-') -or\n                $element.Value -eq $wordToComplete) {\n                break\n        }\n        $element.Value\n    }) -join ';'\n\n    $completions = @(switch ($command) {\n        'delta' {\n"
def endPs := "            break\n        }\n    })\n\n    $completions.Where{ $_.CompletionText -like \"$wordToComplete*\" } |\n        Sort-Object -Property ListItemText\n}\n"

def preElv := "\nuse builtin;\nuse str;\n\nset edit:completion:arg-completer[delta] = {|@words|\n    fn spaces {|n|\n        builtin:repeat $n ' ' | str:join ''\n    }\n    fn cand {|text desc|\n        edit:complex-candidate $text &display=$text' '(spaces (- 14 (wcswidth $text)))$desc\n    }\n    var command = 'delta'\n    for word $words[1..-1] {\n        if (str:has-prefix $word '-') {\n            break\n        }\n        set command = $command';'$word\n    }\n    var completions = [\n        &'delta'= {\n"
def endElv := "        }\n    ]\n    $completions[$command]\n}\n"

def names (o : Opt) :=
  (if o.short == "" then [] else [o.short]) ++ ["--" ++ o.name]

def hints := ["Only query the terminal for its colors if the output is not redirected",
  "Always query the terminal for its colors","Never query the terminal for its colors"]

def fish (o : Opt) : String :=
  let sh := if o.short == "" then "" else "-s " ++ drop o.short 1 ++ " "
  let vals := o.values.zipIdx.map fun (s,i) =>
    let hint := if o.name == "detect-dark-light" then hints[i]?.getD "" else ""
    s ++ "\t'" ++ hint ++ "'"
  "complete -c delta " ++ sh ++ "-l " ++ o.name ++ " -d '" ++ o.desc.replace "'" "\\'" ++ "'" ++
    (if o.arg == "" then "" else if o.name == "config" then " -r -F" else " -r") ++
    (if vals == [] then "" else " -f -a \"{" ++ String.intercalate "," vals ++ "}\"") ++ "\n"

def zsh (o : Opt) (s : String) : String :=
  let desc := ((o.desc.replace "`" "\\`").replace ":" "\\:").replace "'" "'\\''"
  let choices := if o.name == "config" then "_files"
    else if o.name == "detect-dark-light" then "((" ++ String.intercalate "\n" ((o.values.zip hints).map fun (v,h) => v ++ "\\:\"" ++ h ++ "\"") ++ "))"
    else if o.values.isEmpty then " " else "(" ++ String.intercalate " " o.values ++ ")"
  let arg := (o.arg.replace "<" "").replace ">" ""
  let op := if arg == "" then "" else if s == o.short then "+" else "="
  "'" ++ s ++ op ++ "[" ++ desc ++ "]" ++ (if arg == "" then "" else ":" ++ arg ++ ":" ++ choices) ++ "' \\\n"

def entry (shell : String) (o : Opt) (s : String) :=
  let desc := o.desc.replace "'" "''"
  match shell with
  | "zsh" => zsh o s
  | "elvish" => "            cand " ++ s ++ " '" ++ desc ++ "'\n"
  | "powershell" =>
    let label := if s == "-V" then "V " else if s == o.short then drop s 1 else o.name
    "            [CompletionResult]::new('" ++ s ++ "', '" ++ label ++ "', [CompletionResultType]::ParameterName, '" ++ desc ++ "')\n"
  | _ =>
    let choices := if o.values == [] then "-f" else "-W \"" ++ String.intercalate " " o.values ++ "\" --"
    if o.arg == "" then "" else "                " ++ s ++ ")\n                    COMPREPLY=($(compgen " ++ choices ++ " \"${cur}\"))\n                    return 0\n                    ;;\n"

def generate (shell : String) : String :=
  let os := (specs.filter (·.arg != "")) ++ specs.filter (·.arg == "")
  let entries := String.join (os.map fun o => String.join ((if shell == "bash" then (names o).reverse else names o).map (entry shell o)))
  match shell with
  | "fish" => String.join (os.map fish)
  | "elvish" => preElv ++ entries ++ endElv
  | "powershell" => prePs ++ entries ++ endPs
  | "zsh" => preZsh ++ entries ++ endZsh
  | _ =>
    let opts := (specs.map (·.short)).filter (· != "") ++ specs.map ("--" ++ ·.name)
    preBash ++ String.intercalate " " opts ++ " [MINUS_FILE] [PLUS_FILE]\"\n            if [[ ${cur} == -* || ${COMP_CWORD} -eq 1 ]] ; then\n                COMPREPLY=( $(compgen -W \"${opts}\" -- \"${cur}\") )\n                return 0\n            fi\n            case \"${prev}\" in\n" ++ entries ++ endBash
end Delta.Completion
