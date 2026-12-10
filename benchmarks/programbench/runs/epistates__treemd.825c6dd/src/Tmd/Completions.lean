import Tmd.Types
import Tmd.Runtime
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace Tmd.Completions
open Tmd.Types Tmd.Runtime LojitaCtx.Posix LojitaCtx.Io

def instructions : String := "Shell Completion Setup Instructions\n\nAdd the appropriate line to your shell config:\n\nBash (~/.bashrc):\n  source <(COMPLETE=bash treemd)\n\nZsh (~/.zshrc):\n  source <(COMPLETE=zsh treemd)\n\nFish (~/.config/fish/config.fish):\n  COMPLETE=fish treemd | source\n\nAfter adding the line, restart your shell or source the config file.\n"
def script : String → String
  | "bash" => "\n_clap_complete_treemd() {\n    local IFS=$'\\013'\n    local _CLAP_COMPLETE_INDEX=${COMP_CWORD}\n    local _CLAP_COMPLETE_COMP_TYPE=${COMP_TYPE}\n    if compopt +o nospace 2> /dev/null; then\n        local _CLAP_COMPLETE_SPACE=false\n    else\n        local _CLAP_COMPLETE_SPACE=true\n    fi\n    local words=(\"${COMP_WORDS[@]}\")\n    if [[ \"${BASH_VERSINFO[0]}\" -ge 4 ]]; then\n        words[COMP_CWORD]=\"$2\"\n    fi\n    COMPREPLY=( $( \\\n        _CLAP_IFS=\"$IFS\" \\\n        _CLAP_COMPLETE_INDEX=\"$_CLAP_COMPLETE_INDEX\" \\\n        _CLAP_COMPLETE_COMP_TYPE=\"$_CLAP_COMPLETE_COMP_TYPE\" \\\n        _CLAP_COMPLETE_SPACE=\"$_CLAP_COMPLETE_SPACE\" \\\n        COMPLETE=\"bash\" \\\n        \"@PROG@\" -- \"${words[@]}\" \\\n    ) )\n    if [[ $? != 0 ]]; then\n        unset COMPREPLY\n    elif [[ $_CLAP_COMPLETE_SPACE == false ]] && [[ \"${COMPREPLY-}\" =~ [=/:]$ ]]; then\n        compopt -o nospace\n    fi\n}\nif [[ \"${BASH_VERSINFO[0]}\" -eq 4 && \"${BASH_VERSINFO[1]}\" -ge 4 || \"${BASH_VERSINFO[0]}\" -gt 4 ]]; then\n    complete -o nospace -o bashdefault -o nosort -F _clap_complete_treemd treemd\nelse\n    complete -o nospace -o bashdefault -F _clap_complete_treemd treemd\nfi\n\n"
  | "zsh" => "#compdef treemd\nfunction _clap_dynamic_completer_treemd() {\n    local _CLAP_COMPLETE_INDEX=$(expr $CURRENT - 1)\n    local _CLAP_IFS=$'\\n'\n\n    local completions=(\"${(@f)$( \\\n        _CLAP_IFS=\"$_CLAP_IFS\" \\\n        _CLAP_COMPLETE_INDEX=\"$_CLAP_COMPLETE_INDEX\" \\\n        COMPLETE=\"zsh\" \\\n        @PROG@ -- \"${words[@]}\" 2>/dev/null \\\n    )}\")\n\n    if [[ -n $completions ]]; then\n        local -a dirs=()\n        local -a other=()\n        local completion\n        for completion in $completions; do\n            local value=\"${completion%%:*}\"\n            if [[ \"$value\" == */ ]]; then\n                local dir_no_slash=\"${value%/}\"\n                if [[ \"$completion\" == *:* ]]; then\n                    local desc=\"${completion#*:}\"\n                    dirs+=(\"$dir_no_slash:$desc\")\n                else\n                    dirs+=(\"$dir_no_slash\")\n                fi\n            else\n                other+=(\"$completion\")\n            fi\n        done\n        [[ -n $dirs ]] && _describe 'values' dirs -S '/' -r '/'\n        [[ -n $other ]] && _describe 'values' other\n    fi\n}\n\ncompdef _clap_dynamic_completer_treemd treemd\n"
  | "fish" => "complete --keep-order --exclusive --command treemd --arguments \"(COMPLETE=fish @PROG@ -- (commandline --current-process --tokenize --cut-at-cursor) (commandline --current-token))\"\n"
  | "elvish" => "\nset edit:completion:arg-completer[treemd] = { |@words|\n    var index = (count $words)\n    set index = (- $index 1)\n\n    put (env _CLAP_IFS=\"\\n\" _CLAP_COMPLETE_INDEX=(to-string $index) COMPLETE=\"elvish\" @PROG@ -- $@words) | to-lines\n}\n\n"
  | "powershell" => "\nRegister-ArgumentCompleter -Native -CommandName treemd -ScriptBlock {\n    param($wordToComplete, $commandAst, $cursorPosition)\n\n    $prev = $env:COMPLETE;\n    $env:COMPLETE = \"powershell\";\n\n    $args = $commandAst.Extent.Text\n    $args = $args.Substring(0, [math]::Min($cursorPosition, $args.Length));\n    if ($wordToComplete -eq \"\") {\n        $args += \" ''\";\n    }\n\n    $words = @($commandAst.CommandElements | ForEach-Object { $_.Extent.Text });\n    $results = & @PROG@ -- @words;\n    if ($null -eq $prev) {\n        Remove-Item Env:\\COMPLETE;\n    } else {\n        $env:COMPLETE = $prev;\n    }\n    $results | ForEach-Object {\n        $split = $_.Split(\"`t\");\n        $cmd = $split[0];\n\n        if ($split.Length -eq 2) {\n            $help = $split[1];\n        }\n        else {\n            $help = $split[0];\n        }\n\n        [System.Management.Automation.CompletionResult]::new($cmd, $cmd, 'ParameterValue', $help)\n    }\n};\n        \n"
  | _ => ""

def shellName (s : String) := (s.splitOn "/").getLast?.getD s

def setupError (msg : String) (out : String := "") : Out :=
  {stdout := out ++ instructions, stderr := "Error setting up completions: " ++ msg ++ "\n", code := 1}

def config (sh : String) : Option (String × String) := match sh with
  | "zsh" => some (".zshrc","source <(COMPLETE=zsh treemd)")
  | "bash" => some (".bashrc","source <(COMPLETE=bash treemd)")
  | "fish" => some (".config/fish/config.fish","COMPLETE=fish treemd | source")
  | _ => none

def appendLine (path line : String) :=
  FsLib.withFd ioCap
    (FreeSys.call (PolyOp.acquire (.openFile none (bytes path) {access := .writeOnly,create := true,append := true,cloexec := true} 0o666)).toSys fsCap)
    (fun fd => (writeAll ioCap {fd,remaining := bytes ("\n# treemd shell completion\n"++line++"\n")}).map Prod.fst)

def confirm (path line header : String) :=
  let name := esc path
  let prompt := header ++ "\nTo enable shell completions, add this line to "++name++":\n  "++line++
    "\n\nWould you like to add it automatically? (y/N): "
  (say prompt).andThen <| (readLine ioCap {fd := 0}).bind fun (r,_) =>
    let yes := match r with | .ok (some bs) => (strip (string bs)).toLower == "y" | _ => false
    dispatch <| if !yes then .inl (emit {stdout := "\n\nManually add the line above to enable completions.\n"})
    else .inr <| (appendLine path line).bind fun
      | .ok () => emit {stdout := "\n✓ Added completions to "++name++"\n\nRestart your shell or run:\n  source "++name++"\n"}
      | .err e => emit (setupError (diag e) "\n")
      | _ => emit (setupError "Would block" "\n")

def setup (env : Env) :=
  let sh := shellName (getEnv env "SHELL")
  let header := "Detected shell: "++sh++"\n"
  dispatch <| match env.lookup "SHELL",config sh with
    | none, _ => .inl (emit (setupError "Could not detect shell"))
    | _, none => .inl (emit (setupError ("Unsupported shell: "++sh) header))
    | _, some (rel,line) => .inr <|
      let path := joinPath (getEnv env "HOME") rel
      (FsLib.readFileAll ioCap fsCap (bytes path)).bind fun r =>
        let installed := match r with | .ok bs => (string bs).contains line | _ => false
        dispatch <| if installed then .inl (emit {stdout := header ++ "✓ Shell completions are already set up in "++esc path++"\n"})
          else .inr (confirm path line header)

def longOptions : List (String × String) := [("at-line", "Show heading at specific line number"), ("help", "Print this message or the help of the given subcommand(s)"), ("--list", "List all headings in the document (non-interactive)"), ("--tree", "Show heading tree structure with box-drawing characters (non-interactive)"), ("--filter", "Filter headings by text pattern (case-insensitive)"), ("--level", "Show only headings at specific level (1-6)"), ("--output", "Output format for --list and --tree modes"), ("--section", "Extract specific section by heading name"), ("--count", "Count headings by level (shows statistics)"), ("--setup-completions", "Set up shell completions interactively"), ("--theme", "Set theme for TUI mode"), ("--color-mode", "Force color mode (auto, rgb, 256)"), ("--no-images", "Disable image rendering in TUI mode"), ("--images", "Enable image rendering in TUI mode (override config)"), ("--query", "Query expression for selecting/filtering document elements"), ("--query-help", "Show query language documentation and examples"), ("--query-output", "Output format for query results"), ("--help", "Print help (see more with '--help')"), ("--version", "Print version")]
def shortOptions : List (String × String) := [("-l", "List all headings in the document (non-interactive)"), ("--tree", "Show heading tree structure with box-drawing characters (non-interactive)"), ("--filter", "Filter headings by text pattern (case-insensitive)"), ("-L", "Show only headings at specific level (1-6)"), ("-o", "Output format for --list and --tree modes"), ("-s", "Extract specific section by heading name"), ("--count", "Count headings by level (shows statistics)"), ("--setup-completions", "Set up shell completions interactively"), ("--theme", "Set theme for TUI mode"), ("--color-mode", "Force color mode (auto, rgb, 256)"), ("--no-images", "Disable image rendering in TUI mode"), ("--images", "Enable image rendering in TUI mode (override config)"), ("-q", "Query expression for selecting/filtering document elements"), ("--query-help", "Show query language documentation and examples"), ("--query-output", "Output format for query results"), ("-h", "Print help (see more with '--help')"), ("-V", "Print version")]

private def needs : List String := ["--output","-o","--color-mode","--filter","--section","-s","--level","-L","--query","-q","--query-output","--theme"]

private def enums (name word lead : String) : List (String × String) :=
  let items := if name == "--output" || name == "-o" then
      [("plain","Plain text output"),("json","JSON output"),("tree","Tree format with box-drawing")]
    else if name == "--color-mode" then
      [("auto","Automatically detect terminal capabilities"),("rgb","Force RGB/true color mode"),("256","Force 256-color mode")]
    else []
  (items.filter (fun p => p.1.startsWith word)).map fun (v,h) => (lead++v,h)

private def filePrefix (s : String) : String :=
  if s == "." || s == "./." then "" else
  let parts := s.splitOn "/"
  if parts.dropLast == ["."] then parts.getLast?.getD "" else s

def candidates (argv : List String) (idx : Nat) (names : List (String × String)) : List (String × String) := Id.run do
  let word := argv[idx]?.getD ""
  let prior := (argv.drop 1).take (idx-1)
  let mut pending := ""
  let mut command := ""
  let mut positional := false
  let mut doneOpts := false
  for s in prior do
    if pending != "" then pending := ""; continue
    if s == "--" then doneOpts := true; continue
    if s.startsWith "-" && !doneOpts then
      positional := false
      if needs.contains s then pending := s
    else
      if command == "help" then command := "helped" else
        if command.isEmpty && (s == "at-line" || s == "help") then command := s
      positional := true
  if command == "helped" then return []
  if command == "help" then return (longOptions.take 2).filter (fun p => p.1.startsWith word)
  if command == "at-line" then
    if doneOpts then return []
    let short := word == "-"
    let name := if short then "-h" else "--help"
    return if name.startsWith word then [(name,"Print help (see more with '--help')")] else []
  if !pending.isEmpty then return enums pending word ""
  if !doneOpts && word.startsWith "--" && word.contains "=" then
    let p := word.splitOn "="
    return enums (p.headD "") (String.intercalate "=" p.tail) ((p.headD "")++"=")
  if !doneOpts && word.startsWith "-" && !word.startsWith "--" && word != "-" then
    let mut lead := "-"
    let mut rest := (word.drop 1).toString
    for c in rest.toList do
      lead := lead.push c
      rest := (rest.drop 1).toString
      if ['s','q','L','o'].contains c then
        if rest.startsWith "=" then lead := lead ++ "="; rest := (rest.drop 1).toString
        return enums ("-"++String.singleton c) rest lead
    return (shortOptions.filter fun (s,_) => s.length == 2).map (fun (s,h) => (word++(s.drop 1).toString,h))
  let options := if word == "-" then shortOptions else longOptions
  let opts := options.filter (fun p => p.1.startsWith word)
  let files := names.filter (fun p => p.1.toLower.startsWith (filePrefix word).toLower)
  let subs := if positional then [] else opts.filter (!·.1.startsWith "-")
  return subs ++ files ++ (if doneOpts then [] else opts.filter (·.1.startsWith "-"))

def complete (iv : Invocation) :=
  let shell := shellName (getEnv iv.env "COMPLETE")
  let parts := iv.args.dropWhile (· != "--")
  let argv := parts.drop 1
  let valid := ["bash","fish","zsh","elvish","powershell"].contains shell
  let index := (getEnv iv.env "_CLAP_COMPLETE_INDEX").toNat?.getD (if shell == "fish" || shell == "powershell" then argv.length-1 else 0)
  let word := argv[index]?.getD ""
  let d := String.intercalate "/" (word.splitOn "/").dropLast
  dispatch <| if !valid then .inl <| emit {stderr := "error: unknown shell "++String.singleton (Char.ofNat 96)++shell++String.singleton (Char.ofNat 96)++", expected one of "++"`bash`, `elvish`, `fish`, `powershell`, `zsh`", code := 2}
  else if parts.isEmpty || argv.isEmpty then
    let prog := if iv.prog.toList.all (fun c => c.isAlphanum || "/._-".toList.contains c) then iv.prog else "treemd"
    .inl <| emit {stdout := (script shell).replace "@PROG@" prog}
  else if index == 0 || index >= argv.length then .inl (emit {stderr := "error: no completion generated",code := 2})
  else .inr <| (dirContents (if d.isEmpty then "." else d)).bind fun r =>
    let names : List (String × String) := match r with
      | .ok es => es.filterMap fun e =>
        let s := string e.name
        let file := joinPath (if d == "." then "" else d) s
        if e.kind == .directory then some (file++"/","directory") else if isMd s.toLower then some (file,"") else none
      | _ => []
    let hits := candidates argv index names
    let field := if shell == "fish" || shell == "powershell" then "\t" else if shell == "zsh" then ":" else ""
    let sep := (iv.env.lookup "_CLAP_IFS").getD "\n"
    let buf := String.intercalate sep (hits.map fun (s,help) => if field.isEmpty || help.isEmpty then s else s++field++help)
    emit {stdout := buf ++ (if (shell == "fish" || shell == "powershell") && !buf.isEmpty then "\n" else "")}

end Tmd.Completions

