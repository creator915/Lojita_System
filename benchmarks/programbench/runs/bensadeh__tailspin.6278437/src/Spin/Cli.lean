import Spin.Types
namespace Spin.Cli
open Spin.Types

private inductive Shell where
  | bash | fish | zsh

private inductive Flag where
  | follow | print | noBuiltin | help | version
  | completions (shell : Shell)

private inductive ValOpt where
  | config | exec | highlight | enable | disable | pager

private inductive Key where
  | flag (f : Flag)
  | value (v : ValOpt)

private def name : Key → String
  | .flag .follow      => "follow"
  | .flag .print       => "print"
  | .value .config     => "config-path"
  | .value .exec       => "exec"
  | .value .highlight  => "highlight"
  | .value .enable     => "enable"
  | .value .disable    => "disable"
  | .flag .noBuiltin   => "disable-builtin-keywords"
  | .value .pager      => "pager"
  | .flag (.completions .bash) => "generate-bash-completions"
  | .flag (.completions .fish) => "generate-fish-completions"
  | .flag (.completions .zsh)  => "generate-zsh-completions"
  | .flag .help        => "help"
  | .flag .version     => "version"

private def metavar : ValOpt → String
  | .config => "CONFIG_PATH"
  | .exec => "EXEC"
  | .highlight => "COLOR_WORD"
  | .enable => "ENABLED_HIGHLIGHTERS"
  | .disable => "DISABLED_HIGHLIGHTERS"
  | .pager => "PAGER"

private def label (k : Key) : String :=
  "--" ++ name k ++ match k with
    | .flag _ => ""
    | .value v => " <" ++ metavar v ++ ">"

private def keys : List Key :=
  [.flag .follow, .flag .print, .value .config, .value .exec, .value .highlight,
   .value .enable, .value .disable, .flag .noBuiltin, .value .pager, .flag (.completions .bash),
   .flag (.completions .fish), .flag (.completions .zsh), .flag .help, .flag .version]

private def shortKey : Char → Option Key
  | 'f' => some (.flag .follow)
  | 'p' => some (.flag .print)
  | 'e' => some (.value .exec)
  | 'h' => some (.flag .help)
  | 'V' => some (.flag .version)
  | _   => none

private def groups : List String :=
  ["numbers", "urls", "pointers", "dates", "paths", "quotes", "key-value-pairs", "uuids",
   "ip-addresses", "processes", "json"]

private def colors : List String := ["red", "green", "yellow", "blue", "magenta", "cyan"]

private def usage := "Usage: executable [OPTIONS] [FILE]"

private def helpText (long : Bool) : String := Id.run do
  let line := "\n          "
  let extra := line ++ line
  let entry (syn desc : String) := syn ++ line ++ desc
  let groupEntry (v : ValOpt) (verb : String) :=
    entry ("      " ++ label (.value v)) <| verb ++ " specific highlighters" ++
      (if long then extra ++ "[possible values: numbers, urls, pointers, dates, paths, quotes, key-value-pairs, uuids," ++
         line ++ "ip-addresses, processes, json]"
       else " [possible values: numbers, urls, pointers, dates, paths," ++
         line ++ "quotes, key-value-pairs, uuids, ip-addresses, processes, json]")
  let entries := [
    entry "  -f, --follow" "Follow the contents of a file",
    entry "  -p, --print" "Print the output to stdout",
    entry ("      " ++ label (.value .config)) "Provide a custom path to a configuration file",
    entry ("  -e, " ++ label (.value .exec)) "Run command and view the output in a pager",
    entry ("      " ++ label (.value .highlight)) <| "Highlights in the form color:word1,word2" ++
      (if long then extra ++ "[possible values: " ++ ", ".intercalate colors ++ "]" else ""),
    groupEntry .enable "Enable", groupEntry .disable "Disable",
    entry "      --disable-builtin-keywords" <|
      "Disable the highlighting of all builtin keyword groups (booleans, nulls, log severities" ++
      line ++ "and common REST verbs)",
    entry ("      " ++ label (.value .pager)) <|
      "Override the default pager command used by tspin. (e.g. `--pager=\"ov -f [FILE]\"`)" ++
      (if long then extra ++ "[env: TAILSPIN_PAGER=]" else " [env:" ++ line ++ "TAILSPIN_PAGER=]"),
    entry "  -h, --help" <| if long then "Print help (see a summary with '-h')" else "Print help (see more with '--help')",
    entry "  -V, --version" "Print version"]
  return "A log file highlighter\n\n" ++ usage ++ "\n\nArguments:\n  [FILE]" ++
    (if long then line else "  ") ++ "Filepath\n\nOptions:\n" ++
    (if long then "\n\n" else "\n").intercalate entries ++ "\n"

private def err (body : String) : ParseResult :=
  .exit 2 "" ("error: " ++ body ++ "\n\nFor more information, try '--help'.\n")

private def possibleGroups := "\n  [possible values: " ++ ", ".intercalate groups ++ "]"

private def optionsHint (v : ValOpt) : String :=
  match v with
  | .enable | .disable => possibleGroups
  | _ => ""

private def missing (v : ValOpt) : ParseResult :=
  err ("a value is required for '" ++ label (.value v) ++ "' but none was supplied" ++ optionsHint v)

private def duplicate (k : Key) : ParseResult :=
  err ("the argument '" ++ label k ++ "' cannot be used multiple times\n\n" ++ usage)

-- Similarity for spelling tips. Work in character indices; compare rational Jaro scores
-- exactly rather than round scores near the suggestion cutoff.
private def similarity (xs ys : Array Char) : Nat × Nat := Id.run do
  let a := xs.size
  let b := ys.size
  if a == 0 || b == 0 then return (0, 1)
  let d := max a b / 2 - 1
  let mut taken := Array.replicate b false
  let mut matched := #[]
  for i in [:a] do
    for j in [i-d:min b (i+d+1)] do
      if !taken[j]! && xs[i]! == ys[j]! then
        taken := taken.set! j true
        matched := matched.push xs[i]!
        break
  let m := matched.size
  if m == 0 then return (0, 1)
  let mut k := 0
  let mut diff := 0
  for j in [:b] do
    if taken[j]! then
      if matched[k]! != ys[j]! then diff := diff + 1
      k := k + 1
  return (m * m * (a + b) + (m - diff / 2) * a * b, 3 * m * a * b)

private def suggest (bad : String) (choices : List String) : Option String := Id.run do
  let xs := bad.toList.toArray
  let mut best := none
  let mut score := (699999, 1000000)
  for choice in choices do
    let s := similarity xs choice.toList.toArray
    if s.1 * score.2 ≥ score.1 * s.2 then
      best := some choice
      score := s
  return best

private def seenKey (seen : List Key) (k : Key) : Bool := seen.any (fun x => name x == name k)

private def remember (seen : List Key) (k : Key) : List Key :=
  if seenKey seen k then seen else seen ++ [k]

private def visible : Key → Bool
  | .flag (.completions _) => false
  | _ => true

private def groupMember : Key → Bool
  | .flag .help | .flag .version => false
  | _ => true

private def specificUsage (ks : List Key) (hasFile : Bool) : String :=
  let labels := (ks.filter visible).map label
  if labels.isEmpty && !hasFile then usage
  else "Usage: executable " ++ " ".intercalate (labels ++ [if hasFile then "<FILE>" else "[FILE]"])

private def flagValueUsage (k : Key) (hasCommitted : Bool) : String :=
  if !hasCommitted then "Usage: executable " ++ label k ++ " [FILE]"
  else "Usage: executable " ++ (if groupMember k then "" else label k ++ " ") ++
    "<" ++ "|".intercalate ("FILE" :: (keys.filter groupMember).map label) ++ ">"

private def unexpected (arg : String) (tip := "") (syn := usage) : ParseResult :=
  err ("unexpected argument '" ++ arg ++ "' found" ++ tip ++ "\n\n" ++ syn)

private def dashTip (arg : String) :=
  "\n\n  tip: to pass '" ++ arg ++ "' as a value, use '-- " ++ arg ++ "'"

private def unknownLong (seen : List Key) (file : Bool) (n : String) : ParseResult :=
  let arg := "--" ++ n
  match (suggest n (keys.map name)).bind (fun s => keys.find? (fun k => name k == s)) with
  | some k => unexpected arg ("\n\n  tip: a similar argument exists: '--" ++ name k ++ "'")
      (specificUsage (remember seen k) file)
  | none => unexpected arg (dashTip arg) (specificUsage seen file)

private def invalidGroup (v : ValOpt) (s : String) : ParseResult :=
  let tip := match suggest s groups with
    | none => ""
    | some x => "\n\n  tip: a similar value exists: '" ++ x ++ "'"
  err ("invalid value '" ++ s ++ "' for '" ++ label (.value v) ++ "'" ++ possibleGroups ++ tip)

private def cutAux (sep : Char) (acc : List Char) : List Char → String × Option String
  | [] => (String.ofList acc.reverse, none)
  | c :: cs => if c == sep then (String.ofList acc.reverse, some (String.ofList cs))
               else cutAux sep (c :: acc) cs

private def splitFirst (sep : Char) := cutAux sep []

private def parseHighlight (raw : String) : Except ParseResult (List (String × String)) := do
  let (color, rest) := splitFirst ':' raw.toList
  let bad (msg : String) := err ("invalid value '" ++ raw ++ "' for '" ++ label (.value .highlight) ++ "': " ++ msg)
  let some words := rest | throw (bad ("Expected format COLOR:word1,word2,... found `" ++ raw ++ "`"))
  let key := color.toLower
  if !colors.contains key then throw (bad ("invalid variant: " ++ color))
  return (words.splitOn ",").map (fun w => (key, w))

private def parseGroups (v : ValOpt) (raw : String) : Except ParseResult (List String) := do
  let gs := raw.splitOn ","
  for g in gs do
    if g.isEmpty then throw (missing v)
    if !groups.contains g then throw (invalidGroup v g)
  return gs

-- While reading argv, list-valued options are stored newest-first. finish restores
-- left-to-right order so repeated --highlight options do not reverse priority.
private def setValue (o : Options) (v : ValOpt) (s : String) : Except ParseResult Options := do
  match v with
  | .enable =>
    let gs ← parseGroups v s
    return {o with enabled := gs.reverseAux o.enabled}
  | .disable =>
    let gs ← parseGroups v s
    return {o with disabled := gs.reverseAux o.disabled}
  | .highlight =>
    let hs ← parseHighlight s
    return {o with highlights := hs.reverseAux o.highlights}
  | .config =>
    if o.config.isSome then throw (duplicate (.value v))
    if s.isEmpty then throw (missing v)
    return {o with config := some s}
  | .exec =>
    if o.command.isSome then throw (duplicate (.value v))
    return {o with command := some s}
  | .pager =>
    if o.pager.isSome then throw (duplicate (.value v))
    return {o with pager := some s}

-- A separate operand is collected by the scanner, then validated at the
-- start of the next recognized argument (or EOF). An attached value commits
-- immediately. Keep positionals pending as well, including the empty string.
private inductive Pending where
  | need (v : ValOpt)
  | raw (v : ValOpt) (s : String)
  | file (s : String)

private structure Cursor where
  opts : Options := {}
  pending : Option Pending := none
  seen : List Key := []
  positionalOnly : Bool := false

private def hasFile (st : Cursor) : Bool :=
  match st.pending with
  | some (.file _) => true
  | _ => st.opts.file.isSome

private def repeatable : ValOpt → Bool
  | .enable | .disable | .highlight => true
  | _ => false

-- For an unknown long switch the parser builds usage from the partially
-- matched arguments, ignoring any error while resolving the last operand.
private def diagnosticKeys (st : Cursor) : List Key :=
  match st.pending with
  | some (.raw v _) =>
    let k := Key.value v
    if !repeatable v && seenKey st.seen k then st.seen.filter (fun x => name x != name k)
    else remember st.seen k
  | _ => st.seen

private def applyValue (st : Cursor) (v : ValOpt) (s : String) : Except ParseResult Cursor := do
  return {st with opts := ← setValue st.opts v s, pending := none, seen := remember st.seen (.value v)}

private def commit (st : Cursor) : Except ParseResult Cursor := do
  match st.pending with
  | none => return st
  | some (.need v) => throw (missing v)
  | some (.raw v s) => applyValue st v s
  | some (.file s) =>
    if s.isEmpty then throw (err "a value is required for '[FILE]' but none was supplied")
    return {st with opts := {st.opts with file := some s}, pending := none}

private def acceptKey (st : Cursor) (k : Key) (val : Option String) (long : Bool) : Except ParseResult Cursor := do
  match k with
  | .value v =>
    let st ← commit st
    match val with
    | none => return {st with pending := some (.need v)}
    | some s => applyValue st v s
  | .flag f =>
    if let some s := val then
      throw (err ("unexpected value '" ++ s ++ "' for '" ++ label k ++ "' found; no more were expected\n\n" ++
        flagValueUsage k (!st.seen.isEmpty || st.opts.file.isSome)))
    let st ← commit st
    if seenKey st.seen k then throw (duplicate k)
    let st := {st with seen := remember st.seen k}
    let o := st.opts
    match f with
    | .follow    => return {st with opts := {o with follow := true}}
    | .print     => return {st with opts := {o with print := true}}
    | .noBuiltin => return {st with opts := {o with noBuiltin := true}}
    | .completions _ => return st
    | .help      => throw (.exit 0 (helpText long) "")
    | .version   => throw (.exit 0 "tspin 5.6.0\n" "")

private def shortOptions (st : Cursor) : List Char → Except ParseResult Cursor
  | [] => .ok st
  | c :: cs => do
    let arg := "-" ++ String.singleton c
    let some k := shortKey c | throw (unexpected arg (dashTip arg))
    match k with
    | .flag f =>
      let next ← acceptKey st (.flag f) none false
      shortOptions next cs
    | .value v =>
      -- For -eCMD / -e=CMD the entire rest of this token is the operand.
      let attached := match cs with
        | [] => none
        | '=' :: tail => some (String.ofList tail)
        | _ => some (String.ofList cs)
      acceptKey st (.value v) attached false

private def bare (st : Cursor) (arg : String) : Except ParseResult Cursor := do
  if !st.positionalOnly then
    if let some (.need v) := st.pending then return {st with pending := some (.raw v arg)}
  if hasFile st then throw (unexpected arg)
  let st ← commit st
  return {st with pending := some (.file arg)}

private def step (st : Cursor) (arg : String) : Except ParseResult Cursor := do
  if st.positionalOnly then return ← bare st arg
  match arg.toList with
  | ['-', '-'] =>
    return {st with positionalOnly := true}
  | '-' :: '-' :: cs =>
    let (n, val) := splitFirst '=' cs
    let some k := keys.find? (fun k => name k == n) | throw (unknownLong (diagnosticKeys st) (hasFile st) n)
    acceptKey st k val true
  | '-' :: c :: cs => shortOptions st (c :: cs)
  | _ => bare st arg

-- Publicly emitted completion text, selected only after all arguments validate.
private def completionText : Shell → String
  | .bash => "_tspin() {\n    local i cur prev opts cmd\n    COMPREPLY=()\n    if [[ \"${BASH_VERSINFO[0]}\" -ge 4 ]]; then\n        cur=\"$2\"\n    else\n        cur=\"${COMP_WORDS[COMP_CWORD]}\"\n    fi\n    prev=\"$3\"\n    cmd=\"\"\n    opts=\"\"\n\n    for i in \"${COMP_WORDS[@]:0:COMP_CWORD}\"\n    do\n        case \"${cmd},${i}\" in\n            \",$1\")\n                cmd=\"tspin\"\n                ;;\n            *)\n                ;;\n        esac\n    done\n\n    case \"${cmd}\" in\n        tspin)\n            opts=\"-f -p -e -h -V --follow --print --config-path --exec --highlight --enable --disable --disable-builtin-keywords --pager --generate-bash-completions --generate-fish-completions --generate-zsh-completions --help --version [FILE]\"\n            if [[ ${cur} == -* || ${COMP_CWORD} -eq 1 ]] ; then\n                COMPREPLY=( $(compgen -W \"${opts}\" -- \"${cur}\") )\n                return 0\n            fi\n            case \"${prev}\" in\n                --config-path)\n                    COMPREPLY=($(compgen -f \"${cur}\"))\n                    return 0\n                    ;;\n                --exec)\n                    COMPREPLY=($(compgen -f \"${cur}\"))\n                    return 0\n                    ;;\n                -e)\n                    COMPREPLY=($(compgen -f \"${cur}\"))\n                    return 0\n                    ;;\n                --highlight)\n                    COMPREPLY=($(compgen -f \"${cur}\"))\n                    return 0\n                    ;;\n                --enable)\n                    COMPREPLY=($(compgen -W \"numbers urls pointers dates paths quotes key-value-pairs uuids ip-addresses processes json\" -- \"${cur}\"))\n                    return 0\n                    ;;\n                --disable)\n                    COMPREPLY=($(compgen -W \"numbers urls pointers dates paths quotes key-value-pairs uuids ip-addresses processes json\" -- \"${cur}\"))\n                    return 0\n                    ;;\n                --pager)\n                    COMPREPLY=($(compgen -f \"${cur}\"))\n                    return 0\n                    ;;\n                *)\n                    COMPREPLY=()\n                    ;;\n            esac\n            COMPREPLY=( $(compgen -W \"${opts}\" -- \"${cur}\") )\n            return 0\n            ;;\n    esac\n}\n\nif [[ \"${BASH_VERSINFO[0]}\" -eq 4 && \"${BASH_VERSINFO[1]}\" -ge 4 || \"${BASH_VERSINFO[0]}\" -gt 4 ]]; then\n    complete -F _tspin -o nosort -o bashdefault -o default tspin\nelse\n    complete -F _tspin -o bashdefault -o default tspin\nfi\n"
  | .fish => "complete -c tspin -l config-path -d 'Provide a custom path to a configuration file' -r -F\ncomplete -c tspin -s e -l exec -d 'Run command and view the output in a pager' -r\ncomplete -c tspin -l highlight -d 'Highlights in the form color:word1,word2' -r\ncomplete -c tspin -l enable -d 'Enable specific highlighters' -r -f -a \"numbers\\t''\nurls\\t''\npointers\\t''\ndates\\t''\npaths\\t''\nquotes\\t''\nkey-value-pairs\\t''\nuuids\\t''\nip-addresses\\t''\nprocesses\\t''\njson\\t''\"\ncomplete -c tspin -l disable -d 'Disable specific highlighters' -r -f -a \"numbers\\t''\nurls\\t''\npointers\\t''\ndates\\t''\npaths\\t''\nquotes\\t''\nkey-value-pairs\\t''\nuuids\\t''\nip-addresses\\t''\nprocesses\\t''\njson\\t''\"\ncomplete -c tspin -l pager -d 'Override the default pager command used by tspin. (e.g. `--pager=\"ov -f [FILE]\"`)' -r\ncomplete -c tspin -s f -l follow -d 'Follow the contents of a file'\ncomplete -c tspin -s p -l print -d 'Print the output to stdout'\ncomplete -c tspin -l disable-builtin-keywords -d 'Disable the highlighting of all builtin keyword groups (booleans, nulls, log severities and common REST verbs)'\ncomplete -c tspin -l generate-bash-completions -d 'Print bash completions to stdout'\ncomplete -c tspin -l generate-fish-completions -d 'Print fish completions to stdout'\ncomplete -c tspin -l generate-zsh-completions -d 'Print zsh completions to stdout'\ncomplete -c tspin -s h -l help -d 'Print help (see more with \\'--help\\')'\ncomplete -c tspin -s V -l version -d 'Print version'\n"
  | .zsh => "#compdef tspin\n\nautoload -U is-at-least\n\n_tspin() {\n    typeset -A opt_args\n    typeset -a _arguments_options\n    local ret=1\n\n    if is-at-least 5.2; then\n        _arguments_options=(-s -S -C)\n    else\n        _arguments_options=(-s -C)\n    fi\n\n    local context curcontext=\"$curcontext\" state line\n    _arguments \"${_arguments_options[@]}\" : \\\n'--config-path=[Provide a custom path to a configuration file]:CONFIG_PATH:_files' \\\n'-e+[Run command and view the output in a pager]:EXEC:_default' \\\n'--exec=[Run command and view the output in a pager]:EXEC:_default' \\\n'*--highlight=[Highlights in the form color\\:word1,word2]:COLOR_WORD:_default' \\\n'*--enable=[Enable specific highlighters]:ENABLED_HIGHLIGHTERS:(numbers urls pointers dates paths quotes key-value-pairs uuids ip-addresses processes json)' \\\n'*--disable=[Disable specific highlighters]:DISABLED_HIGHLIGHTERS:(numbers urls pointers dates paths quotes key-value-pairs uuids ip-addresses processes json)' \\\n'--pager=[Override the default pager command used by tspin. (e.g. \\`--pager=\"ov -f \\[FILE\\]\"\\`)]:PAGER:_default' \\\n'-f[Follow the contents of a file]' \\\n'--follow[Follow the contents of a file]' \\\n'-p[Print the output to stdout]' \\\n'--print[Print the output to stdout]' \\\n'--disable-builtin-keywords[Disable the highlighting of all builtin keyword groups (booleans, nulls, log severities and common REST verbs)]' \\\n'--generate-bash-completions[Print bash completions to stdout]' \\\n'--generate-fish-completions[Print fish completions to stdout]' \\\n'--generate-zsh-completions[Print zsh completions to stdout]' \\\n'-h[Print help (see more with '\\''--help'\\'')]' \\\n'--help[Print help (see more with '\\''--help'\\'')]' \\\n'-V[Print version]' \\\n'--version[Print version]' \\\n'::FILE -- Filepath:_files' \\\n&& ret=0\n}\n\n(( $+functions[_tspin_commands] )) ||\n_tspin_commands() {\n    local commands; commands=()\n    _describe -t commands 'tspin commands' commands \"$@\"\n}\n\nif [ \"$funcstack[1]\" = \"_tspin\" ]; then\n    _tspin \"$@\"\nelse\n    compdef _tspin tspin\nfi\n"

private def finish (st : Cursor) : ParseResult := Id.run do
  for shell in [Shell.bash, .fish, .zsh] do
    if seenKey st.seen (.flag (.completions shell)) then return .exit 0 (completionText shell) ""
  let o := st.opts
  if o.file.isSome && o.command.isSome then
    return .exit 1 "" "Error:   × Cannot read from both file and \x1b[35m--listen-command\x1b[0m\n\n"
  return .run {o with enabled := o.enabled.reverse, disabled := o.disabled.reverse, highlights := o.highlights.reverse}

-- argv excludes the executable name. Only syntactic and option-interaction errors
-- are handled here; opening files, running commands, and pager/config I/O are external.
def parse (args : List String) : ParseResult :=
  match (args.foldlM step ({} : Cursor)).bind commit with
  | .ok st => finish st
  | .error r => r

end Spin.Cli

