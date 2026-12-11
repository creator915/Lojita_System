import Srgn.Types
import Srgn.Help
namespace Srgn.Cli

open Srgn.Types

-- The single table drives recognition, canonical names, value and environment
-- parsing, and the argument labels printed in diagnostics.
private structure Opt where
  name : String
  short : Option Char := none
  aliases : List String := []
  param : String := ""
  choices : List String := []
  envKey : String := ""
  grp : String := ""
  lang : String := ""
  scopeKind : String := ""
  deriving Inhabited

private def Opt.label (o : Opt) : String :=
  if o.name == "verbose" then "--verbose..."
  else "--" ++ o.name ++ (if o.param.isEmpty then "" else " <" ++ o.param ++ ">")

private def Opt.spellings (o : Opt) : List String := o.name :: o.aliases

private def langOptions (name : String) (aliases values : List String) : List Opt :=
  let cap := name.toUpper
  [{ name := name, aliases := aliases, param := cap, choices := values, envKey := cap,
     grp := name, lang := name, scopeKind := "prepared" },
   { name := name ++ "-query", param := "TREE-SITTER-QUERY-VALUE", envKey := cap ++ "_QUERY",
     grp := name, lang := name, scopeKind := "query" },
   { name := name ++ "-query-file", param := "TREE-SITTER-QUERY-FILENAME", envKey := cap ++ "_QUERY_FILE",
     grp := name, lang := name, scopeKind := "file" }]

private def languageOptions : List Opt :=
  langOptions "c" []
    ["comments", "strings", "includes", "type-def", "enum", "struct", "variable",
     "function", "function-def", "function-decl", "switch", "if", "for", "while", "do",
     "union", "identifier", "declaration", "call-expression"] ++
  langOptions "csharp" ["cs"]
    ["comments", "strings", "usings", "struct", "enum", "interface", "class", "method",
     "variable-declaration", "property", "constructor", "destructor", "field", "attribute",
     "identifier"] ++
  langOptions "go" []
    ["comments", "strings", "imports", "expression", "type-def", "type-alias", "struct",
     "struct~<PATTERN>", "interface", "interface~<PATTERN>", "const", "var", "func",
     "func~<PATTERN>", "method", "free-func", "init-func", "type-params", "defer", "select",
     "go", "switch", "labeled", "goto", "struct-tags"] ++
  langOptions "hcl" []
    ["variable", "resource", "data", "output", "provider", "required-providers", "terraform",
     "locals", "module", "variables", "resource-names", "resource-types", "data-names",
     "data-sources", "comments", "strings"] ++
  langOptions "python" ["py"]
    ["comments", "strings", "imports", "doc-strings", "function-names", "function-calls",
     "class", "def", "async-def", "methods", "class-methods", "static-methods", "with",
     "try", "lambda", "globals", "variable-identifiers", "types", "identifiers"] ++
  langOptions "rust" ["rs"]
    ["comments", "doc-comments", "uses", "strings", "attribute", "struct", "struct~<PATTERN>",
     "priv-struct", "pub-struct", "pub-crate-struct", "pub-self-struct", "pub-super-struct",
     "enum", "enum~<PATTERN>", "priv-enum", "pub-enum", "pub-crate-enum", "pub-self-enum",
     "pub-super-enum", "enum-variant", "fn", "fn~<PATTERN>", "impl-fn", "priv-fn", "pub-fn",
     "pub-crate-fn", "pub-self-fn", "pub-super-fn", "const-fn", "async-fn", "unsafe-fn",
     "extern-fn", "test-fn", "trait", "trait~<PATTERN>", "impl", "impl-type", "impl-trait",
     "mod", "mod-tests", "type-def", "identifier", "type-identifier", "closure", "unsafe"] ++
  langOptions "typescript" ["ts"]
    ["comments", "strings", "imports", "function", "async-function", "sync-function", "method",
     "constructor", "class", "enum", "interface", "try-catch", "var-decl", "let", "const",
     "var", "type-params", "type-alias", "namespace", "export"]

private def options : List Opt :=
  [{ name := "completions", param := "SHELL", choices := ["bash", "elvish", "fish", "powershell", "zsh"] },
   { name := "help", short := some 'h' }, { name := "version", short := some 'V' },
   { name := "upper", short := some 'u', envKey := "UPPER", grp := "actions" },
   { name := "lower", short := some 'l', envKey := "LOWER", grp := "actions" },
   { name := "titlecase", short := some 't', envKey := "TITLECASE", grp := "actions" },
   { name := "normalize", short := some 'n', envKey := "NORMALIZE", grp := "actions" },
   { name := "german", short := some 'g', grp := "actions" },
   { name := "symbols", short := some 'S', grp := "actions" },
   { name := "delete", short := some 'd', grp := "standalone" },
   { name := "squeeze", short := some 's', aliases := ["squeeze-repeats"], envKey := "SQUEEZE", grp := "standalone" },
   { name := "glob", short := some 'G', aliases := ["files"], param := "GLOB", grp := "global" },
   { name := "fail-no-files", aliases := ["fail-empty-glob"], grp := "global" }, { name := "dry-run", grp := "global" },
   { name := "invert", short := some 'i', envKey := "INVERT", grp := "global" },
   { name := "literal-string", short := some 'L', envKey := "LITERAL_STRING", grp := "global" },
   { name := "fail-any", grp := "global" }, { name := "fail-none", grp := "global" },
   { name := "join-language-scopes", short := some 'j', grp := "global" },
   { name := "line-numbers", grp := "global" }, { name := "only-matching", grp := "global" },
   { name := "hidden", short := some 'H', grp := "global" }, { name := "gitignored", grp := "global" },
   { name := "sorted", grp := "global" },
   { name := "stdin-detection", param := "STDIN_DETECTION", choices := ["auto", "force-readable", "force-unreadable"], grp := "global" },
   { name := "stdout-detection", param := "STDOUT_DETECTION", choices := ["auto", "force-tty", "force-pipe"], grp := "global" },
   { name := "threads", param := "THREADS", grp := "global" },
   { name := "verbose", short := some 'v', grp := "global" }] ++ languageOptions ++
  [{ name := "german-prefer-original", envKey := "GERMAN_PREFER_ORIGINAL", grp := "german-opts" },
   { name := "german-naive", envKey := "GERMAN_NAIVE", grp := "german-opts" }]

private def byName (name : String) : Option Opt :=
  options.find? fun o => o.name == name || o.aliases.contains name

private def byShort (c : Char) : Option Opt :=
  options.find? fun o => o.short == some c

private def splitOnce (chars : List Char) (sep : Char) : String × Option String :=
  (String.ofList (chars.takeWhile (· != sep)),
   match chars.dropWhile (· != sep) with
   | [] => none
   | _ :: val => some (String.ofList val))

private def groupLabel (o : Opt) : String :=
  if o.grp.isEmpty then o.label
  else
    let labels := (options.filter (fun x => x.grp == o.grp)).map Opt.label
    let labels := if o.grp == "actions" then "REPLACEMENT" :: labels else labels
    "<" ++ "|".intercalate labels ++ ">"

private def footer := "For more information, try '--help'.\n"
private def tailUsage := "[SCOPE] [-- <REPLACEMENT>]"
private def generalUsage := "Usage: executable [OPTIONS] " ++ tailUsage
private def appUsage := "Usage: srgn [OPTIONS] " ++ tailUsage

private def diagnostic (body : String) (usage : String := "") : Response :=
  let u := if usage.isEmpty then "" else usage ++ "\n\n"
  { code := 2, err := "error: " ++ body ++ "\n\n" ++ u ++ footer }

private def possible (values : List String) : String :=
  if values.isEmpty then "" else "\n  [possible values: " ++ ", ".intercalate values ++ "]"

-- Jaro's matching window permits near-miss diagnostics for both values and
-- option names. Use integer scores (one million == identical), not host floats.
private def similarity (x y : String) : Nat := Id.run do
  if x == y then return 1000000
  let a := x.toList.toArray
  let b := y.toList.toArray
  if a.isEmpty || b.isEmpty then return 0
  let d := max a.size b.size / 2 - 1
  let mut marked := Array.replicate b.size false
  let mut as := #[]
  for i in [:a.size] do
    let lo := i - d
    let hi := min b.size (i + d + 1)
    for j in [lo:hi] do
      if !marked[j]! && a[i]! == b[j]! then
        marked := marked.set! j true
        as := as.push a[i]!
        break
  let m := as.size
  if m == 0 then return 0
  let mut k := 0
  let mut diff := 0
  for j in [:b.size] do
    if marked[j]! then
      if as[k]! != b[j]! then diff := diff + 1
      k := k + 1
  return ((m * 1000000 / a.size) + (m * 1000000 / b.size) +
          ((2 * m - diff) * 1000000 / (2 * m))) / 3

private def suggest (s : String) (xs : List String) : Option String :=
  let pick (acc : Nat × Option String) (x : String) :=
    let n := similarity s x
    if n > 700000 && n >= acc.1 then (n, some x) else acc
  (xs.foldl pick (0, none)).2

private def requireValue (o : Opt) : Response :=
  diagnostic ("a value is required for '" ++ o.label ++ "' but none was supplied" ++ possible o.choices)

private def duplicate (o : Opt) : Response :=
  diagnostic ("the argument '" ++ o.label ++ "' cannot be used multiple times") generalUsage

private def badValue (o : Opt) (v : String) (reason : String) : Response :=
  diagnostic ("invalid value '" ++ v ++ "' for '" ++ o.label ++ "': " ++ reason)

private def badChoice (o : Opt) (v : String) : Response :=
  let tip := match suggest v o.choices with
    | some x => "\n\n  tip: a similar value exists: '" ++ x ++ "'"
    | none => ""
  diagnostic ("invalid value '" ++ v ++ "' for '" ++ o.label ++ "'" ++ possible o.choices ++ tip)

private def unexpectedLong (s : String) : Response :=
  let token := "--" ++ s
  let near := suggest s (options.flatMap Opt.spellings)
  let simTip := near.elim "" fun n => "  tip: a similar argument exists: '--" ++ n ++ "'\n"
  let usage := match near.bind byName with
    | some o => "Usage: executable " ++ groupLabel o ++ " " ++ (if o.grp == "actions" then "[SCOPE]" else tailUsage)
    | none => generalUsage
  diagnostic ("unexpected argument '" ++ token ++ "' found\n\n" ++ simTip ++
    "  tip: to pass '" ++ token ++ "' as a value, use '-- " ++ token ++ "'") usage

private def unexpectedShort (c : Char) : Response :=
  let tok := "-" ++ String.singleton c
  diagnostic ("unexpected argument '" ++ tok ++ "' found\n\n  tip: to pass '" ++
    tok ++ "' as a value, use '-- " ++ tok ++ "'") generalUsage

private def extraPositional (s : String) : Response :=
  diagnostic ("unexpected argument '" ++ s ++ "' found") generalUsage

-- The glob lexer distinguishes bracket expressions from path-component
-- wildcards. Positions reported by the pattern grammar are character indices.
private def globProblem (pat : String) : Option (Nat × String) := Id.run do
  let cs := pat.toList.toArray
  let mut bracket : Option (Nat × Nat) := none
  for i in [:cs.size] do
    let c := cs[i]!
    if let some (_, first) := bracket then
      if c == ']' && i > first then bracket := none
    else if c == '[' then
      let first := if cs[i+1]? == some '!' then i + 2 else i + 1
      bracket := some (i, first)
    else if c == '*' && (i == 0 || cs[i-1]? != some '*') && cs[i+1]? == some '*' then
      if cs[i+2]? == some '*' then
        return some (i + 2, "wildcards are either regular `*` or recursive `**`")
      if i != 0 && cs[i-1]? != some '/' then
        return some (i - 1, "recursive wildcards must form a single path component")
      if i + 2 < cs.size && cs[i+2]? != some '/' then
        return some (i + 2, "recursive wildcards must form a single path component")
  return bracket.map (fun (i, _) => (i, "invalid range pattern"))

-- Cheap structural checks for regex-valued prepared names. This does not try
-- to compile general search regexes or interpret tree-sitter queries.
private def regexProblem (pat : String) : Option (Nat × Nat × String) := Id.run do
  let cs := pat.toList.toArray
  -- A free-spacing comment may contain delimiters. Leave those patterns to
  -- the full language engine instead of rejecting valid ones here.
  if pat.contains "(?" && pat.contains "x" && pat.contains "#" then return none
  let mut groups : List Nat := []
  let mut classes : List (Nat × Nat) := []
  let mut escaped := false
  let mut hasAtom := false
  for i in [:cs.size] do
    let c := cs[i]!
    if escaped then
      if c.isDigit then return some (i-1, 2, "backreferences are not supported")
      if c.isAlpha && !("bBAzdDsSwWpPxXutnrfavU".toList.contains c) then
        return some (i-1, 2, "unrecognized escape sequence")
      escaped := false
      hasAtom := true
    else if c == '\\' then
      escaped := true
    else if let (_, first) :: rest := classes then
      if c == '-' && i > first && cs[i+1]?.any (fun d => d != ']' && d != '-' && d != '\\' && d < cs[i-1]!) && cs[i-1]! != '\\' && cs[i-1]! != '-' then
        return some (i-1, 3, "invalid character class range, the start must be <= the end")
      if c == ']' && i > first then
        classes := rest
        hasAtom := true
      else if c == '[' then
        let first := if cs[i+1]? == some '^' then i + 2 else i + 1
        classes := (i, first) :: classes
    else if c == '[' then
      let first := if cs[i+1]? == some '^' then i + 2 else i + 1
      classes := [(i, first)]
    else if c == '(' then
      if cs[i+1]? == some '?' then
        let j := i+2
        let first := cs[j]?.getD '\x00'
        let second := cs[j+1]?.getD '\x00'
        if first == '=' || first == '!' || (first == '<' && (second == '=' || second == '!')) then
          return some (i, if first == '<' then 4 else 3, "look-around, including look-ahead and look-behind, is not supported")
        if first != '<' && !(first == 'P' && second == '<') && cs.size > j then
          for k in [j:cs.size] do
            let f := cs[k]!
            if f == ')' || f == ':' then break
            if !("imsUuxR-".toList.contains f) then return some (k,1,"unrecognized flag")
      groups := i :: groups
      hasAtom := false
    else if c == '{' && !(i ≥ 2 && ['p','P','u','x','b'].contains cs[i-1]! && cs[i-2]! == '\\') then
      if !hasAtom then return some (i,1,"repetition operator missing expression")
      let rest := cs.extract (i+1) cs.size
      let close := (rest.toList.takeWhile (· != '}')).length
      if rest.isEmpty then return some (i,1,"unclosed counted repetition")
      if !rest[0]!.isDigit then return some (i+1,1,"repetition quantifier expects a valid decimal")
      if close == rest.size then return some (i,close+1,"unclosed counted repetition")
      let ns := (String.ofList (rest.extract 0 close).toList).splitOn ","
      if let [x,y] := ns then
        if let some n := x.toNat? then
          if let some m := y.toNat? then
            if m < n then return some (i,close+2,"invalid repetition count range, the start must be <= the end")
    else if c == ')' then
      if groups.isEmpty then return some (i, 1, "unopened group")
      groups := groups.tail
      hasAtom := true
    else if c == '|' then
      hasAtom := false
    else if c == '*' || c == '+' || c == '?' then
      if !hasAtom && !(c == '?' && i > 0 && cs[i-1]? == some '(') then
        return some (i, 1, "repetition operator missing expression")
    else
      hasAtom := true
  if escaped then return some (cs.size - 1, 1, "incomplete escape sequence, reached end of pattern prematurely")
  if let (i, _) :: _ := classes then return some (i, 1, "unclosed character class")
  return groups.head?.map fun i => (i, 1, "unclosed group")

private def checkPrepared (o : Opt) (v : String) : Except Response Unit :=
  match splitOnce v.toList '~' with
  | (base, some pat) =>
    if !o.choices.contains (base ++ "~<PATTERN>") then .error (badChoice o v)
    else match regexProblem pat with
      | none => .ok ()
      | some (pos, width, why) =>
        .error (diagnostic ("invalid value '" ++ pat ++ "' for '" ++ base ++
          "'\n\n  tip: error was: regex parse error:\n    " ++ pat ++ "\n    " ++
          String.ofList (List.replicate pos ' ') ++ String.ofList (List.replicate width '^') ++ "\nerror: " ++ why))
  | _ =>
    if o.choices.contains v then .ok () else .error (badChoice o v)

private def positiveSize (o : Opt) (v : String) : Except Response Nat :=
  let digits := match v.toList with | '+' :: cs => String.ofList cs | _ => v
  if v.isEmpty then .error (badValue o v "cannot parse integer from empty string")
  else match digits.toNat? with
    | none => .error (badValue o v "invalid digit found in string")
    | some 0 => .error (badValue o v "number would be zero for non-zero type")
    | some n =>
      if n > 18446744073709551615 then .error (badValue o v "number too large to fit in target type")
      else .ok n

-- The basic parser needs no file contents. A caller with a version asset or a
-- snapshot of query files can supply those checks at value-parse time, before
-- later argument conflicts. Neither hook performs effects here.
structure ParseHooks where
  versionText : String := "srgn 0.14.1\n"
  checkLanguageValue : LangScope → Except Response Unit := fun _ => .ok ()

private structure ParseState where
  cfg : Config := {}
  used : List String := []
  revLangs : List LangScope := []
  shell : Option String := none

private abbrev Environment := List (String × String)

private def fromEnv (env : Environment) (k : String) : Option String :=
  (env.find? fun p => p.1 == k).map Prod.snd

private def note (s : ParseState) (o : Opt) : ParseState :=
  if s.used.contains o.name then s else { s with used := s.used ++ [o.name] }

private def labelOf (name : String) : String :=
  (byName name).elim ("--" ++ name) Opt.label

private def smartUsage (s : ParseState) (names : List String) : String :=
  let names := if names.contains "invert" && !names.contains "symbols" then "symbols" :: names else names
  let scope := if names.contains "delete" || names.contains "squeeze" || s.cfg.scope.isSome then "<SCOPE>" else "[SCOPE]"
  let repl := if s.cfg.replacement.isSome then "-- <REPLACEMENT>" else "[-- <REPLACEMENT>]"
  " ".intercalate (["Usage: executable"] ++ names.map labelOf ++ [scope, repl])

private def putFlag (s : ParseState) (o : Opt) : Except Response ParseState :=
  if s.used.contains o.name then .error (duplicate o)
  else .ok { (note s o) with cfg := { s.cfg with flags := s.cfg.flags ++ [o.name] } }

private def putValue (hooks : ParseHooks) (s : ParseState) (o : Opt) (v : String) :
    Except Response ParseState := do
  if !o.lang.isEmpty then
    if o.scopeKind == "prepared" then checkPrepared o v
    let sc : LangScope := { lang := o.lang, kind := o.scopeKind, value := v }
    hooks.checkLanguageValue sc
    return { (note s o) with revLangs := sc :: s.revLangs }
  if s.used.contains o.name then throw (duplicate o)
  if !o.choices.isEmpty && !o.choices.contains v then throw (badChoice o v)
  let s := note s o
  let c := s.cfg
  match o.name with
  | "glob" =>
    if let some (pos, msg) := globProblem v then
      throw (badValue o v ("Pattern syntax error near position " ++ toString pos ++ ": " ++ msg))
    return { s with cfg := { c with glob := some v } }
  | "threads" =>
    let t ← positiveSize o v
    return { s with cfg := { c with threads := some t } }
  | "stdin-detection" => return { s with cfg := { c with stdinDetection := v } }
  | "stdout-detection" => return { s with cfg := { c with stdoutDetection := v } }
  | "completions" => return { s with shell := some v }
  | _ => throw (unexpectedLong o.name)

private def helpText (env : Environment) (shortForm : Bool) : String :=
  let h := if shortForm then Srgn.Help.shortHelp else Srgn.Help.longHelp
  let keys := "REPLACE" :: ((options.map Opt.envKey).filter (!·.isEmpty))
  keys.foldl (init := h) fun acc k =>
    match fromEnv env k with
    | some v => acc.replace (k ++ "=]") (k ++ "=" ++ v ++ "]")
    | none => acc

private def switch (hooks : ParseHooks) (env : Environment) (s : ParseState)
    (o : Opt) (shortForm : Bool) : Except Response ParseState :=
  match o.name with
  | "help" => .error { out := helpText env shortForm }
  | "version" => .error { out := hooks.versionText }
  | "verbose" => .ok { (note s o) with cfg := { s.cfg with verbosity := min 255 (s.cfg.verbosity + 1) } }
  | _ => putFlag s o

private def assignedFlag (s : ParseState) (o : Opt) (v : String) : Response :=
  diagnostic ("unexpected value '" ++ v ++ "' for '" ++ o.label ++ "' found; no more were expected")
    (smartUsage s (note s o).used)

-- A short option taking an argument ends its bundle: -uvG*.rs and -uvG=*.rs
-- are both valid; the other characters are not additional switches.
private def shortOptions (hooks : ParseHooks) (env : Environment) (s : ParseState) :
    List Char → Except Response (ParseState × Option Opt)
  | [] => .ok (s, none)
  | c :: rest => do
    let some o := byShort c | throw (unexpectedShort c)
    if o.param.isEmpty then
      let s ← switch hooks env s o true
      shortOptions hooks env s rest
    else match rest with
      | [] => return (s, some o)
      | h :: t =>
        let v := String.ofList (if h == '=' then t else rest)
        let s ← putValue hooks s o v
        return (s, none)

private def longOption (hooks : ParseHooks) (env : Environment) (s : ParseState) (cs : List Char) :
    Except Response (ParseState × Option Opt) := do
  let (name, value) := splitOnce cs '='
  let some o := byName name | throw (unexpectedLong name)
  if o.param.isEmpty then
    if let some v := value then throw (assignedFlag s o v)
    let s ← switch hooks env s o false
    return (s, none)
  else
    match value with
    | none => return (s, some o)
    | some v =>
      let s ← putValue hooks s o v
      return (s, none)

private def scan (hooks : ParseHooks) (env : Environment) (s : ParseState)
    (waiting : Option Opt) (lastOnly : Bool) : List String → Except Response ParseState
  | [] => match waiting with
    | none => .ok s
    | some o => .error (requireValue o)
  | t :: ts => do
    if let some o := waiting then
      if t != "-" && t.startsWith "-" then throw (requireValue o)
      let s ← putValue hooks s o t
      return ← scan hooks env s none false ts
    if lastOnly then
      if s.cfg.replacement.isSome then throw (diagnostic "the argument '[REPLACEMENT]' cannot be used multiple times" generalUsage)
      let s := { s with cfg := { s.cfg with replacement := some t } }
      return ← scan hooks env s none true ts
    match t.toList with
    | ['-', '-'] => scan hooks env s none true ts
    | '-' :: '-' :: cs =>
      let (s, w) ← longOption hooks env s cs
      scan hooks env s w false ts
    | '-' :: c :: cs =>
      let (s, w) ← shortOptions hooks env s (c :: cs)
      scan hooks env s w false ts
    | _ =>
      if s.cfg.scope.isSome then throw (extraPositional t)
      scan hooks env { s with cfg := { s.cfg with scope := some t } } none false ts

private def envOption (hooks : ParseHooks) (env : Environment) (s : ParseState) (o : Opt) :
    Except Response ParseState := do
  if o.envKey.isEmpty || s.used.contains o.name then return s
  let some v := fromEnv env o.envKey | return s
  if o.param.isEmpty then
    match v with
    | "true" => putFlag s o
    | "false" => return s
    | "" => throw (requireValue { o with choices := ["true","false"] })
    | _ => throw (badChoice { o with choices := ["true", "false"] } v)
  else putValue hooks s o v

private def addEnv (hooks : ParseHooks) (env : Environment) (s : ParseState) :
    Except Response ParseState := do
  let s ← options.foldlM (envOption hooks env) s
  if s.cfg.replacement.isSome then return s
  return { s with cfg := { s.cfg with replacement := fromEnv env "REPLACE" } }

private def incompatible (a b : String) : Bool :=
  if a == b then false
  else match byName a, byName b with
    | some x, some y =>
      (x.grp == "standalone" && y.grp == "standalone") || (!x.lang.isEmpty && x.lang == y.lang)
    | _, _ => false

private def firstConflict (s : ParseState) : Option Response := Id.run do
  for a in s.used do
    let bs := s.used.filter (incompatible a)
    if a == "delete" && (s.cfg.replacement.isSome || ["upper","lower","titlecase","normalize","german","symbols"].any s.cfg.has) then
      let labels := bs.map labelOf ++ ["[REPLACEMENT]","--upper","--lower","--titlecase","--normalize","--german","--symbols"]
      return some (diagnostic ("the argument '--delete' cannot be used with:\n  " ++ "\n  ".intercalate labels)
        (smartUsage s (s.used.filter fun k => !bs.contains k)))
    if !bs.isEmpty then
      let labels := bs.map labelOf
      let other := match labels with
        | [b] => " '" ++ b ++ "'"
        | _ => ":\n  " ++ "\n  ".intercalate labels
      let names := s.used.filter fun k => !bs.contains k
      return some (diagnostic ("the argument '" ++ labelOf a ++ "' cannot be used with" ++ other)
        (smartUsage s names))
  return none

private def finalize (s : ParseState) : Except Response Config := do
  if let some r := firstConflict s then throw r
  let needScope := (s.cfg.has "delete" || s.cfg.has "squeeze") && s.cfg.scope.isNone
  let needSymbols := s.cfg.has "invert" && !s.cfg.has "symbols"
  if needScope || needSymbols then
    let missingOpts := if needSymbols then ["symbols"] else []
    let missing := (missingOpts.map labelOf) ++ (if needScope then ["<SCOPE>"] else [])
    throw (diagnostic ("the following required arguments were not provided:\n  " ++
      "\n  ".intercalate missing) (smartUsage s (missingOpts ++ s.used)))
  if let some sh := s.shell then throw { out := Srgn.Help.completion sh }
  if s.cfg.has "literal-string" && s.cfg.scope.isNone then
    throw (diagnostic "The following required argument was not provided: scope" appUsage)
  if let sc :: xs := s.revLangs then
    if xs.any (fun t => t.lang != sc.lang) then
      throw (diagnostic "Can only use one language at a time." appUsage)
  return { s.cfg with langs := s.revLangs.reverse }

def parseWith (hooks : ParseHooks) (args : List String) (env : List (String × String)) :
    Except Response Config := do
  let s ← scan hooks env {} none false args
  let s ← addEnv hooks env s
  finalize s

-- argv excludes the program name. A terminal stdout response (including
-- help or completions) is an .error with status 0, not a processing Config.
def parse (args : List String) (env : List (String × String)) : Except Response Config :=
  parseWith {} args env

end Srgn.Cli
