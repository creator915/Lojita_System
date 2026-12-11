import Rg.Types
import Rg.WalkCatalog
namespace Rg.Log
open Rg.Types

private def line (level target file : String) (n : Nat) (message : String) : String :=
  "rg: " ++ level ++ "|" ++ target ++ "|" ++ file ++ ":" ++ toString n ++ ": " ++ message ++ "\n"

private def hi (n : Nat) (message : String) : String :=
  line "DEBUG" "rg::flags::hiargs" "crates/core/flags/hiargs.rs" n message

private def latestOn (o : Opts) (keys : List String) : String :=
  o.last (keys.filter fun k => o.on k)

private def level (o : Opts) : String :=
  if o.on "version" || o.on "help" || o.on "pcre2-version" then ""
  else latestOn o ["debug", "trace"]

def enabled (o : Opts) : Bool := !(level o).isEmpty
def tracing (o : Opts) : Bool := level o == "trace"

private def config (o : Opts) (configPath : String) (args : List String) : String :=
  let parse := line "DEBUG" "rg::flags::parse" "crates/core/flags/parse.rs"
  if !(o.on "config" true) then
    parse 89 "not reading config files because --no-config is present"
  else if configPath.isEmpty || args.isEmpty then
    parse 97 "no extra arguments found from configuration file"
  else
    -- Expanded argv alone doesn't identify the arguments contributed by this file.
    ""

private def modeKey (o : Opts) : String :=
  latestOn o ["files", "type-list", "json", "count", "count-matches", "files-with-matches",
    "files-without-match"]

private def searches (key : String) : Bool := key != "files" && key != "type-list"

-- Labels here are the internal spellings seen in the stdin heuristic, not CLI flag names.
private def modeName? : String → Option String
  | "" => some "Search(Standard)"
  | "files" => some "Files"
  | "count" => some "Search(Count)"
  | "count-matches" => some "Search(CountMatches)"
  | "json" => some "Search(JSON)"
  | "files-with-matches" => some "Search(FilesWithMatches)"
  | "files-without-match" => some "Search(FilesWithoutMatch)"
  | "type-list" => some "Types"
  | _ => none

private def pathChoice (o : Opts) (key : String) (paths : List String)
    (stdinKind : String) (oneFile : Bool) : String :=
  let count := hi 1083 ("number of paths given to search: " ++ toString paths.length)
  if !paths.isEmpty then
    count ++ hi 1094 ("is_one_file? " ++ toString oneFile)
  else
    let file := stdinKind == "file"
    let fifo := stdinKind == "fifo"
    let socket := stdinKind == "socket"
    let readable := file || fifo || socket
    let consumed := (o.all "file").contains "-"
    let detection := line "DEBUG" "grep_cli" "crates/cli/src/lib.rs" 209
      ("for heuristic stdin detection on Unix, found that is_file=" ++ toString file ++
       ", is_fifo=" ++ toString fifo ++ " and is_socket=" ++ toString socket ++
       ", and thus concluded that is_stdin_readable=" ++ toString readable)
    let reasoning := match modeName? key with
      | none => ""
      | some name => hi 1108
          ("using heuristics to determine whether to read from stdin or search ./ (is_readable_stdin=" ++
           toString readable ++ ", stdin_consumed=" ++ toString consumed ++ ", mode=" ++ name ++ ")")
    let choice := if searches key && readable && !consumed then hi 1121 "heuristic chose to search stdin"
      else hi 1118 "heuristic chose to search ./"
    count ++ detection ++ reasoning ++ choice

private def hyperlink (o : Opts) (hostname : String) : String :=
  let host := if hostname.isEmpty then ""
    else hi 1269 ("found hostname for hyperlink configuration: " ++ hostname)
  -- A custom format can be an alias; the raw option isn't necessarily the resolved format.
  let fmt := if (o.get "hyperlink-format").isEmpty then hi 1279 "hyperlink format: \"\"" else ""
  host ++ fmt

/-- Endpoints in startup order. Use the last reached phase if validation failed; in
    particular a file-type error is after `paths` and a matcher parse error after `hiArgs`. -/
inductive Phase where
  | config
  | paths
  | hiArgs
  | matcher
  deriving DecidableEq

private def missingPattern (o : Opts) (key : String) (pats : List String) : Bool :=
  searches key && pats.isEmpty && !(o.has "regexp" || o.has "file")

structure GlobCounts where
  literals : Nat := 0
  basenames : Nat := 0
  extensions : Nat := 0
  prefixes : Nat := 0
  suffixes : Nat := 0
  requiredExtensions : Nat := 0
  regexes : Nat := 0

/-- A completed set, not an estimate based on the number of input globs. -/
def builtGlobSet (o : Opts) (c : GlobCounts) : String :=
  if !enabled o then "" else
    line "DEBUG" "globset" "crates/globset/src/lib.rs" 453
      ("built glob set; " ++ toString c.literals ++ " literals, " ++ toString c.basenames ++
       " basenames, " ++ toString c.extensions ++ " extensions, " ++ toString c.prefixes ++
       " prefixes, " ++ toString c.suffixes ++ " suffixes, " ++ toString c.requiredExtensions ++
       " required extensions, " ++ toString c.regexes ++ " regexes")

def globInfo (o : Opts) (pats : List String) (typed : Bool := false) : String := Id.run do
  if !enabled o || pats.isEmpty then return ""
  let mut c : GlobCounts := {}
  for orig in pats do
    let p := ((orig.dropPrefix "!").dropSuffix "/").toString
    let magic := fun (s : String) => s.toList.any (fun ch => "*?[]{".toList.contains ch)
    let byBase := !typed && (!p.contains '/' || p.startsWith "**/")
    let p := (p.dropPrefix "**/").toString
    if byBase && p.startsWith "*." && !(p.drop 2).toString.contains '.' && !magic (p.drop 2).toString then
      c := {c with extensions := c.extensions + 1}
    else if !magic p then
      if !byBase then c := {c with literals := c.literals + 1} else c := {c with basenames := c.basenames + 1}
    else if p.contains '.' && (p.splitOn ".").getLast?.any (fun ext => !ext.isEmpty && !magic ext && !ext.contains '/') then
      c := {c with requiredExtensions := c.requiredExtensions+1}
    else c := {c with regexes := c.regexes+1}
  return builtGlobSet o c

private def typeInfo (o : Opts) : String := Id.run do
  let names := (o.opts.filter (fun (k,_) => k == "type" || k == "type-not")).map Prod.snd
  if names.isEmpty then return ""
  let .ok t := Rg.WalkCatalog.table o | return ""
  let ps := names.flatMap (fun nm => if nm == "all" then t.flatMap Prod.snd else (Rg.WalkCatalog.findGlobs? t nm).getD [])
  return globInfo o ps true

private def preludeLog (phase : Phase) (o : Opts) (configPath hostname : String)
    (args paths pats : List String) (stdinKind : String) (oneFile : Bool) (threads : Nat) : String :=
  let cfg := config o configPath args
  let key := modeKey o
  if phase == .config || missingPattern o key pats then cfg else
    let pathsLog := cfg ++ pathChoice o key paths stdinKind oneFile ++ hyperlink o hostname
    if phase == .paths then pathsLog else
      pathsLog ++ globInfo o (o.all "glob" ++ o.all "iglob") ++ typeInfo o ++ hi 174 ("using " ++ toString threads ++ " thread(s)")

private def wantsPCRE2 (o : Opts) : Bool :=
  match o.pick ["pcre2", "no-pcre2", "engine", "auto-hybrid-regex", "no-auto-hybrid-regex"] with
  | some ("pcre2", _) | some ("engine", "pcre2") => true
  | _ => false

private def lookTail : List Char → Bool
  | '?' :: '=' :: _ | '?' :: '!' :: _ => true
  | '?' :: '<' :: '=' :: _ | '?' :: '<' :: '!' :: _ => true
  | _ => false

private def scanLook : List Char → Bool
  | [] => false
  | '\\' :: _ :: cs => scanLook cs
  | '(' :: cs => lookTail cs || scanLook cs
  | _ :: cs => scanLook cs

-- A sufficient check, not another regex parser. Don't mistake an escape, a
-- character class, or the text of an extended-mode comment for an operator.
private def hasLookaround (p : String) : Bool :=
  match p.toList with
  | '(' :: tail => lookTail tail || simple ('(' :: tail)
  | cs => simple cs
where
  simple (cs : List Char) := !cs.contains '[' && !cs.contains '#' && scanLook cs

private def plainLiteral (s : String) : Bool :=
  let special := "\\.^$|?*+()[]{}#&-~".toList
  !s.toList.any fun c => special.contains c

private def caseKey (o : Opts) : String :=
  latestOn o ["case-sensitive", "ignore-case", "smart-case"]

private def fixedAssembly (o : Opts) (pats : List String) : Bool :=
  let k := caseKey o
  k != "ignore-case" && k != "smart-case" && (o.on "fixed-strings" || pats.all plainLiteral)

private def asciiWordChar (c : Char) : Bool :=
  c.toNat < 128 && (c.isAlpha || c.isDigit || c == '_' || c == ' ')

private def simplePair (c : Char) : Bool :=
  -- S and K have non-ASCII partners under Unicode case folding.
  c.toNat < 128 && c.isAlpha && c.toLower != 's' && c.toLower != 'k'

private def literalTrace (o : Opts) (p : String) : String :=
  if !tracing o || o.on "word-regexp" || o.on "line-regexp" then "" else
    let cs := ((p.replace "\\n" "a").replace "\\t" "a").toList
    if cs.isEmpty || !cs.all asciiWordChar then "" else
      let k := caseKey o
      let fold := k == "ignore-case" || (k == "smart-case" && !cs.any Char.isUpper)
      if fold && !cs.all simplePair then "" else
        let body := if fold then String.join (cs.map fun c => String.ofList ['[', c.toUpper, c.toLower, ']'])
          else p
        let finalRE := line "TRACE" "grep_regex::matcher" "/workspace/crates/regex/src/matcher.rs"
          66 ("final regex: \"" ++ (if cs.length == 1 then body else "(?:" ++ body ++ ")") ++ "\"")
        -- The optimizer decision isn't recoverable from argv in general. Stay
        -- with a single plain literal or the observed small folded-literal shape.
        let skip := if o.on "multiline" then line "TRACE" "grep_regex::literal" "crates/regex/src/literal.rs" 59 "skipping inner literal extraction, no line terminator is set" else if fold && cs.length > 3 then "" else
          line "TRACE" "grep_regex::literal" "crates/regex/src/literal.rs" 75
            "skipping inner literal extraction, existing regex is believed to already be accelerated"
        finalRE ++ skip

private def matcherLog (o : Opts) (pats : List String) : String :=
  if pats.isEmpty || wantsPCRE2 o || (!o.on "fixed-strings" && pats.any hasLookaround) then "" else
    let assembly := if fixedAssembly o pats then
      line "DEBUG" "grep_regex::config" "/workspace/crates/regex/src/config.rs" 175
        ("assembling HIR from " ++ toString pats.length ++ " fixed string literals")
      else ""
    let details := match pats with
      | [p] => literalTrace o p
      | _ => ""
    assembly ++ details ++ builtGlobSet o { extensions := 12 }

/-- Startup diagnostics up to a phase known by the caller. No file-system,
    matcher-error, per-input search, or walk events are inferred here. -/
def startThrough (phase : Phase) (o : Opts) (configPath cwd hostname : String)
    (args paths pats : List String) (stdinKind : String) (oneFile : Bool) (threads : Nat) : String :=
  let _ := cwd -- The observed default is displayed as "./", not expanded against cwd.
  if !enabled o then "" else
    let head := preludeLog phase o configPath hostname args paths pats stdinKind oneFile threads
    if phase != .matcher || !searches (modeKey o) then head else head ++ matcherLog o pats

/-- Startup-only log. With unresolved type selectors the type database is not an
    input: return the prefix before lookup rather than logging a successful lookup.
    Call `startThrough .matcher` when the caller knows selection succeeded. -/
def start (o : Opts) (configPath cwd hostname : String) (args paths pats : List String)
    (stdinKind : String) (oneFile : Bool) (threads : Nat) : String :=
  let phase := if o.has "type" || o.has "type-not" then Phase.paths else Phase.matcher
  startThrough phase o configPath cwd hostname args paths pats stdinKind oneFile threads

private def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 87 + n)

private def quoted (s : String) : String :=
  "\"" ++ String.join (s.toList.map escape) ++ "\""
where
  escape (c : Char) : String :=
    match c with
    | '\\' => "\\\\"
    | '"' => "\\\""
    | '\n' => "\\n"
    | '\t' => "\\t"
    | '\r' => "\\r"
    | _ =>
      let n := c.toNat
      if n == 0 then "\\0"
      else if n < 32 || (127 ≤ n && n < 160) then
        let digits := if n < 16 then [hexDigit n] else [hexDigit (n / 16), hexDigit (n % 16)]
        "\\u{" ++ String.ofList digits ++ "}"
      else String.singleton c

/-- Optional post-start events. Inputs are actual display paths, matched rule fields,
    and decisions, not candidates inferred from the arguments or a sample directory. -/
inductive Event where
  | openedIgnore (path : String)
  | ignoredHidden (path : String)
  | ignoredRule (path source original actual : String) (onlyDir : Bool)
  | convertNul (displayPath : String)
  | mapped (path : String)
  | rollBuffer
  | sliceByLine
  | fastLines

def event (o : Opts) (e : Event) : String :=
  if !enabled o then "" else
    let tr (target file : String) (n : Nat) (s : String) :=
      if tracing o then line "TRACE" target file n s else ""
    let reader := tr "grep_searcher::searcher" "/workspace/crates/searcher/src/searcher/mod.rs"
    let walk := line "DEBUG" "ignore::walk" "crates/ignore/src/walk.rs" 1799
    match e with
    | .openedIgnore path =>
      line "DEBUG" "ignore::gitignore" "crates/ignore/src/gitignore.rs" 393
        ("opened gitignore file: " ++ path)
    | .ignoredHidden path => walk ("ignoring " ++ path ++ ": Ignore(IgnoreMatch(Hidden))")
    | .ignoredRule path src orig actual onlyDir =>
      walk ("ignoring " ++ path ++ ": Ignore(IgnoreMatch(Gitignore(Glob { from: Some(" ++ quoted src ++
        "), original: " ++ quoted orig ++ ", actual: " ++ quoted actual ++
        ", is_whitelist: false, is_only_dir: " ++ toString onlyDir ++ " })))")
    | .convertNul path => tr "rg::search" "crates/core/search.rs" 254
        (path ++ ": binary detection: BinaryDetection(Convert(0))")
    | .mapped path => reader 670 ("Some(" ++ quoted path ++ "): searching via memory map")
    | .rollBuffer => reader 742 "generic reader: searching via roll buffer strategy"
    | .sliceByLine => reader 772 "slice reader: searching via slice-by-line strategy"
    | .fastLines => tr "grep_searcher::searcher::core" "/workspace/crates/searcher/src/searcher/core.rs"
        65 "searcher core: will use fast line searcher"

def ruleEvent (path reason : String) (allow : Bool) : String :=
  let body := (if allow then "whitelisting " ++ path ++ ": Whitelist(" else "ignoring " ++ path ++ ": Ignore(") ++ "IgnoreMatch(" ++ reason ++ "))"
  line "DEBUG" "ignore::walk" "crates/ignore/src/walk.rs" (if allow then 1802 else 1799) body

def ruleBody (source : Option String) (original actual : String) (white dir : Bool) : String :=
  let src := match source with | none => "None" | some p => "Some(" ++ quoted p ++ ")"
  "Glob { from: " ++ src ++ ", original: " ++ quoted original ++ ", actual: " ++ quoted actual ++
    ", is_whitelist: " ++ toString white ++ ", is_only_dir: " ++ toString dir ++ " }"

def typeBody (name : String) (ps : List String) : String :=
  "Types(Glob(Matched { def: FileTypeDef { name: " ++ quoted name ++ ", globs: [" ++
    String.intercalate ", " (ps.map quoted) ++ "] } }))"

def inputLog (o : Opts) (path : String) (direct mapping transcoding preprocessed : Bool) : String := Id.run do
  if !tracing o then return ""
  let mode := o.last ["text","binary","no-text","no-binary"]
  let kind := if mode == "text" || o.on "null-data" then "None" else if direct || mode == "binary" then "Convert(0)" else "Quit(0)"
  let disp := if path == "-" then "<stdin>" else path
  let detection := line "TRACE" "rg::search" "crates/core/search.rs" 254 (disp ++ ": binary detection: BinaryDetection(" ++ kind ++ ")")
  let reader := line "TRACE" "grep_searcher::searcher" "/workspace/crates/searcher/src/searcher/mod.rs"
  let start := if path == "-" || preprocessed then "" else if mapping then event o (.mapped path) else
    reader 691 ("Some(" ++ quoted path ++ "): searching using generic reader")
  let view := if mapping && transcoding then reader 763 "slice reader: needs transcoding, using generic reader" else ""
  let slice := mapping && !transcoding
  if o.on "cross-record" then
    let mid := if slice then reader 769 "slice reader: searching via multiline strategy" else
      reader 727 "generic reader: reading everything to heap for multiline" ++ reader 731 "generic reader: searching via multiline strategy"
    return detection ++ start ++ view ++ mid
  let strategy := event o (if slice then .sliceByLine else .rollBuffer)
  let slow := o.on "null-data" || o.on "passthru"
  let core := if !slow then event o .fastLines else
    line "TRACE" "grep_searcher::searcher::core" "/workspace/crates/searcher/src/searcher/core.rs" 67 "searcher core: will use slow line searcher"
  return detection ++ start ++ view ++ strategy ++ core

end Rg.Log
