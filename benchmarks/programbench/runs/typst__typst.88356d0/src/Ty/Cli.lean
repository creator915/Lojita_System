import Ty.Types
namespace Ty.Cli
open Ty.Types

private def commands : List String :=
  ["compile", "watch", "init", "eval", "query", "fonts", "completions", "info", "update", "help"]

private def canonical : String → String
  | "c" => "compile"
  | "w" => "watch"
  | s => s

private def isBuild (cmd : String) : Bool := cmd == "compile" || cmd == "watch"

private def params : String → List String
  | "compile" | "watch" => ["<INPUT>", "[OUTPUT]"]
  | "eval" => ["<EXPRESSION>"]
  | "query" => ["<INPUT>", "<SELECTOR>"]
  | "init" => ["<TEMPLATE>", "[DIR]"]
  | "completions" => ["<SHELL>"]
  | "update" => ["[VERSION]"]
  | "help" => ["[COMMAND]..."]
  | "" => ["<COMMAND>"]
  | _ => []

private def fonts := ["font-path", "ignore-system-fonts", "ignore-embedded-fonts"]
private def packages := ["package-path", "package-cache-path"]
private def paths := ["root", "input"] ++ fonts ++ packages ++ ["creation-timestamp"]
private def procOpts := ["jobs", "features", "diagnostic-format"]
private def buildOpts := ["format"] ++ paths ++ ["pages", "pdf-standard", "no-pdf-tags",
  "ppi", "deps", "deps-format"] ++ procOpts ++ ["open", "timings"]

private def options : String → List String
  | "" => ["color", "cert", "help", "version"]
  | "compile" => buildOpts ++ ["help"]
  | "watch" => buildOpts ++ ["no-serve", "no-reload", "port", "help"]
  | "init" => packages ++ ["help"]
  | "eval" => ["in", "target", "format", "pretty"] ++ paths ++ procOpts ++ ["help"]
  | "query" => ["field", "one", "format", "pretty", "target"] ++ paths ++ procOpts ++ ["help"]
  | "fonts" => fonts ++ ["variants", "help"]
  | "info" => ["format", "pretty", "help"]
  | "completions" => ["help"]
  | "update" => ["force", "revert", "backup-path", "help"]
  | _ => []

private def envKey : String → String
  | "cert" => "TYPST_CERT"
  | "root" => "TYPST_ROOT"
  | "package-path" => "TYPST_PACKAGE_PATH"
  | "package-cache-path" => "TYPST_PACKAGE_CACHE_PATH"
  | "font-path" => "TYPST_FONT_PATHS"
  | "ignore-system-fonts" => "TYPST_IGNORE_SYSTEM_FONTS"
  | "ignore-embedded-fonts" => "TYPST_IGNORE_EMBEDDED_FONTS"
  | "creation-timestamp" => "SOURCE_DATE_EPOCH"
  | "features" => "TYPST_FEATURES"
  | "backup-path" => "TYPST_UPDATE_BACKUP_PATH"
  | _ => ""

private def choices (cmd : String) : String → List String
  | "color" => ["auto", "always", "never"]
  | "target" => ["paged", "html"]
  | "format" => if isBuild cmd then ["pdf", "png", "svg", "html"] else ["json", "yaml"]
  | "features" => ["html", "a11y-extras"]
  | "diagnostic-format" => ["human", "short"]
  | "deps-format" => ["json", "zero", "make"]
  | "pdf-standard" => ["1.4", "1.5", "1.6", "1.7", "2.0", "a-1b", "a-1a",
      "a-2b", "a-2u", "a-2a", "a-3b", "a-3u", "a-3a", "a-4", "a-4f", "a-4e", "ua-1"]
  | "shell" => ["bash", "elvish", "fish", "powershell", "zsh"]
  | "ignore-system-fonts" | "ignore-embedded-fonts" => ["true", "false"]
  | _ => []

private def isSwitch (key : String) : Bool :=
  ["ignore-system-fonts", "ignore-embedded-fonts", "no-pdf-tags", "pretty", "variants",
   "one", "force", "revert", "no-serve", "no-reload", "help", "version"].contains key

private def isMany (key : String) : Bool :=
  ["input", "font-path", "pages", "features", "pdf-standard"].contains key

private def metavar : String → String
  | "font-path" | "root" | "package-path" | "package-cache-path" => "DIR"
  | "input" => "key=value"
  | "deps" => "PATH"
  | "backup-path" => "FILE"
  | "creation-timestamp" => "UNIX_TIMESTAMP"
  | "open" => "VIEWER"
  | "timings" => "OUTPUT_JSON"
  | k => (k.replace "-" "_").toUpper

private def optVal (k : String) := k == "open" || k == "timings"

private def label (k : String) : String :=
  if k == "shell" then "<SHELL>" else
  let v := "<" ++ metavar k ++ ">"
  "--" ++ k ++ (if isSwitch k then "" else if optVal k then " [" ++ v ++ "]" else " " ++ v)

private def usage (cmd : String) (keys : List String := []) (full := true)
    (needOut := false) : String :=
  let p := if needOut then ["<INPUT>", "<OUTPUT>"] else params cmd
  let ks := if full && keys.isEmpty && cmd != "completions" && cmd != "help"
    then ["[OPTIONS]"] else keys.eraseDups.map label
  "\n\nUsage: " ++ String.intercalate " "
    (["executable"] ++ (if cmd == "" then [] else [cmd]) ++ ks ++ p)

private def failMsg (msg : String) : Output :=
  {code := 2, err := "error: " ++ msg ++ "\n\nFor more information, try '--help'.\n"}

-- Match characters at most half a word apart, then count transpositions.
private def similar (a b : String) : Nat := Id.run do
  if a == b then return 10000
  let n := a.length
  let m := b.length
  if n == 0 || m == 0 || n > 256 then return 0
  let w := max n m / 2 - 1
  let bs := b.toList.zipIdx
  let mut used : List Nat := []
  let mut matched : List Char := []
  for (x,i) in a.toList.zipIdx do
    if let some (_,j) := bs.find? (fun (y,j) =>
        x == y && j ≤ i + w && i ≤ j + w && !used.contains j) then
      used := j :: used
      matched := x :: matched
  let k := used.length
  if k == 0 then return 0
  let ys := bs.filterMap (fun (y,j) => if used.contains j then some y else none)
  let t := ((matched.reverse.zip ys).filter (fun (x,y) => x != y)).length / 2
  return (10000 * k / m + 10000 * k / n + 10000 * (k-t) / k) / 3

private def suggestions (s : String) (xs : List String) : List String :=
  let scored := xs.map fun x => (similar s x, x)
  ((scored.filter fun item => item.1 > 7000).mergeSort
    (fun a b => a.1 ≤ b.1)).map Prod.snd

private def quote (s : String) : String := "'" ++ s ++ "'"

private def tip (kind : String) (xs : List String) : String :=
  match xs with
  | [] => ""
  | [v] => "\n\n  tip: a similar " ++ kind ++ " exists: " ++ quote v
  | vs => "\n\n  tip: some similar " ++ kind ++ "s exist: " ++
      String.intercalate ", " (vs.map quote)

private def possible (vs : List String) : String :=
  if vs.isEmpty then "" else "\n  [possible values: " ++ String.intercalate ", " vs ++ "]"

private def badValue (key value : String) (reason : String) : Output :=
  failMsg ("invalid value " ++ quote value ++ " for " ++ quote (label key) ++ ": " ++ reason)

private def enumError (key value : String) (vs : List String) : Output :=
  failMsg ("invalid value " ++ quote value ++ " for " ++ quote (label key) ++ possible vs ++
    tip "value" ((suggestions value vs).getLast?).toList)

private def noValue (cmd key : String) : Output :=
  failMsg ("a value is required for " ++ quote (label key) ++
    " but none was supplied" ++ possible (choices cmd key))

private def stripPlus (s : String) := if s.startsWith "+" then (s.drop 1).toString else s
private def unsigned (s : String) := if s.startsWith "-" then (s.drop 1).toString else stripPlus s

private def u64max : Nat := 18446744073709551615

private def pageNum (s : String) : Except String Nat := do
  let some n := (stripPlus s).toNat? | throw "not a valid page number"
  if n > u64max then throw "not a valid page number"
  if n == 0 then throw "page numbers start at one"
  return n

private def pageRange (s : String) : Except String Unit := do
  match s.splitOn "-" with
  | [""] => throw "page export range must not be empty"
  | [v] => let _ ← pageNum v; return ()
  | ["",""] => throw "page export range must have start or end"
  | [l,r] =>
    let a ← if l == "" then pure 1 else pageNum l
    let b ← if r == "" then pure u64max else pageNum r
    if b < a then throw "page export range must end at a page after the start"
  | _ => throw "page export range must have a single hyphen"

private def digits (s : String) : Bool := !s.isEmpty && s.toList.all Char.isDigit
private def floatOK (s : String) : Bool :=
  let s := (unsigned s).toLower
  let parts := s.splitOn "e"
  if ["inf","infinity","nan"].contains s then true
  else if parts.length > 2 || (parts.drop 1).any (fun v => !digits (unsigned v)) then false
  else match (parts.headD "").splitOn "." with
    | [a] => digits a
    | [a,b] => digits (a ++ b)
    | _ => false

private def intErr (s : String) (bound : Nat) : String :=
  if s == "" then "cannot parse integer from empty string"
  else match (stripPlus s).toNat? with
    | none => "invalid digit found in string"
    | some n => if n > bound then "number too large to fit in target type" else ""

private def checkOne (cmd key v : String) : Except Output Unit := do
  let vs := choices cmd key
  if !vs.isEmpty && !vs.contains v then throw (enumError key v vs)
  match key with
  | "pages" =>
    if let .error msg := pageRange v then throw (badValue key v msg)
  | "input" =>
    if !v.contains '=' then
      throw (badValue key v "input must be a key and a value separated by an equal sign")
    if ((v.splitOn "=").headD "").trimAscii.isEmpty then throw (badValue key v "the key was missing or empty")
  | "jobs" | "port" =>
    let msg := intErr v (if key == "port" then 65535 else u64max)
    if msg != "" then throw (badValue key v msg)
  | "creation-timestamp" =>
    let neg := v.startsWith "-"
    let mag := unsigned v
    let err := intErr mag (if neg then 9223372036854775808 else 9223372036854775807)
    let msg := if v != "" && !digits mag then "invalid digit found in string"
      else if neg then err.replace "too large" "too small" else err
    if msg != "" then
      throw (badValue key v ("timestamp must be decimal integer (" ++ msg ++ ")"))
    let n := mag.toNat?.getD 0
    if n > (if neg then 8334601228800 else 8210266876799) then
      throw (badValue key v "timestamp out of range")
  | "ppi" =>
    if !floatOK v then
      throw (badValue key v (if v == "" then "cannot parse float from empty string" else "invalid float literal"))
  | _ => pure ()

private def addValues (c : Config) (key value : String) : Except Output Config := do
  let vs := match key with
    | "font-path" => value.splitOn ":"
    | "pages" | "features" | "pdf-standard" => value.splitOn ","
    | _ => [value]
  let mut acc := c.opts
  for v in vs do
    if !isSwitch key then checkOne c.cmd key v
    acc := (key,v) :: acc
  return {c with opts := acc}

-- Track only arguments local to the current subcommand in contextual usage.
private def used (c : Config) : List String :=
  let keys := options c.cmd
  (c.opts.reverse.filterMap fun (k,_) => if keys.contains k then some k else none).eraseDups

private def unknownCommand (cmd v : String) (viaHelp := false) : Output :=
  let xs := if viaHelp || cmd != "" then [] else
    suggestions v (["c","w"] ++ commands.filter fun k => k != "query" && k != "update")
  failMsg ("unrecognized subcommand " ++ quote v ++ tip "subcommand" xs ++ usage cmd)

private def unexpected (s : String) := "unexpected argument " ++ quote s ++ " found"

private def otherCommand (key : String) (args : List String) : Option String := do
  let mut candidates := []
  for cmd in commands do
    let some name := (suggestions key (options cmd)).getLast? | continue
    candidates := candidates ++ [(cmd,name)]
  let (cmd,name) ← (candidates.find? fun (cmd,_) => args.contains cmd) <|> candidates.head?
  return "\n\n  tip: " ++ quote (cmd ++ " --" ++ name) ++ " exists"

private def badFlag (c : Config) (s : String) (rest : List String) : Output :=
  let long := s.startsWith "--"
  let key := (s.drop 2).toString
  let candidate := if long then (suggestions key (options c.cmd)).getLast? else none
  let passTip := if c.cmd != "" && !(params c.cmd).isEmpty then
    "\n\n  tip: to pass " ++ quote s ++ " as a value, use " ++ quote ("-- " ++ s) else ""
  let (hint,extra) := match candidate with
    | some k => (tip "argument" ["--" ++ k], [k])
    | none =>
      let hint := if c.cmd == "" && long then (otherCommand key rest).getD "" else passTip
      (hint,[])
  failMsg (unexpected s ++ hint ++ usage c.cmd (used c ++ extra) c.pos.isEmpty)

private def withEnv (c : Config) (keys : List String) : Except Output Config := do
  -- Environment values precede all explicit options in command-line order.
  let mut result := {c with opts := []}
  for k in keys do
    let envName := envKey k
    if envName == "" || c.has k then continue
    let some v := c.env.lookup envName | continue
    if isSwitch k then
      if v == "true" then
        result ← addValues result k ""
      else if v != "false" then
        throw (enumError k v (choices c.cmd k))
    else result ← addValues result k v
  return {c with opts := c.opts ++ result.opts}

private def conflict (c : Config) (k other : String) : Output :=
  let b := if other == "version-pos" then "[VERSION]" else label other
  failMsg ("the argument " ++ quote (label k) ++ " cannot be used with " ++ quote b ++
    usage c.cmd ((used c).filter (· != other)) false)

private def finish (c : Config) : Except Output Config := do
  let ctx ← withEnv c (if c.cmd == "" then ["cert"] else "cert" :: options c.cmd)
  if c.cmd == "" then return {ctx with cmd := "welcome"}
  if c.cmd == "update" && c.has "revert" then
    if !c.pos.isEmpty then throw (conflict c "revert" "version-pos")
    if c.has "force" then throw (conflict c "revert" "force")
  let feed := isBuild c.cmd && c.pos == ["-"]
  let remaining := (params c.cmd).drop c.pos.length
  let missing := if feed then ["<OUTPUT>"] else remaining.filter (fun p => p.startsWith "<")
  if !missing.isEmpty then
    throw (failMsg ("the following required arguments were not provided:\n  " ++
      String.intercalate "\n  " missing ++ usage c.cmd (used c) false feed))
  return ctx

private def showHelp (env : Pairs) (cmd : String) (short : Bool) : Config :=
  {cmd := "help", pos := if cmd == "" then [] else [cmd],
   opts := if short then [("short","")] else [], env := env}

private def helpCmd (env : Pairs) (args : List String) : Except Output Config := do
  match args with
  | [] => return showHelp env "" false
  | arg :: tail =>
    let cmd := canonical arg
    if !commands.contains cmd then throw (unknownCommand "" arg true)
    if let extra :: _ := tail then throw (unknownCommand cmd extra true)
    return showHelp env cmd false

private def shortKey (cmd : String) : Char → String
  | 'h' => "help"
  | 'V' => "version"
  | 'f' => if isBuild cmd || cmd == "info" then "format" else ""
  | 'j' => "jobs"
  | _ => ""

private def isFlag (a : String) := a.startsWith "-" && a != "-"

private structure Flag where
  key : String
  raw : String
  val : Option String

private def splitFlag (cmd a : String) : Flag :=
  if a.startsWith "--" then
    match (a.drop 2).toString.splitOn "=" with
    | [] => ⟨"",a,none⟩
    | k :: vs => ⟨k,"--" ++ k, if vs.isEmpty then none else some (String.intercalate "=" vs)⟩
  else
    let ch := a.toList[1]?.getD '-'
    let k := shortKey cmd ch
    let v := (a.drop 2).toString
    let val := if v == "" || isSwitch k then none else
      some (if v.startsWith "=" then (v.drop 1).toString else v)
    ⟨k,"-" ++ String.singleton ch,val⟩

private def putFlag (c : Config) (k v : String) : Except Output Config := do
  if c.has k && !isMany k then
    throw (failMsg ("the argument " ++ quote (label k) ++ " cannot be used multiple times" ++
      usage c.cmd (used c)))
  addValues c k v


private inductive Step where
  | stop (out : Config)
  | next (c : Config) (literal takeVal : Bool)

private def parseFlag (c : Config) (a : String) (rest : List String) : Except Output Step := do
  let f := splitFlag c.cmd a
  let k := f.key
  if !(options c.cmd).contains k then throw (badFlag c f.raw rest)
  if isSwitch k then
    if let some v := f.val then
      throw (failMsg ("unexpected value " ++ quote v ++ " for " ++ quote (label k) ++
        " found; no more were expected" ++ usage c.cmd (used c ++ [k])))
    if k == "help" then return .stop (showHelp c.env c.cmd (a.startsWith "-h"))
    if k == "version" then return .stop {cmd := "version", env := c.env}
    return .next (← putFlag c k "") false false
  if let some v := f.val then return .next (← putFlag c k v) false false
  if let v :: more := rest then
    if !isFlag v then return .next (← putFlag c k v) false true
    if !optVal k then
      let next := splitFlag c.cmd v
      if v != "--" && !(options c.cmd).contains next.key then throw (badFlag {c with pos := []} next.raw more)
      if next.key == "help" then return .stop (showHelp c.env c.cmd (v.startsWith "-h"))
      if next.key == "version" then return .stop {cmd := "version", env := c.env}
  if optVal k then return .next (← putFlag c k "") false false
  throw (noValue c.cmd k)

private def step (c : Config) (literal : Bool) (a : String) (rest : List String) : Except Output Step := do
  if !literal && a == "--" then return .next c true false
  if !literal && isFlag a then return ← parseFlag c a rest
  if c.cmd == "" then
    let cmd := canonical a
    if !commands.contains cmd then throw (unknownCommand "" a)
    if literal then
      throw (failMsg (unexpected a ++ "\n\n  tip: subcommand " ++ quote a ++
        " exists; to use it, remove the '--' before it" ++ usage ""))
    if cmd == "help" then return .stop (← helpCmd c.env rest)
    return .next {c with cmd := cmd} false false
  if c.pos.length >= (params c.cmd).length then
    throw (failMsg (unexpected a ++ usage c.cmd))
  if c.cmd == "completions" then checkOne c.cmd "shell" a
  return .next {c with pos := c.pos ++ [a]} literal false

private def scan (c : Config) (literal : Bool) : List String → Except Output Config
  | [] => finish c
  | a :: rest =>
    match step c literal a rest with
    | .error err => .error err
    | .ok (.stop out) => .ok out
    | .ok (.next ctx lit false) => scan ctx lit rest
    | .ok (.next ctx lit true) =>
      match rest with
      | [] => finish ctx
      | _ :: more => scan ctx lit more

-- args excludes argv[0]. Repeated values are recovered in source order via Config.all.
-- Preserve raw input pairs, and ranges rather than eagerly enumerating page numbers.
def parse (args : List String) (env : Pairs) : Except Output Config :=
  scan {env := env} false args

end Ty.Cli

