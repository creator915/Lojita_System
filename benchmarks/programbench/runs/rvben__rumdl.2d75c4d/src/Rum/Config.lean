import Rum.Types
import Rum.Assets
import Rum.Catalog
import Rum.Args
import Rum.Convert
namespace Rum.Config
open Rum.Types Rum.Catalog Rum.Args

structure Data where
  file : String := ""
  raw : Options := []
  warnings : String := ""
  deriving Inhabited

def unquote (s : String) :=
  let x := strip s
  if (x.startsWith "\"" && x.endsWith "\"") || (x.startsWith "'" && x.endsWith "'") then
    cut (firstN x (x.length-1)) 1
  else x

def unbox (s : String) := cut (firstN s (s.length-1)) 1
def value (s : String) :=
  if s.startsWith "[" then String.intercalate "," ((csv (unbox s)).map unquote)
  else unquote s

def Data.options (d : Data) : Options :=
  d.raw.filterMap fun (k,v) =>
    let field := if k.startsWith "global." then cut k 7 else k
    if ["disable","enable","include","exclude"].contains field && !v.startsWith "[" then none
    else some (field,value v)

def commentFree (s : String) : String := Id.run do
  let mut q := ' '
  let mut r := ""
  for c in s.toList do
    if q == ' ' then
      if c == '#' then break
      if c == '"' || c == '\'' then q := c
    else if q == c then q := ' '
    r := r.push c
  return strip r

def warning (s : String) := "\x1b[33m[config warning]\x1b[0m " ++ s ++ "\n"

def suggest (s : String) :=
  match s.toUpper with
  | "MD999" => " (did you mean: MD069?)"
  | "MD000" => " (did you mean: MD050?)"
  | "MD002" => " (did you mean: MD042?)"
  | "MD006" => " (did you mean: MD001?)"
  | "MD008" => " (did you mean: MD028?)"
  | _ => ""

def invalid (path : String) (i col : Nat) (line msg : String) (width : Nat := 1) :=
  failure (s!"Config error: Failed to parse config: {path}: Failed to parse TOML: TOML parse error at line {i}, column {col}\n  |\n{i} | {line}\n  | " ++
    repeatStr " " (col-1) ++ repeatStr "^" (max 1 width) ++ "\n" ++ msg ++ "\n")

def glKeys := csv "enable,disable,exclude,include,extend-enable,extend-disable,respect-gitignore,line-length,fixable,unfixable,flavor,force-exclude,cache,cache-dir,output-format,fail-on,default-severity"

def parseToml (path raw : String) : Except Result Data := do
  let py := path.endsWith "pyproject.toml"
  let mut sect := ""
  let mut pairs : Options := []
  let mut warnings := ""
  let mut pending := ""
  let mut i := 0
  for row in raw.splitOn "\n" do
    i := i+1
    let line := pending ++ commentFree row
    if line.isEmpty then continue
    if line.startsWith "[" then
      if !line.endsWith "]" then throw (invalid path i (row.length+1) row "unclosed table, expected `]`")
      sect := strip (unbox line)
      if py then
        if sect == "tool.rumdl" then sect := "global"
        else if sect.startsWith "tool.rumdl." then sect := cut sect 11
        else sect := "_skip"
      if sect.startsWith "md" then sect := sect.toUpper
      if sect != "_skip" && !["global","per-file-ignores","per-file-flavor"].contains sect && !sect.startsWith "code-block-tools" &&
         !rules.any (fun r => r.code == sect) then
        warnings := warnings ++ warning (s!"Unknown rule in {path}: {sect}" ++ suggest sect)
    else if sect != "_skip" then
      let ps := line.splitOn "="
      let lhs := strip (ps.headD "")
      if ps.length == 1 || (lhs.contains " " && !lhs.startsWith "\"" && !lhs.startsWith "'") then
        let n := (line.toList.takeWhile (fun c => c.isAlphanum || c == '-' || c == '_')).length
        throw (invalid path i (line.length - (lstrip (cut line n)).length+1) row "key with no value, expected `=`")
      let key := unquote (ps.headD "")
      let k := if sect.startsWith "per-file" then key else key.replace "_" "-"
      let v := strip (String.intercalate "=" ps.tail)
      if v.startsWith "[" && !v.endsWith "]" then
        pending := line
        continue
      pending := ""
      if !path.isEmpty then
        let test := if v.startsWith "[" then strip (unbox v) else v
        let word := String.ofList (test.toList.takeWhile Char.isAlpha)
        if v.isEmpty || (!word.isEmpty && !["false","true","nan","inf"].contains word) then
          let col := if v.isEmpty then row.length+1 else ((row.splitOn test).headD "").length+1
          throw (invalid path i col row "string values must be quoted, expected literal string" word.length)
      if sect.isEmpty then
        if !py && !path.isEmpty then warnings := warnings ++ warning s!"Unknown rule in {path}: {key}"
        continue
      if sect == "global" && !glKeys.contains k then warnings := warnings ++ warning s!"Unknown global option in {path}: {key}"
      let clean := if v.startsWith "[" then "[" ++ String.intercalate ", " (csv (unbox v)) ++ "]" else v
      pairs := (sect ++ "." ++ k,clean) :: pairs
  if !pending.isEmpty then
    let extra := if raw.endsWith "\n" then 1 else 0
    let last := ((raw.trimAsciiEnd.toString.splitOn "\n").getLastD "")
    throw (invalid path (i-extra) (last.length+1+extra) last "unclosed array, expected `]`")
  return ⟨path,pairs.reverse,warnings⟩

def noConfig (c : Cli) := has c.opts "isolated" || has c.opts "no-config"
def candidates (c : Cli) := if noConfig c then [] else if has c.opts "config" then [get c.opts "config"]
  else [".rumdl.toml","rumdl.toml","pyproject.toml",".markdownlint.json",".markdownlint.jsonc",".markdownlint.yaml",".markdownlint.yml",".markdownlint-cli2.jsonc",".markdownlint-cli2.yaml"]
def load (c : Cli) (files : Options) : Except Result Data := do
  for name in candidates c do
    if let some src := files.lookup name then
      if [".json",".jsonc",".yaml",".yml"].any (fun s => name.endsWith s) then
        match Convert.parseConfig name src with
        | .error e => throw (failure ("Config error: Failed to parse config: " ++ name ++ ": " ++ e))
        | .ok fields =>
          let sections := Convert.convert (match fields.lookup "config" with
            | some (.obj sub) => sub
            | _ => fields)
          return ← parseToml name (Convert.toml sections)
      if name != "pyproject.toml" || src.contains "[tool.rumdl" then return ← parseToml name src
  if has c.opts "config" then
    throw (failure ("Config error: Failed to read config file at " ++ get c.opts "config" ++ ": No such file or directory (os error 2)"))
  return {}

def defaults : Options :=
  match parseToml "" Assets.defaults with | .ok d => d.raw | _ => []

def origin (d : Data) (k : String) : String :=
  if !has d.raw k then "[from default]" else if d.file.endsWith "pyproject.toml" then "[from pyproject.toml]" else "[from project config]"

def validate (d : Data) : String := Id.run do
  let mut result := ""
  for (k,v) in d.raw do
    if !k.startsWith "MD" then continue
    let fields := k.splitOn "."
    let name := fields.headD ""
    let key := fields.getLastD ""
    if !rules.any (·.code == name) then continue
    if k == "MD009.br-spaces" && ["0","1"].contains v then
      result := result ++ s!"Warning: Invalid configuration for rule MD009: Line break spaces must be at least 2, got {v}. Markdown requires at least 2 trailing spaces to create a line break (CommonMark specification). Values of 0 or 1 do not create line breaks.\nin `br-spaces`\n\nUsing default values for rule MD009.\nHint: Check the documentation for valid configuration values.\n"
    if !has defaults k && !["severity","headers","code-blocks"].contains key then
      let hint := if key == "line-lenght" then " (did you mean: line-length?)" else ""
      result := result ++ warning s!"Unknown option for rule {name}: {key}{hint}"
  return result

def query (d : Data) (s : String) : Result := Id.run do
  let [sect,field] := s.splitOn "." | return failure "Key must be in the form global.key or MDxxx.key"
  let key := sect ++ "." ++ field.replace "_" "-"
  let all := d.raw ++ defaults
  if sect == "global" then
    if !has defaults key then return failure s!"Unknown global key: {field}"
    let v := if field == "flavor" then quote (unquote (get all key)).toLower else get all key
    return success s!"{s} = {v} {origin d key}\n"
  if !has all key then
    let code := if sect.startsWith "md" then sect.toUpper else sect
    return failure s!"Unknown config key: {code}.{field}"
  return success s!"{key} = {get all key} {origin d key}\n"

def sections (opts : Options) :=
  let ks := (opts.map fun (k,_) => (k.splitOn ".").headD "").eraseDups
  (["global"].filter ks.contains) ++ ((ks.filter (· != "global")).mergeSort (· <= ·))

def display (d : Data) (changed : Bool) : String := Id.run do
  let keys := (defaults.map Prod.fst ++ d.raw.map Prod.fst).eraseDups.filter fun k =>
    if changed then has d.raw k else has defaults k || !k.startsWith "global."
  let mut ls : List (String × String) := []
  for sect in sections (d.raw ++ defaults) do
    let ks := keys.filter (·.startsWith (sect ++ "."))
    if ks.isEmpty then continue
    ls := ("[" ++ sect ++ "]","") :: ls
    for key in ks do
      let name := cut key (sect.length+1)
      let name := if sect == "global" then name.replace "-" "_" else name
      let v := get (d.raw ++ defaults) key
      let v := if key != "global.flavor" then v else match (unquote v).toLower with
        | "mkdocs" => "MkDocs" | "mdx" => "MDX" | _ => (unquote v).capitalize
      ls := (name ++ " = " ++ v, origin d key)::ls
    ls := ("","")::ls
  if ls.isEmpty then return "All configurations are using default values.\n"
  let width := ls.foldl (fun n p => max n (p.1.length+1)) 0
  return String.join (ls.reverse.map fun (s,tag) =>
    if s.isEmpty then "\n" else s ++ repeatStr " " (width-s.length) ++ tag ++ "\n")

def dumpArray (v : String) (json : Bool) : String :=
  if !v.startsWith "[" || v == "[]" then v else
    let vs := csv (unbox v)
    if json then "[\n      " ++ String.intercalate ",\n      " vs ++ "\n    ]"
    else if vs.length < 2 then v else "[\n    " ++ String.intercalate ",\n    " vs ++ ",\n]"

def dump (d : Data) (json : Bool) : String := Id.run do
  let base := match parseToml "" Assets.toml with | .ok data => data.raw | _ => []
  let opts := d.raw ++ base
  let mut parts := #[]
  let blocks := ["global","per-file-ignores","per-file-flavor","code-block-tools"] ++
    (if json then [] else ["code-block-tools.languages","code-block-tools.language-aliases","code-block-tools.tools"]) ++
    ((sections d.raw).filter (·.startsWith "MD"))
  for block in blocks do
    let keys := ((base ++ d.raw).map Prod.fst).eraseDups.filter (·.startsWith (block ++ "."))
    let mut fields := #[]
    for key in keys do
      let k := cut key (block.length+1)
      let v := dumpArray (get opts key) json
      if json then fields := fields.push (quote k ++ ": " ++ v)
      else fields := fields.push ((if block.startsWith "per-file" then quote k else k) ++ " = " ++ v)
    if json then
      if block == "code-block-tools" then
        fields := fields ++ #["\"languages\": {}","\"language-aliases\": {}","\"tools\": {}"]
      let obj := if fields.isEmpty then "{}" else "{\n    " ++ String.intercalate ",\n    " fields.toList ++ "\n  }"
      parts := parts.push (quote block ++ ": " ++ obj)
    else parts := parts.push (String.intercalate "\n" (("[" ++ block ++ "]") :: fields.toList))
  if json then return "{\n  " ++ String.intercalate ",\n  " parts.toList ++ "\n}\n"
  let s := String.intercalate "\n\n" parts.toList ++ "\n\n"
  return s.replace "preferred-aliases = {}\nstyle = \"disabled\"\nunknown-language-action = \"ignore\"" "style = \"disabled\"\nunknown-language-action = \"ignore\"\n\n[MD040.preferred-aliases]"

def run (c : Cli) (cfg : Data) (cwd : String) : Result := Id.run do
  let only := has c.opts "defaults"
  let changed := has c.opts "no-defaults"
  if only && changed then return failure "Error: Cannot use both --defaults and --no-defaults flags together"
  if c.cmd == "config get" then return query cfg c.arg
  if c.cmd == "config file" then
    if noConfig c then return success "No configuration file loaded (--no-config/--isolated specified)\n"
    if cfg.file.isEmpty then return success "No configuration file found (using defaults)\n"
    return success ((if cfg.file.startsWith "/" then "" else cwd ++ "/") ++ cfg.file ++ "\n")
  let d : Data := if only then {} else cfg
  let fmt := get c.opts "output"
  if fmt == "json" || fmt == "toml" then
    let d := if only then { d with raw := defaults.filter fun p => !p.1.startsWith "global." } else d
    return success (dump d (fmt == "json"))
  return success (display d changed)

end Rum.Config
