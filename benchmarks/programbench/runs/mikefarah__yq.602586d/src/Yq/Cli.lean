import Yq.Types
import Yq.Help
import Yq.Driver
namespace Yq.Cli
open Yq.Types Yq.Driver

structure Parsed where
  cmd : String := ""
  cfg : Settings := []
  pos : List String := []
  helpCmd : Option String := none
  warn : String := ""
  deriving Inhabited

def shorts : List (Char × String) :=
  [('C',"colors"),('e',"exit-status"),('f',"front-matter"),('h',"help"),('I',"indent"),
   ('i',"inplace"),('p',"input-format"),('M',"no-colors"),('N',"no-doc"),('0',"nul-output"),
   ('n',"null-input"),('o',"output-format"),('P',"prettyPrint"),('s',"split-exp"),
   ('r',"unwrapScalar"),('v',"verbose"),('V',"version"),('c',"yaml-compact-seq-indent"),('j',"tojson")]

def hasArg (s : String) : Bool :=
  ["expression","from-file","front-matter","csv-separator","indent","input-format",
   "lua-prefix","lua-suffix","output-format","properties-separator","shell-key-separator","split-exp",
   "split-exp-file","xml-attribute-prefix","xml-content-name","xml-directive-name","xml-proc-inst-prefix"].contains s

def known (s : String) : Bool :=
  hasArg s || (shorts.any (fun (_,n) => n == s)) ||
  ["csv-auto-parse","debug-node-info","header-preprocess","lua-globals","lua-unquoted",
   "properties-array-brackets","security-disable-env-ops","security-disable-file-ops","security-enable-system-operator",
   "string-interpolation","tsv-auto-parse","xml-keep-namespace","xml-raw-token","xml-skip-directives",
   "xml-skip-proc-inst","xml-strict-mode","yaml-fix-merge-anchor-to-spec"].contains s

def cmdOf (p : Parsed) : String :=
  if p.cmd != "" then p.cmd else if !p.pos.isEmpty then "eval" else ""

def flagErr (p : Parsed) (msg : String) : String := msg ++ "\n" ++ Yq.Help.usage (cmdOf p)
def displayFlag (n : String) : String :=
  ((shorts.find? fun (_,s) => s == n).map (fun (c,_) => "-" ++ String.singleton c ++ ", ")).getD "" ++ "--" ++ n
def setOpt (p : Parsed) (n v : String) : Except String Parsed := do
  let why := fun (s : String) => flagErr p ("invalid argument \"" ++ v ++ "\" for \"" ++ displayFlag n ++ "\" flag: " ++ s)
  if n == "indent" && v.toInt?.isNone then
    throw (why ("strconv.ParseInt: parsing \"" ++ v ++ "\": invalid syntax"))
  if n == "csv-separator" && v.length != 1 then throw (why ("[" ++ v ++ "] is not a valid character. Must be length 1 was " ++ toString v.length))
  let val ← if hasArg n then pure v else
    match v.toLower with
    | "true" | "t" | "1" => pure "true"
    | "false" | "f" | "0" => pure "false"
    | _ => throw (why ("strconv.ParseBool: parsing \"" ++ v ++ "\": invalid syntax"))
  return {p with
    cfg := (n,val) :: p.cfg
    helpCmd := if n == "help" then (if val == "true" then some (cmdOf p) else none) else p.helpCmd
    warn := if n == "tojson" then p.warn ++ "Flag --tojson has been deprecated, please use -o=json instead\n" else p.warn}

def scanShort (whole : String) (rest : List String) : List Char → Parsed → Except String (Parsed × List String)
  | [], p => .ok (p,rest)
  | c :: cs, p => do
    let some (_,name) := shorts.find? (fun (k,_) => k == c)
      | throw (flagErr p ("unknown shorthand flag: '" ++ String.singleton c ++ "' in " ++ whole))
    if name == "version" && cmdOf p != "" then
      throw (flagErr p ("unknown shorthand flag: '" ++ String.singleton c ++ "' in " ++ whole))
    match cs with
    | '=' :: v => return (← setOpt p name (String.ofList v), rest)
    | _ =>
      if hasArg name then
        if cs.isEmpty then
          match rest with
          | v::vs => return (← setOpt p name v,vs)
          | [] => throw (flagErr p ("flag needs an argument: '" ++ String.singleton c ++ "' in " ++ whole))
        else return (← setOpt p name (String.ofList cs), rest)
      else scanShort whole rest cs (← setOpt p name "true")

def positional (p : Parsed) (s : String) : Parsed :=
  if p.pos.isEmpty && p.cmd.isEmpty then
    match s with
    | "eval" | "e" => {p with cmd := "eval"}
    | "eval-all" | "ea" => {p with cmd := "eval-all"}
    | "completion" | "shell-completion" => {p with cmd := "completion"}
    | _ => {p with pos := [s]}
  else {p with pos := p.pos ++ [s]}

def parseAux : Nat → List String → Parsed → Except String Parsed
  | _, [], p => .ok p
  | 0, _, p => .ok p
  | k+1, a::args, p => do
    if a == "--" then return {p with pos := p.pos ++ args}
    if a.startsWith "--" then
      let kv := (a.drop 2).toString.splitOn "="
      let n := kv.headD ""
      if !known n || (n == "version" && cmdOf p != "") then throw (flagErr p ("unknown flag: --" ++ n))
      if !kv.tail.isEmpty then parseAux k args (← setOpt p n (String.intercalate "=" kv.tail))
      else if hasArg n then
        match args with
        | v::r => parseAux k r (← setOpt p n v)
        | [] => throw (flagErr p ("flag needs an argument: --" ++ n))
      else parseAux k args (← setOpt p n "true")
    else if a.startsWith "-" && a != "-" then
      let (next,r) ← scanShort a args a.toList.tail p
      parseAux k r next
    else parseAux k args (positional p a)

def parse (args : List String) := parseAux args.length args {}

def fmt? : String → Option String
  | "auto" | "a" => some "auto"
  | "yaml" | "y" | "yml" => some "yaml"
  | "kyaml" | "ky" => some "kyaml"
  | "json" | "j" => some "json"
  | "props" | "p" | "properties" => some "props"
  | "csv" | "c" => some "csv"
  | "tsv" | "t" => some "tsv"
  | "xml" | "x" => some "xml"
  | "base64" => some "base64" | "uri" => some "uri"
  | "ini" | "i" => some "ini"
  | "toml" => some "toml" | "hcl" | "h" | "tf" | "tfvars" => some "hcl"
  | "shell" | "s" | "sh" => some "shell"
  | "lua" | "l" => some "lua"
  | _ => none

def fmtErr (s : String) := "unknown format '" ++ s ++ "' please use [yaml|y|kyaml|ky|json|j|props|p|csv|c|tsv|t|xml|x|base64|uri|toml|hcl|h|shell|s|lua|l|ini|i]"

def ext (p : String) : String :=
  let name := (p.splitOn "/").getLast?.getD p
  let parts := name.splitOn "."
  if parts.length <= 1 then "" else (parts.getLast?.getD "").toLower

structure Spec where
  cfg : Settings
  source : String
  files : List String
  splitExpr : String
  ifmt : String
  ofmt : String
  allDocs : Bool
  warn : String
  deriving Inhabited

def prepare (w : Inputs) (p : Parsed) : Calc Spec := do
  let cfg := p.cfg
  let srcFile := opt cfg "from-file"
  let splitFile := opt cfg "split-exp-file"
  let forced := opt cfg "expression"
  let forced ← if srcFile.isEmpty then pure forced else fetch w (.file srcFile)
  let splitExpr ← if splitFile.isEmpty then pure (opt cfg "split-exp") else fetch w (.file splitFile)
  let headArg := p.pos.headD ""
  let useFirstFile ←
    if p.pos.isEmpty || headArg == "-" || forced != "" then pure true
    else if headArg == "." then pure false else
      match ← getRead w (.info headArg) with
      | .ok "file" => pure true
      | _ => pure false
  let source := if forced != "" then forced else if useFirstFile then "." else headArg
  let files := if useFirstFile then p.pos else p.pos.tail
  if flag cfg "inplace" && (files.isEmpty || files.head? == some "-") then
    throw (.fail "write in place flag only applicable when giving an expression and at least one file")
  if flag cfg "inplace" && splitExpr != "" then throw (.fail "write in place cannot be used with split file")
  if flag cfg "null-input" && !files.isEmpty then throw (.fail "cannot pass files in when using null-input flag")
  let first := files.headD "-"
  let rawIn := opt cfg "input-format" "auto"
  let rawOut := if flag cfg "tojson" then "json" else opt cfg "output-format" "auto"
  let autoFmt := (fmt? (ext first)).getD "yaml"
  let some ifmt := fmt? rawIn | throw (.fail (fmtErr rawIn))
  let some ofmt := fmt? rawOut | throw (.fail (fmtErr rawOut))
  let ofmt := if ofmt != "auto" then ofmt else if ifmt == "auto" then autoFmt else "yaml"
  let ifmt := if ifmt == "auto" then autoFmt else ifmt
  if ifmt == "shell" then throw (.fail "no support for shell input format")
  let cfg := ("active-output",ofmt) :: cfg
  return {cfg,source, files := if flag cfg "null-input" then [] else if files.isEmpty then ["-"] else files,
          splitExpr, ifmt, ofmt, allDocs := p.cmd == "eval-all", warn := p.warn}

end Yq.Cli
