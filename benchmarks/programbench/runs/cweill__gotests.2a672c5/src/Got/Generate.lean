import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Got.Types
import Got.Lex
import Got.Parser
import Got.Model
import Got.Render
import Got.Format
import Got.Regex
import Got.Json
import Got.Files
import Got.Custom
import Got.Ollama
namespace Got.Generate
open Got.Types Got.Parser Got.Model Got.Files LojitaCtx.Posix LojitaCtx.Io

structure Options where
  cfg : Config
  filter : Func → Bool
  vars : Texts := []
  templateFiles : Texts := []
  templateError : String := ""

def warning (c : Config) :=
  if !c.ai then "" else
    "⚠️  WARNING: Function source code will be sent to AI provider at " ++ c.endpoint ++
    "\n   Ensure your code does not contain secrets or sensitive information.\n\n"

def validateAI (c : Config) : String :=
  if c.model.isEmpty then "-ai-model cannot be empty when using -ai flag"
  else if c.minCases < 1 then "-ai-min-cases must be at least 1, got " ++ toString c.minCases
  else if c.maxCases > 100 then "-ai-max-cases must be at most 100, got " ++ toString c.maxCases
  else if c.minCases > c.maxCases then
    "-ai-min-cases (" ++ toString c.minCases ++ ") cannot be greater than -ai-max-cases (" ++ toString c.maxCases ++ ")"
  else ""

def check (c : Config) : Except Result Options := do
  let err := warning c
  if c.ai && validateAI c != "" then
    throw {err := err ++ "Error: " ++ validateAI c ++ "\n", code := 1}
  if !c.all && !c.exported && c.onlyPat == "" && c.exclPat == "" then
    throw {out := "Please specify either the -only, -excl, -exported, or -all flag\n", err}
  let incl ← (Got.Regex.compile c.onlyPat).mapError (fun s => {out := "Invalid -only regex: " ++ s ++ "\n", err : Result})
  let excl ← (Got.Regex.compile c.exclPat).mapError (fun s => {out := "Invalid -excl regex: " ++ s ++ "\n", err : Result})
  let vars ← if c.params.isEmpty then pure [] else
    (Got.Json.parseObject c.params).mapError (fun s => {out := "Failed to unmarshal template_params JSON: " ++ s, err : Result})
  return {cfg := c, filter := selected c incl excl, vars}

def parameters (o : Options) :=
  let p := o.cfg.paramsFile
  doneOr (A := Except Result Options) <|
    if p.isEmpty then .inl (.ok o) else .inr <|
    (readText p).map fun r =>
      let err := warning o.cfg
      match r with
      | .ok s =>
        match Got.Json.parseObject s with
        | .ok vars => .ok {o with vars := vars ++ o.vars}
        | .error e => .error {out := "Failed to umarshal " ++ p ++ " er " ++ e, err}
      | .err e =>
        let op := if e = .EISDIR then "read " else "open "
        .error {out := "Failed to read from " ++ p ++ " ,err " ++ op ++ p ++ ": " ++ errmsg e, err}
      | _ => .ok o

def templates (o : Options) :=
  let d := o.cfg.tmplDir
  let msg := "output.Process: loading custom templates"
  doneOr (A := Options) <|
    if d == "" then
      let name := o.cfg.tmpl
      if name == "" || name == "testify" then .inl o else
        let why := if name == "test" then "function.tmpl:1: comment ends before closing delimiter"
                   else "pattern matches no files: " ++ "\x60*.tmpl\x60"
        .inl {o with templateError := msg ++ " of name: templates.ParseFS: template: " ++ why}
    else .inr <|
      next (FsLib.readDir hIo hFs (bytes d)) fun r =>
        let o := {o with cfg := {o.cfg with tmpl := ""}}
        let fail := fun e => Sum.inl {o with templateError := msg ++ ": " ++ e}
        doneOr <| match r with
        | .ok es =>
          let files := (es.filterMap fun e => if e.kind = .directory then none else some (string e.name)).mergeSort
          if files.isEmpty then fail "tmpls.ParseFiles: template: no files named in call to ParseFiles"
          else .inr <| (gather files fun f => (readText (join d f)).map fun
            | .ok text => (f,text)
            | _ => (f,"")).map fun ts => {o with templateFiles := ts}
        | .err e =>
          let op := if e = .ENOTDIR then "readdirent " else "open "
          fail ("ioutil.ReadDir: " ++ op ++ d ++ ": " ++ errmsg e)
        | _ => .inl o

def aiUnavailable (ep : String) : String := Id.run do
  let before := "output.Process: failed to create AI provider: invalid endpoint: "
  let malformed := before ++ "invalid URL format: parse \"" ++ ep ++ "\": "
  if ep == "" then return before ++ "endpoint cannot be empty"
  if ep.startsWith ":" then return malformed ++ "missing protocol scheme"
  let scheme := if ep.contains ":" then ((ep.splitOn ":").headD "").toLower else ""
  if scheme.toList.head?.any Char.isDigit then return malformed ++ "first path segment in URL cannot contain colon"
  if scheme != "http" && scheme != "https" then
    return before ++ "invalid URL scheme \"" ++ scheme ++ "\": only http and https are allowed"
  let host := (((ep.splitOn "://")[1]?.getD "").splitOn "/").headD ""
  if host == "" then return before ++ "URL must include a host"
  if host.contains " " then return malformed ++ "invalid character \" \" in host name"
  if host.contains ":" && !host.endsWith "]" then
    let port := (host.splitOn ":").getLast?.getD ""
    if !port.toList.all Char.isDigit then return malformed ++ "invalid port \":" ++ port ++ "\" after host"
  return "output.Process: AI provider ollama is not available - ensure Ollama is running at " ++ ep

structure OutputFile where
  name : String
  report : String
  content : String

structure Input where
  path : String
  dir : String
  empty : Bool
  parsed : Except String Parsed

def parseInput (pair : String × String) : Input :=
  {path := pair.1, dir := dirOf pair.1, empty := pair.2.isEmpty, parsed := parse pair.2}

def parseTarget (file : Input) (kind : String) : Except String Parsed := do
  let msg := "Parser.Parse " ++ kind ++ " file: "
  if file.empty then throw (msg ++ "file is empty")
  file.parsed.mapError (fun e => msg ++ "target parser.ParseFile(): " ++ file.path ++ ":" ++ e)

structure Suite where
  src : Source
  dest : String
  existing : Option Parsed
  plans : List TestPlan

def generateOne (o : Options) (data : List Input) (path : String) :
    Except String (Option Suite) := do
  let some target := data.find? (·.path == path)
    | throw "Parser.Parse source file: file is empty"
  let file ← parseTarget target "source"
  let mut src := file.src
  for other in data do
    if other.path == path || other.dir != target.dir || !isSrc other.path then continue
    let parsed ← other.parsed.mapError (fun e =>
      "Parser.Parse source file: other file parser.ParseFile: " ++ other.path ++ ":" ++ e)
    if parsed.src.pkg == src.pkg then
      src := {src with decls := parsed.src.decls ++ src.decls, imports := src.imports ++ parsed.src.imports}
  let dest := testPath path
  let existing ← match data.find? (fun a => a.path == dest && !a.empty) with
    | none => pure none
    | some prev => some <$> parseTarget prev "test"
  let prior := ((existing.map fun p => p.src.funcs).getD []).map (·.name)
  let chosen := src.funcs.filter fun f => o.filter f && !prior.contains (testName f)
  if chosen.isEmpty then return none
  if o.templateError != "" then throw o.templateError
  let plans := chosen.map (plan o.cfg src.decls)
  return some {src, dest, existing, plans}

def materialize (o : Options) (suite : Suite) :=
  (Got.Ollama.generateCases o.cfg suite.plans).map fun r =>
    if !r.available then Except.error (aiUnavailable o.cfg.endpoint)
    else do
      let generated := suite.plans.zipIdx.map fun (p,i) =>
        let cases := r.cases[i]?.getD []
        if cases.isEmpty || o.cfg.tmpl == "testify" then Got.Render.render o.cfg p
        else Got.Render.render o.cfg p cases
      let report := String.join (suite.plans.map fun p => "Generated " ++ testName p.fn ++ "\n")
      let content ← Got.Custom.customFile o.cfg o.vars o.templateFiles suite.src suite.existing suite.plans generated
      let file : OutputFile := {name := suite.dest,report,content}
      return (file,r.warnings)

def generate (o : Options) (sel : Selection) (data : Texts) :
    Except String (List Suite) := do
  let sources := data.map parseInput
  let mut result := []
  for t in sel.targets do
    if let some output ← generateOne o sources t then result := output :: result
  return result.reverse

end Got.Generate
