import Jq.Debug
import Jq.TestRunner
import Jq.Types
import Jq.Core
import Jq.Ops
import Jq.Json
import Jq.Paths
import Jq.Regex
import Jq.Strings
import Jq.Builtin
import Jq.Higher
import Jq.Eval
import Jq.Parser
import Jq.Cli
namespace Jq.Driver
open Jq.Types Jq.Core

open Jq.Cli

abbrev Result := Nat × String × String
abbrev FileData := List (String × Except String String)

structure Launch where
  options : Options := {}
  env : J := .obj []
  cwd : String := "/work"
  now : J := .null

def err (n : Nat) (s : String) : Result := (n,"",s)

def fileValue (files : FileData) (path : String) : Except String String :=
  match (files.lookup path).getD (.error "No such file or directory") with
  | .ok value => .ok value
  | .error msg => .error ("Could not open " ++ path ++ ": " ++ msg)

def argFiles (o : Options) :=
  (if o.fromFile then [o.program] else []) ++ o.fileArgs.map fun p => p.2.2

def parseFile (text path : String) : Except String J := do
  let xs := Jq.Json.parseInputs text path false false false
  if let some item := xs.find? (·.err != "") then throw item.err
  return .arr (xs.map Input.val)

def bindings (o : Options) (files : FileData) : Except Result Vars := do
  let mut vs := o.named
  for (flag,name,path) in o.fileArgs do
    let value := fileValue files path >>= fun s =>
      if flag == "--rawfile" then .ok (J.str s) else parseFile s path
    match value with
    | .ok v => vs := putField vs name v
    | .error msg => throw (err 2 ("jq: Bad JSON in " ++ flag ++ " " ++ name ++ " " ++ path ++ ": " ++ msg ++ "\n"))
  return vs

structure Library where
  name : String
  alias : String
  paths : List String
  data : Bool
  optional : Bool := false
  deriving Inhabited

def joinPath (dir path : String) :=
  if path.startsWith "/" || dir == "" then path else dir ++ "/" ++ path

def modulePaths (libs : List String) (name : String) (data : Bool) :=
  let ext := if data then ".json" else ".jq"
  libs.flatMap fun dir =>
    let path := joinPath dir name
    [path ++ ext,path ++ "/" ++ ((name.splitOn "/").getLast?.getD name) ++ ext]

def trimComments (source : String) : String :=
  let lines := source.splitOn "\n"
  let content := lines.dropWhile fun s => s.trimAscii.isEmpty || s.trimAscii.startsWith "#"
  (String.intercalate "\n" content).trimAscii.toString

def directives (libs : List String) (source : String) : List Library × String := Id.run do
  let mut ds := []
  let mut rest := source
  for line in source.splitOn ";" do
    let cmd := trimComments line
    if !(cmd.startsWith "include " || cmd.startsWith "import " || cmd.startsWith "module ") then break
    rest := (rest.drop (line.length+1)).toString
    if cmd.startsWith "module " then continue
    let fields := cmd.splitOn "\""
    let name := fields[1]?.getD ""
    let tail := (fields[2]?.getD "").trimAscii.toString
    let alias := if tail.startsWith "as " then
      String.ofList ((tail.drop 3).toString.toList.takeWhile fun c => Jq.Parser.namePart c || c == '$') else ""
    let data := alias.startsWith "$"
    let custom := if cmd.contains "search" then fields[3]?.toList else []
    let paths := modulePaths (custom ++ libs) name data
    let optional := (cmd.replace " " "").contains "optional:true"
    ds := {name, alias, paths, data, optional : Library} :: ds
  return (ds.reverse,rest)

def moduleDefns (body file : String) (c : Context) : Except String (List Closure) := do
  let expr ← Jq.Parser.parse (body ++ "\n.") file
  let msg := checkFilter body file c.vars expr c.defs
  if !msg.isEmpty then throw msg
  let mut f := expr
  let mut ctx := c
  let mut count := 0
  for _ in [:body.length+1] do
    if f.tag != "def" then break
    ctx := Jq.Eval.defineFn ctx f
    count := count+1
    f := f.xs.getLast?.getD default
  return ctx.defs.take count

def renamed (aliasName : String) (fn : Closure) : Closure :=
  if aliasName.isEmpty then fn else
  match fn with
  | .fn name ps body vars outer _ =>
    .fn (aliasName ++ "::" ++ name) ps body vars (fn :: outer) false

def resolveModule (paths : List String) (files : FileData) : Option (String × String) :=
  paths.findSome? fun path =>
    match files.lookup path with
    | some (.ok text) => some (path,text)
    | _ => none

def link (fuel : Nat) (dirs : List String) (files : FileData) (libs : List Library) (c : Context) :
    Except String Context := do
  match fuel with
  | 0 => throw "jq: error: too many module dependencies\njq: 1 compile error\n"
  | n+1 =>
    let mut ctx := c
    for lib in libs do
      match resolveModule lib.paths files with
      | none =>
        unless lib.optional do
          throw ("jq: error: module not found: " ++ lib.name ++ "\n\njq: 1 compile error\n")
      | some (filename,source) =>
        if lib.data then
          let name := (lib.alias.drop 1).toString
          let json ← parseFile source filename
          ctx := (ctx.extend name json).extend (name ++ "::" ++ name) json
        else
          let (imports,body) := directives dirs source
          let localCtx ← link n dirs files imports c
          let exports ← moduleDefns body filename localCtx
          ctx := {ctx with defs := exports.map (renamed lib.alias) ++ ctx.defs}
    return ctx

def moduleInfo (source : String) : J := Id.run do
  let (ds,body) := directives [] source
  let mut info := J.obj []
  let head := trimComments ((source.splitOn ";").headD "")
  if head.startsWith "module " then
    if let .ok exp := Jq.Parser.parse (head.drop 7).toString then
      info := (Jq.Eval.eval 128 {} exp .null {}).1.headD (.obj [])
  let mut names := []
  if let .ok expr := Jq.Parser.parse (body ++ "\n.") then
    let mut f := expr
    for _ in [:body.length+1] do
      if f.tag != "def" then break
      names := J.str (keyOf f.s (f.xs.length-2)) :: names
      f := f.xs.getLast?.getD default
  let deps := ds.map fun d =>
    let alias := if d.data then (d.alias.drop 1).toString else d.alias
    let fields := if d.alias == "" then [] else [("as",J.str alias)]
    J.obj (fields ++ [("is_data",.bool d.data),("relpath",.str d.name)])
  return (info.put "deps" (.arr deps)).put "defs" (.arr names.reverse)

structure Job where
  opts : Options
  ctx : Context
  imports : List Library
  program : String
  names : List String
  dirs : List String
  metaNames : List String

def requests (job : Job) :=
  (job.imports.flatMap Library.paths ++
    job.metaNames.flatMap (fun n => modulePaths job.opts.libs n false)).eraseDups

def moreRequests (job : Job) (name text : String) : List String :=
  if !name.endsWith ".jq" then [] else
    (directives job.dirs text).1.flatMap Library.paths

def prepare (launch : Launch) (files : FileData) : Except Result Job := do
  let o := launch.options
  let vs ← bindings o files
  let source ← if o.fromFile then (fileValue files o.program).mapError (fun m => err 2 ("jq: " ++ m ++ "\n"))
    else pure o.program
  let args := J.obj [("positional",.arr o.positional),("named",.obj vs)]
  let vars := vs ++ [("ARGS",args),("ENV",launch.env),("JQ_BUILD_CONFIGURATION",.str buildConfig),
                    ("__loc__",.obj [("file",.str "<top-level>"),("line",jnat 1)])]
  let dir := if o.fromFile then String.intercalate "/" (o.program.splitOn "/").dropLast else ""
  let origin := if dir == "" then launch.cwd else joinPath launch.cwd dir
  let libs := if o.libs.isEmpty then ({} : Context).libs else o.libs
  let dirs := o.libs ++ [launch.cwd]
  let (ds,body) := directives dirs source
  let query := if !body.contains "modulemeta" then [] else
    match Jq.Parser.lex body with
    | .ok ts => (ts.filter (·.kind == "text")).map Jq.Parser.Tok.val ++
      vs.filterMap fun (_,v) => if v.kind == "string" then some v.asStr else none
    | _ => []
  let ctx := { vars, env := launch.env, libs, origin, now := launch.now, source : Context }
  let consume := !o.nullInput || source.contains "input" || !ds.isEmpty
  let names := if o.runTests then [(Jq.TestRunner.plan o.files).file]
    else if !consume then [] else if o.files.isEmpty then ["-"] else o.files
  return ⟨o,ctx,ds,body,names,dirs,query⟩

def compile (job : Job) (files : FileData) : Except String (Context × F) := do
  let mut ctx ← link 64 job.dirs files job.imports job.ctx
  for name in job.metaNames do
    if let some (_,source) := resolveModule (modulePaths job.opts.libs name false) files then
      ctx := {ctx with metadata := (name,moduleInfo source) :: ctx.metadata}
  let removed := ctx.source.length - job.program.length
  let pad := String.ofList ((ctx.source.toList.take removed).map fun c => if c == '\n' then c else ' ')
  let expr ← Jq.Parser.parse (pad ++ job.program)
  let msg := checkFilter ctx.source "<top-level>" ctx.vars expr ctx.defs
  if !msg.isEmpty then throw msg
  return (ctx,expr)

def lines (text file : String) (count : Nat) : List Input :=
  let xs := text.splitOn "\n"
  let xs := if text.endsWith "\n" || text == "" then xs.dropLast else xs
  xs.zipIdx.map fun (s,i) => { val := .str s, file, line := min count (i+1) }

def makeInputs (o : Options) (files : FileData) : List Input × String × Nat := Id.run do
  let mut log := ""
  let mut failed := 0
  let mut rev := []
  let mut lastFile := "<stdin>"
  let mut line := 0
  let mut raw := ""
  for (name,content) in files do
    let file := if name == "-" then "<stdin>" else name
    match content with
    | .error msg =>
      log := log ++ "jq: error: Could not open file " ++ name ++ ": " ++ msg ++ "\n"
      failed := 2
    | .ok s =>
      lastFile := file
      line := s.foldl (fun i c => if c == '\n' then i+1 else i) 0
      if o.slurp && o.rawInput then
        raw := raw ++ s
        continue
      let parsed := if o.rawInput then lines s file line
        else Jq.Json.parseInputs s file o.stream o.streamErrors o.seqMode
      for item in parsed do
        if o.seqMode && !item.err.isEmpty then
          log := log ++ "jq: ignoring parse error: " ++ item.err ++ "\n"
        else rev := { item with line := min item.line line } :: rev
      if o.seqMode && !o.rawInput && !(s.toList.any (·.toNat == 30)) then
        let col := ((s.splitOn "\n").getLast?.getD "").utf8ByteSize
        log := log ++ "jq: ignoring parse error: Unfinished abandoned text at EOF at line " ++
          toString (line+1) ++ ", column " ++ toString col ++ "\n"
  if o.slurp then
    if let some bad := rev.reverse.find? (·.err != "") then return ([bad],log,failed)
    let value := if o.rawInput then J.str raw else .arr (rev.reverse.map Input.val)
    return ([{file := lastFile,line,val := value}],log,failed)
  return (rev.reverse,log,failed)

def output (o : Options) (x : J) : Except String String := do
  let ending := if o.zero then String.singleton (Char.ofNat 0) else if o.join then "" else "\n"
  if o.raw && x.kind == "string" && !o.print.ascii then
    if o.zero && x.asStr.toList.contains (Char.ofNat 0) then
      throw "Cannot dump a string containing NUL with --raw-output0 option"
    return x.asStr ++ ending
  let mark := if o.seqMode && !(o.raw && x.kind == "string") then String.singleton (Char.ofNat 30) else ""
  return mark ++ Jq.Json.render o.print x ++ ending

def runtimeError (s : World) (e : J) : String :=
  let loc := if s.file == "" then "<unknown>" else s.file ++ ":" ++ toString s.line
  let msg := match e with
    | .str text => ": " ++ text
    | _ => " (not a string): " ++ Jq.Json.dump e
  "jq: error (at " ++ loc ++ ")" ++ msg ++ "\n"

def run (job : Job) (mods files : FileData) : Result := Id.run do
  let o := job.opts
  if o.runTests then
    match files with
    | (_, .ok text)::_ => return Jq.TestRunner.run (Jq.TestRunner.plan o.files) text
    | _ => return (1,"","fopen: No such file or directory\n")
  let compiled := compile job mods
  let .ok (c,expr) := compiled | return err 3 (match compiled with | .error m => m | _ => "")
  let (inputs,log,failed) := makeInputs o files
  let colors := o.print.colors
  let log := if colors.toList.all (fun c => c.isDigit || c == ':' || c == ';') then log
             else "Failed to set $JQ_COLORS\n" ++ log
  let mut st : World := { pending := inputs, log }
  let asm := if o.debugDisasm || o.debugTrace then Jq.Debug.instructions expr else []
  let mut out := if o.debugDisasm then Jq.Debug.listing asm else ""
  let mut code := 0
  let mut status := 4
  let evaluate := Jq.Eval.eval 1024
  for _ in [:inputs.length+1] do
    let mut val := J.null
    if !o.nullInput then
      let item::rest := st.pending | break
      if !item.err.isEmpty then
        return (5,out,st.log ++ "jq: parse error: " ++ item.err ++ "\n")
      st := {st with pending := rest,file := item.file,line := item.line}
      val := item.val
    let (xs,s) := evaluate c expr val st
    code := 0
    if o.debugTrace then out := out ++ Jq.Debug.prefixLog o.debugTraceAll asm val
    let mut i := 0
    let n := if o.debugTrace then xs.length else 0
    for v in xs do
      match output o v with
      | .ok text =>
        out := out ++ (if o.debugTrace then Jq.Debug.traceResult asm val v text i n else text)
        i := i+1
        status := if v.truth then 0 else 1
      | .error m => return (5,out,s.log ++ runtimeError s (.str m))
    if let some rc := s.halt then return (rc,out,s.log)
    if let some e := s.err then
      st := {s.resumeW with log := s.log ++ runtimeError s e}
      code := 5
    else st := s
    if o.nullInput then break
  if failed != 0 then code := failed
  if o.exitStatus && code == 0 then code := status
  return (code,out,st.log)

end Jq.Driver
