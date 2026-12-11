import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
import Rum.Types
import Rum.Runtime
import Rum.Assets
import Rum.Catalog
import Rum.Args
import Rum.Completions
import Rum.Convert
import Rum.Config
import Rum.Paths
import Rum.Engine
import Rum.Reporter
import Rum.Server
import Rum.Cache
namespace Rum.Main
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle Rum.Types Rum.Args Rum.Runtime
open Rum.Catalog

def setup (c : Cli) (t : Tree) (contents : Options) (stdin : String) : Result := Id.run do
  if !(has c.opts "pyproject") then
    if t.files.contains ".rumdl.toml" then
      return failure "Error: Failed to create config file: Configuration file already exists at .rumdl.toml"
    return { out := Assets.initMsg, writes := [(".rumdl.toml", Assets.initToml)] }
  let path := "pyproject.toml"
  if let some old := contents.lookup path then
    let msg := "pyproject.toml already exists. Would you like to append rumdl configuration? [y/N]\n> "
    if ["y","yes"].contains (strip stdin).toLower then
      let chunk := ((Assets.initPy.splitOn "[tool.rumdl]")[1]?).getD ""
      return { out := msg ++ "Added rumdl configuration to pyproject.toml\n", writes := [(path,old ++ "\n\n[tool.rumdl]" ++ chunk)] }
    return success (msg ++ "Aborted. No changes made to pyproject.toml\n")
  return { out := "Created pyproject.toml with rumdl configuration\n", writes := [(path,Assets.initPy)] }

def simple (c : Cli) (t : Tree) (contents env : Options) (stdin cwd : String) : Result :=
  let schemaPath := cwd ++ "/rumdl.schema.json"
  match c.cmd with
  | "version" => success "rumdl 0.1.13\n"
  | "rule" | "explain" => Catalog.run c.opts c.arg (c.cmd == "explain")
  | "import" => Convert.run c.arg (contents.lookup c.arg) c.opts (t.files.contains (get c.opts "output" ".rumdl.toml"))
  | "init" => setup c t contents stdin
  | "schema print" => success Assets.schema
  | "schema generate" =>
    { out := s!"Schema updated: {schemaPath}\n", writes := [("rumdl.schema.json",rstrip Assets.schema)] }
  | "schema check" =>
    match contents.lookup "rumdl.schema.json" with
    | none => failure s!"Error: Schema file not found: {schemaPath}\nRun 'rumdl schema generate' to create it."
    | some src => if strip src == strip Assets.schema then success s!"Schema is up-to-date: {schemaPath}\n" else
      failure s!"Error: Schema is out of date: {schemaPath}\nRun 'rumdl schema generate' to update it."
  | "vscode" => failure "Error: VS Code (or compatible editor) not found. Please ensure one of the following commands is available: code, cursor, windsurf, codium, vscodium"
  | "completions" =>
    let shell := if c.arg.isEmpty then ((get env "SHELL").splitOn "/").getLast?.getD "" else c.arg
    let script := Completions.script shell
    if has c.opts "list" then success Assets.shells else
    if script.isEmpty then failure "Error: Could not detect shell from $SHELL environment variable\n\nPlease specify a shell explicitly:\n  rumdl completions bash\n  rumdl completions zsh\n  rumdl completions fish\n  rumdl completions powershell\n  rumdl completions elvish\n\nOr use --list to see all available shells"
    else success script
  | _ => {}

def now : FreeSys CoreCaps Nat := do
  match ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock with
  | .ok n => return n
  | _ => return 0

def cacheLabel (c : Cli) (cfg : Config.Data) (env : Options) (cwd : String) :=
  let path := Paths.cachePath cfg c env
  let base := if cfg.file.isEmpty then "" else if has c.opts "config" then
      String.intercalate "/" (cfg.file.splitOn "/").dropLast
    else cwd
  if base.isEmpty || path.startsWith "/" then path else base ++ "/" ++ path

def sizeLabel (n : Nat) : String :=
  if n < 1024 then s!"{n} B" else
  let (den,unit) := if n < 1048576 then (1024,"KB") else (1048576,"MB")
  let scaled := (n*100 + den/2)/den
  let pad := if scaled%100 < 10 then "0" else ""
  s!"{scaled/100}.{pad}{scaled%100} {unit}"

def clean (t : Tree) (label cwd : String) : FreeSys CoreCaps Result := do
  let dir := Paths.localPath cwd label
  if !t.dirs.contains dir || dir == "." || dir.isEmpty || (dir.splitOn "/").contains ".." then
    return success s!"No cache found at {label} (nothing to clean)\n"
  let mut size := 0
  let mut count := 0
  for p in t.files do
    if p.startsWith (dir ++ "/") then
      let st ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (b p) false))).toSys hFs
      if let .ok info := st then
        size := size + info.size
        count := count + 1
  removeCache t dir
  if count == 0 then return success s!"Cache is empty at {label} (nothing to clean)\n"
  return success s!"Cleared cache: {label}\n  Removed {sizeLabel size} across {count} files\n"

def runLint (c : Cli) (t : Tree) (cfg : Config.Data) (env : Options)
    (cwd stdin : String) (contents : Options) :=
  let root := Paths.localPath cwd (cacheLabel c cfg env cwd)
  let useCache := !has c.opts "no-cache" && get cfg.options "cache" != "false" &&
    !t.links.any (fun p => root == p || root.startsWith (p ++ "/") || p == root ++ "/0.1.13") && root != "." && !root.startsWith "/" && !(root.splitOn "/").contains ".."
  let cache := if useCache then Paths.cacheFiles t root else []
  (PosixMachine.ofFree do
    if useCache then mkdir [root,root ++ "/0.1.13"]
    now).bind fun started =>
  let sel := if c.stdin then Except.ok ([],"") else Paths.select c t cfg contents cwd
  PosixMachine.doneOr <| match sel with
  | .error res => .inl { res with writes := cache }
  | .ok (paths,msg) => .inr <|
    (readChecked paths).bind fun data =>
    let texts := data.filterMap fun (k,v) => v.map (fun s => (k,s))
    let bad := data.filterMap fun (k,v) => if v.isNone then some k else none
    let msg := msg ++ String.join (bad.map fun k =>
      s!"Error reading file {cwd}/{k}: Failed to read file {cwd}/{k}: stream did not contain valid UTF-8\n")
    let inputs := if c.stdin then [(get c.opts "stdin-filename" "<stdin>",stdin)] else texts
    let files := (t.files ++ t.links ++ t.dirs).filter fun p => p != root && !p.startsWith (root ++ "/")
    let fixing := Reporter.fixMode c || (!c.stdin && Reporter.diffMode c)
    let ctx := if useCache && !c.stdin then Cache.context c cfg files else ""
    let jobs := inputs.map fun (path,src) =>
      let target := if ctx.isEmpty || src.isEmpty then "" else Cache.key root ctx path src
      (path,src,if t.links.contains target then "" else target)
    let previous := (jobs.map (fun j => j.2.2)).filter (fun x => !x.isEmpty && t.files.contains x)
    (readMany previous).bind fun cached =>
    let (reports,writes) := Cache.run c cfg files cwd jobs cached fixing
    PosixMachine.ofFree do
      let stop ← now
      let ms := if c.stdin then 0 else (stop-started)/1000000
      let result := Reporter.render c cfg env reports msg ms
      return {result with writes := cache ++ writes ++ result.writes}


def execute (c : Cli) (env : Options) (cwd : String) :=
  let needsConfig := c.lint || c.cmd.startsWith "config" || c.cmd == "clean"
  (scan ".").bind fun t =>
  (input (c.stdin || (c.cmd == "init" && has c.opts "pyproject" && t.files.contains "pyproject.toml"))).bind fun stdin =>
  let paths := match c.cmd with
    | "import" => [c.arg]
    | "init" => ["pyproject.toml"]
    | "schema check" => ["rumdl.schema.json"]
    | _ => if needsConfig then ".gitignore" :: Config.candidates c else []
  (readMany paths).bind fun contents =>
    let cfg := if needsConfig then Config.load c contents else Except.ok {}
    (PosixMachine.doneOr <| match cfg with
    | .error r => .inl (if c.lint && c.args == ["."] && has c.opts "config" && !(get c.opts "config").startsWith "/" then
        {r with err := r.err.replace "read config file at " ("read config file at " ++ cwd ++ "/")} else r)
    | .ok data =>
      if stdin.isNone then .inl {code := 1,err := "Error reading from stdin: stream did not contain valid UTF-8\n"}
      else
      let stdin := stdin.getD ""
      if c.lint then .inr (PosixMachine.doneOr (.inr (runLint c t data env cwd stdin contents)))
      else .inr (PosixMachine.doneOr (.inl (if c.cmd.startsWith "config" then Config.run c data cwd
        else simple c t contents env stdin cwd))))
    |>.bind fun res => PosixMachine.ofFree <|
      if c.cmd == "clean" && res.code == 0 then clean t (cacheLabel c (cfg.toOption.getD {}) env cwd) cwd
      else pure res

def clockLabel : FreeSys CoreCaps String := do
  let .ok ns ← FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock | return ""
  let t := Nat.div ns 1000000000
  let two := fun (v : Nat) => (if v < 10 then "0" else "") ++ toString v
  return "\x1b[2J\x1b[1;1H[" ++ two ((t/3600)%24) ++ ":" ++ two ((t/60)%60) ++ ":" ++ two (t%60) ++ "] "

def runOnce (c : Cli) (env : Options) (cwd : String) (initial : Bool) :=
  (execute c env cwd).bind fun r =>
    let watch := has c.opts "watch"
    (PosixMachine.ofFree (if watch then clockLabel else .pure "")).bind fun label =>
      let pre := if !watch then "" else label ++ (if initial then
          "Starting linter in watch mode...\nPress Ctrl-C to exit\n\n" else "File change detected...\n\n")
      let post := if watch && !c.stdin then "\nWatching for file changes...\n" else ""
      let warning := if watch && c.stdin then "Warning: Failed to watch -: No path was found.\n" else ""
      emit {r with out := pre ++ r.out ++ post, err := warning ++ r.err}

def watchOpen (paths : List String) : FreeSys CoreCaps (Option Fd) := do
  let .ok fd ← FreeSys.call (PolyOp.acquire (.inotify false true)).toSys hFs | return none
  let mut valid := false
  for path in paths do
    let r ← FreeSys.call (PolyOp.acquire (.inotifyWatch fd (b path) 0x3c8)).toSys hFs
    if let .ok _ := r then valid := true
  if !valid then
    let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
    return none
  return some fd

def runCli (c : Cli) (env : Options) (cwd : String) :=
  (runOnce c env cwd true).bind fun rc =>
    PosixMachine.doneOr <| if c.stdin || !has c.opts "watch" || rc > 1 then .inl rc else .inr <|
      (PosixMachine.ofFree (watchOpen (if c.args.isEmpty then ["."] else c.args))).bind fun
      | none => PosixMachine.doneOr (.inl rc)
      | some fd => PosixMachine.doneOr <| .inr <|
        cycleM rc fun last =>
          (PosixMachine.ofFree (Server.receive fd)).bind fun reply =>
            PosixMachine.doneOr <| match reply with
            | .ok bytes => if bytes.size == 0 then .inl (.inr last) else .inr <|
              (runOnce c env cwd false).map fun code => Sum.inl code
            | _ => .inl (.inr last)

def serveCli (c : Cli) :=
  (readMany (Config.candidates c)).bind fun inputs =>
    let cfg := (Config.load c inputs).toOption.getD {}
    Server.run (get c.opts "port").toNat? cfg

def app :=
  start.bind fun (argv,env,cwd) =>
  let parsed := parse argv
  let c := parsed.toOption.getD {}
  let port := get c.opts "port"
  let error := if c.cmd == "server" && has c.opts "port" && port.toNat?.isNone then
      some (Args.err s!"invalid value '{port}' for '--port <PORT>': invalid digit found in string")
    else match parsed with | .error r => some r | _ => none
  (PosixMachine.doneOr <| match error with
    | some r => .inr (emit r)
    | none => .inl (0 : UInt32)).bind fun rc =>
      (PosixMachine.doneOr <| if error.isSome || c.cmd != "server" then .inl rc else .inr (serveCli c)).bind fun status =>
        PosixMachine.doneOr <| if error.isSome || c.cmd == "server" then .inl status
          else .inr (runCli c env cwd)

end Rum.Main
