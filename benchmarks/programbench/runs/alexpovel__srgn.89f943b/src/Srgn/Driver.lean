import Srgn.Engine
import Srgn.Platform
import Srgn.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
namespace Srgn.Driver
open Srgn.Types Srgn.Engine Srgn.Platform LojitaCtx.Posix

def getEnv (c : Context) (key : String) : Option String :=
  (c.env.find? (fun kv => kv.1 == key)).map Prod.snd

private def ioMsg (e : Errno) : String :=
  (match e with
    | .ENOENT => "No such file or directory" | .EACCES => "Permission denied"
    | .EISDIR => "Is a directory" | .ENOTDIR => "Not a directory"
    | .ENOSPC => "No space left on device" | .EROFS => "Read-only file system"
    | .EPIPE => "Broken pipe" | .EBADF => "Bad file descriptor"
    | .EAGAIN => "Resource temporarily unavailable" | _ => "Input/output error") ++
    " (os error " ++ toString e.code ++ ")"

def decode (r : Ret Bytes) : Except String String := do
  let b ← match r with
    | .ok v => pure v
    | .err e => throw (ioMsg e)
    | .wouldBlock _ => throw (ioMsg .EAGAIN)
  match stringOf b with
  | some s => pure s
  | none => throw "stream did not contain valid UTF-8"

def readQueries : List LangScope → List LangScope → (List LangScope → Job) → Job
  | [], rev, k => k rev.reverse
  | q :: qs, rev, k =>
    if q.kind == "file" || q.kind == "query-file" then
      .readPath q.value fun r =>
        match decode r with
        | .error e => failure ("Error: I/O error: " ++ e ++ "\n")
        | .ok s => readQueries qs ({ q with kind := "query", value := s }::rev) k
    else readQueries qs (q::rev) k

def errSome := "Some input was in scope\n"
def errNone := "No input was in scope\n"

def stdinJob (p : Pipeline) (cfg : Config) (tty : Bool) (success : Job) : Job :=
  .readStdin fun r =>
    match decode r with
    | .error msg => failure ("Error: I/O error: " ++ msg ++ "\n")
    | .ok s => match applyTo p cfg "(stdin)" tty s with
      | .error msg => failure msg
      | .ok .veto => failure ("Error: Error applying: " ++ errSome)
      | .ok .noInput => failure ("Error: Error applying: " ++ errNone)
      | .ok (.value _ t) => .emit 1 t success

private def fileErr (already : String) :=
  failure ("Error: Error processing path: " ++ (already.dropPrefix "Error: ").toString)

private def fileIOErr (why : String) :=
  fileErr ("I/O error: " ++ why ++ "\n")

def filesJob (p : Pipeline) (cfg : Config) (tty : Bool) (success : Job) :
    List String → Bool → Job
  | [], found =>
    if !found && (searchMode cfg || cfg.has "fail-none") then failure ("Error: " ++ errNone)
    else success
  | path :: todo, found =>
    .readPath path fun r =>
      match decode r with
      | .error e =>
        if e == "stream did not contain valid UTF-8" then filesJob p cfg tty success todo found
        else fileIOErr e
      | .ok s =>
        match applyTo p cfg path tty s with
        | .error msg => fileErr msg
        | .ok .noInput => filesJob p cfg tty success todo found
        | .ok .veto => if cfg.has "sorted" then failure ("Error: " ++ errSome)
                       else fileErr ("Error applying: " ++ errSome)
        | .ok (.value hit t) =>
          let next := fun (_ : Unit) => filesJob p cfg tty success todo (found || hit)
          if searchMode cfg then .emit 1 t (next ())
          else if t == s then next ()
          else if t.isEmpty then fileIOErr "attempt to wipe non-empty file (failsafe guard)"
          else .writePath path t fun
            | .ok () => .emit 1 (path ++ "\n") (next ())
            | .err e => fileIOErr (ioMsg e)
            | .wouldBlock _ => fileIOErr (ioMsg .EAGAIN)

private def camel (s : String) : String := String.join ((s.splitOn "-").map String.capitalize)

private def configSummary (cfg : Config) : String :=
  let yn := fun (f : String) => toString (cfg.has f)
  let fld := fun (f : String) => (f.replace "-" "_") ++ ": " ++ yn f
  let fields := fun fs => ", ".intercalate (fs.map fld)
  let opt := fun (x : Option String) => (x.map (fun s => "Some(" ++ s ++ ")")).getD "None"
  let lang := fun (l : String) =>
    let xs := cfg.langs.filter (fun q => q.lang == l)
    let x := if xs.isEmpty then "None" else
      let bracket := fun (ys : List String) => "[" ++ ", ".intercalate ys ++ "]"
      let values := fun k f => bracket ((xs.filter (fun q => q.kind == k)).map fun q => f q.value)
      "Some(" ++ camel l ++ "Scope { " ++ l ++ ": " ++ values "prepared" camel ++ ", " ++
        l ++ "_query: " ++ values "query" String.quote ++ ", " ++ l ++ "_query_file: " ++ values "file" String.quote ++ " })"
    l ++ ": " ++ x
  "Launching app with args: Args { scope: " ++ (cfg.scope.getD ".*").quote ++ ", shell: None, composable_actions: ComposableActions { replace: " ++
    opt (cfg.replacement.map String.quote) ++ ", " ++ fields ["upper","lower","titlecase","normalize","german","symbols"] ++
    " }, standalone_actions: StandaloneActions { " ++ fields ["delete","squeeze"] ++ " }, options: GlobalOptions { glob: " ++
    opt (cfg.glob.map String.quote) ++ ", " ++ fields ["fail-no-files","dry-run","invert","literal-string","fail-any","fail-none","join-language-scopes","line-numbers","only-matching","hidden","gitignored","sorted"] ++
    ", stdin_detection: " ++ camel cfg.stdinDetection ++ ", stdout_detection: " ++ camel cfg.stdoutDetection ++
    ", threads: " ++ opt (cfg.threads.map toString) ++ ", additional_verbosity: " ++ toString cfg.verbosity ++
    " }, languages_scopes: LanguageScopes { " ++ ", ".intercalate (["c","csharp","go","hcl","python","rust","typescript"].map lang) ++
    " }, german_options: GermanOptions { " ++ fields ["german-prefer-original","german-naive"] ++ " } }"

def logLevel (ctx : Context) (cfg : Config) : Nat :=
  let base := match getEnv ctx "RUST_LOG" with
    | some "off" => 0 | some "warn" => 2 | some "info" => 3 | some "debug" => 4 | some "trace" => 5
    | _ => 1
  base + cfg.verbosity

private def info (lv : Nat) (s : String) (next : Job) : Job :=
  if lv ≥ 3 then .logLine "INFO " s next else next

def dispatch (ctx : Context) (cfg : Config) (p : Pipeline) : Job :=
  let stdinRd := cfg.stdinDetection == "force-readable" || (cfg.stdinDetection == "auto" && ctx.stdinReadable)
  let tty := cfg.stdoutDetection == "force-tty" || (cfg.stdoutDetection == "auto" && ctx.stdoutTty)
  let useFiles := !stdinRd && (cfg.glob.isSome || !cfg.langs.isEmpty)
  let lv := logLevel ctx cfg
  let done := info lv "Done, exiting" (.done 0)
  let next := if useFiles then .paths cfg fun
      | .error msg => failure msg
      | .ok paths =>
        if paths.isEmpty && cfg.has "fail-no-files" then failure "Error: No files found\n"
        else filesJob p cfg tty done paths false
    else info lv "Will use stdin to stdout." (stdinJob p cfg tty done)
  let next := if !cfg.active && !searchMode cfg && lv > 0 then
      .logLine "ERROR" "No actions specified, and not in search mode. Will return input unchanged, if any." next
    else next
  let next := info lv (if useFiles then "Will walk file tree, applying actions." else "Will read from stdin and write to stdout, applying actions.") next
  let next := if stdinRd && cfg.glob.isSome && lv > 0 then
      .logLine "ERROR" "Detected stdin, and request for files: will use stdin and ignore files." next else next
  let next := if searchMode cfg then info lv "Will use search mode." next else next
  info lv ("Treating stdout as tty: " ++ toString tty ++ ".") <|
    info lv ("Treating stdin as readable: " ++ toString stdinRd ++ ".") next

def launch {P : Type} (parse : List String → List (String × String) → Except Response Config)
    (regex : Config → Except Response P) (finalize : Config → P → Except String Pipeline) : Job :=
  .context fun ctx => match parse ctx.args ctx.env with
    | .error r => respond r
    | .ok cfg =>
      let forced := (getEnv ctx "CLICOLOR_FORCE").any (fun z => z != "0")
      let colored := forced || (ctx.stdoutTty && (getEnv ctx "NO_COLOR").isNone &&
        getEnv ctx "CLICOLOR" != some "0")
      let cfg := if colored then {cfg with flags := "ansi-output" :: cfg.flags} else cfg
      info (logLevel ctx cfg) (configSummary cfg) <| match regex cfg with
      | .error r => respond r
      | .ok re => readQueries cfg.langs [] fun langs =>
        let cfg := {cfg with langs}
        match finalize cfg re with
        | .error msg => failure msg
        | .ok p => dispatch ctx cfg p

end Srgn.Driver
