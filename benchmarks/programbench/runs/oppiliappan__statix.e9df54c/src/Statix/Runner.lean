import Statix.Types
import Statix.Files
import Statix.Engine
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
namespace Statix.Runner
open LojitaCtx.Posix Statix.Types Statix.Files Statix.Engine

/-- Ports for pure analysis, text presentation, and option/configuration decoding.
    No front end is allowed to perform its own file access. -/
structure Services where
  cli : List String → Result ⊕ Opts
  analyzer : Analyzer
  config : String → Except String (List String × List String)
  invalidGlob : List String → Option String
  ignored : List String → String → Bool → Bool
  formatReport : String → String → String → Report → String
  diff : String → String → String → String

def join (dir name : String) := dir ++ (if dir.endsWith "/" then "" else "/") ++ name

/-- Walk the physical parent chain; lexical stripping of the last component
    would look in the wrong place when the selected directory is a symlink. -/
private def seekConfig (dir : String) (here : StatObs) : Nat → Job (Option String)
  | 0 => .done none
  | budget+1 =>
    let file := join dir "statix.toml"
    (stat file).bind fun
      | .ok _ => .done (some file)
      | _ =>
        let parent := join dir ".."
        (stat parent).bind fun
          | .ok p =>
            if p.ino == here.ino && p.dev == here.dev then .done none
            else seekConfig parent p budget
          | _ => .done none

def readConfig (api : Services) (p : String) : Job (Except String (List String × List String)) :=
  letI := jobMonad
  do
    let kind ← stat p
    let path ← match kind with
      | .ok st =>
        if st.kind == .directory then seekConfig p st 4096
        else pure (some p)
      | _ => pure (some p)
    let some cp := path | return .ok ([],[])
    match ← contents cp with
    | .ok b =>
      let some s := String.fromUTF8? b.toByteArray
        | return .error "config error: path error: stream did not contain valid UTF-8\n"
      return api.config s
    | .err e => return .error ("config error: path error: " ++ errmsg e ++ "\n")
    | _ => return .error "config error: path error: Resource temporarily unavailable (os error 11)\n"

def runResult (r : Result) : Job UInt32 :=
  letI := jobMonad
  do
    put 1 r.out
    if r.rc == 101 then
      let idn ← pid
      put 2 (r.err.replace "thread 'main' ({pid})" ("thread 'main' (" ++ toString idn ++ ")"))
    else put 2 r.err
    return r.rc

private def panicText (location message : String) : String :=
  "\nthread 'main' ({pid}) panicked at " ++ location ++ ":\n" ++ message ++
  "\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n"

private def fragmentFailure (piece : String) : Result :=
  let shown := ((((piece.replace "\\" "\\\\").replace "\"" "\\\"").replace "\t" "\\t").replace "\r" "\\r").replace "\n" "\\n"
  {rc := 101, err := panicText "lib/src/make.rs:13:9" ("Failed to parse `\"" ++ shown ++ "\"`")}

def checkResult (api : Services) (opts : Opts) (disabled : List String) (path s : String) : Result := Id.run do
  let rs := analyze api.analyzer s disabled
  if rs.any (fun r => r.code == 0) then
    if let some piece := generatedError? api.analyzer s disabled then return fragmentFailure piece
  if s.isEmpty && opts.format == "stderr" && !rs.isEmpty then
    return { 
      rc := 101
      out := "\x1b[31m[E00] Error:\x1b[0m Syntax error\n"
      err := panicText "/usr/local/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/ariadne-0.1.3/src/source.rs:109:35"
                       "index out of bounds: the len is 0 but the index is 0" }
  return { rc := if rs.isEmpty then 0 else 1, out := String.join (rs.map (api.formatReport s path opts.format)) }

def processText (api : Services) (opts : Opts) (disabled : List String) (path s : String) : Job UInt32 :=
  letI := jobMonad
  do
    if opts.cmd == "check" then return ← runResult (checkResult api opts disabled path s)
    if opts.cmd == "single" then
      let (line,col) := lineCol opts.pos
      if (byteAtPos s line col).isSome then
        if let some p := generatedError? api.analyzer s [] then
          return ← runResult (fragmentFailure p)
    let attempt := if opts.cmd == "single" then single api.analyzer s opts.pos
                   else .ok (fixAll api.analyzer s disabled)
    let newText := attempt.toOption.getD s
    if opts.dry then
      put 1 (api.diff path s newText)
    else if opts.stream then
      put 1 (newText ++ "\n")
    else
      match attempt with
      | .error msg => put 2 msg
      | .ok fixed =>
        if s != fixed then
          if let .err e ← rewrite path fixed then
            let who := if opts.cmd == "single" then "single fix error" else "fixer error"
            put 2 (who ++ ": path error: " ++ errmsg e ++ "\n")
    return 0

def streaming (api : Services) (opts : Opts) (disabled : List String) : Job UInt32 :=
  letI := jobMonad
  do
    let raw ← getStdin
    if let .ok b := raw then
      if let some s := String.fromUTF8? b.toByteArray then
        return ← processText api opts disabled "<stdin>" (streamText s)
    let pos := if opts.cmd == "fix" then "127" else if opts.cmd == "check" then "74" else "183"
    let err := panicText ("bin/src/config.rs:" ++ pos ++ ":28")
      "called `Result::unwrap()` on an `Err` value: Error { kind: InvalidData, message: \"stream did not contain valid UTF-8\" }"
    return ← runResult { rc := 101, err }

def singleFile (api : Services) (opts : Opts) : Job UInt32 :=
  letI := jobMonad
  do
    if opts.target.isEmpty then
      let err := panicText "bin/src/config.rs:188:68" "called `Option::unwrap()` on a `None` value"
      return ← runResult { rc := 101, err }
    match ← contents opts.target with
    | .ok b =>
      if let some s := String.fromUTF8? b.toByteArray then
        return ← processText api opts [] "<stdin>" s
      put 2 "config error: path error: stream did not contain valid UTF-8\n"
    | .err e => put 2 ("config error: path error: " ++ errmsg e ++ "\n")
    | _ => put 2 "config error: path error: Resource temporarily unavailable (os error 11)\n"
    return 0

structure Pending where
  path : String
  parents : List (Nat × Nat) := []
  root : Bool := false
  deriving Inhabited

structure Walk where
  opts : Opts
  disabled : List String
  patterns : List String
  todo : List Pending
  rc : UInt32 := 0

inductive Phase where
  | boot
  | walk (w : Walk)

def initJob (api : Services) : Job (Phase ⊕ UInt32) :=
  letI := jobMonad
  do
    let opts := api.cli (← args)
    let .inr o := opts | match opts with
      | .inl result => return .inr (← runResult result)
      | _ => return .inr 0
    if o.cmd == "single" then
      return .inr (← if o.stream then streaming api o [] else singleFile api o)
    let config ← readConfig api o.config
    match config with
    | .error msg => put 2 msg; return .inr 0
    | .ok (disabled, skip) =>
      if o.stream then return .inr (← streaming api o disabled)
      let explicit := o.ignore ++ skip
      if let some msg := api.invalidGlob explicit then
        put 2 msg
        return .inr 0
      let mut patterns := []
      if !o.unrestricted then
        if let .ok lines ← contents (join o.target ".gitignore") then
          patterns := ((string lines).splitOn "\n").filter fun p => (api.invalidGlob [p]).isNone
        patterns := patterns ++ [".git"]
      return .inl (.walk {opts := o,disabled,patterns := patterns ++ explicit,
                          todo := [⟨o.target,[],true⟩]})

def nixName (p : String) : Bool :=
  let lastPart := (p.splitOn "/").getLast?.getD ""
  lastPart != ".nix" && lastPart.endsWith ".nix"

def walkJob (api : Services) (w : Walk) : Job (Phase ⊕ UInt32) :=
  letI := jobMonad
  do
    let item :: rest := w.todo | return .inr w.rc
    let next := fun (xs : List Pending) (rc : UInt32) => Sum.inl (Phase.walk {w with todo := xs, rc})
    let .ok st ← stat item.path | do
      if item.root then put 2 ("config error: path error: file not found: " ++ item.path ++ "\n")
      return next rest w.rc
    let isDir := st.kind == .directory
    let mp := if item.path.startsWith "./" then (item.path.drop 2).toString else item.path
    if (!item.root || isDir) && api.ignored w.patterns mp isDir then return next rest w.rc
    if isDir then
      let idn := (st.dev,st.ino)
      if item.parents.contains idn then return next rest w.rc
      let ps := idn :: item.parents
      let children ← entries item.path
      let names := children.map fun e => Pending.mk (join item.path (string e.name)) ps false
      return next (names ++ rest) w.rc
    if st.kind != .regular || !(nixName item.path) then return next rest w.rc
    let .ok b ← contents item.path | do
      put 1 ("`" ++ item.path ++ "` contains non-utf8 content\n")
      return next rest w.rc
    let some s := String.fromUTF8? b.toByteArray | do
      put 1 ("`" ++ item.path ++ "` contains non-utf8 content\n")
      return next rest w.rc
    let rc ← processText api w.opts w.disabled item.path s
    if rc > 1 then return .inr rc
    return next rest (max w.rc rc)

def run (api : Services) :=
  machine Phase.boot (fun | .boot => initJob api | .walk w => walkJob api w)

end Statix.Runner







