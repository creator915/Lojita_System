import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Io.Buf
import Rg.Pipe
import Rg.Input
import Rg.Log
import Rg.WalkIgnore
import Rg.Render
import Rg.RenderFmt
import Rg.InputRules
import Rg.InputProcess
import Rg.Json
import Rg.Types
import Rg.Runtime
import Rg.Control
namespace Rg.Runner
open LojitaCtx.Posix LojitaCtx.Io Rg.Types Rg.Runtime Rg.Control

structure Ports (I W : Type) where
  parse : List String → Except String (Opts × List String)
  validate : Opts → Except String Unit
  typeList : Opts → Except String String
  compile : Opts → List String → Except String Finder
  walk : Opts → List String → Bool → Machine W Walked
  read : Opts → String → Machine I (Except String (Bytes × String))
  search : Opts → Finder → String → Bool → Bool → Bytes → FileResult
  json : Opts → Finder → String → Bool → Bytes → FileResult
  summary : Bool → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bytes

structure Totals where
  selected : Bool := false
  error : Bool := false
  printed : Bool := false
  searched : Nat := 0
  withMatch : Nat := 0
  numHits : Nat := 0
  lines : Nat := 0
  nRead : Nat := 0
  nWritten : Nat := 0
  nanos : Nat := 0
  deriving Inhabited

inductive State (I : Type) where
  | next (todo : List FoundFile) (totals : Totals)
  | starting (f : FoundFile) (tail : List FoundFile) (totals : Totals) (since : Nat) (wr : WriteProgress)
  | reading (f : FoundFile) (tail : List FoundFile) (totals : Totals) (since : Nat) (rd : I)
  | writing (tail : List FoundFile) (totals : Totals) (wr : WriteProgress)
  | warning (tail : List FoundFile) (totals : Totals) (buffer : Bytes) (wr : WriteProgress)
  | endRun (totals : Totals)

def fileOpts (q : Query) (w : Walked) (f : FoundFile) : Opts := Id.run do
  let mut o := q.opts
  let mapped := f.path != "-" && o.on "mmap" (!w.sawDir && f.direct && q.roots.length <= 10) &&
     (Rg.InputRules.select o f.path).isNone && ["none","auto"].contains (o.get "encoding" "auto")
  if mapped then o := o.put "mapped"
  if f.path != "-" && (o.get "hyperlink-format" != "") then
    o := o.put "link-absolute" (Rg.WalkIgnore.absolute (o.get "working-dir") f.path)
  return o

def listed (q : Query) (w : Walked) (file : FoundFile) : Bytes :=
  let o := fileOpts q w file
  let fmt := Rg.RenderFmt.mkFormat o (pathName q file.path) true
  Rg.RenderFmt.labelOf fmt ++ [if q.opts.on "null" then 0 else 10]

def jsonSize (bs : Bytes) : Nat :=
  let lst := bs.reverse
  match lst with
  | _ :: xs => (xs.dropWhile (· != 10)).length
  | _ => 0

def countResult (q : Query) (t : Totals) (r : FileResult) (nanos : Nat) : Totals :=
  let printed := if q.mode == "json" then jsonSize r.out else if q.mode.isEmpty then r.out.length else 0
  let searched := if q.mode != "json" || !r.out.isEmpty || q.opts.on "quiet" then 1 else 0
  { t with
    selected := t.selected || r.selected, printed := t.printed || !r.out.isEmpty,
    searched := t.searched + searched, withMatch := t.withMatch + (if r.matchedLines > 0 then 1 else 0),
    numHits := t.numHits + r.matchCount, lines := t.lines + r.matchedLines,
    nRead := t.nRead + (if searched == 1 then r.bytesSearched else 0), nWritten := t.nWritten + printed,
    nanos := t.nanos + (if searched == 1 then nanos else 0)}

def writeThen {I : Type} (fd : Fd) (data : Bytes) (tail : List FoundFile) (t : Totals) : State I :=
  if data.isEmpty then .next tail t else .writing tail t ((putBytes fd data).init)

def ignoreWarn (q : Query) (msg : String) : Bool :=
  msg.contains ": error parsing glob '" || (q.opts.all "ignore-file").any fun p => msg.startsWith ("rg: " ++ p ++ ":")
def adjustDiag (q : Query) (msg : String) : String :=
  let unsorted := match q.opts.pick ["sort","sortr","sort-files"] with
    | none => true | some (k,v) => k != "sort-files" && v == "none"
  if q.roots.length == 1 || q.opts.num "threads" == 1 || !unsorted then msg
  else q.roots.foldl (fun s p => s.replace ("IO error for operation on " ++ p ++ ": ") "") msg

def runFiles {I W : Type} (p : Ports I W) (q : Query) (w : Walked) (finder : Finder) :
    Machine (State I) Totals :=
  let o := q.opts
  let stats := o.on "stats" || q.mode == "json"
  let quiet := o.on "quiet"
  let showPath := showFilename q w
  let warn := q.implicitDot && w.files.isEmpty && q.mode != "files"
  let isLog := fun (s : String) => s.startsWith "rg: DEBUG|" || s.startsWith "rg: TRACE|"
  let errs := w.errors.any (fun s => !isLog s && !ignoreWarn q s)
  let filtered := if o.on "ignore-messages" true then w.errors else w.errors.filter (!ignoreWarn q ·)
  let msg := String.join ((filtered.filter (fun s => o.on "messages" true || isLog s)).map (adjustDiag q)) ++ (if warn && o.on "messages" true then
    "rg: No files were searched, which means ripgrep probably applied a filter you didn't expect.\nRunning with --debug will show why files are being skipped.\n" else "")
  let sep := groupSeparator q
  let initial := writeThen 2 (b msg) w.files {error := errs || warn}
  ⟨initial, fun
    | .endRun t => pure (.inr t)
    | .next todo t => do
      if quiet && t.selected && !stats then return .inr t
      let f :: tail := todo | return .inr t
      if q.mode == "files" then
        let bytes := if quiet then [] else listed q w f
        return .inl (writeThen 1 bytes tail {t with selected := true})
      let since ← if stats then ticks else pure 0
      if Rg.Log.tracing o then
        let proc := (Rg.InputRules.select o f.path).isSome
        let mmap := f.path != "-" && !proc && o.on "mmap" (!w.sawDir && f.direct && q.roots.length <= 10)
        let trans := !(["none", "auto", "utf-8"].contains (o.get "encoding" "auto"))
        let logs := Rg.Log.inputLog o f.path f.direct mmap trans proc
        return .inl (.starting f tail t since (putBytes 2 (b logs)).init)
      return .inl (.reading f tail t since (p.read o f.path).init)
    | .starting f tail t since s => do
      match ← (putBytes 2 []).step s with
      | .inl n => return .inl (.starting f tail t since n)
      | .inr _ => return .inl (.reading f tail t since (p.read o f.path).init)
    | .reading f tail t since s => do
      match ← (p.read o f.path).step s with
      | .inl n => return .inl (.reading f tail t since n)
      | .inr (.error e) => return .inl (writeThen 2 (if o.on "messages" true then b e else []) tail {t with error := true})
      | .inr (.ok (bs,lateError)) =>
        let fo := fileOpts q w f
        let r := if q.mode == "json" && !quiet then p.json fo finder (if f.path == "-" then "<stdin>" else f.path) f.direct bs
          else p.search fo finder (pathName q f.path) showPath f.direct bs
        let now ← if stats then ticks else pure 0
        let r := if quiet then {r with out := []} else if q.mode == "json" then {r with out := Rg.Json.timed (now-since) r.out} else r
        let buf := if !r.out.isEmpty && t.printed then sep ++ r.out else r.out
        let next := countResult q t r (now - since)
        if lateError.isEmpty then return .inl (writeThen 1 buf tail next)
        if !o.on "messages" true then return .inl (writeThen 1 buf tail {next with error := true})
        return .inl (.warning tail {next with error := true} buf ((putBytes 2 (b lateError)).init))
    | .warning rest t buf s => do
      match ← (putBytes 2 []).step s with
      | .inl n => return .inl (.warning rest t buf n)
      | .inr _ => return .inl (writeThen 1 buf rest t)
    | .writing todo t s => do
      match ← (putBytes 1 []).step s with
      | .inl n => return .inl (.writing todo t n)
      | .inr (.ok _) => return .inl (.next todo t)
      | .inr (.err .EPIPE) => return .inr {t with selected := true}
      | .inr _ => return .inr {t with error := true}⟩

def runSearch {I W : Type} (p : Ports I W) (ctx : Context) (q : Query) (findHits : Finder) :=
  cacheBind (p.walk q.opts q.roots q.implicitDot) fun w =>
    cacheBind (runFiles p q w findHits) fun t =>
    cacheBind (PosixMachine.ofFree ticks) fun now =>
      let stats := (q.opts.on "stats" && q.mode != "files") || q.mode == "json"
      let summary := if stats then p.summary (q.mode == "json") t.searched t.numHits t.lines t.withMatch
        t.nRead t.nWritten (now-ctx.startTime) t.nanos else []
      let status : UInt32 := if q.opts.on "quiet" && t.selected then 0 else if t.error then 2 else if t.selected then 0 else 1
      flush {stdout := summary, code := status}

def dispatch {I W : Type} (p : Ports I W) (q : Query) (ps : List String) : Except Reply Finder := do
  if let .error e := p.validate q.opts then throw (errorReply e)
  if q.mode == "type-list" then
    match p.typeList q.opts with
    | .error e => throw (errorReply e)
    | .ok s => throw (output s)
  if q.mode == "generate" then throw (generator q.opts)
  if q.mode == "files" then return (fun _ => [])
  if ps.isEmpty || q.opts.num? "max-count" == some 0 then throw {code := 1}
  match compileFinder p.compile q.opts ps.eraseDups with
  | .error e => throw (errorReply e)
  | .ok f => return f

def hostOverride (q : Query) :=
  let o := q.opts
  let cmd := o.get "hostname-bin"
  if cmd.isEmpty || ((o.get "hyperlink-format").isEmpty && !o.on "debug" && !o.on "trace") then doneOr (.inl q)
  else doneOr <| .inr <| (Rg.InputProcess.run "/dev/null" ⟨cmd,[],true⟩).map fun
    | .ok bs =>
      let name := (str bs).trimAscii.toString
      if name.isEmpty then q else {q with opts := o.put "host-name" name}
    | _ => q

def quietRoots {I W : Type} (p : Ports I W) (q : Query) (f : Finder) :=
  repeatM (q.roots, false) fun (roots,err) => match roots with
    | [] => doneOr (.inl (.inr (if err then (2 : UInt32) else 1)))
    | path :: more => doneOr <| .inr <| cacheBind (p.walk q.opts [path] false) fun w =>
      (runFiles p q w f).map fun t => if t.selected then .inr 0 else .inl (more,err || t.error)

def route {I W : Type} (p : Ports I W) (ctx : Context) (q : Query) (f : Finder) :=
  let sort := (q.opts.pick ["sort","sortr","sort-files","no-sort-files"]).getD ("","none")
  let serial := q.opts.num "threads" == 1 || (sort.2 != "none" && sort.1 != "no-sort-files")
  if serial && q.roots.length > 1 && q.opts.on "quiet" && !q.opts.on "stats" && q.mode != "json" then
    branch (.inl (quietRoots p q f))
  else branch (.inr (runSearch p ctx q f))

def routeStream {I W : Type} (p : Ports I W) (ctx : Context) (q : Query) (f : Finder) :=
  if q.roots == ["-"] && !q.opts.on "stats" && q.mode != "json" && q.mode != "files" &&
      !q.opts.has "ignore-file" && !Rg.Log.tracing q.opts && Rg.Pipe.eligible q.opts then
    let render := fun o finder path showPath direct bs => p.search o finder path showPath direct (Rg.Input.decode o bs)
    branch (.inl (Rg.Pipe.run q.opts f (showFilename q {}) render (fun o bs => (Rg.Input.decode o bs).length)
      (fun n => Rg.Render.binaryMsg (Rg.RenderFmt.mkFormat q.opts "<stdin>" (showFilename q {})) n)))
  else branch (.inr (route p ctx q f))

def configTrace (o : Opts) (ctx : Context) (used : List String) : String :=
  if !Rg.Log.enabled o || used.isEmpty || (ctx.var "RIPGREP_CONFIG_PATH").isEmpty then ""
  else "rg: DEBUG|rg::flags::config|crates/core/flags/config.rs:41: " ++ ctx.var "RIPGREP_CONFIG_PATH" ++
       ": arguments loaded from config file: [" ++ String.intercalate ", " (used.map reprStr) ++ "]\n"

def logFor (ctx : Context) (q : Query) (ps : List String) (phase : Rg.Log.Phase) : FreeSys CoreCaps Bytes := do
  if !Rg.Log.enabled q.opts then return []
  let oneFile ← match q.roots with
    | [path] => do
      if path == "-" then pure true else
        match ← Rg.WalkIgnore.statPath path true with
        | .ok info => pure (info.kind == .regular)
        | _ => pure false
    | _ => pure false
  let sort := (q.opts.pick ["sort","sortr","sort-files","no-sort-files"]).getD ("","none")
  let count := q.opts.num "threads"
  let threads := if oneFile || (sort.2 != "none" && sort.1 != "no-sort-files") then 1 else
    if count == 0 then min 12 (max 1 ctx.cpuCount) else count
  return b (configTrace q.opts ctx q.configArgsUsed ++ Rg.Log.startThrough phase q.opts
    (ctx.var "RIPGREP_CONFIG_PATH") ctx.cwd (q.opts.get "host-name") q.configArgsUsed q.given ps ctx.stdinKind oneFile threads)

def withQuery {I W : Type} (p : Ports I W) (ctx : Context) (q : Query) :=
  cacheBind (hostOverride q) fun q =>
  cacheBind (loadPats q.sources) fun pats =>
    let result : Except Reply Finder := match pats with | .error e => .error (errorReply e) | .ok ps => dispatch p q ps
    let ps := pats.toOption.getD []
    let phase := if pats.isOk then
      if !result.isOk then
        if !(p.validate q.opts).isOk then Rg.Log.Phase.paths else .hiArgs
      else .matcher
      else .config
    cacheBind (PosixMachine.ofFree (logFor ctx q ps phase)) fun log =>
      (putBytes 2 log).andThen <| match result with
        | .error r => branch (.inl (flush r))
        | .ok f =>
          let cross := Rg.Log.tracing q.opts && q.opts.on "multiline" && ps.any (fun s =>
            s.contains '\n' || s.contains "\\n" || s.contains "\\s" || (q.opts.on "multiline-dotall" && s.contains '.'))
          let q := if cross then {q with opts := q.opts.put "cross-record"} else q
          branch (.inr (routeStream p ctx q f))

def parseQuery {I W : Type} (p : Ports I W) (ctx : Context) (args : List String) : Except Reply Query := do
  let (o,pos) ← (p.parse args).mapError errorReply
  if let some r := special o then throw r
  let cfg := args.take (args.length - ctx.args.length)
  match prepare ctx o pos with
  | .error e =>
    let info := configTrace o ctx cfg ++ Rg.Log.startThrough .config o (ctx.var "RIPGREP_CONFIG_PATH") ctx.cwd "" cfg [] [] ctx.stdinKind false 1
    throw (errorReply (info ++ e))
  | .ok q => return {q with configArgsUsed := cfg}

def run {I W : Type} (p : Ports I W) :=
  cacheBind (PosixMachine.ofFree getContext) fun ctx =>
    let preliminary := p.parse ctx.args
    let skip := match preliminary with | .error _ => true | .ok (o,_) => o.has "no-config" || (special o).isSome
    let silent := match preliminary with | .error _ => false | .ok (o,_) => !o.on "messages" true
    cacheBind (config ctx skip silent) fun (args,msg) =>
      (putBytes 2 (b msg)).andThen <|
        match parseQuery p ctx args with
        | .error r => branch (.inl (flush r))
        | .ok q => branch (.inr (withQuery p ctx q))

end Rg.Runner
