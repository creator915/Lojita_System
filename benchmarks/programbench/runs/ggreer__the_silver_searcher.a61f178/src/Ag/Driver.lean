import Ag.Types
import Ag.Runtime
import Ag.Stream
import Ag.Pager
import Ag.Trace
import Ag.Debug
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
namespace Ag.Driver
open Ag.Types Ag.Runtime LojitaCtx.Posix

abbrev Parse := List String → String → Except (UInt32 × String × String) Options
abbrev Find := ByteArray → List Span
abbrev Compile := Options → Except String Find
abbrev Render := Options → Display → ByteArray → List Span → Rendered
abbrev Expand := ByteArray → Option ByteArray
abbrev Walk (S : Type) := Options → (String → Bool) → (String → Bool) → String → Machine S Listing

structure Plan where
  pl : Platform
  o : Options
  pipeIn : Bool
  find : Find
  nameOK : String → Bool
  dirOK : String → Bool

def prepare (p : Platform) (parse : Parse) (compile : Compile) :
    Except (UInt32 × String × String) Plan := do
  let parsed ← parse p.args p.prog
  let o := if p.dumb && parsed.color.isNone then {parsed with color := some false} else parsed
  let bad := fun s => ((2 : UInt32), "", if o.silent then "" else s)
  let dirOK : String → Bool ← match o.dirPattern with
    | none => pure (fun _ => true)
    | some pat => do
      let pred ← (compile {o with query := pat, caseMode := "sensitive", word := false, literal := false, multiline := true, maxCount := 1}).mapError bad
      pure (fun (s : String) => pat.isEmpty || !(pred s.toUTF8).isEmpty)
  let nameOK : String → Bool ← match o.filePattern with
    | none => pure (fun _ => true)
    | some pat => do
      let query := if o.word then "\\b" ++ pat ++ "\\b" else pat
      let pred ← (compile {o with query, word := false, literal := false, invert := false, maxCount := 1, multiline := true}).mapError bad
      pure (fun (s : String) => !o.exts.isEmpty || pat.isEmpty || !(pred s.toUTF8).isEmpty)
  if !o.info.isEmpty then throw (0,o.info,"")
  if !o.queryError.isEmpty then throw (1,"", if o.silent then "" else "ERR: " ++ o.queryError ++ "\n")
  let pred ← (compile o).mapError bad
  let find := if o.query == "." && !o.literal && !o.word then
    fun (d : ByteArray) => if d.size == 0 then [] else [⟨0,d.size⟩]
    else pred
  return {pl := p, o, find, nameOK, dirOK, pipeIn := p.pipeIn && !o.parallel && !o.ackmate && !o.vimgrep}

structure Analyzed where
  spans : List Span
  warnings : Nat
  units : Nat
  unitsMatched : Nat

def hasWarning (o : Options) (spans : List Span) : Bool :=
  o.maxCount > 0 && spans.length >= o.maxCount && !(o.query == "." && !o.literal && !o.word)

def analyze (p : Plan) (stream : Bool) (d : ByteArray) : Analyzed :=
  if !stream then
    let xs := p.find d
    ⟨xs, (hasWarning p.o xs).toNat, 1, (!xs.isEmpty).toNat⟩
  else Id.run do
    let mut xs := []
    let mut warns := 0
    let mut withMatches := 0
    let mut read := 0
    for (a,b) in ranges d do
      let spans := p.find (d.extract a b)
      warns := warns + (hasWarning p.o spans).toNat
      withMatches := withMatches + (if p.o.invert then spans.isEmpty else !spans.isEmpty).toNat
      read := read+1
      for x in spans do xs := ⟨x.start+a,x.stop+a⟩ :: xs
    return ⟨xs.reverse, warns, read, withMatches⟩

def shownPath (path : String) : String :=
  if path.startsWith "./" then (path.drop 2).toString else path

def reason : Errno → String
  | .ENOENT => "No such file or directory"
  | .EACCES => "Permission denied"
  | .EPERM => "Operation not permitted"
  | .EISDIR => "Is a directory"
  | .ELOOP => "Too many levels of symbolic links"
  | _ => "Input/output error"

def outputOptions (o : Options) (ctx : Display) : Options := Id.run do
  if ctx.pipeIn || o.ackmate || o.vimgrep then return o
  let autoGroup := o.group.getD ctx.ttyOut
  let useDefaults := !autoGroup && o.heading.isNone && o.filename != some false && o.breaks != some false
  let heading := if ctx.singleFile then o.heading else some (o.heading.getD (!useDefaults))
  let breaks := if useDefaults then false else o.breaks.getD true
  return {o with heading, breaks := some breaks}

def processData (p : Plan) (render : Render) (expand : Expand)
    (tot : Counts) (c : Candidate) (stream : Bool) (raw : ByteArray) (lineBase : Nat := 0) :
    Counts × Bytes × String := Id.run do
  let o := p.o
  let d := if o.searchZip && !stream then (expand raw).getD raw else raw
  if d.size == 0 then return (tot, [], "")
  let binary := !stream && isBinary d
  if binary && !(o.searchBinary || o.allTypes || o.unrestricted) then return (tot, [], "")
  let ctx : Display := {
    path := c.path, fromStdin := stream, pipeIn := p.pipeIn, ttyOut := p.pl.ttyOut
    singleFile := c.explicitFile && o.paths.length == 1
    binary, lineBase, hadOutput := tot.hadOutput }
  let a := analyze p stream d
  let view := outputOptions o ctx
  let view := if c.fifo && !p.pipeIn && view.numbers.isNone then {view with numbers := some true} else view
  let r := render view ctx d a.spans
  let found := if stream then a.unitsMatched else (r.hits != 0).toNat
  let next : Counts := {
    hits := tot.hits + r.hits, found := tot.found + found
    files := tot.files + a.units, bytes := tot.bytes + d.size
    success := tot.success || r.success, hadOutput := tot.hadOutput || !r.out.isEmpty }
  let wp := c.path
  let msg := "ERR: Too many matches in " ++ wp ++ ". Skipping the rest of this file.\n"
  let err := if o.silent then "" else String.join (List.replicate a.warnings msg)
  let events := if o.debug then (if !stream then Ag.Debug.fileEvent o c else "") ++
       Ag.Trace.«matches» o c.path a.spans r.hits else ""
  return (next, bs events ++ r.out, err)

def listName (p : Plan) (tot : Counts) (path : String) : Counts × Bytes :=
  let o := p.o
  let showName := !p.pipeIn && !o.statsOnly && (o.filename.getD true)
  let name := if o.color.getD p.pl.ttyOut && !o.ackmate && !o.vimgrep then
      "\x1b[" ++ o.colorPath ++ "m" ++ path ++ "\x1b[0m\x1b[K" else path
  let out := if showName then (if o.ackmate then bs ":" else []) ++ bs name ++
    (if o.nul then [0] else [10]) else []
  ({tot with success := true, hadOutput := tot.hadOutput || !out.isEmpty},out)

def visit (p : Plan) (render : Render) (expand : Expand) (stream : Bool)
    (tot : Counts) (c : Candidate) :=
  if p.o.listNames && !c.explicitFile && !stream then
    let (next,out) := listName p tot (shownPath c.path)
    choice (.inl (ioPair ((if p.o.debug then bs (Ag.Debug.fileEvent p.o c) else []) ++ out) "" next))
  else
    let rd := if stream then choice (.inl (readFD 0)) else choice (.inr (readPath c.path))
    choice <| .inr <| seqM rd fun
      | .ok raw =>
        let (next,out,err) := processData p render expand tot c (stream || c.fifo) raw
        ioPair out err next
      | bad =>
        let why := match bad with | .err e => reason e | _ => "Resource temporarily unavailable"
        let err := if p.o.silent then "" else "ERR: Skipping " ++ c.path ++ ": Error opening file: " ++ why ++ "\n"
        ioPair [] err tot

def runPlan {S : Type} (p : Plan) (walk : Walk S) (render : Render) (expand : Expand) :=
  let stream := p.pipeIn && p.o.paths.isEmpty
  let listing := if stream then choice (.inl (PosixMachine.ofFree (pure ({files := [⟨"",false,false⟩]} : Listing))))
    else choice (.inr (walk p.o p.nameOK p.dirOK p.pl.home))
  let header := if p.o.debug then choice (.inl (Ag.Debug.startup p.pl p.o stream)) else
    choice (.inr (PosixMachine.ofFree (pure ())))
  seqM (header.andThen listing) fun ls =>
    let report := send 2 (if p.o.silent then ByteArray.empty else ls.errors.toUTF8)
    let run := if stream && p.o.before == 0 && p.o.after == 0 then
        choice (.inl (Ag.Stream.foldLines 0 ({} : Counts) fun n acc line =>
          let (next,out,err) := processData p render expand acc ⟨"",false,false⟩ true line n
          ioPair out err next))
      else choice (.inr (readAllCandidates ls.files ({} : Counts) (visit p render expand stream)))
    seqM (report.andThen run) fun c =>
      let code : UInt32 := if c.success then 0 else 1
      seqM (PosixMachine.ofFree now) fun n =>
        let stats := if p.o.stats || p.o.statsOnly then formatStats c (n - p.pl.startNs) else ""
        (send 1 stats.toUTF8).map fun _ => code

def application {S : Type} (parse : Parse) (compile : Compile) (walk : Walk S)
    (render : Render) (expand : Expand) :=
  seqM (PosixMachine.ofFree platform) fun pl =>
    match prepare pl parse compile with
    | .error (n,out,err) => choice (.inl (ioPair (bs out) err n))
    | .ok p => choice (.inr (Ag.Pager.run p.o.pager (runPlan p walk render expand)))

end Ag.Driver
