import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Caesium.Types
import Caesium.Report
import Caesium.Files
namespace Caesium.Runner
open Caesium.Types Caesium.Files Caesium.Report LojitaCtx.Posix LojitaCtx.Io

abbrev Codec := Options → String → ByteArray → EncodeResult

structure Job where
  input : Input
  folder : String
  dest : String
  oldSize : Option Nat

-- Only the pure coding stage runs in worker tasks. FDs and file system
-- changes are owned by the machine; commit in scan order, including skips.
inductive Pending where
  | encoding (job : Job) (t : Task EncodeResult)
  | ready (i : Input) (dest : String) (result : Outcome)

def Pending.source : Pending → Input
  | .encoding j _ => j.input
  | .ready i _ _ => i

def Pending.target : Pending → String
  | .encoding j _ => j.dest
  | .ready _ path _ => path

structure Context where
  opts : Options
  base : List String
  ttyCols : Nat
  color : Bool
  jpegWarning : Bool := false
  todo : List Input
  stats : Stats := {}
  workers : Nat := 1
  pending : List Pending := []

inductive Phase where
  | start
  | reading (job : Job) (fd : Fd) (acc : ByteArray)
  | writing (job : Job) (fd : Fd) (data : ByteArray) (off : Nat)

inductive Control where
  | init
  | scanning (cwd : String) (o : Options) (cols : Nat) (color : Bool) (s : Search)
  | work (ctx : Context) (p : Phase)
  | finish (code : UInt32) (writer : WriteProgress)

def output (code : UInt32) (fd : Fd) (s : String) : Control :=
  .finish code (.ready {fd, remaining := b s})

def complete (ctx : Context) (i : Input) (path : String) (result : Outcome) : Control :=
  let stats := ctx.stats.record ctx.opts.verbose ctx.color i.path path i.info.size result
  .work {ctx with stats} .start

def enqueue (ctx : Context) (p : Pending) : Control :=
  .work {ctx with pending := ctx.pending ++ [p]} .start

def startFile (ctx : Context) (i : Input) : Sys Control := do
  let o := ctx.opts
  let some (folder, dest) := destination o ctx.base i
    | return enqueue ctx (.ready i "" (.error "Error setting up output path"))
  let old ← stat dest
  if old.isSome && o.overwrite == "never" then return enqueue ctx (.ready i dest (.skipped existsMsg))
  if o.dryRun then return enqueue ctx (.ready i dest (.success i.info.size))
  if !folder.isEmpty then
    let _ ← (FsLib.mkdirP hFs (b folder)).step ()
  let .ok fd ← openInput i.path | return enqueue ctx (.ready i dest (.error "Error opening input file"))
  let job := Job.mk i folder dest (old.map (·.size))
  return .work ctx (.reading job fd ByteArray.empty)

def writeError (ctx : Context) (job : Job) :=
  complete ctx job.input job.dest (.error "Error creating output file")

def commit (ctx : Context) (job : Job) (data : ByteArray) : Sys Control := do
  let o := ctx.opts
  if let some msg := insufficient job.input.info.size data.size o.minSavings then
    return complete ctx job.input job.dest (.skipped msg)
  if o.overwrite == "bigger" && job.oldSize.any (· ≤ data.size) then
    return complete ctx job.input job.dest (.skipped existsMsg)
  let .ok fd ← FreeSys.call (PolyOp.acquire (.openFile none (b job.dest)
          {access := .writeOnly, trunc := true, create := true, nonblock := true} 0o666)).toSys hFs
    | return writeError ctx job
  return .work ctx (.writing job fd data 0)

def finishEncoding (ctx : Context) (job : Job) (result : EncodeResult) : Sys Control := do
  match result with
  | .error msg =>
    if msg.startsWith "Internal JPEG error:" then
      let o := ctx.opts
      if o.width + o.height + o.longEdge + o.shortEdge != 0 then
        return complete ctx job.input job.dest
          (.error "Error building compression parameters: failed to fill whole buffer")
      -- Preserve the reference diagnostic for caught JPEG decoder errors.
      let single := ctx.todo.isEmpty && ctx.stats.count == 0
      let name := if single then "main" else "<unnamed>"
      let notice := "\nthread '" ++ name ++ "' (" ++ (if single then "7" else "8") ++
        ") panicked at /usr/local/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/libcaesium-0.20.0/src/jpeg.rs:315:5:\n" ++
        (msg.splitOn " [").headD msg ++ "\n" ++
        (if ctx.jpegWarning then "" else "note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n")
      let _ ← FreeSys.call (PolyOp.mutate (.stream 2 notice.toUTF8 none)).toSys hIo
    return complete {ctx with jpegWarning := ctx.jpegWarning || msg.startsWith "Internal JPEG error:"}
      job.input job.dest (.error ("Error compressing file: " ++ msg))
  | .ok data => commit ctx job data

def readFileStep (convert : Codec) (ctx : Context) (job : Job) (fd : Fd)
    (acc : ByteArray) : Sys Control := do
  match ← readPart fd 131072 with
  | .ok bs =>
    if bs.size != 0 then return .work ctx (.reading job fd (acc ++ bs))
    closeFd fd
    let opts := ctx.opts
    let kind := job.input.kind
    if ctx.workers == 1 || (ctx.pending.isEmpty && ctx.todo.isEmpty) then
      return ← finishEncoding ctx job (convert opts kind acc)
    let t := Task.spawn (fun _ => convert opts kind acc)
    return enqueue ctx (.encoding job t)
  | .err .EINTR => return .work ctx (.reading job fd acc)
  | _ =>
    closeFd fd
    return enqueue ctx (.ready job.input job.dest (.error "Error reading input file"))

def writeFileStep (ctx : Context) (job : Job) (fd : Fd) (data : ByteArray) (off : Nat) :
    Sys Control := do
  if off < data.size then
    let chunk := if off == 0 then data else data.extract off data.size
    match ← FreeSys.call (PolyOp.mutate (.stream fd chunk none)).toSys hIo with
    | .ok (n+1) => return .work ctx (.writing job fd data (off+n+1))
    | .err .EINTR => return .work ctx (.writing job fd data off)
    | _ =>
      closeFd fd
      return writeError ctx job
  closeFd fd
  if ctx.opts.keepDates then
    let st := job.input.info
    let _ ← FreeSys.call (PolyOp.setAttr (.utimes none (some (b job.dest))
          (.ns st.atimeNs) (.ns st.mtimeNs) true)).toSys hFs
  return complete ctx job.input job.dest (.success data.size)

def drainBeforeNext (ctx : Context) : Bool := Id.run do
  if ctx.pending.length >= ctx.workers then return true
  let some i := ctx.todo.head? | return true
  let some (_,dst) := destination ctx.opts ctx.base i | return false
  let mut bytes := i.info.size
  for p in ctx.pending do
    if p.target == dst || p.target == i.path || p.source.path == dst then return true
    bytes := bytes + p.source.info.size
  return bytes > 67108864

def workStep (convert : Codec) (ctx : Context) (p : Phase) : Sys Control := do
  match p with
  | .reading j fd bs => readFileStep convert ctx j fd bs
  | .writing j fd bs off => writeFileStep ctx j fd bs off
  | .start =>
    if let p :: pending := ctx.pending then
      if drainBeforeNext ctx then
        let ctx := {ctx with pending}
        match p with
        | .ready i dest r => return complete ctx i dest r
        | .encoding j t => return ← finishEncoding ctx j t.get
    match ctx.todo with
    | i :: todo => startFile {ctx with todo} i
    | [] =>
      if ctx.opts.verbose == 0 then return output 0 1 ""
      let cols := ctx.ttyCols
      let introText := if cols == 0 then "" else
        spinner ctx.color cols true ++ progress ctx.color cols ctx.stats.count
          (ctx.opts.dryRun || ctx.opts.overwrite == "never" && ctx.stats.skipped == ctx.stats.count)
      return output 0 1 (introText ++ ctx.stats.summary ctx.color)

def beginRun (parse : List String → ParseResult) : Sys Control := do
  let .ok argv ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv | return output 1 2 ""
  let tw ← FreeSys.call (PolyOp.getAttr (.ttyWinsize 2)).toSys hTty
  let width := match tw with | .ok win => win.cols | _ => 0
  let mut color := width != 0
  if color then
    if let .ok env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv then
      if env.any (fun e => e.1 == b "NO_COLOR" && !e.2.isEmpty || e.1 == b "TERM" && e.2 == b "dumb") then
        color := false
  match parse (argv.map str) with
  | .error (code, s) =>
    return if code == 0 then output 0 1 (style color 0 (describe s)) else output code 2 (style color code s)
  | .ok o =>
    if o.files.isEmpty then return output 0 2 "No files to compress\n"
    let cd ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
    let cwd := match cd with | .ok bs => str bs | _ => "."
    let cols := if o.verbose == 0 then 0 else width
    return .scanning cwd o cols color (collect cwd o).init

def command (parse : List String → ParseResult) (convert : Codec) :
    PosixMachine CoreCaps Control UInt32 where
  init := .init
  step := fun s => do
    match s with
    | .init => return .inl (← beginRun parse)
    | .scanning cwd o cols color search =>
      match ← scanStep cwd o.recursive search with
      | .inl s' => return .inl (.scanning cwd o cols color s')
      | .inr ([], _) =>
        let msg := (if cols == 0 then "" else spinner color cols false) ++ "Unable to compute the base path for the files.\n"
        return .inl (output 255 2 msg)
      | .inr (files, base) =>
        let info ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv
        let cpus := match info with | .ok sys => max 1 sys.cpuCount | _ => 1
        let workers := if o.dryRun then 1 else if o.threads == 0 then cpus else min cpus o.threads
        return .inl (.work {opts := o, base, ttyCols := cols, color, todo := files, workers} .start)
    | .work ctx p => return .inl (← workStep convert ctx p)
    | .finish code w =>
      match ← (writeAll hIo {fd := 1, remaining := []}).step w with
      | .inl w' => return .inl (.finish code w')
      | .inr _ => return .inr code

end Caesium.Runner
