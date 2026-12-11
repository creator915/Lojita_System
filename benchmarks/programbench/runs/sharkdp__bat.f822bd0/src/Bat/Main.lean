import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Bat.Types
import Bat.Cli
import Bat.Catalog
import Bat.Select
import Bat.Engine
import Bat.Driver
import Bat.Git
import Bat.Pager
import Bat.Cache
import LojitaCtx.Posix.ExtTypes
namespace Bat.Main
open LojitaCtx.Posix LojitaCtx.Io Bat.Types Bat.Cli Bat.Select Bat.Driver Bat.Engine

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

abbrev FileRead := Option (Fd × ReadProgress)

inductive State where
  | start
  | config (ctx : Context) (s : FileRead)
  | ask (path : String) (s : ReadProgress)
  | cache (r : Bat.Cache.Request) (s : Bat.Cache.Progress)
  | generate (path : String) (s : Option (Fd × WriteProgress))
  | next (b : Batch)
  | relay (b : Batch) (path : String) (fd : Fd) (out : Option WriteProgress)
  | diff (b : Batch) (info : Info) (path : String) (child chan : Fd) (s : ReadProgress)
  | file (b : Batch) (changes : Marks) (info : Info) (path : String) (s : FileRead)
  | stdin (b : Batch) (info : Info) (s : ReadProgress)
  | write (s : WriteProgress) (err : Bytes) (status : UInt32) (cont : Option Batch)
  | finish (status : UInt32)

def writeInit (fd : Fd) (data : Bytes) : WriteProgress :=
  .ready { fd, remaining := data }

def emit (out : Output) (b : Option Batch := none) :=
  let target := (b.bind fun ctx => ctx.pager.map Prod.snd).getD 1
  State.write (writeInit target out.raw) (bytes out.err) out.code b

def failure (b : Batch) (s : String) := emit (toOutput (batError s)) (some { b with first := false })

def fileError (b : Batch) (path : String) (e : Errno) : State :=
  if e == .EISDIR then failure b ("'" ++ path ++ "' is a directory.")
  else
    let msg := match e with
      | .EACCES => "Permission denied (os error 13)"
      | .ENOTDIR => "Not a directory (os error 20)"
      | .ELOOP => "Too many levels of symbolic links (os error 40)"
      | _ => "No such file or directory (os error 2)"
    failure b ("'" ++ path ++ "': " ++ msg)

def process (b : Batch) (info : Info) (bs : Bytes) (changes : Marks := []) : State :=
  let out := run b.st b.sel info changes bs
  emit out (some { b with first := false })

def reader (p : String) := FsLib.readFileAll hIo hFs (bytes p)
def stdReader := readAll hIo { fd := 0 }
def generator (p : String) := FsLib.writeFileTrunc hIo hFs (bytes p) (bytes Bat.Catalog.defaultConfig)

def ready (ctx : Context) (file : Option String) : FreeSys CoreCaps State := do
  match prepare ctx file with
  | .error r => return emit (toOutput r)
  | .ok (.cache r) =>
    if r.clear then return emit (toOutput (← Bat.Cache.clearFiles r))
    return .cache r (Bat.Cache.build r).init
  | .ok (.batch b) =>
    let (batch,warning) ← Bat.Pager.launch ctx b
    let msg := b.st.warnings ++ warning
    if ctx.terminal.isSome && getOpt b.st.cfg.opts "theme" "auto" == "auto" then
      return .write (writeInit 1 (bytes "\x1b]10;?\x07\x1b]11;?\x07\x1b[c")) (bytes msg) 0 (some batch)
    if msg.isEmpty then return .next batch
    return emit { err := msg } (some batch)
  | .ok (.generate p) =>
    if file.isSome then
      let _ ← FreeSys.call (PolyOp.mutate (.stream 1 (bytes ("A config file already exists at: " ++ p ++ "\nOverwrite? (y/N): ")).toByteArray none)).toSys hIo
      return .ask p (readLine hIo {fd := 0}).init
    let parent := (FsLib.parentAndName (bytes p)).1
    if !parent.isEmpty then
      let _ ← (FsLib.mkdirP hFs parent).step ()
    return .generate p (generator p).init

def start : FreeSys CoreCaps State := do
  let args ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let tty ← FreeSys.call (PolyOp.getAttr (.ttyWinsize 1)).toSys hTty
  let args := match args with | .ok xs => xs.map str | _ => []
  let env := match env with | .ok xs => xs.map (fun (k,v) => (str k,str v)) | _ => []
  let terminal := match tty with | .ok w => some (if w.cols == 0 then 80 else w.cols) | _ => none
  let sys ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv
  let release := match sys with | .ok st => str st.release | _ => ""
  let cacheFile ← if args.head? == some "cache" then do
      let r ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes "cache") true))).toSys hFs
      pure (match r with | .ok _ => true | _ => false)
    else pure false
  let assets ← if (args.head? == some "cache" && !cacheFile) then pure (.ok []) else Bat.Cache.load (cacheDir env)
  let ctx := { args,env,terminal,release,assets,cacheFile : Context }
  let path := configPath env
  if args.contains "--no-config" && !args.contains "--generate-config-file" then ready ctx none
  else return .config ctx (reader path).init

-- The simple concatenator never waits for EOF (or a complete line).
def direct (b : Batch) :=
  !b.st.pretty && !b.st.cfg.showAll && b.sel.limit.isNone && b.sel.ranges.isEmpty && !b.sel.diff

def relay (b : Batch) (path : String) (fd : Fd) (out : Option WriteProgress) : FreeSys CoreCaps State := do
  if let some s := out then
    match ← (writeAll hIo {fd := 1, remaining := []}).step s with
    | .inl t => return .relay b path fd (some t)
    | .inr (.ok _,_) => return .relay b path fd none
    | .inr _ =>
      if fd != 0 then Bat.Git.close fd
      Bat.Pager.finish b
      return .finish b.status
  match ← FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys hIo with
  | .ok data =>
    if data.isEmpty then
      if fd != 0 then Bat.Git.close fd
      return .next {b with first := false}
    let target := (b.pager.map Prod.snd).getD 1
    return .relay b path fd (some (writeInit target data.data.toList))
  | .err .EINTR => return .relay b path fd none
  | _ =>
    if fd != 0 then Bat.Git.close fd
    return fileError b path .EIO

def advance : State → FreeSys CoreCaps State
  | .start => start
  | .relay b p fd o => relay b p fd o
  | .config ctx s => do
    match ← (reader (configPath ctx.env)).step s with
    | .inl t => return .config ctx t
    | .inr (.ok data) => ready ctx (some (str data))
    | _ => ready ctx none
  | .ask p s => do
    match ← (readLine hIo {fd := 0}).step s with
    | .inl t => return .ask p t
    | .inr (.ok (some bs),_) =>
      if ["y","yes"].contains ((str bs).trimAscii.toString.toLower) then
        return .generate p (generator p).init
      return .finish 0
    | _ => return .finish 0
  | .cache r s => do
    match ← (Bat.Cache.build r).step s with
    | .inl t => return .cache r t
    | .inr out => return emit (toOutput out)
  | .generate p s => do
    match ← (generator p).step s with
    | .inl t => return .generate p t
    | .inr (.ok _) => return emit { raw := bytes ("Success! Config file written to " ++ p ++ "\n") }
    | _ => return emit (toOutput (batError ("Could not write configuration file: " ++ p)))
  | .next b => do
    let (p,name) :: tail := b.files | Bat.Pager.finish b; return .finish b.status
    let b := { b with files := tail }
    let info := { name,first := b.first : Info }
    if p == "-" then
      if b.sel.diff then return .next b
      if direct b then return .relay b p 0 none
      return .stdin b info stdReader.init
    match ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes p) true))).toSys hFs with
    | .ok st =>
      if st.kind == .directory then return fileError b p .EISDIR
      if direct b then
        match ← FreeSys.call (PolyOp.acquire (.openFile none (bytes p) {cloexec := true} 0)).toSys hFs with
        | .ok fd => return .relay b p fd none
        | .err e => return fileError b p e
        | _ => return fileError b p .EIO
      let info := { info with size := some st.size }
      if b.sel.diff || b.st.cfg.styles.contains "changes" then
        if let some (child,chan) ← Bat.Git.start p then
          return .diff b info p child chan (readAll hIo { fd := chan }).init
      return .file b [] info p (reader p).init
    | .err e => return fileError b p e
    | _ => return fileError b p .ENOENT
  | .diff b info p child chan s => do
    match ← (readAll hIo { fd := chan }).step s with
    | .inl t => return .diff b info p child chan t
    | .inr (r,_) =>
      Bat.Git.close chan
      Bat.Git.reap child
      let changes := match r with | .ok bs => Bat.Git.parseMarks bs | _ => []
      return .file b changes {info with git := !changes.isEmpty} p (reader p).init
  | .file b changes info p s => do
    match ← (reader p).step s with
    | .inl t => return .file b changes info p t
    | .inr (.ok bs) => return process b info bs changes
    | .inr (.err e) => return fileError b p e
    | _ => return fileError b p .EIO
  | .stdin b info s => do
    match ← stdReader.step s with
    | .inl t => return .stdin b info t
    | .inr (.ok bs,_) => return process b info bs
    | _ => return failure b "Cannot read from standard input"
  | .write s err code cont => do
    match ← (writeAll hIo { fd := 1, remaining := [] }).step s with
    | .inl t => return .write t err code cont
    | .inr _ =>
      if !err.isEmpty then return .write (writeInit 2 err) [] code cont
      if let some b := cont then return .next { b with status := max b.status code }
      return .finish code
  | .finish code => pure (.finish code)

def app : PosixMachine CoreCaps State UInt32 :=
  ⟨.start, fun s => match s with
    | .finish code => pure (.inr code)
    | _ => do return .inl (← advance s)⟩

end Bat.Main
