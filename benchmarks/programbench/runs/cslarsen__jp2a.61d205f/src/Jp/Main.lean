import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import Jp.Types
import Jp.Parser
import Jp.Jpeg
import Jp.Paint
import Jp.Url
namespace Jp.Main
open LojitaCtx.Posix Jp.Types

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hNet : .netCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

abbrev Action := FreeSys CoreCaps
def bytes (s : String) : Bytes := s.toUTF8.data.toList
def stringOf (b : Bytes) : String := (String.fromUTF8? b.toByteArray).getD ""

def close (fd : Fd) : Action Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return ()

def envVar (env : List (Bytes × Bytes)) (name : String) : Option String :=
  (env.find? (·.1 == bytes name)).map (stringOf ·.2)

def termKnown (term : String) : Action Bool := do
  if term.isEmpty || term.contains '/' || term == "." || term == ".." then return false
  let rel := (term.take 1).toString ++ "/" ++ term
  let a ← FreeSys.call (PolyOp.getAttr (.access none (bytes ("/lib/terminfo/" ++ rel)) 0 false)).toSys hFs
  if let .ok _ := a then return true
  let b ← FreeSys.call (PolyOp.getAttr (.access none (bytes ("/usr/share/terminfo/" ++ rel)) 0 false)).toSys hFs
  if let .ok _ := b then return true
  return ["xterm","xterm-256color","linux","screen","vt100","ansi","dumb"].contains term

def terminal (o : Options) : Action (Except String Options) := do
  if !Jp.Parser.needsTerm o then return Jp.Parser.validate o 0 0
  let notSet := "Environment variable TERM not set.\n"
  let .ok env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
    | return .error notSet
  let some term := envVar env "TERM" | return .error notSet
  if !(← termKnown term) then return .error s!"Terminal type '{term}' not recognized.\n"
  let size ← FreeSys.call (PolyOp.getAttr (.ttyWinsize 1)).toSys hTty
  let ws : Winsize := match size with | .ok t => t | _ => {}
  let get := fun name actual fallback =>
    let n := ((envVar env name).getD "").toNat?.getD 0
    if n > 0 then n else if actual > 0 then actual else fallback
  return Jp.Parser.validate o (get "COLUMNS" ws.cols 80) (get "LINES" ws.rows 24)

inductive Phase where
  | start
  | next
  | fetch (target : Jp.Url.Target) (depth : Nat)
  | read (fd : Fd) (http : Option (Jp.Url.Target × Nat)) (data : ByteArray)
  | transfer (fd child : Fd) (data : ByteArray)
  | finish (code : UInt32)

-- Pending writes must drain before the next phase. The output descriptor
-- belongs to the entire sequence; each read phase owns one input stream.
structure State where
  phase : Phase := .start
  pending : List (Fd × ByteArray) := []
  options : Options := {}
  output : Fd := 1
  prev : Option Nat := some 0
  buffered : ByteArray := ByteArray.empty
  terminalOut : Bool := false

def note (s : State) (message : String) : State :=
  if message.isEmpty then s else { s with pending := s.pending ++ [(2,message.toUTF8)] }

def stop (s : State) (message : String) (code : UInt32 := 1) : State :=
  let s := note { s with phase := .finish code } message
  if code ≥ 128 || s.buffered.isEmpty then s else
    { s with pending := s.pending ++ [(s.output,s.buffered)], buffered := ByteArray.empty }

def enqueue (s : State) (buf : ByteArray) : State :=
  if s.terminalOut then { s with pending := s.pending ++ [(s.output,buf)] } else
  let data := s.buffered ++ buf
  let stopAt := data.size / 4096 * 4096
  if stopAt == 0 then { s with buffered := data }
  else { s with buffered := data.extract stopAt data.size,
                pending := s.pending ++ [(s.output,data.extract 0 stopAt)] }

def startup : Action State := do
  let .ok args ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv | return stop {} ""
  let (warning,result) := Jp.Parser.parse (args.map stringOf)
  let init := note {} warning
  match result with
  | .error (code,msg) => return stop init msg code
  | .ok opts =>
    match ← terminal opts with
    | .error msg => return stop init msg
    | .ok o =>
      let s := { init with options := o, phase := Phase.next }
      if o.output == "-" then
        let tty : Ret Bool ← FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys hTty
        return { s with terminalOut := match tty with | .ok b => b | _ => false }
      let flags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
      let .ok fd ← FreeSys.call (PolyOp.acquire (.openFile none (bytes o.output) flags 0o666)).toSys hFs
        | return stop s s!"Could not open '{o.output}' for writing.\n"
      return { s with output := fd }

def process (s : State) (data : ByteArray) : State := Id.run do
  match Jp.Jpeg.decode data with
  | .error e => return stop s e
  | .ok (im,warn) =>
    let o := s.options
    let (w,h) := Jp.Paint.dimensions o im
    let (progress,failed) := Jp.Paint.progress o im w h
    let s := note s (warn ++ progress)
    if failed then return stop s "" 134
    if (o.scale == .both && (o.width < 0 || o.height < 0)) || w*h > 25000000 || w > 25000000 || h > 25000000 then
      return stop s "Not enough memory for given output dimension\n"
    -- A single-row source has no final scanline interval. Preserve the
    -- reference's failure status if another image tries to resume it,
    -- without an invalid index or an actual fault.
    let some prev := s.prev | return stop s "" 139
    let buf := Jp.Paint.render o im w h prev
    -- Horizontal border lines go to standard output even with --output.
    let s := if o.output != "-" && o.border then
        let edge := Jp.Paint.borderLine w
        { s with pending := s.pending.append [(1,edge ++ edge)] }
      else s
    return enqueue { s with phase := .next, prev := if im.height == 1 then none else some (h-1) } buf

-- For protocols needing TLS, name resolution or FTP negotiation, use
-- the system curl transport when available. Only its response body is
-- consumed; the JPEG decoder and rendering pipeline are shared. There
-- is no shell, configuration file expansion, or URL globbing.
def transport (s : State) (url : String) : Action State := do
  let fail := stop s "Empty input file\n"
  let .ok (rd,wr) ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo
    | return fail
  let options := ["curl","--disable","--silent","--fail","--globoff","--location",
    "--proto","=http,https,ftp,ftps,tftp","--user-agent",""] ++
    (if s.options.debug then ["--verbose"] else []) ++ ["--url",url]
  let spec : SpawnSpec := {
    program := bytes "/usr/bin/curl"
    argv := options.map bytes
    fdMap := [(wr,1),(2,2)]
  }
  let result ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
  close wr
  match result with
  | .ok child => return { s with phase := .transfer rd child ByteArray.empty }
  | _ =>
    close rd
    let t := Jp.Url.target url
    if s.options.debug then
      return stop s s!"* Could not resolve host: {t.host}\n* Closing connection 0\nEmpty input file\n"
    return fail

def pull (s : State) (fd child : Fd) (data : ByteArray) : Action State := do
  let r ← FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys hIo
  match r with
  | .ok chunk =>
    if chunk.size > 0 then return { s with phase := .transfer fd child (ByteArray.append data chunk) }
  | .err .EINTR => return { s with phase := .transfer fd child data }
  | _ => pure ()
  close fd
  let _ ← FreeSys.call (PolyOp.observe (.childReap child false)).toSys hProc
  close child
  return process s data

def nextFile (s : State) : Action State := do
  let o := s.options
  let name :: rest := o.files | return stop s "" 0
  let s := { s with options := { o with files := rest } }
  if name == "-" then return { s with phase := .read 0 none ByteArray.empty }
  let url := Jp.Url.isUrl name
  let s := if url && o.verbose then note s ("URL: " ++ name ++ "\n") else s
  if url && !name.startsWith "file://" then
    let target := Jp.Url.target name
    if name.startsWith "http://" && (Jp.Url.address target).isSome then
      return { s with phase := .fetch target 0 }
    return ← transport s name
  let path := if url then Jp.Url.fileName name else bytes name
  let .ok fd ← FreeSys.call (PolyOp.acquire (.openFile none path {cloexec := true} 0)).toSys hFs
    | if !url then return stop s ("Can't open " ++ name ++ "\n")
      let s := if o.debug then note s s!"* Couldn't open file {stringOf path}\n* Closing connection -1\n" else s
      return stop s "Empty input file\n"
  let s := if !url && o.verbose then note s ("File: " ++ name ++ "\n") else s
  let s := if url && o.debug then note s "* Closing connection 0\n" else s
  return { s with phase := .read fd none ByteArray.empty }

def fetch (s : State) (t : Jp.Url.Target) (depth : Nat) : Action State := do
  let noImage := "Empty input file\n"
  let some ip := Jp.Url.address t
    | let s := if s.options.debug then note s s!"* Could not resolve host: {t.host}\n* Closing connection 0\n" else s
      return stop s noImage
  if t.port > 65535 || t.path.contains '\n' || t.path.contains '\r' then return stop s noImage
  let .ok fd ← FreeSys.call (PolyOp.acquire (.socket .inet .stream false true)).toSys hNet
    | return stop s noImage
  let .ok _ ← FreeSys.call (PolyOp.setAttr (.sockConnect fd (.addr (.ipv4 ip t.port)))).toSys hNet
    | close fd
      let s := if s.options.debug then note s (Jp.Url.connectionLog t depth false) else s
      return stop s noImage
  let s := if s.options.debug then note s (Jp.Url.connectionLog t depth true) else s
  return { s with phase := .read fd (some (t,depth)) ByteArray.empty,
                  pending := s.pending.append [(fd,(Jp.Url.request t).toUTF8)] }

def receive (s : State) (fd : Fd) (remote : Option (Jp.Url.Target × Nat)) (data : ByteArray) : Action State := do
  let r ← FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys hIo
  match r with
  | .ok chunk =>
    if chunk.size > 0 then return { s with phase := .read fd remote (ByteArray.append data chunk) }
  | .err .EINTR => return { s with phase := .read fd remote data }
  | _ => pure ()
  if fd != 0 then close fd
  match remote with
  | none => return process s data
  | some (t,depth) =>
    let (log,redirect,body) := Jp.Url.parseResponse data depth t
    let s := if s.options.debug then note s log else s
    if let some u := redirect then
      if depth ≥ 20 then return stop s "Empty input file\n"
      let dest := Jp.Url.target u
      let s := if s.options.debug then note s s!"* Issue another request to this URL: '{u}'\n* Hostname {dest.host} was found in DNS cache\n" else s
      return { s with phase := .fetch dest (depth+1) }
    return process s body

def step (s : State) : Action (Sum State UInt32) := do
  match s.pending with
  | (fd,buf) :: rest =>
    let r : Ret Nat ← FreeSys.call (PolyOp.mutate (.stream fd buf none)).toSys hIo
    match r with
    | .ok n =>
      if n > 0 && n < buf.size then
        return .inl { s with pending := (fd,buf.extract n buf.size) :: rest }
    | .err .EINTR => return .inl s
    | _ => pure ()
    return .inl { s with pending := rest }
  | [] =>
    let phase := s.phase
    let s := { s with phase := .next }
    match phase with
    | .start => return .inl (← startup)
    | .next => return .inl (← nextFile s)
    | .fetch target depth => return .inl (← fetch s target depth)
    | .read fd remote data => return .inl (← receive s fd remote data)
    | .transfer fd child data => return .inl (← pull s fd child data)
    | .finish code =>
      if s.output != 1 then close s.output
      return .inr code

def app : PosixMachine CoreCaps State UInt32 := ⟨{},step⟩

end Jp.Main
