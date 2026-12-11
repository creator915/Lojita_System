import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import Art.Base
import Art.Cli
import Art.Gif
import Art.Decode
import Art.Render
import Art.Paint
import Art.Font
import Art.Stream
namespace Art.Main
open LojitaCtx.Posix Art.Base Art.Cli Art.Decode Art.Render Art.Stream

structure Job where
  opts : Options
  cols : Nat
  rows : Nat
  bits : Nat
  noColor : Bool

abbrev Reel := Array (String × Nat)

inductive State where
  | start
  | next (job : Job)
  | reading (job : Job) (name : String) (fd : Fd) (buf : ByteArray) (atUrl : String) (hops : Nat)
  | readFace (job : Job) (name : String) (frames : Frames) (isAnim : Bool) (fd : Fd) (buf : ByteArray)
  | playback (frames : Reel) (idx : Nat)
  | exit (code : UInt32)

def report (job : Job) (msg : String) : Action State := do
  put ("Error: " ++ msg ++ if job.opts.has "only-save" then "\n" else "\n\n")
  return .next job

def saveError (msg : String) : Action State := do
  put ("Error: can't save file: " ++ msg ++ "\n\n")
  return .exit 0

abbrev Face := Option Art.Paint.Typeface
def raster (o : Options) (face : Face) (g : Grid) := Art.Paint.paint g.w g.h g.cells o.background face
def display (job : Job) (g : Grid) : String :=
  g.text (if job.noColor then 0 else job.bits) (job.opts.has "color-bg") ++ "\n"

def still (job : Job) (face : Face) (path : String) (grid : Grid) : Action State := do
  let o := job.opts
  let name := stem path false
  let only := o.has "only-save"
  if let some err ← save o.png name "png" (fun _ => Art.Paint.encode (raster o face grid)) only then
    return ← saveError err
  if let some err ← save o.txt name "txt" (fun _ => grid.text.toUTF8) only then
    return ← saveError err
  if !only then put (display job grid)
  return .next job

def progress (s : String) (n : Nat) (skipFirst := false) : String := Id.run do
  let mut t := ""
  for i in [(if skipFirst then 1 else 0):n+1] do
    t := t ++ s ++ "... " ++ toString (i*100/n) ++ "%\r"
  return t ++ String.ofList (List.replicate (if s == "Saving gif" then 21 else 30) ' ') ++ "\r"

def animatedArt (job : Job) (face : Face) (path : String) (frames : Frames) (w h : Nat) : Action State := do
  let o := job.opts
  let grids := frames.map fun (im,d) => (convert o im w h,d)
  put (progress "Generating ascii art" frames.length true)
  if o.gif != "" then
    if let some err ← checkDir (destination o.gif) "gif" then return ← saveError err
    put (progress "Saving gif" frames.length)
    let original := (frames.headD (default,0)).1
    let (outW,outH) := if w > 2*h then (original.h*w/(2*h),original.h)
                       else (original.w,original.w*2*h/w)
    if outW+10 > 65535 || outH+10 > 65535 || (outW+10)*(outH+10) > 16777216 then
      return ← saveError "invalid GIF dimensions"
    let data := fun _ : Unit => Art.Gif.encode (grids.map fun (g,d) =>
      (resize (raster o face g) (outW+10) (outH+10),d))
    if let some err ← save o.gif (stem path true) "gif" data true then return ← saveError err
  if o.has "only-save" then return .next job
  let esc := if job.cols > 0 then "\x1b[H\x1b[2J\x1b[3J" else ""
  let showFrames := grids.map fun (g,d) => (esc ++ display job g,d)
  return .playback showFrames.toArray 0

def render (job : Job) (name : String) (frames : Frames) (isAnim : Bool) (face : Face) : Action State := do
  let o := job.opts
  if isAnim then put "Generating ascii art... 0%\r"
  let (im,_) := frames.headD (default,0)
  let (w,h) := dimensions o im job.cols job.rows
  if w == 0 || h == 0 then
    put "panic: runtime error: index out of range [0] with length 0\n" 2
    return .exit 2
  let rasterize := if isAnim then o.gif != "" else o.png != ""
  let samples := if o.has "braille" then 8 else 1
  if w*h*samples > 16777216 || w*im.h > 67108864 || (rasterize && w*h > 100000) then
    return ← report job "invalid values for dimensions"
  if job.bits == 0 && o.colored then
    let msg := "your terminal supports neither 24-bit nor 8-bit colors. Other coloring options aren't available"
    if isAnim then
      put ("Error: " ++ msg ++ "\n")
      return .next job
    return ← report job msg
  if isAnim then return ← animatedArt job face name frames w h
  return ← still job face name (convert o im w h)

def process (job : Job) (name : String) (data : ByteArray) : Action State := do
  let o := job.opts
  if url name then put "                          \r"
  let raw := if url name then httpBody data else data
  match decode name raw with
  | .error err =>
    let label := if name == "-" then "piped input" else name
    return ← report job ("can't decode " ++ label ++ ": " ++ err)
  | .ok frames =>
    let anim := animated name raw
    if o.font == "" then return ← render job name frames anim none
    match ← openRead o.font with
    | .error e => report job ("unable to open font file: " ++ e)
    | .ok fd => return .readFace job name frames anim fd ByteArray.empty

def init : Action State := do
  let .ok argv ← FreeSys.call (PolyOp.getAttr .args).toSys env | return .exit 1
  match parse ((argv : List Bytes).map stringOf) with
  | .error err =>
    put ("Error: " ++ err ++ "\n" ++ usage ++ "\n") 2
    put (err ++ "\n")
    return .exit 1
  | .ok o =>
    if let some s := validate o then
      put s
      return .exit 0
    let environment ← FreeSys.call (PolyOp.getAttr .environ).toSys env
    let vars : List (Bytes × Bytes) := match environment with
      | .ok vs => vs
      | _ => []
    let get := fun k => stringOf ((vars.lookup (bytes k)).getD [])
    let bits := if o.colored then depth (get "COLORTERM") (get "TERM") else 0
    let terminal ← FreeSys.call (PolyOp.getAttr (.ttyWinsize 1)).toSys tty
    let win : Winsize := match terminal with
      | .ok w => w
      | _ => ⟨0,0⟩
    return .next ⟨o,win.cols,win.rows,bits,get "NO_COLOR" != ""⟩

def pause (ns : Nat) : Action Unit := do
  let _ ← FreeSys.call (PolyOp.await (.sleep ns)).toSys (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  return ()

def advance : State → Action State
  | .start => init
  | .next job => do
    let name :: rest := job.opts.paths | return .exit 0
    let next := {job with opts := {job.opts with paths := rest}}
    match ← openInput name with
    | .error e => report next e
    | .ok fd => return .reading next name fd ByteArray.empty name 0
  | .reading job name fd buf here hops => do
    let mut data := buf
    match ← FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys io with
    | .err .EINTR => return .reading job name fd buf here hops
    | .ok b =>
      let chunk : ByteArray := b
      if chunk.size != 0 then
        data := buf ++ chunk
        if !url name || !httpDone data then return .reading job name fd data here hops
    | _ => pure ()
    if name != "-" then close fd
    if url name then
      if let some dest := redirect data here then
        if hops >= 9 then return ← report job ("can't fetch content: Get " ++ quote dest ++ ": stopped after 10 redirects")
        match ← fetch dest here with
        | .error msg => return ← report job msg
        | .ok f => return .reading job name f ByteArray.empty dest (hops+1)
    process job name data
  | .readFace job name frames anim fd buf => do
    let reply ← FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys io
    match reply with
    | .err .EINTR => return .readFace job name frames anim fd buf
    | .ok bytes' =>
      let chunk : ByteArray := bytes'
      if chunk.size != 0 && buf.size < 67108864 then
        return .readFace job name frames anim fd (buf ++ chunk)
    | .err e =>
      close fd
      return ← report job ("unable to open font file: read " ++ job.opts.font ++ ": " ++ errorName e)
    | _ => pure ()
    close fd
    match Art.Font.read buf with
    | .error e => report job ("unable to parse font file: " ++ e)
    | .ok face => render job name frames anim (some face)
  | .playback frames idx => do
    let some (s,d) := frames[idx]? | return .exit 0
    let sent ← writeRest 1 s.toUTF8 (s.utf8ByteSize+8)
    if !sent then return .exit 1
    pause (max 1 d * 10000000)
    return .playback frames ((idx+1)%frames.size)
  | .exit code => pure (.exit code)

def app : PosixMachine CoreCaps State UInt32 :=
  ⟨.start, fun s => do
    match ← advance s with
    | .exit code => return .inr code
    | s' => return .inl s'⟩

end Art.Main
