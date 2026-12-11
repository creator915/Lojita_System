import LojitaCtx.Oracle.PosixFunctor
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Pix.Types
import Pix.Cli
import Pix.Scale
import Pix.Render
import Pix.Inflate
import Pix.Png
import Pix.Bitmap
import Pix.Jpeg
import Pix.Tiff
import Pix.Webp
import Pix.Http
import Pix.Fetch
import Pix.Time
namespace Pix.Main
open Pix.Time LojitaCtx.Oracle Pix.Types LojitaCtx.Posix LojitaCtx.Io

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def bytes (s : String) : Bytes := s.toUTF8.data.toList
def string (b : Bytes) : String := (String.fromUTF8? b.toByteArray).getD ""

def decode (bs : ByteArray) : Except String Raster :=
  let magic := be32 bs 0
  if magic == 0x89504e47 && be32 bs 4 == 0x0d0a1a0a then Png.decode bs
  else if be16 bs 0 == 0xffd8 then Jpeg.decode bs
  else if magic == 0x47494638 && (be16 bs 4 == 0x3961 || be16 bs 4 == 0x3761) then Bitmap.gif bs
  else if be16 bs 0 == 0x424d && bs.size ≥ 10 && le32 bs 6 == 0 then Bitmap.bmp bs
  else if magic == 0x49492a00 || magic == 0x4d4d002a then Tiff.decodeWith Inflate.decode bs
  else if magic == 0x52494646 && be32 bs 8 == 0x57454250 && be32 bs 12 / 256 == 0x565038
    then Webp.decode bs
  else .error "image: unknown format"

def zonePath (env : List (Bytes × Bytes)) : String := Id.run do
  let some (_,v) := env.find? (fun p => p.1 == bytes "TZ") | return "/etc/localtime"
  let raw := string v
  let zone := if raw.startsWith ":" then (raw.drop 1).toString else raw
  if zone.isEmpty || zone == "UTC" || zone.contains ".." then return ""
  if zone.startsWith "/usr/share/zoneinfo/" then return zone
  return "/usr/share/zoneinfo/" ++ zone

def readZone (path : String) (len : Nat) : FreeSys CoreCaps (Option ByteArray) := do
  let .ok fd ← FreeSys.call (PolyOp.acquire (.openFile none (bytes path) {} 0)).toSys Fetch.hFs
    | return none
  let data ← FreeSys.call (PolyOp.observe (.stream fd len none)).toSys hIo
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  match data with
  | .ok bs => return some bs
  | _ => return none

def localTime : FreeSys CoreCaps String := do
  let .ok ns ← FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock | return timestamp 0
  let n : Nat := ns
  let sec := n / 1000000000
  let .ok env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv | return timestamp sec
  let path := zonePath env
  if path.isEmpty then return timestamp sec
  if let some bs ← readZone path 65536 then
    return timestamp (Int.ofNat sec + zoneOffset bs sec).toNat
  if path.startsWith "/usr/share/zoneinfo/" then
    if let some bs ← readZone "/usr/local/go/lib/time/zoneinfo.zip" 1048576 then
      let name := (path.drop "/usr/share/zoneinfo/".length).toString
      return timestamp (Int.ofNat sec + zipOffset bs name sec).toNat
  return timestamp sec

structure Output where
  code : UInt32
  stdout : String
  problem : String := ""

def failure (s : String) (code : UInt32 := 1) : Output := ⟨code, Cli.banner, s⟩

def prepare : FreeSys CoreCaps (Cli.Action × Option Winsize) := do
  let .ok args ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv | return (Cli.bad,none)
  let size ← FreeSys.call (PolyOp.getAttr (.ttyWinsize 1)).toSys hTty
  return (Cli.parse (args.map string), match size with | .ok s => some s | _ => none)

def run (a : Cli.Action) (term : Option Winsize) :=
  PosixMachine.doneOr <|
    match a with
    | .print c s => .inl (Output.mk c s "")
    | .fail c s => .inl (failure s c)
    | .render cfg path =>
      let win := term.getD {cols := 80, rows := 24}
      let c := { cfg with
        cols := if cfg.cols > 0 then cfg.cols else win.cols
        rows := if cfg.rows > 0 then cfg.rows+1 else win.rows - 1 }
      .inr <| (Fetch.load path).map fun data =>
        match (data.bind decode).bind (fun im => Render.render im c term.isSome) with
        | .ok s => ⟨0,s,""⟩
        | .error e => failure e

def report (o : Output) :=
  (writeAll hIo {fd := 1, remaining := bytes o.stdout}).bind fun _ =>
    PosixMachine.doneOr <|
      if o.problem.isEmpty then .inl o.code
      else .inr <| (PosixMachine.ofFree localTime).bind fun t =>
        let msg := "[PIXTERM ERROR] " ++ t ++ " " ++ o.problem ++ "\n"
        (writeAll hIo {fd := 2, remaining := bytes msg}).map fun _ => o.code

def app :=
  ((PosixMachine.ofFree prepare).bind fun (action,win) => run action win).bind report

end Pix.Main
