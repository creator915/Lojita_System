import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import Tokei.Types
import Tokei.Platform
namespace Tokei.Diagnostics
open LojitaCtx.Posix Tokei.Platform

def pad2 (n : Nat) : String := (if n < 10 then "0" else "") ++ toString n

def isoTime (seconds : Nat) : String :=
  let z := seconds / 86400 + 719468
  let era := z / 146097
  let doe := z % 146097
  let yoe := (doe - doe/1460 + doe/36524 - doe/146096) / 365
  let doy := doe - (365*yoe + yoe/4 - yoe/100)
  let mp := (5*doy+2)/153
  let d := doy - (153*mp+2)/5 + 1
  let m := if mp < 10 then mp+3 else mp-9
  let y := yoe + era*400 + (if m ≤ 2 then 1 else 0)
  toString y ++ "-" ++ pad2 m ++ "-" ++ pad2 d ++ "T" ++ pad2 ((seconds/3600)%24) ++
    ":" ++ pad2 ((seconds/60)%60) ++ ":" ++ pad2 (seconds%60) ++ "Z"

def colorEnabled (ctx : Startup) : Bool :=
  (envGet ctx.env "CLICOLOR_FORCE").any (· != "0") ||
  (ctx.tty && !(envGet ctx.env "NO_COLOR").any (· != "") &&
    envGet ctx.env "TERM" != some "dumb" && envGet ctx.env "CLICOLOR" != some "0")

def format (now s : String) (color : Bool) : String :=
  if !color then "[" ++ now ++ " " ++ s ++ "\n" else
  let level := (s.take 5).toString
  let tint := match level with
    | "DEBUG" => "\x1b[34m" | "TRACE" => "\x1b[36m" | "WARN " => "\x1b[33m"
    | "ERROR" => "\x1b[1m\x1b[31m" | _ => "\x1b[32m"
  let parts := (s.drop 5).toString.splitOn "]"
  "\x1b[90m[\x1b[0m" ++ now ++ " " ++ tint ++ level ++ "\x1b[0m" ++ parts.headD "" ++
    "\x1b[90m]\x1b[0m" ++ String.intercalate "]" (parts.drop 1) ++ "\n"

def send (ba : ByteArray) (start : Nat) : Nat → Call Unit
  | 0 => pure ()
  | k+1 => do
    if start >= ba.size then return ()
    let n := min (ba.size-start) 65536
    let r : Ret Nat ← FreeSys.call (PolyOp.mutate (.stream 2 (ba.extract start (start+n)) none)).toSys hIo
    match r with
    | .ok w => if w == 0 then pure () else send ba (start+w) k
    | .err .EINTR => send ba start k
    | _ => pure ()

def emit (s : String) (color : Bool) : Call Unit := do
  let now : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock
  let when := match now with | .ok ns => isoTime (ns/1000000000) | _ => "1970-01-01T00:00:00Z"
  let data := (format when s color).toUTF8
  send data 0 (data.size+1)

end Tokei.Diagnostics
