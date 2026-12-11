import Amber.Platform
import Amber.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Amber.CliPrint
open LojitaCtx.Posix Amber.Platform Amber.Types

private def paint (color text : String) := "\x1b[" ++ color ++ "m" ++ text ++ "\x1b[0m"

private def token (w : String) : String :=
  if w.startsWith "-" then
    if w.endsWith "," then paint "32" (w.dropEnd 1).toString ++ "," else paint "32" w
  else if w.startsWith "<" then paint "32" w
  else if w.endsWith "]" && (w.dropEnd 1).toString.toNat?.isSome then
    paint "32" (w.dropEnd 1).toString ++ "]"
  else w

def help (plain : String) : String := Id.run do
  if !plain.startsWith "ambr 0.6.0\n\nUSAGE:" then return plain
  let cols := (plain.splitOn "\n").map fun line =>
    if !line.startsWith "    " || line.startsWith "    executable " then line
    else String.intercalate " " ((line.splitOn " ").map token)
  let mut msg := (String.intercalate "\n" cols).replace "ambr 0.6.0\n" (paint "32" "ambr" ++ " 0.6.0\n")
  msg := msg.replace "\n\nUSAGE:" ("\n" ++ paint "33" "\nUSAGE:")
  for sec in ["FLAGS:","OPTIONS:","ARGS:"] do
    msg := msg.replace ("\n" ++ sec ++ "\n") ("\n" ++ paint "33" (sec ++ "\n"))
  return msg

private def errorLine (line : String) : String := Id.run do
  if line.startsWith "error:" then
    let after := (line.drop 6).toString
    let fields := after.splitOn "'"
    match fields with
    | hd :: arg :: rest =>
      return paint "1;31" "error:" ++ hd ++ "'" ++ paint "33" arg ++ "'" ++ String.intercalate "'" rest
    | _ => return paint "1;31" "error:" ++ after
  else if line.startsWith "    <" then return "    " ++ paint "1;31" (line.drop 4).toString
  else if line == "For more information try --help" then return "For more information try " ++ paint "32" "--help"
  return line

def emit (env : List (String × String)) (out err : String) : F Unit := do
  let styled := env.lookup "TERM" != some "dumb"
  if !out.isEmpty then
    let tty : Ret Bool ← FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys hTty
    say 1 (if styled && tty == .ok true then help out else out)
  if !err.isEmpty then
    let tty : Ret Bool ← FreeSys.call (PolyOp.getAttr (.isatty 2)).toSys hTty
    say 2 (if styled && tty == .ok true then String.intercalate "\n" ((err.splitOn "\n").map errorLine) else err)

end Amber.CliPrint
