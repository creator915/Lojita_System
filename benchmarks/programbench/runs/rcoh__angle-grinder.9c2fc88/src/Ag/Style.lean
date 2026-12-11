import Ag.Options
import Ag.System
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Oracle.PosixFunctor
namespace Ag.Style
open Ag.Options Ag.System LojitaCtx.Posix LojitaCtx.Oracle

private def paint (code body : String) := "\x1b[" ++ code ++ "m" ++ body ++ "\x1b[0m"
private def title := paint "1m\x1b[4"
private def bold := paint "1"
private def flag (s : String) :=
  if !s.startsWith "-" then s
  else if s.endsWith "," then bold ((s.dropEnd 1).toString) ++ ","
  else bold s

private def quotes (codes : List String) (s : String) : String :=
  let parts := s.splitOn "'"
  String.intercalate "'" (parts.zipIdx.map fun (p,i) =>
    if i % 2 == 1 then (codes[i/2]?).elim p (fun c => paint c p) else p)

private def padL (s : String) := (s.takeWhile (· == ' ')).toString

def optionLine (s : String) : String := Id.run do
  if s.startsWith "Usage: " then
    let words := ((s.drop 7).toString.splitOn " ").map fun w => if w == "executable" then bold w else flag w
    return title "Usage:" ++ " " ++ String.intercalate " " words
  if s == "Arguments:" || s == "Options:" then return title s
  if s.startsWith "error: " then
    return paint "1m\x1b[31" "error:" ++ " " ++ quotes ["33","1"] (s.drop 7).toString
  if s.startsWith "  tip: " then
    let msg := (s.drop 7).toString
    return "  " ++ paint "32" "tip:" ++ " " ++ quotes (if msg.startsWith "to pass" then ["33","32"] else ["32"]) msg
  if s.startsWith "For more information," then return quotes ["1"] s
  let spaces := padL s
  let rest := (s.drop spaces.length).toString
  if (spaces.length == 2 || spaces.length == 6) && rest.startsWith "-" then
    let cols := rest.splitOn "  "
    return spaces ++ String.intercalate "  " (String.intercalate " " (((cols.headD "").splitOn " ").map flag) :: cols.tail!)
  return s

private def red := paint "1;38;5;9"
private def blue := paint "1;38;5;12"
private def cyan := paint "1;38;5;14"

def queryLine (s : String) : String := Id.run do
  if s.startsWith "error: " then return red "error" ++ ": " ++ bold (s.drop 7).toString
  let spaces := padL s
  let rest := (s.drop spaces.length).toString
  if rest.startsWith "= help: " then return spaces ++ blue "=" ++ " " ++ cyan "help" ++ ": " ++ (rest.drop 8).toString
  let num := (rest.takeWhile Char.isDigit).toString
  if !num.isEmpty && (rest.drop num.length).toString.startsWith " |" then
    return blue (spaces ++ num ++ " |") ++ (rest.drop (num.length+2)).toString
  if rest.startsWith "|" && !spaces.isEmpty then
    let body := (rest.drop 1).toString
    let g := blue (spaces ++ "|")
    if body.isEmpty then return g
    let leading := padL body
    let mark := ((body.drop leading.length).toString.takeWhile (· == '^')).toString
    if mark.isEmpty && leading.length < body.length then
      return g ++ red (leading.dropEnd 1).toString ++ " " ++ red (body.drop leading.length).toString
    let rem := (body.drop (leading.length + mark.length)).toString
    return g ++ red (leading ++ mark) ++ (if rem.isEmpty then "" else " " ++ red (rem.drop 1).toString)
  return s

private def colors (fd : Fd) (clap : Bool) : FreeSys CoreCaps Bool := do
  let r ← FreeSys.call (PolyOp.getAttr (.isatty fd)).toSys hTty
  let tty := match r with | .ok yes => yes | _ => false
  if !clap && !tty then return false
  let env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let get (k : String) := match env with | .ok xs => (xs.lookup (bytes k)).map lossy | _ => none
  if !clap then return (get "NO_COLOR").isNone
  if (get "NO_COLOR").any (· != "") then return false
  if (get "CLICOLOR_FORCE").any (fun v => !v.isEmpty && v != "0") then return true
  return tty && get "TERM" != some "dumb" && get "CLICOLOR" != some "0"

def cli (r : Reply) : FreeSys CoreCaps Reply := do
  if r.code == 0 && !r.out.startsWith "Usage: " then return r
  if !(← colors (if r.err.isEmpty then 1 else 2) true) then return r
  let render (s : String) := String.intercalate "\n" ((s.splitOn "\n").map optionLine)
  return {r with out := render r.out, err := render r.err}

def diagnostics (s : String) : FreeSys CoreCaps String := do
  if !s.contains "error: " then return s
  if ← colors 2 false then return String.intercalate "\n" ((s.splitOn "\n").map queryLine)
  return s

end Ag.Style
