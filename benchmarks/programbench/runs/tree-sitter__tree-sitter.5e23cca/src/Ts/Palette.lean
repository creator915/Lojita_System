import Ts.Types
import Ts.Commands
namespace Ts.Palette
open Ts.Types Ts.Commands

def paint (n : String) (s : String) := "\x1b[" ++ n ++ "m" ++ s ++ "\x1b[0m"
def red := paint "1m\x1b[31"
def yellow := paint "1m\x1b[33"
def green := paint "32"
def bright := paint "1m\x1b[32"
def white := paint "37"

def flag (f : Flag) :=
  (if f.short == "" then "      " else "  " ++ green ("-" ++ f.short) ++ ", ") ++
  green ("--" ++ f.key) ++ if f.arg == "" then "" else if f.arg.startsWith "[" then
    white " [" ++ white "<DEBUG>" ++ white "]" else white " " ++ white f.arg

def usage (s : String) : String := Id.run do
  let ws := (s.splitOn " ").drop 2
  let cmd := ws.headD ""
  let known := commands.contains cmd
  let mut out := yellow "Usage:" ++ " " ++ green (if known then "executable " ++ cmd else "executable")
  let mut prev := ""
  for x in ws.drop (if known then 1 else 0) do
    let gap := if prev.startsWith "--" && x.startsWith "<" then white " " else " "
    out := out ++ gap ++ if x.startsWith "--" then green x else white x
    prev := x
  return out

def quoted (s : String) (col : Nat → String → String) : String :=
  String.intercalate "'" (((s.splitOn "'").zipIdx).map fun (a,i) => if i%2 == 1 then col i a else a)

def line (cmd : String) (err : Bool) (s : String) : String := Id.run do
  if s.startsWith "Usage:" then return usage s
  if ["Options:","Commands:","Arguments:"].contains s then return yellow s
  if err then
    if s.startsWith "error:" then
      return red "error:" ++ quoted (s.drop 6).toString (fun i => if i == 1 || s.contains "cannot be used" then red else green)
    if s.startsWith "  tip:" then
      return "  " ++ bright "tip:" ++ quoted (s.drop 6).toString (fun i => if i == 1 && s.contains "to pass" then red else bright)
    if s.startsWith "For more" then return quoted s (fun _ => green)
    if s.startsWith "  [possible values: " then
      return "  [possible values: " ++ String.intercalate ", " ((((s.drop 20).dropEnd 1).toString.splitOn ", ").map bright) ++ "]"
    if s.startsWith "  --" || s.startsWith "  <" then return "  " ++ bright (s.drop 2).toString
    return s
  for f in flags cmd do
    if s == f.label || s.startsWith (f.label ++ " ") then return flag f ++ (s.drop f.label.length).toString
  if !s.startsWith "  " then return s
  let a := ((s.drop 2).toString.splitOn " ").headD ""
  if commands.contains a || a.startsWith "[" || a.startsWith "<" then
    return "  " ++ (if commands.contains a then green a else white a) ++ (s.drop (a.length+2)).toString
  return s

def colorize (c : Ctx) (args : List String) (o : Out) : Out :=
  let force := c.getenv "CLICOLOR_FORCE" "0" != "0"
  let enabled := force || (c.tty && c.getenv "TERM" != "dumb" && c.getenv "CLICOLOR" "1" != "0")
  if !enabled || c.getenv "NO_COLOR" != "" then o else
  let a := args.headD ""
  let cmd := (aliases.lookup a).getD a
  let color := fun (s : String) =>
    String.intercalate "\n" ((s.splitOn "\n").map (line cmd (s.startsWith "error:")))
  {o with stdout := color o.stdout, stderr := color o.stderr}

end Ts.Palette
