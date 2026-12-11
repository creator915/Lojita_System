import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import Nom.Files
import Nom.Terminfo
namespace Nom.Terminal
open LojitaCtx.Posix Nom.Files

structure Interface where
  cliOut : Bool := false
  cliErr : Bool := false
  appColor : Bool := false
  rowColor : Bool := false
  style : Nom.Terminfo.Style := {}
  term : String := ""

def terminal (fd : Fd) : Call Bool := do
  match ← FreeSys.call (PolyOp.getAttr (.isatty fd)).toSys hTty with
  | .ok v => return v
  | _ => return false

def environment : Call (List String × Interface) := do
  let r ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let en ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let env := match en with
    | .ok v => v.map fun (k,e) => (str k, str e)
    | _ => []
  let envVal := fun (key : String) => (env.lookup key).getD ""
  let term := envVal "TERM"
  let noColor := !(envVal "NO_COLOR").isEmpty
  let tt1 ← terminal 1
  let tt2 ← terminal 2
  let forced := envVal "CLICOLOR_FORCE" != "" && envVal "CLICOLOR_FORCE" != "0"
  let clap := fun tty => !noColor && (forced || (tty && term != "dumb" && envVal "CLICOLOR" != "0"))
  let ink ← if tt1 then Nom.Terminfo.style term (envVal "TERMINFO") (envVal "HOME") (envVal "TERMINFO_DIRS") else pure {}
  return ((match r with | .ok a => a.map str | _ => []),
    { cliOut := clap tt1, cliErr := clap tt2, appColor := tt2, style := ink, term,
      rowColor := forced || (tt1 && (env.lookup "NO_COLOR").isNone && envVal "CLICOLOR" != "0") })

def esc : String := String.singleton (Char.ofNat 27)
def ansi (style s : String) : String := esc ++ "[" ++ style ++ "m" ++ s ++ esc ++ "[0m"
def bold := ansi "1"
def heading (s : String) := esc ++ "[1m" ++ ansi "4" s

def shortWord (s : String) : String :=
  if s.startsWith "-" && s.endsWith "," then bold ((s.dropEnd 1).toString) ++ ","
  else if s.startsWith "-" then bold s else s

def helpLine (s : String) : String :=
  if s.startsWith "Usage: executable" then
    heading "Usage:" ++ " " ++ bold "executable" ++ " " ++
      String.intercalate " " (((s.splitOn " ").drop 2).map shortWord)
  else if s == "Arguments:" || s == "Options:" then heading s
  else if s.startsWith "  -" || s.startsWith "      --" then Id.run do
    let words := s.splitOn " "
    -- Only option names in the declaration column are emphasized.
    let (_, acc) := words.foldl (init := ((true, []) : Bool × List String)) fun (active, acc) w =>
      let isOpt := w.startsWith "-"
      (active && (isOpt || w.isEmpty), (if active && isOpt then shortWord w else w) :: acc)
    return String.intercalate " " acc.reverse
  else if s.startsWith "          - asc:" then s.replace "asc:" (bold "asc" ++ ":")
  else if s.startsWith "          - desc:" then s.replace "desc:" (bold "desc" ++ ":")
  else s

def mapLines (f : String → String) (s : String) := String.intercalate "\n" ((s.splitOn "\n").map f)

-- Color individual quoted clap arguments, not the prose or delimiters.
def paintQuotes (f : Nat → String → String) (s : String) : String := Id.run do
  let parts := (s.splitOn "'").zipIdx
  return String.intercalate "'" (parts.map fun (w,i) => if i % 2 == 1 then f (i / 2) w else w)

def clapLine (s : String) : String :=
  if s.startsWith "error:" then
    let rest := (s.drop 6).toString
    esc ++ "[1m" ++ ansi "31" "error:" ++ paintQuotes (fun j w =>
      if j == 0 then ansi "33" w else bold w) rest
  else if s.startsWith "  tip:" then
    "  " ++ ansi "32" "tip:" ++ paintQuotes (fun j w =>
      if s.startsWith "  tip: to pass" && j == 0 then ansi "33" w else ansi "32" w)
      ((s.drop 6).toString)
  else if s.startsWith "  [possible values:" then
    (s.replace "asc" (ansi "32" "asc")).replace "desc" (ansi "32" "desc")
  else if s.startsWith "  <" then "  " ++ ansi "32" ((s.drop 2).toString)
  else if s.startsWith "For more information," then paintQuotes (fun _ => bold) s
  else helpLine s

def appError (ui : Interface) (s : String) : String :=
  if !ui.appColor then s else
  let e := if s.startsWith "error:" then ansi "1;31" "error" ++ (s.drop 5).toString else s
  if !s.contains "\nusage: run " then e else
    ((((e.replace "'regex'" ("'" ++ ansi "36" "regex" ++ "'")).replace "'sort'" ("'" ++ ansi "36" "sort" ++ "'")).replace "'map'" ("'" ++ ansi "36" "map" ++ "'")).replace "'SOURCE'" ("'" ++ ansi "36" "SOURCE" ++ "'")).replace "\nusage: run '/workspace/executable --help'" ("\n" ++ ansi "1;33" "usage" ++ ": run '" ++ ansi "36" "/workspace/executable" ++ " " ++ ansi "36" "--help" ++ "'")

def cliMessage (ui : Interface) (code : UInt32) (out err : String) :=
  let stdout := if ui.cliOut then mapLines helpLine out else out
  let stderr := if code == 2 then (if ui.cliErr then mapLines clapLine err else err) else appError ui err
  printBoth stdout stderr code

end Nom.Terminal
