import Zox.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Zox.Console
open Zox.Types LojitaCtx.Posix

private def esc (n : String) := "\x1b[" ++ n ++ "m"

private def style (k s : String) := (esc k) ++ s ++ (esc "0")
private def headStyle (s : String) := esc "1" ++ esc "4" ++ s ++ esc "0"

private def boldFlags (s : String) : String :=
  String.intercalate " " <| (s.splitOn " ").map fun t =>
    if !t.startsWith "-" then t
    else if t.endsWith "," then style "1" (t.dropEnd 1).toString ++ ","
    else style "1" t

private def usage (s name : String) (color : Bool) : String :=
  let words := (s.splitOn " ").drop 1
  let pre := words.takeWhile fun w => !(w.startsWith "[" || w.startsWith "<" || w.startsWith "-" || w == "")
  let exe := String.intercalate " " (name :: pre)
  let positions := String.intercalate " " (words.drop pre.length)
  let left := if color then style "1" exe else exe
  if positions.isEmpty then left else left ++ " " ++ (if color then boldFlags positions else positions)

private def colorQuotes (s : String) (a b : String) : String :=
  String.intercalate "'" <| (s.splitOn "'").zipIdx.map fun (t,i) =>
    if i % 2 == 1 then style (if i == 1 then a else b) t else t

private def renderLine (s prev name : String) (color errorMsg : Bool) : String :=
  if s.startsWith "Usage: executable" then
    (if color then headStyle "Usage:" else "Usage:") ++ " " ++ usage (s.drop 7).toString name color
  else if s.startsWith "  executable" && prev == "Usage:" then "  " ++ usage (s.drop 2).toString name color
  else if !color then s
  else if s.startsWith "error: " then
    let t := (s.drop 7).toString
    esc "1" ++ esc "31" ++ "error:" ++ esc "0" ++ " " ++
      colorQuotes t "33" (if t.startsWith "invalid value" || t.startsWith "unexpected value" then "1" else "33")
  else if s.startsWith "  tip: " then
    let t := (s.drop 7).toString
    "  " ++ style "32" "tip:" ++ " " ++ colorQuotes t (if t.startsWith "to pass '" then "33" else "32") "32"
  else if s.startsWith "For more information" then colorQuotes s "1" "1"
  else if errorMsg && s.startsWith "  [possible values: " then
    let vals := ((s.drop 20).dropEnd 1).toString
    "  [possible values: " ++ String.intercalate ", " ((vals.splitOn ", ").map (style "32")) ++ "]"
  else if errorMsg && s.startsWith "  " then "  " ++ style "32" (s.drop 2).toString
  else if s.startsWith "zoxide" && s.endsWith " 0.9.9" || s == "Environment variables:" then
    esc "1" ++ esc "4" ++ s ++ esc "22" ++ esc "24"
  else if ["Options:", "Commands:", "Usage:", "Arguments:"].contains s then headStyle s
  else if s.startsWith "  " then
    let lead := String.ofList (s.toList.takeWhile (· == ' '))
    let body := (s.drop lead.length).toString
    let (hd,tl) := (body.splitOn "  ").headD "" |> (fun b => (b, (body.drop b.length).toString))
    if body.startsWith "_ZO_" then lead ++ esc "1" ++ hd ++ esc "22" ++ tl
    else if body.startsWith "-" then lead ++ boldFlags hd ++ tl
    else if ["add","init","edit","import","query","remove"].contains hd then lead ++ style "1" hd ++ tl
    else s
  else s

private def render (s name : String) (color : Bool) : String :=
  if !s.contains "Usage:" && !s.startsWith "error: " then s else
    let errorMsg := s.startsWith "error: "
    let ls := s.splitOn "\n"
    String.intercalate "\n" <| (ls.zip ("" :: ls)).map fun (l,p) => renderLine l p name color errorMsg

private def colorOn (ctx : Context) (fd : Nat) : Sys Bool := do
  if ctx.var "NO_COLOR" != "" then return false
  if ctx.var "CLICOLOR_FORCE" != "" then return true
  if ctx.var "CLICOLOR" == "0" || ((lookup ctx.env "CLICOLOR").isNone && ctx.var "TERM" == "dumb") then return false
  let .ok tty ← FreeSys.call (PolyOp.getAttr (.isatty fd)).toSys hTty | return false
  return tty

def forCli (ctx : Context) (exe : String) (r : Reply) : Sys Reply := do
  if r.err.isEmpty && r.out.isEmpty then return r
  let color ← colorOn ctx (if r.err.isEmpty then 1 else 2)
  return {r with out := render r.out exe color, err := render r.err exe color}

end Zox.Console
