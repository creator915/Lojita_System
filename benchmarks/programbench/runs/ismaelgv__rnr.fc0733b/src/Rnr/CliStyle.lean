import Rnr.Util
namespace Rnr.CliStyle

open Rnr.Util

private def hdr (s : String) := "\x1b[1m\x1b[4m" ++ s ++ "\x1b[0m"
private def bold := ink true "1"

private def boldFlags (s : String) :=
  String.intercalate " " <| (s.splitOn " ").map fun w =>
    if w.startsWith "-" then
      if w.endsWith "," then bold (w.dropEnd 1).toString ++ "," else bold w
    else w

private def quoted (s : String) (first rest : String) :=
  String.intercalate "'" <| (s.splitOn "'").zipIdx.map fun (w, i) =>
    if i % 2 == 1 then ink true (if i == 1 then first else rest) w else w

private def commands := ["regex", "from-file", "to-ascii", "help"]

private def styleLine (isErr isConflict : Bool) (s : String) : String := Id.run do
  if s.startsWith "Usage: executable" then
    let lead := "Usage: executable"
    let t := (s.drop lead.length).toString
    let cmd := commands.find? fun w => t == " " ++ w || t.startsWith (" " ++ w ++ " ")
    let name := cmd.map (fun w => " " ++ w) |>.getD ""
    return hdr "Usage:" ++ " " ++ bold ("executable" ++ name) ++ boldFlags (t.drop name.length).toString
  if ["Options:", "Arguments:", "Commands:"].contains s then return hdr s
  if s.startsWith "error: " then
    let t := (s.drop 7).toString
    let next := if t.startsWith "invalid value" || t.startsWith "unexpected value" then "1" else "33"
    return "\x1b[1m\x1b[31merror:\x1b[0m " ++ quoted t "33" next
  if s.startsWith "  tip: " then
    let t := (s.drop 7).toString
    return "  " ++ ink true "32" "tip:" ++ " " ++ quoted t (if t.startsWith "to pass" then "33" else "32") (if t.startsWith "subcommand " then "33" else "32")
  if s.startsWith "  [possible values: " then
    let t := ((s.drop 20).dropEnd 1).toString
    return "  [possible values: " ++ String.intercalate ", " ((t.splitOn ", ").map (ink true "32")) ++ "]"
  if s == "For more information, try '--help'." then return quoted s "1" "1"
  if isErr && (s.startsWith "  <" || s.startsWith "  --") then return "  " ++ ink true (if isConflict then "33" else "32") (s.drop 2).toString
  if s.trimAsciiStart.toString.startsWith "-" then return boldFlags s
  if let some cmd := commands.find? fun w => s.startsWith ("  " ++ w ++ " ") then
    return "  " ++ bold cmd ++ (s.drop (cmd.length + 2)).toString
  return s

def apply (enabled : Bool) (s : String) : String :=
  if !enabled then s else String.intercalate "\n" ((s.splitOn "\n").map (styleLine (s.startsWith "error:") (s.contains "cannot be used with:\n")))

def enabled (tty : Bool) (env : List (String × String)) : Bool :=
  let val := fun k => (env.lookup k).getD ""
  (val "NO_COLOR").isEmpty && (
    (!(val "CLICOLOR_FORCE").isEmpty && val "CLICOLOR_FORCE" != "0") ||
    (tty && val "TERM" != "dumb" && val "CLICOLOR" != "0"))

end Rnr.CliStyle
