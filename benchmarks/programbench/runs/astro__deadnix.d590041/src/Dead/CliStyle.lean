import Dead.Types
namespace Dead.CliStyle

private def paint (s t : String) : String := "\x1b[" ++ s ++ "m" ++ t ++ "\x1b[0m"
private def bold (s : String) := paint "1" s
private def title (s : String) := "\x1b[1m" ++ paint "4" s

private def word (s : String) : String :=
  if s.startsWith "-" then
    if s.endsWith "," then bold (s.dropEnd 1).toString ++ "," else bold s
  else if s == "executable" then bold s else s

private def quoted (s : String) (color1 color2 : String) : String :=
  "'".intercalate ((s.splitOn "'").zipIdx.map fun (c,i) =>
    if i % 2 == 1 then paint (if i == 1 then color1 else color2) c else c)

def line (s : String) : String :=
  if s == "Arguments:" || s == "Options:" then title s
  else if s.startsWith "Usage: " then title "Usage:" ++ " " ++
    " ".intercalate (((s.drop 7).toString.splitOn " ").map word)
  else if s.startsWith "  -" || s.startsWith "      --" then " ".intercalate ((s.splitOn " ").map word)
  else if s.startsWith "error:" then
    let rest := (s.drop 6).toString
    "\x1b[1m" ++ paint "31" "error:" ++ quoted rest "33" "1"
  else if s.startsWith "  tip:" then
    let rest := (s.drop 6).toString
    "  " ++ paint "32" "tip:" ++ quoted rest (if rest.startsWith " to pass" then "33" else "32") "32"
  else if s.startsWith "For more information" then quoted s "1" "1"
  else if s == "  [possible values: human-readable, json]" then
    "  [possible values: " ++ paint "32" "human-readable" ++ ", " ++ paint "32" "json" ++ "]"
  else s

def styled (s : String) : String := "\n".intercalate ((s.splitOn "\n").map line)
end Dead.CliStyle
