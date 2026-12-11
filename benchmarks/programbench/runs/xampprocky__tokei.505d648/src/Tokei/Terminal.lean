import Tokei.Types
import Tokei.Catalog
import Tokei.Platform
namespace Tokei.Terminal
open Tokei.Platform Tokei.Types

def rep (n : Nat) (c : Char := ' ') : String := String.ofList (List.replicate n c)
def padded (s : String) (w : Nat) := s ++ rep (w - s.length)

def clip (s : String) (w : Nat) : String :=
  if s.length ≤ w then padded s w
  else (s.take (w-3)).toString ++ "..."

def bold (on : Bool) (s : String) : String := if on then "\x1b[1m" ++ s ++ "\x1b[0m" else s

def outputColor (ctx : Startup) :=
  (envGet ctx.env "CLICOLOR_FORCE").any (· != "0") ||
  (ctx.tty && (envGet ctx.env "NO_COLOR").isNone && envGet ctx.env "CLICOLOR" != some "0")

def languages (cols : Nat) (color : Bool) : String :=
  let w1 := min 42 (cols / 2 - 2)
  let w2 := if w1 == 42 then cols - 46 else w1
  let lr := bold color "┃"
  let line := bold color (rep (w1+w2+2) '━')
  let row := fun (head : Bool) (a b : String) =>
    let l := " " ++ clip a (w1-2) ++ " "
    let r := "    " ++ clip b (w2-5) ++ " "
    lr ++ (if head then bold color l ++ bold color r else l ++ r) ++ lr ++ "\n"
  let data := Tokei.Catalog.entries.map fun (name, exts) =>
    row false name (if exts.isEmpty then "<None>" else String.intercalate ", " exts)
  line ++ "\n" ++ row true "Language" "Extensions" ++
    lr ++ bold color (rep w1 '━') ++ bold color (rep w2 '━') ++ lr ++ "\n" ++
    String.join data ++ line ++ "\n\n"

def helpRows : List (String × String × String) := [
  ("  -c, --columns <columns>", "  \x1b[1m\x1b[96m-c\x1b[0m, \x1b[1m\x1b[96m--columns\x1b[0m\x1b[36m \x1b[0m\x1b[36m<columns>\x1b[0m", "Sets a strict column width of the output, only available for terminal output."),
  ("  -e, --exclude <exclude>", "  \x1b[1m\x1b[96m-e\x1b[0m, \x1b[1m\x1b[96m--exclude\x1b[0m\x1b[36m \x1b[0m\x1b[36m<exclude>\x1b[0m", "Ignore all files & directories matching the pattern."),
  ("  -f, --files", "  \x1b[1m\x1b[96m-f\x1b[0m, \x1b[1m\x1b[96m--files\x1b[0m", "Will print out statistics on individual files."),
  ("  -i, --input <file_input>", "  \x1b[1m\x1b[96m-i\x1b[0m, \x1b[1m\x1b[96m--input\x1b[0m\x1b[36m \x1b[0m\x1b[36m<file_input>\x1b[0m", "Gives statistics from a previous tokei run. Can be given a file path, or \"stdin\" to read from stdin."),
  ("      --hidden", "      \x1b[1m\x1b[96m--hidden\x1b[0m", "Count hidden files."),
  ("  -l, --languages", "  \x1b[1m\x1b[96m-l\x1b[0m, \x1b[1m\x1b[96m--languages\x1b[0m", "Prints out supported languages and their extensions."),
  ("      --no-ignore", "      \x1b[1m\x1b[96m--no-ignore\x1b[0m", "Don't respect ignore files (.gitignore, .ignore, etc.). This implies --no-ignore-parent, --no-ignore-dot, and --no-ignore-vcs."),
  ("      --no-ignore-parent", "      \x1b[1m\x1b[96m--no-ignore-parent\x1b[0m", "Don't respect ignore files (.gitignore, .ignore, etc.) in parent directories."),
  ("      --no-ignore-dot", "      \x1b[1m\x1b[96m--no-ignore-dot\x1b[0m", "Don't respect .ignore and .tokeignore files, including those in parent directories."),
  ("      --no-ignore-vcs", "      \x1b[1m\x1b[96m--no-ignore-vcs\x1b[0m", "Don't respect VCS ignore files (.gitignore, .hgignore, etc.) including those in parent directories."),
  ("  -o, --output <output>", "  \x1b[1m\x1b[96m-o\x1b[0m, \x1b[1m\x1b[96m--output\x1b[0m\x1b[36m \x1b[0m\x1b[36m<output>\x1b[0m", "Outputs Tokei in a specific format. Compile with additional features for more format support."),
  ("      --streaming <streaming>", "      \x1b[1m\x1b[96m--streaming\x1b[0m\x1b[36m \x1b[0m\x1b[36m<streaming>\x1b[0m", "prints the (language, path, lines, blanks, code, comments) records as simple lines or as Json for batch processing [possible values: simple, json]"),
  ("  -s, --sort <sort>", "  \x1b[1m\x1b[96m-s\x1b[0m, \x1b[1m\x1b[96m--sort\x1b[0m\x1b[36m \x1b[0m\x1b[36m<sort>\x1b[0m", "Sort languages based on column [possible values: files, lines, blanks, code, comments]"),
  ("  -r, --rsort <rsort>", "  \x1b[1m\x1b[96m-r\x1b[0m, \x1b[1m\x1b[96m--rsort\x1b[0m\x1b[36m \x1b[0m\x1b[36m<rsort>\x1b[0m", "Reverse sort languages based on column [possible values: files, lines, blanks, code, comments]"),
  ("  -t, --types <types>", "  \x1b[1m\x1b[96m-t\x1b[0m, \x1b[1m\x1b[96m--types\x1b[0m\x1b[36m \x1b[0m\x1b[36m<types>\x1b[0m", "Filters output by language type, separated by a comma. i.e. -t=Rust,Markdown"),
  ("  -C, --compact", "  \x1b[1m\x1b[96m-C\x1b[0m, \x1b[1m\x1b[96m--compact\x1b[0m", "Do not print statistics about embedded languages."),
  ("  -n, --num-format <num_format_style>", "  \x1b[1m\x1b[96m-n\x1b[0m, \x1b[1m\x1b[96m--num-format\x1b[0m\x1b[36m \x1b[0m\x1b[36m<num_format_style>\x1b[0m", "Format of printed numbers, i.e., plain (1234, default), commas (1,234), dots (1.234), or underscores (1_234). Cannot be used with --output. [possible values: commas, dots, plain, underscores]"),
  ("  -v, --verbose...", "  \x1b[1m\x1b[96m-v\x1b[0m, \x1b[1m\x1b[96m--verbose\x1b[0m\x1b[36m...\x1b[0m", "Set log output level:\n                        1: to show unknown file extensions,\n                        2: reserved for future debugging,\n                        3: enable file level trace. Not recommended on multiple files"),
  ("  -h, --help", "  \x1b[1m\x1b[96m-h\x1b[0m, \x1b[1m\x1b[96m--help\x1b[0m", "Print help"),
  ("  -V, --version", "  \x1b[1m\x1b[96m-V\x1b[0m, \x1b[1m\x1b[96m--version\x1b[0m", "Print version") ]

def wrapWords (width : Nat) (s : String) : List String := Id.run do
  let mut lines := []
  let mut cur := ""
  for w in s.splitOn " " do
    if w.isEmpty then continue
    if !cur.isEmpty && cur.length + 1 + w.length > width then
      lines := cur :: lines
      cur := w
    else if cur.isEmpty then cur := w else cur := cur ++ " " ++ w
  return (cur :: lines).reverse

def item (width col : Nat) (label labelPaint desc : String) : String := Id.run do
  let separate := width ≥ col && width * 2 < col*5
  let indent := if separate then 10 else col
  let lead := if separate then labelPaint ++ "\n" ++ rep indent
              else labelPaint ++ rep (col-label.length)
  let mut out := ""
  let mut first := true
  for ln in desc.splitOn "\n" do
    let blank := (ln.toList.takeWhile (· == ' ')).length
    for w in wrapWords (max 1 (width-indent-blank)) ln.trimAscii.toString do
      out := out ++ (if first then lead else rep indent) ++ rep blank ++ w ++ "\n"
      first := false
  return out

def help (width : Nat) (col : Bool) : String :=
  let paint := fun (s : String) => if col then "\x1b[1m\x1b[92m" ++ s ++ "\x1b[0m" else s
  let usage := if col then "\x1b[1m\x1b[96mexecutable\x1b[0m \x1b[36m[OPTIONS]\x1b[0m \x1b[36m[input]...\x1b[0m"
    else "executable [OPTIONS] [input]..."
  let arg := if col then "  \x1b[36m[input]...\x1b[0m" else "  [input]..."
  String.intercalate "\n" (wrapWords width "Count your code, quickly." ++
    wrapWords width "Support this project on GitHub Sponsors: https://github.com/sponsors/XAMPPRocky") ++
    "\n\n" ++ paint "Usage:" ++ " " ++ usage ++ "\n\n" ++ paint "Arguments:" ++ "\n" ++
    item width 14 "  [input]..." arg "The path(s) to the file or directory to be counted. (default current directory)" ++
    "\n" ++ paint "Options:" ++ "\n" ++ String.join (helpRows.map fun (l,c,d) => item width 39 l (if col then c else l) d)

private def ans (c s : String) := "\x1b[1m\x1b[" ++ c ++ "m" ++ s ++ "\x1b[0m"
private def argVal (s : String) := "\x1b[36m" ++ s ++ "\x1b[0m"

private def quotes : List String → List String → String
  | a :: b :: rest, style :: more => a ++ "'" ++ ans style b ++ "'" ++ quotes rest more
  | parts, _ => String.intercalate "'" parts

private def paintUsage (line : String) : String :=
  let words := ((line.drop 7).toString.splitOn " ").filter (!·.isEmpty)
  let text := words.foldl (fun (prev : String) x =>
    if x.startsWith "<" then prev ++ argVal " " ++ argVal x
    else prev ++ " " ++ (if x.startsWith "[" then argVal x else ans "96" x)) ""
  ans "92" "Usage:" ++ text

private def errLine (s : String) : String :=
  if s.startsWith "error: " then
    let rest := (s.drop 7).toString
    let styles := if rest.startsWith "invalid value " || rest.startsWith "unexpected value " then ["33","96"]
      else ["33","33"]
    ans "91" "error:" ++ " " ++ quotes (rest.splitOn "'") styles
  else if s.startsWith "  tip:" then
    let rest := (s.drop 6).toString
    let styles := if rest.startsWith " to pass" then ["33","96"] else ["96"]
    "  " ++ ans "96" "tip:" ++ quotes (rest.splitOn "'") styles
  else if s.startsWith "Usage: " then paintUsage s
  else if s.startsWith "  [possible values: " then
    let vals := (((s.drop 20).dropEnd 1).toString.splitOn ", ").map (ans "96")
    "  [possible values: " ++ String.intercalate ", " vals ++ "]"
  else if s.startsWith "For more information, try " then quotes (s.splitOn "'") ["96"]
  else if s.startsWith "  --" then "  " ++ ans "33" (s.drop 2).toString
  else s

def early (ctx : Startup) (r : Reply) : Reply :=
  let color := outputColor ctx
  let clapColor := (envGet ctx.env "CLICOLOR_FORCE").any (· != "0") ||
    (ctx.tty && !(envGet ctx.env "NO_COLOR").any (· != "") &&
     envGet ctx.env "TERM" != some "dumb" && envGet ctx.env "CLICOLOR" != some "0")
  if r.out.startsWith "Count your code, quickly." && (ctx.tty || clapColor) then
    { r with out := help (if ctx.tty then max 1 ctx.cols else 100) clapColor }
  else if r.out == Tokei.Catalog.listing && (ctx.tty || color) then
    { r with out := languages (if ctx.tty then ctx.cols else 74) color }
  else if clapColor && r.status == 2 then
    { r with err := String.intercalate "\n" ((r.err.splitOn "\n").map errLine) }
  else r

end Tokei.Terminal
