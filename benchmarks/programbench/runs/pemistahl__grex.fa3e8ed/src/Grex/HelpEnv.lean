import Grex.Types
namespace Grex.HelpEnv

open Grex.Types

private def getEnv (env : List (String × String)) (key : String) : Option String :=
  (env.find? (fun p => p.1 == key)).map Prod.snd

private def pad (n : Nat) := String.ofList (List.replicate n ' ')

private def paint (code s : String) := code ++ s ++ "\x1b[0m"
private def bold := paint "\x1b[1m"
private def warning := paint "\x1b[33m"

private def heading (color : Bool) (s : String) :=
  if color then paint "\x1b[1m\x1b[4m" s else s

private def usageLine (color : Bool) (s : String) :=
  heading color "Usage:" ++ (s.drop 6).toString

private def showLabel (color : Bool) (s : String) : String :=
  if !color then s else
    String.intercalate " " ((s.splitOn " ").map fun t =>
      if !t.startsWith "-" then t
      else if t.endsWith "," then bold (t.dropEnd 1).toString ++ ","
      else bold t)

-- All characters in the help copy, including the copyright sign, occupy one column.
-- Break only at word boundaries; do not split a URL or hyphenated word to fit.
private def wrap (width : Nat) (s : String) : List String :=
  let (doneLines, lastLine) := (s.splitOn " ").foldl (init := (([] : List String), "")) fun (ls, line) w =>
    if w.isEmpty then (ls, line)
    else if line.isEmpty then (ls, w)
    else if line.length + 1 + w.length ≤ width then (ls, line ++ " " ++ w)
    else (line :: ls, w)
  (lastLine :: doneLines).reverse

private def renderRow (width col : Nat) (stack color : Bool) (label : String) (paragraphs : List String) :=
  let hang := if stack then 10 else col
  let indent := pad hang
  let nl := "\n" ++ indent
  let bodies := paragraphs.map (fun p => String.intercalate nl (wrap (width - hang) p))
  showLabel color label ++ (if stack then nl else pad (col - label.length)) ++
    String.intercalate (nl ++ nl) bodies

-- In the baseline short help, the first double space after the label separates
-- fields. Only continuations have a leading indent of ten columns or more.
private def shortRows (ls : List String) : List (String × String) :=
  let step := fun (rev : List (String × String)) (line : String) =>
    let t := line.trimAsciiStart.toString
    let lead := line.length - t.length
    if lead < 10 then
      match t.splitOn "  " with
      | l :: r => (pad lead ++ l, (String.intercalate "  " r).trimAsciiStart.toString) :: rev
      | [] => rev
    else
      match rev with
      | (l, d) :: rs => (l, if d.isEmpty then t else d ++ " " ++ t) :: rs
      | [] => []
  (ls.foldl step []).reverse

private def shortGroup (width : Nat) (color : Bool) (ls : List String) :=
  let rows := shortRows ls
  let col := rows.foldl (fun n p => max n (p.1.length + 2)) 0
  let stack := width >= col && 5 * col > 2 * width && rows.any (fun p => col + p.2.length > width)
  String.intercalate "\n" (rows.map fun (l, d) => renderRow width col stack color l [d])

private def longRow (width : Nat) (color : Bool) : List String → String
  | [] => ""
  | l :: body =>
    let paragraphs := (String.intercalate "\n" body).splitOn ("\n" ++ pad 10 ++ "\n")
    let unfill := fun (p : String) =>
      String.intercalate " " ((p.splitOn "\n").map fun t => t.trimAscii.toString)
    renderRow width 10 true color l (paragraphs.map unfill)

private def block (width : Nat) (longForm color : Bool) (b : String) : String :=
  match b.splitOn "\n" with
  | h :: ls =>
    if h.endsWith ":" then
      heading color h ++ "\n" ++
        (if longForm then longRow width color ls else shortGroup width color ls)
    else if longForm && h.startsWith "  " then longRow width color (h :: ls)
    else String.intercalate "\n" ((h :: ls).map fun t =>
      if t.startsWith "Usage:" then usageLine color t else if t.startsWith "grex 1.4.6" then t else String.intercalate "\n" (wrap width t))
  | [] => b

private def help (width : Nat) (color : Bool) (s : String) :=
  let longForm := s.contains ("\n" ++ pad 10 ++ "\n")
  let endNL := s.endsWith "\n"
  let core := if endNL then (s.dropEnd 1).toString else s
  String.intercalate "\n\n" ((core.splitOn "\n\n").map (block width longForm color)) ++
    (if endNL then "\n" else "")

private def yellowQuotes : List String → List String
  | a :: b :: bs => a :: warning b :: yellowQuotes bs
  | rest => rest

-- Split from the right: a value is user text and can itself contain "' for '",
-- quotes or newlines. The argument's canonical display name contains none.
private def valueMessage (intro msg : String) : String :=
  let sep := "' for '"
  match ((msg.drop intro.length).toString.splitOn sep).reverse with
  | finalPart :: prior@(_ :: _) =>
    match finalPart.splitOn "'" with
    | arg :: suffix => intro ++ warning (String.intercalate sep prior.reverse) ++ sep ++
      String.intercalate "'" (bold arg :: suffix)
    | [] => msg
  | _ => msg

private def message (msg : String) : String :=
  if msg.startsWith "invalid value '" then valueMessage "invalid value '" msg
  else if msg.startsWith "unexpected value '" then valueMessage "unexpected value '" msg
  else if msg.startsWith "the following required arguments were not provided:" then
    match msg.splitOn "\n" with
    | h :: ls =>
      let names := (ls.map (fun s => s.trimAscii.toString)).mergeSort
      String.intercalate "\n" (h :: names.map (fun name => "  " ++ paint "\x1b[32m" name))
    | [] => msg
  else String.intercalate "'" (yellowQuotes (msg.splitOn "'"))

private def tip := "\n\nFor more information, try '--help'.\n"

private def diagnostic (err : String) : String :=
  let core := ((err.dropEnd tip.length).drop 7).toString
  let (msg, usage) := match (core.splitOn "\n\n").reverse with
    | lastPart :: rest =>
      if lastPart == "Usage: grex [OPTIONS] {INPUT...|--file <FILE>}" then
        (String.intercalate "\n\n" rest.reverse, "\n\n" ++ usageLine true lastPart)
      else (core, "")
    | [] => (core, "")
  paint "\x1b[1m\x1b[31m" "error:" ++ " " ++ message msg ++ usage ++
    "\n\nFor more information, try '" ++ bold "--help" ++ "'.\n"

/-- Present a CLI request using the caller's environment; never perform any reads. -/
def adjust (env : List (String × String)) (r : Request) : Request :=
  match r with
  | .emit code out err =>
    let f := (getEnv env "CLICOLOR_FORCE").getD ""
    let color := !f.isEmpty && ((getEnv env "NO_COLOR").getD "").isEmpty
    let width := ((getEnv env "COLUMNS").bind String.toNat?).getD 100
    if code == 0 && (color || width != 100) && out.contains "\nInput:\n" && out.contains "--help" then
      -- A zero width denotes unconstrained layout. The copy itself bounds all lines.
      .emit code (help width color out) err
    else if code == 2 && color && err.startsWith "error: " && err.endsWith tip then
      .emit code out (diagnostic err)
    else r
  | _ => r

theorem adjust_inputs (env) (c : Config) (xs : List String) :
    adjust env (.inputs c xs) = .inputs c xs := rfl

theorem adjust_file (env) (c : Config) (name : String) :
    adjust env (.file c name) = .file c name := rfl

theorem adjust_empty_env (r : Request) : adjust [] r = r := by
  cases r <;> simp [adjust, getEnv]

theorem adjust_other_success (env) (out err : String) (h : out.contains "\nInput:\n" = false) :
    adjust env (.emit 0 out err) = .emit 0 out err := by
  simp [adjust, h]

end Grex.HelpEnv
