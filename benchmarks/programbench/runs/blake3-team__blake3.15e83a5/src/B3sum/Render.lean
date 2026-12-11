import LojitaCtx.Posix.Types
namespace B3sum.Render

private def bold := "\x1b[1m"
private def heading := "\x1b[1m\x1b[4m"
private def redBold := "\x1b[1m\x1b[31m"
private def yellow := "\x1b[33m"
private def green := "\x1b[32m"

private def paint (style s : String) : String := style ++ s ++ "\x1b[0m"

private def spaces (n : Nat) := String.ofList (List.replicate n ' ')

private def flag (s : String) : String :=
  if !s.startsWith "-" then s
  else if s.endsWith "," then paint bold (s.dropEnd 1).toString ++ ","
  else paint bold s

private def usage (ansi : Bool) (s : String) : String :=
  if !ansi || !s.startsWith "Usage: " then s else
  match ((s.drop 7).toString.splitOn " ") with
  | prog :: args =>
    paint heading "Usage:" ++ " " ++ " ".intercalate (paint bold prog :: args.map flag)
  | [] => s

-- Columns are measured on plain text. Even with zero space left, a word is
-- emitted intact; neither long words nor hyphenated options are split.
private def wrap (cols : Nat) (s : String) : List String :=
  match (s.splitOn " ").filter (· != "") with
  | [] => [""]
  | first :: rest =>
    let (last, doneRev) := rest.foldl (init := (first, ([] : List String))) fun (line, acc) w =>
      if line.length + 1 + w.length ≤ cols then (line ++ " " ++ w, acc)
      else (w, line :: acc)
    (last :: doneRev).reverse

private structure Row where
  label : String              -- Includes the short/long flag gutter, not the help column.
  inlineHelp : Bool
  paragraphs : List String    -- Soft line breaks from the reference width have been removed.
  blankAfter : Nat            -- Unindented blank lines between entries (and the final LF).

private def row? (line : String) (following : List String) : Option Row := do
  let bare := line.trimAsciiStart.toString
  guard (line.startsWith "  " &&
    (bare.startsWith "-" || bare.startsWith "[" || bare.startsWith "<"))
  let name :: rest := bare.splitOn "  " | none
  let inlineText := ("  ".intercalate rest).trimAsciiStart.toString
  let continued := following.takeWhile (· != "")
  let blanks := following.drop continued.length
  guard (blanks.all (· == ""))
  let body := continued.map (·.trimAsciiStart.toString)
  let body := if inlineText.isEmpty then body else inlineText :: body
  guard (!body.isEmpty)
  -- Inside a long entry a blank paragraph line has indentation. It is not
  -- an entry separator. Only consecutive nonblank prose lines should join.
  let paragraphs := (("\n".intercalate body).splitOn "\n\n").map (·.replace "\n" " ")
  return { label := spaces (line.length - bare.length) ++ name,
           inlineHelp := !inlineText.isEmpty, paragraphs, blankAfter := blanks.length }

private def section? (s : String) : Option (List Row) := do
  let (leading, groups) := (s.splitOn "\n").foldr (init := (([] : List String),
      ([] : List (String × List String)))) fun line (below, rows) =>
    if line.isEmpty || line.startsWith "          " then (line :: below, rows)
    else ([], (line, below) :: rows)
  guard (leading.isEmpty && !groups.isEmpty)
  groups.mapM fun (line, below) => row? line below

private def rowText (width col : Nat) (crowded ansi : Bool) (r : Row) : String :=
  let next := !r.inlineHelp || crowded
  let indent := if next then 10 else col
  let nl := "\n" ++ spaces indent
  let start := if next then nl else spaces (col - r.label.length)
  let label := if ansi then " ".intercalate ((r.label.splitOn " ").map flag) else r.label
  let ps := r.paragraphs.map fun p => nl.intercalate (wrap (width - indent) p)
  label ++ start ++ (nl ++ nl).intercalate ps ++ String.ofList (List.replicate r.blankAfter '\n')

private def renderSection (rows : List Row) (width : Nat) (ansi : Bool) : String :=
  let col := rows.foldl (fun n r => max n (r.label.length + 2)) 0
  -- Short help has one shared description column per section. Move below
  -- the label when that column consumes over 40% of the terminal and there
  -- is still room past it. At very small widths the inline column remains.
  let crowded := width ≥ col && 5 * col > 2 * width
  "\n".intercalate (rows.map (rowText width col crowded ansi))

private def help? (out : String) (width : Nat) (ansi : Bool) : Option String := do
  guard (out.startsWith "Usage: ")
  let [u, sections] := out.splitOn "\n\nArguments:\n" | none
  let [args, opts] := sections.splitOn "\n\nOptions:\n" | none
  let a ← section? args
  let o ← section? opts
  let title := fun s => if ansi then paint heading s else s
  return usage ansi u ++ "\n\n" ++ title "Arguments:" ++ "\n" ++ renderSection a width ansi ++
    "\n\n" ++ title "Options:" ++ "\n" ++ renderSection o width ansi

/-- Reflow the parser's plain help to the requested terminal width, then
style its syntax. Versions, digest output, and other stdout pass through. -/
def stdout (out : String) (width : Nat) (ansi : Bool) : String :=
  (help? out (min 100 width) ansi).getD out

private def splitFirst? (s sep : String) : Option (String × String) :=
  match s.splitOn sep with
  | a :: b :: rest => some (a, sep.intercalate (b :: rest))
  | _ => none

private def splitLast? (s sep : String) : Option (String × String) :=
  match (s.splitOn sep).reverse with
  | z :: y :: rest => some (sep.intercalate (y :: rest).reverse, z)
  | _ => none

-- A free-form value may itself contain apostrophes. For a single quoted
-- field it is the *outer* quotes that delimit the style span.
private def oneQuote (style s : String) : String := Id.run do
  let some (pre, rest) := splitFirst? s "'" | return s
  let some (val, post) := splitLast? rest "'" | return s
  return pre ++ "'" ++ paint style val ++ "'" ++ post

-- Lists of quoted clap argument names (not free-form input values).
private def nameQuotes (style s : String) : String :=
  let rec go : List String → List String
    | a :: b :: c :: cs => a :: paint style b :: go (c :: cs)
    | rest => rest
  "'".intercalate (go (s.splitOn "'"))

private def valueMessage (s : String) : String := Id.run do
  let some (pre, fields) := splitFirst? s "'" | return s
  let some (val, tail) := splitLast? fields "' for '" | return s
  let some (arg, reason) := splitFirst? tail "'" | return s
  return pre ++ "'" ++ paint yellow val ++ "' for '" ++ paint bold arg ++ "'" ++ reason

private def listMessage (style s : String) : String :=
  match s.splitOn "\n" with
  | line :: items =>
    let items := items.map fun item =>
      if item.startsWith "  " then "  " ++ paint style (item.drop 2).toString else item
    "\n".intercalate (nameQuotes yellow line :: items)
  | [] => s

private def message (s : String) : String :=
  if s.startsWith "invalid value '" || s.startsWith "unexpected value '" then valueMessage s
  else if s.startsWith "the following required arguments were not provided:" then listMessage green s
  else if s.startsWith "the argument '" then listMessage yellow s
  else if s.startsWith "unexpected argument '" || s.startsWith "a value is required for '" then
    oneQuote yellow s
  else s

private def tip (s : String) : String :=
  let content := if s.startsWith "to pass '" then
      match splitFirst? s " as a value, use " with
      | some (a, b) => oneQuote yellow a ++ " as a value, use " ++ oneQuote green b
      | none => s
    else nameQuotes green s
  "  " ++ paint green "tip:" ++ " " ++ content

private def footer := "For more information, try '--help'."

/-- Style clap diagnostics only. In particular an ordinary runtime error
isn't a clap diagnostic just because the text starts with `error:`. -/
def stderr (err : String) (ansi : Bool) : String := Id.run do
  if !ansi || !err.startsWith "error: " then return err
  let lf := if err.endsWith "\n" then "\n" else ""
  let ending := "\n\n" ++ footer ++ lf
  if !err.endsWith ending then return err
  let body := ((err.drop 7).dropEnd ending.length).toString
  let (beforeUsage, usagePart) := match splitLast? body "\n\nUsage: " with
    | some (m, u) => (m, "\n\n" ++ usage true ("Usage: " ++ u))
    | none => (body, "")
  let (m, tipPart) := match splitLast? beforeUsage "\n\n  tip: " with
    | some (m, t) => (m, "\n\n" ++ tip t)
    | none => (beforeUsage, "")
  return paint redBold "error:" ++ " " ++ message m ++ tipPart ++ usagePart ++
    "\n\n" ++ oneQuote bold footer ++ lf

end B3sum.Render
