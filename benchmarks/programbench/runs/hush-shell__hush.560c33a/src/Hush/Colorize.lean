import LojitaCtx.Posix.Types
namespace Hush.Colorize

private def fg (n s : String) : String := "\x1b[38;5;" ++ n ++ "m" ++ s ++ "\x1b[39m"
private def red    := fg "1"
private def green  := fg "2"
private def yellow := fg "3"
private def blue   := fg "4"
private def bold (s : String) : String := "\x1b[1m" ++ s ++ "\x1b[m"

private def bar := "--------------------------------------------------"

private def nameStart (c : Char) : Bool :=
  c.isAlpha || c == '_' || c.toNat ≥ 128

private def namePart (c : Char) : Bool := nameStart c || c.isDigit

private def isName : List Char → Bool
  | c :: cs => nameStart c && cs.all namePart
  | [] => false

private def word (declType : Bool) (s : String) : String :=
  if (declType && s == "auto") ||
     ["let", "function", "if", "then", "else", "elseif", "elif", "end", "for", "in",
      "while", "do", "break", "continue", "return", "true", "false", "nil", "and",
      "or", "not"].contains s then blue s
  else green s

private def opChar (c : Char) : Bool := "+-*/%<>=!.?&|^~".contains c

-- The driver always consumes the head. A step may consume more characters
-- of lookahead (e.g. one identifier), but never re-scans its ANSI output.
private structure Piece (σ : Type) where
  extra : Nat
  text  : String
  next  : σ

private def scan {σ : Type} (step : σ → Char → List Char → Piece σ)
    (state : σ) (xs : List Char) (acc : String := "") : σ × String :=
  match xs with
  | [] => (state, acc)
  | c :: cs =>
    let p := step state c cs
    scan step p.next (cs.drop p.extra) (acc ++ p.text)
termination_by xs.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

-- Number of characters before the closing quote, not unescaping anything.
private def quoteLen (q : Char) : List Char → Nat → Nat × Bool
  | [], n => (n, false)
  | '\\' :: _ :: cs, n => quoteLen q cs (n + 2)
  | c :: cs, n => if c == q then (n, true) else quoteLen q cs (n + 1)

private def slot (digits : List Char) := green "#" ++ green (String.ofList digits)

-- Lexer arguments spell a substitution with double braces; the AST and
-- Program printers use single braces. Only the name/slot takes color.
private def expansion (dbl : Bool) (afterDollar : List Char) : Option (Nat × String) := do
  let (opn, cls) := if dbl then ("{{", "}}") else ("{", "}")
  if !opn.toList.isPrefixOf afterDollar then none else
    let body := afterDollar.drop opn.length
    let (len, value) ← match body with
      | '#' :: ds =>
        let digits := ds.takeWhile Char.isDigit
        if digits.isEmpty then none else some (1 + digits.length, slot digits)
      | c :: cs =>
        if nameStart c then
          let chars := c :: cs.takeWhile namePart
          some (chars.length, green (String.ofList chars))
        else none
      | [] => none
    if cls.toList.isPrefixOf (body.drop len) then
      some (opn.length + len + cls.length, "$" ++ opn ++ value ++ cls)
    else none

private def shellText (dbl : Bool) (xs : List Char) : String :=
  (scan (σ := Unit) (fun _ c cs =>
    match c, cs with
    | '\\', d :: _ => ⟨1, String.ofList [c, d], ()⟩
    | '$', _ =>
      match expansion dbl cs with
      | some (n, v) => ⟨n, v, ()⟩
      | none => ⟨0, "$", ()⟩
    | _, _ => ⟨0, String.singleton c, ()⟩) () xs).2

private def lexCode (s : String) : String :=
  let cs := s.toList
  match cs with
  | [] => s
  | c :: rest =>
    if c == '"' || c == '\'' then
      let (n, closed) := quoteLen c rest 0
      if closed && n + 1 == rest.length then
        String.singleton c ++ bold (String.ofList (rest.take n)) ++ String.singleton c
      else s
    else if isName cs then word false s
    else if s != "=" && cs.all opChar then yellow s
    else s

private def shellSigil (c : Char) : Bool := "@$&!".contains c

private def lexToken (depth : Nat) (s : String) : Nat × String :=
  let opens := match s.toList with
    | ['{'] => true
    | [c, '{'] => shellSigil c
    | _ => false
  if opens then (depth + 1, s)
  else if s == "}" then (depth - 1, s)
  else if depth == 0 then (depth, lexCode s)
  else if ["|", "?", ">", ">>", "<", "<<", "<>", ">&", "<&", "&>", "&>>",
           "&&", "||", "&"].contains s then (depth, yellow s)
  else (depth, shellText true s.toList)

private def lexRow (file line : String) (depth : Nat) : Nat × String := Id.run do
  unless line.startsWith (file ++ " (line ") do return (depth, line)
  let rest := (line.drop file.length).toString
  -- Split after the location, not at tabs/spaces inside the filename/token.
  match rest.splitOn "):\t" with
  | loc :: first :: more =>
    let (d, s) := lexToken depth (String.intercalate "):\t" (first :: more))
    return (d, green file ++ loc ++ "):\t" ++ s)
  | _ => return (depth, line)

private def nextDigit : List Char → Bool
  | c :: _ => c.isDigit
  | [] => false

-- Includes radix prefixes, fractional digits and signed exponents, but not
-- a following member access or an infix operator.
private def numLen (prev : Char) (xs : List Char) (n : Nat) : Nat :=
  match xs with
  | [] => n
  | c :: cs =>
    if c.isDigit || c.isAlpha || c == '_' || (nextDigit cs &&
       (c == '.' || ((prev == 'e' || prev == 'E') && (c == '-' || c == '+')))) then
      numLen c cs (n + 1)
    else n

private def treeStep (declType : Bool) (depth : Nat) (c : Char) (cs : List Char) : Piece Nat :=
  let atom := String.singleton c
  if c == '"' || c == '\'' then
    let (n, closed) := quoteLen c cs 0
    let body := cs.take n
    if !closed then ⟨n, atom ++ String.ofList body, depth⟩
    else
      let inside := if depth == 0 then bold (String.ofList body) else shellText false body
      ⟨n + 1, atom ++ inside ++ atom, depth⟩
  else if c == '{' then ⟨0, atom, depth + 1⟩
  else if c == '}' then ⟨0, atom, depth - 1⟩
  else if shellSigil c && cs.head? == some '{' then
    let ref := if c == '$' && depth != 0 then expansion false cs else none
    match ref with
    | some (n, v) => ⟨n, v, depth⟩
    | none => ⟨1, atom ++ "{", depth + 1⟩
  else if opChar c then
    let more := cs.takeWhile opChar
    let op := String.ofList (c :: more)
    -- Field access and assignment punctuation differ from lex tokens.
    -- Shell redirections (e.g. 1>"f") are printed as plain syntax here.
    let paint := if depth == 0 then op != "." && op != "="
                 else ["|", "?", "&&", "||", "&"].contains op
    ⟨more.length, if paint then yellow op else op, depth⟩
  else if depth != 0 then ⟨0, atom, depth⟩
  else if c == '#' && nextDigit cs then
    let digits := cs.takeWhile Char.isDigit
    ⟨digits.length, slot digits, depth⟩
  else if c.isDigit then
    let n := numLen c cs 0
    ⟨n, String.ofList (c :: cs.take n), depth⟩
  else if nameStart c then
    let more := cs.takeWhile namePart
    ⟨more.length, word declType (String.ofList (c :: more)), depth⟩
  else ⟨0, atom, depth⟩

private inductive Section where
  | outside
  | lex (depth : Nat)
  | tree (program : Bool) (depth : Nat)

private def dumpLine (file : String) (section_ : Section) (line : String) : Section × String :=
  if line == bar then
    let next := match section_ with | .outside => Section.lex 0 | _ => .outside
    (next, yellow line)
  else match section_ with
    | .outside => (.outside, line)
    | .lex depth =>
      if line == "AST for " ++ file then (.tree false 0, yellow "AST" ++ " for " ++ green file)
      else if line == "Program for " ++ file then
        (.tree true 0, yellow "Program" ++ " for " ++ green file)
      else
        let (d, s) := lexRow file line depth
        (.lex d, s)
    | .tree program depth =>
      let cs := line.toList
      let decl := program && "let #".toList.isPrefixOf (cs.dropWhile Char.isWhitespace)
      let (d, s) := scan (treeStep decl) depth cs
      (.tree program d, s)

-- Feed logical lines to either renderer while retaining the original LF or
-- CRLF, empty lines, and the distinction between a final newline and EOF.
private def mapLines {σ : Type} (step : σ → String → σ × String) (s : σ) (input : String) :
    String :=
  let line := fun st (raw : String) =>
    if raw.endsWith "\r" then
      let (st', rendered) := step st (raw.dropEnd 1).toString
      (st', rendered.push '\r')
    else step st raw
  match input.splitOn "\n" with
  | [] => ""
  | first :: more =>
    let init := line s first
    (more.foldl (fun (st, acc) raw =>
      let (st', rendered) := line st raw
      (st', (acc.push '\n') ++ rendered)) init).2

/-- Color framed debug sections; ordinary output outside their bars is left alone. -/
def out (file : String) (dump : String) : String := mapLines (dumpLine file) .outside dump

-- In diagnostics, quotes are prose punctuation. Only paint a name/token in
-- its syntactic role, not arbitrary quoted data (especially in panic text).
private def diagStep (_ : Unit) (c : Char) (cs : List Char) : Piece Unit := Id.run do
  unless nameStart c do return ⟨0, String.singleton c, ()⟩
  let more := cs.takeWhile namePart
  let w := String.ofList (c :: more)
  let named := ["variable", "identifier", "parameter", "function", "field", "symbol"].contains w
  let token := ["token", "expected", "found", "got"].contains w
  if named || token then
    if let ' ' :: '\'' :: body := cs.drop more.length then
      let (n, closed) := quoteLen '\'' body 0
      let raw := body.take n
      if closed && (token || isName raw) then
        let value := String.ofList raw
        let style := if token then lexCode value else green value
        return ⟨more.length + n + 3, w ++ " '" ++ style ++ "'", ()⟩
  return ⟨more.length, w, ()⟩

private def errLine (file line : String) : String := Id.run do
  let located := fun (s : String) (render : String → String) =>
    if s.startsWith (file ++ " (line ") then green file ++ render (s.drop file.length).toString
    else render s
  if line.startsWith "Error:" then
    let rest := (line.drop "Error:".length).toString
    let spaces := rest.toList.takeWhile (fun c => c == ' ' || c == '\t')
    let body := (rest.drop spaces.length).toString
    return red "Error" ++ ":" ++ String.ofList spaces ++ located body
      (fun s => (scan diagStep () s.toList).2)
  if line.startsWith "Panic in " then
    return red "Panic" ++ " in " ++ located (line.drop "Panic in ".length).toString id
  if line.startsWith "Panic:" then return red "Panic" ++ (line.drop "Panic".length).toString
  return line

/-- Color diagnostic labels, locations, and named offenders without changing line endings. -/
def err (file msg : String) : String := mapLines (fun _ s => ((), errLine file s)) () msg

end Hush.Colorize
