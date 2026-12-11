import Fetch.Types
namespace Fetch.Cli
open Fetch.Types

-- The value placeholders double as the usage/error rendering schema.
structure Arg where
  name : String
  short : String := ""
  param : String := ""
  choices : List String := []

def grammar : List Arg := [
  {name := "disabled-fields", short := "d", param := "<FIELD>...", choices := fields},
  {name := "no-title"},
  {name := "number-of-authors", param := "<NUM>"},
  {name := "number-of-languages", param := "<NUM>"},
  {name := "number-of-file-churns", param := "<NUM>"},
  {name := "churn-pool-size", param := "<NUM>"},
  {name := "exclude", short := "e", param := "<EXCLUDE>..."},
  {name := "no-bots", param := "[=<REGEX>]"},
  {name := "no-merges"},
  {name := "email", short := "E"},
  {name := "http-url"},
  {name := "hide-token"},
  {name := "include-hidden"},
  {name := "type", short := "T", param := "<TYPE>...",
   choices := ["programming", "markup", "prose", "data"]},
  {name := "text-colors", short := "t", param := "<X>..."},
  {name := "iso-time", short := "z"},
  {name := "number-separator", param := "<SEPARATOR>",
   choices := ["plain", "comma", "space", "underscore"]},
  {name := "no-bold"},
  {name := "ascii-input", param := "<STRING>"},
  {name := "ascii-colors", short := "c", param := "<X>..."},
  {name := "ascii-language", short := "a", param := "<LANGUAGE>", choices := langKeys},
  {name := "true-color", param := "<WHEN>", choices := ["auto", "never", "always"]},
  {name := "image", short := "i", param := "<IMAGE>"},
  {name := "image-protocol", param := "<PROTOCOL>", choices := ["kitty", "sixel", "iterm"]},
  {name := "color-resolution", param := "<VALUE>", choices := ["16", "32", "64", "128", "256"]},
  {name := "no-color-palette"},
  {name := "no-art"},
  {name := "nerd-fonts"},
  {name := "output", short := "o", param := "<FORMAT>", choices := ["json", "yaml"]},
  {name := "generate", param := "<SHELL>", choices := ["bash","elvish","fish","powershell","zsh"]},
  {name := "languages", short := "l"},
  {name := "package-managers", short := "p"},
  {name := "help", short := "h"},
  {name := "version", short := "V"}]

def Arg.label (a : Arg) : String :=
  "--" ++ a.name ++ (if a.param.startsWith "<" then " " else "") ++ a.param

def Arg.possible (a : Arg) : String :=
  if a.choices.isEmpty then "" else
  "\n  [possible values: " ++ String.intercalate ", " a.choices ++ "]"

def Arg.many (a : Arg) := a.param.endsWith "..."

-- Jaro matching, scored with integer arithmetic. Keep each character
-- occurrence in the candidate available for at most one match.
def similarity (x y : String) : Nat := Id.run do
  let xs := x.toList
  let ys := y.toList
  let a := xs.length
  let b := ys.length
  let radius := max a b / 2 - 1
  let mut hits := []
  let mut taken := Array.replicate b false
  for (c,i) in xs.zipIdx do
    for (d,j) in ys.zipIdx do
      if i <= j + radius && j <= i + radius && c == d && !taken[j]! then
        hits := c :: hits
        taken := taken.set! j true
        break
  let mut right := []
  for (d,j) in ys.zipIdx do
    if taken[j]! then right := d :: right
  let m := hits.length
  let t := ((hits.zip right).filter fun p => p.1 != p.2).length / 2
  return (m*m*(a+b) + (m-t)*a*b) * 1000000 / (3*a*b*m)

def suggestions (s : String) (choices : List String) : List String :=
  let scores := choices.map fun v => (v, similarity s v)
  ((scores.filter (·.2 > 700000)).mergeSort (fun x y => x.2 >= y.2)).map Prod.fst

def valueHint (s : String) (choices : List String) : String :=
  match suggestions s choices with
  | [] => ""
  | v::_ => "\n\n  tip: a similar value exists: '" ++ v ++ "'"

abbrev Result := Except (UInt32 × String)

def failArg {α : Type} (msg : String) : Result α :=
  .error (2, "error: " ++ msg ++ "\n\nFor more information, try '--help'.\n")

def usage (seen : List String) : String :=
  let labels := seen.filterMap fun n => (grammar.find? (·.name == n)).map Arg.label
  "\n\nUsage: executable " ++
    (if seen.contains "input" then String.intercalate " " (labels ++ ["<INPUT>"]) else
      (if labels.isEmpty then "[OPTIONS]" else String.intercalate " " labels) ++ " [INPUT]")

def unexpected {α : Type} (seen : List String) (s : String) : Result α :=
  let msg := "unexpected argument '" ++ s ++ "' found"
  let near := if s.startsWith "--" then
      (suggestions (s.drop 2).toString (grammar.map Arg.name)).head? else none
  match near with
  | some n =>
    failArg (msg ++ "\n\n  tip: a similar argument exists: '--" ++ n ++ "'" ++
      usage (if seen.contains n then seen else seen ++ [n]))
  | none =>
    let tip := if s.startsWith "-" && s != "-" then
      "\n\n  tip: to pass '" ++ s ++ "' as a value, use '-- " ++ s ++ "'" else ""
    failArg (msg ++ tip ++ usage seen)

def invalid {α : Type} (a : Arg) (v reason : String) : Result α :=
  failArg ("invalid value '" ++ v ++ "' for '" ++ a.label ++ "'" ++
    if reason.isEmpty then a.possible ++ valueHint v a.choices else ": " ++ reason)

def number (a : Arg) (v : String) : Result Nat := do
  let s := if v.startsWith "+" then (v.drop 1).toString else v
  let some n := s.toNat? | invalid a v (if v.isEmpty then "cannot parse integer from empty string"
                                          else "invalid digit found in string")
  if n > 18446744073709551615 then invalid a v "number too large to fit in target type"
  else if a.param == "<X>..." && n >= 16 then invalid a v (toString n ++ " is not in 0..16")
  else return n

-- Validate common regex syntax for the optional custom bot pattern. No
-- pattern matching against authors is done by the command-line parser.
def patternError (a : Arg) (v : String) (pos : Nat) (msg : String)
    (width : Nat := 1) : Result Unit :=
  invalid a v ("regex parse error:\n    " ++ v ++ "\n    " ++
    String.ofList (List.replicate pos ' ') ++ String.ofList (List.replicate width '^') ++
    "\nerror: " ++ msg)

def checkCount (a : Arg) (v : String) (i : Nat) (remainder : List Char) : Result Unit := do
  let original := remainder.length
  let mut rest := remainder.dropWhile Char.isWhitespace
  let mut lower := 0
  for j in [:2] do
    let start := i + 1 + original - rest.length
    if rest.isEmpty then return ← patternError a v i "unclosed counted repetition" (start-i)
    if j == 1 && rest.head? == some '}' then return
    let ds := rest.takeWhile Char.isDigit
    let some n := (String.ofList ds).toNat? |
      return ← patternError a v start "repetition quantifier expects a valid decimal"
    if n > 4294967295 then return ← patternError a v start "decimal literal invalid" ds.length
    rest := (rest.drop ds.length).dropWhile Char.isWhitespace
    let width := 1 + original - rest.length
    if rest.head? == some '}' then
      if lower > n then
        return ← patternError a v i "invalid repetition count range, the start must be <= the end" (width+1)
      return
    if rest.head? != some ',' || j == 1 then
      return ← patternError a v i "unclosed counted repetition" width
    lower := n
    rest := (rest.drop 1).dropWhile Char.isWhitespace

def checkPattern (a : Arg) (v : String) : Result Unit := do
  let cs := v.toList
  let mut groups : List Nat := []
  let mut brackets : List Nat := []
  let mut escaped := false
  let mut repeatable := false
  for (c,i) in cs.zipIdx do
    if escaped then
      if c.isDigit then
        return ← patternError a v (i-1) "backreferences are not supported" 2
      if c.isAlpha && !"aftnrvxuUpPdDsSwWbBAz".toList.contains c then
        return ← patternError a v (i-1) "unrecognized escape sequence" 2
      escaped := false
      repeatable := true
    else if c == '\\' then escaped := true
    else if c == '[' then brackets := i :: brackets
    else if let j :: rest := brackets then
      if c == ']' && i > j+1 && !(i == j+2 && cs[j+1]? == some '^') then
        brackets := rest
        repeatable := true
      else if c == '-' && i > j+1 then
        if let some next := cs[i+1]? then
          let prev := cs[i-1]!
          if next != ']' && next != '\\' && next != '-' && prev != '^' &&
             prev != '-' && prev > next then
            return ← patternError a v (i-1) "invalid character class range, the start must be <= the end" 3
    else if c == '(' then
      groups := i :: groups
      repeatable := false
      if cs[i+1]? == some '?' then
        let behind := cs[i+2]? == some '<'
        let w := if behind then 4 else 3
        let op := cs[i+w-1]?
        if op == some '!' || op == some '=' then
          return ← patternError a v i
            "look-around, including look-ahead and look-behind, is not supported" w
        if let some flag := cs[i+2]? then
          if flag == ')' then return ← patternError a v (i+1) "repetition operator missing expression"
          if !"imsRUux-:<P".toList.contains flag then return ← patternError a v (i+2) "unrecognized flag"
    else if c == ')' then
      if groups.isEmpty then return ← patternError a v i "unopened group"
      groups := groups.drop 1
      repeatable := true
    else if c == '*' || c == '+' || c == '?' then
      if !repeatable && !(c == '?' && groups.head? == some (i-1)) then
        return ← patternError a v i "repetition operator missing expression"
    else if c == '{' then
      if !repeatable then return ← patternError a v i "repetition operator missing expression"
      checkCount a v i (cs.drop (i+1))
    else repeatable := c != '|'
  if escaped then return ← patternError a v (cs.length-1) "incomplete escape sequence, reached end of pattern prematurely"
  if let j :: _ := brackets then
    let width := match cs.drop (j+1) with
      | '^' :: ']' :: _ => 3
      | ']' :: _ | '^' :: _ => 2
      | _ => 1
    return ← patternError a v j "unclosed character class" width
  if let j :: _ := groups then return ← patternError a v j "unclosed group"

structure Parsed where
  opts : Fetch.Types.Options := {}
  seen : List String := []

def update (p : Parsed) (a : Arg) (vs : List String) : Result Parsed := do
  let o := p.opts
  let dup := p.seen.contains a.name
  if (vs.isEmpty || (vs.contains "" && (!a.choices.isEmpty || a.name == "image"))) && a.param.startsWith "<" then
    return ← failArg ("a value is required for '" ++ a.label ++ "' but none was supplied" ++ a.possible)
  if !vs.isEmpty && a.param.isEmpty then
    return ← failArg ("unexpected value '" ++ vs.headD "" ++ "' for '" ++ a.label ++
      "' found; no more were expected" ++ usage (p.seen ++ [a.name]))
  if dup && !a.many then
    return ← failArg ("the argument '" ++ a.label ++ "' cannot be used multiple times" ++
      usage [])
  for v in vs do
    if !a.choices.isEmpty && !a.choices.contains v then return ← invalid a v ""
  let v := vs.headD ""
  let opts : Fetch.Types.Options ← match a.name with
    | "disabled-fields" => pure {o with disabled := o.disabled ++ vs}
    | "no-title" => pure {o with noTitle := true}
    | "number-of-authors" => pure {o with numAuthors := ← number a v}
    | "number-of-languages" => pure {o with numLanguages := ← number a v}
    | "number-of-file-churns" => pure {o with numChurns := ← number a v}
    | "churn-pool-size" => pure {o with pool := some (← number a v)}
    | "exclude" => pure {o with exclude := o.exclude ++ vs}
    | "no-bots" => do
      checkPattern a v
      pure {o with noBots := some (if vs.isEmpty then "\\[bot\\]" else v)}
    | "no-merges" => pure {o with noMerges := true}
    | "email" => pure {o with email := true}
    | "http-url" => pure {o with http := true}
    | "hide-token" => pure {o with hideToken := true}
    | "include-hidden" => pure {o with hidden := true}
    | "type" => pure {o with types := (if dup then o.types else []) ++ vs}
    | "text-colors" => pure {o with textColors := o.textColors ++ (← vs.mapM (number a))}
    | "iso-time" => pure {o with iso := true}
    | "number-separator" => pure {o with separator := v}
    | "no-bold" => pure {o with noBold := true}
    | "ascii-input" => pure {o with asciiInput := some v}
    | "ascii-colors" => pure {o with asciiColors := o.asciiColors ++ (← vs.mapM (number a))}
    | "ascii-language" => pure {o with asciiLang := v}
    | "true-color" => pure {o with trueColor := v}
    | "image" => pure {o with image := v}
    | "image-protocol" => pure {o with protocol := v}
    | "color-resolution" => pure {o with resolution := ← number a v}
    | "no-color-palette" => pure {o with noPalette := true}
    | "no-art" => pure {o with noArt := true}
    | "nerd-fonts" => pure {o with nerd := true}
    | "output" => pure {o with format := v}
    | "generate" => pure {o with special := if o.special.isEmpty then v else o.special}
    | "languages" => pure {o with special := a.name}
    | "package-managers" => pure {o with special := if o.special == "languages" then o.special else a.name}
    | _ => pure {o with special := a.name}
  return ⟨opts, if dup then p.seen else p.seen ++ [a.name]⟩

-- An open option consumes ordinary words until another option or its
-- arity bound. Attached '=value' completes an occurrence immediately.
structure Pending where
  arg : Arg
  rev : List String := []

def finish (p : Parsed) : Option Pending → Result Parsed
  | none => pure p
  | some pend => update p pend.arg pend.rev.reverse

def parse (args : List String) : Except (UInt32 × String) Options := do
  let mut p : Parsed := {}
  let mut pending : Option Pending := none
  let mut trailing := false
  for word in args do
    if !trailing && word.startsWith "-" && word != "-" then
      if word == "--" then
        p ← finish p pending
        pending := none
        trailing := true
      else if word.startsWith "--" then
        let parts := (word.drop 2).toString.splitOn "="
        let name := parts.headD ""
        let some a := grammar.find? (·.name == name)
          | return ← unexpected (p.seen ++ (pending.toList.filterMap fun k => if k.rev.isEmpty then none else some k.arg.name)) ("--" ++ name)
        p ← finish p pending
        pending := none
        if parts.length > 1 then
          p ← update p a [String.intercalate "=" (parts.drop 1)]
        else if a.param.startsWith "<" then
          pending := some {arg := a}
        else
          p ← update p a []
          if name == "help" || name == "version" then return p.opts
      else
        for (c,i) in (word.toList.drop 1).zipIdx do
          let short := String.singleton c
          let some a := grammar.find? (·.short == short)
            | return ← unexpected (p.seen ++ (pending.toList.filterMap fun k => if k.rev.isEmpty then none else some k.arg.name)) ("-" ++ short)
          p ← finish p pending
          pending := none
          if a.param.isEmpty then
            p ← update p a []
            if short == "h" then return {p.opts with special := "short"}
            if short == "V" then return p.opts
          else
            let rest := (word.drop (i+2)).toString
            if rest.isEmpty then
              pending := some {arg := a}
            else if rest.startsWith "=" then
              p ← update p a [(rest.drop 1).toString]
            else
              p ← update p a [rest]
            break
    else if let some pend := pending then
      let a := pend.arg
      let rev := word :: pend.rev
      if !a.many || (a.name == "text-colors" && rev.length >= 6) then
        p ← update p a rev.reverse
        pending := none
      else pending := some ⟨a,rev⟩
    else if word.isEmpty then
      return ← failArg "a value is required for '[INPUT]' but none was supplied"
    else if p.seen.contains "input" then
      return ← unexpected [] word
    else
      p := {opts := {p.opts with input := word}, seen := p.seen ++ ["input"]}
  p ← finish p pending
  if (p.seen.contains "image-protocol" || p.seen.contains "color-resolution") && !p.seen.contains "image" then
    return ← failArg ("the following required arguments were not provided:\n  --image <IMAGE>" ++
      usage ("image" :: p.seen))
  return p.opts

end Fetch.Cli

