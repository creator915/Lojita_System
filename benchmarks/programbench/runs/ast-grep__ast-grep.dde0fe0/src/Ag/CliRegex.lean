import Std
namespace Ag.CliRegex

-- Local syntax diagnostics for the command-line --filter argument. This is
-- not a matcher: leave the expression and its spelling intact for execution.
private structure Problem where
  atPos : Nat
  width : Nat
  message : String
  second : Option (Nat × Nat)
  deriving Inhabited

private def charAt (a : Array Char) (i : Nat) := a[i]?.getD '\x00'
private def advance (a : Array Char) (i : Nat) (p : Char → Bool) : Nat := Id.run do
  for j in [i:a.size] do
    if !p a[j]! then return j
  return a.size

private def frag (a : Array Char) (lo hi : Nat) :=
  String.ofList (a.extract lo hi).toList

private def scalar (n : Nat) := n ≤ 0x10ffff && !(n ≥ 0xd800 && n ≤ 0xdfff)
private def hexVal (c : Char) :=
  if c.isDigit then c.toNat - '0'.toNat
  else if c.toLower ≥ 'a' && c.toLower ≤ 'f' then c.toLower.toNat - 'a'.toNat + 10
  else 16

private def premature := "incomplete escape sequence, reached end of pattern prematurely"

private def hexEscape (a : Array Char) (i count : Nat) : Except Problem Nat := do
  let braces := charAt a i == '{'
  let lo := if braces then i+1 else i
  let bound := if braces then a.size else min a.size (lo + count)
  let mut n := 0
  let mut stop := lo
  for j in [lo:bound] do
    if braces && charAt a j == '}' then break
    let d := hexVal (charAt a j)
    if d == 16 then throw ⟨j,1,"invalid hexadecimal digit",none⟩
    n := min (0x110000 : Nat) (n * 16 + d)
    stop := j+1
  if braces then
    if stop == a.size then throw ⟨i, stop - i, premature,none⟩
    if stop == lo then throw ⟨i,2,"hexadecimal literal empty",none⟩
  else if stop < lo + count then throw ⟨stop,1,premature,none⟩
  if !scalar n then
    throw ⟨lo,stop-lo,"hexadecimal literal is not a Unicode scalar value",none⟩
  return if braces then stop+1 else stop

private def escapeEnd (a : Array Char) (i : Nat) (inClass : Bool) : Except Problem Nat := do
  let j := i+1
  let k := j+1
  if j == a.size then throw ⟨i,1,premature,none⟩
  let c := charAt a j
  if c.isDigit then throw ⟨i,2,"backreferences are not supported",none⟩
  if c == 'x' || c == 'u' || c == 'U' then
    return ← hexEscape a k (if c == 'x' then 2 else if c == 'u' then 4 else 8)
  if c == 'p' || c == 'P' then
    if k == a.size then throw ⟨k,1,premature,none⟩
    if charAt a k == '{' then
      let stop := advance a (k+1) (· != '}')
      if stop == a.size then throw ⟨stop,1,premature,none⟩
      return stop+1
    return k+1
  if inClass && "bBAz<>".contains c then throw ⟨i,2,"invalid escape sequence found in character class",none⟩
  if c == 'b' && charAt a k == '{' then
    if k+1 == a.size then
      throw ⟨i,3,"found either the beginning of a special word boundary or a bounded repetition on a \\b with an opening brace, but no closing brace",none⟩
    if (charAt a (k+1)).isAlpha then
      let stop := advance a (k+1) fun x => x.isAlpha || x == '-'
      if charAt a stop != '}' then throw ⟨k, stop-k, "special word boundary assertion is either unclosed or contains an invalid character",none⟩
      if !["start", "end", "start-half", "end-half"].contains (frag a (k+1) stop) then
        throw ⟨k+1, stop-(k+1), "unrecognized special word boundary assertion, valid choices are: start, end, start-half or end-half",none⟩
      return stop+1
  if "aftnrvdswDSWbBAz".contains c then return k
  if c.toNat < 128 && !c.isAlphanum then return k
  throw ⟨i,2,"unrecognized escape sequence",none⟩

private def countEnd (a : Array Char) (i : Nat) : Except Problem Nat := do
  let lo := advance a (i+1) Char.isWhitespace
  if lo == a.size then throw ⟨i,lo-i,"unclosed counted repetition",none⟩
  let d := advance a lo Char.isDigit
  let decimal := "repetition quantifier expects a valid decimal"
  if d == lo then throw ⟨lo,1,decimal,none⟩
  let n := (frag a lo d).toNat?.getD 0
  if n > 0xffffffff then throw ⟨lo,d-lo,"decimal literal invalid",none⟩
  let comma := advance a d Char.isWhitespace
  if charAt a comma == '}' then return comma+1
  if charAt a comma != ',' then throw ⟨i,comma-i,"unclosed counted repetition",none⟩
  let lo₂ := advance a (comma+1) Char.isWhitespace
  if lo₂ == a.size then throw ⟨i,lo₂-i,"unclosed counted repetition",none⟩
  if comma+1 == lo₂ && charAt a lo₂ == '}' then return lo₂+1
  let d₂ := advance a lo₂ Char.isDigit
  if d₂ == lo₂ then throw ⟨lo₂,1,decimal,none⟩
  let m := (frag a lo₂ d₂).toNat?.getD 0
  if m > 0xffffffff then throw ⟨lo₂,d₂-lo₂,"decimal literal invalid",none⟩
  let endPos := advance a d₂ Char.isWhitespace
  if charAt a endPos != '}' then throw ⟨i,endPos-i,"unclosed counted repetition",none⟩
  if m < n then throw ⟨i,endPos+1-i,"invalid repetition count range, the start must be <= the end",none⟩
  return endPos+1

private structure ClassStart where
  start : Nat
  width : Nat := 1
  first : Bool := true

private def checkExpr (a : Array Char) : Except Problem Unit := do
  let mut groups : List (Nat × Bool) := []
  let mut extended := false
  let mut names : List (String × Nat) := []
  let mut classes : List ClassStart := []
  let mut skip := 0
  let mut hasAtom := false
  for i in [:a.size] do
    if i < skip then continue
    let c := charAt a i
    if extended && c.isWhitespace then continue
    if extended && c == '#' then
      skip := advance a (i+1) (· != '\n')
      continue
    if c == '\\' then
      -- Extended-mode escapes may contain ignored trivia in the literal.
      if extended && "xuUpPb".contains (charAt a (i+1)) then return ()
      skip ← escapeEnd a i (!classes.isEmpty)
      if let cl :: cls := classes then classes := {cl with first := false} :: cls
      hasAtom := true
      continue
    if let cl :: cls := classes then
      if c == '^' && i == cl.start+1 then
        classes := {cl with width := 2} :: cls
      else if c == ']' && !cl.first then classes := cls
      else
        let width := if c == ']' && cl.first then cl.width+1 else if c == '-' && cl.first then 1 else cl.width
        classes := {cl with first := false, width} :: cls
        if c == '[' then classes := {start := i} :: classes
        if c == '-' && i == cl.start + cl.width + 1 &&
            (charAt a (i-1)).isAlphanum && (charAt a (i+1)).isAlphanum &&
            charAt a (i-1) > charAt a (i+1) then
          throw ⟨i-1,3,"invalid character class range, the start must be <= the end",none⟩
      continue
    if c == '[' then
      classes := [{start := i}]
      hasAtom := true
    else if c == '(' then
      groups := (i,extended) :: groups
      hasAtom := false
      let q := if extended then advance a (i+1) Char.isWhitespace else i+1
      if extended && charAt a q == '#' then return ()
      if charAt a q == '?' then
        let j := q+1
        let n := charAt a j
        let m := charAt a (j+1)
        skip := j
        if n == '=' || n == '!' || (n == '<' && (m == '=' || m == '!')) then
          throw ⟨i, (j-i) + (if n == '<' then 2 else 1), "look-around, including look-ahead and look-behind, is not supported",none⟩
        else if n == '<' || (n == 'P' && m == '<') then
          let lo := if n == '<' then j+1 else j+2
          let stop := advance a lo (· != '>')
          for t in [lo:stop] do
            let ch := charAt a t
            if ch.toNat < 128 && !(ch.isAlpha || ch == '_' || (t > lo && (ch.isDigit || ".[]".contains ch))) then
              throw ⟨t,1,"invalid capture group character",none⟩
          if stop == a.size then throw ⟨stop,1,"unclosed capture group name",none⟩
          if stop == lo then throw ⟨lo,1,"empty capture group name",none⟩
          let name := frag a lo stop
          if let some (_, first) := names.find? (fun p => p.1 == name) then
            throw ⟨first,stop-lo,"duplicate capture group name",some (lo,stop-lo)⟩
          names := (name,lo) :: names
          skip := stop+1
        else if n == ')' then throw ⟨i+1,1,"repetition operator missing expression",none⟩
        else if j < a.size then
          let stop := advance a j ("imsRUux-".contains ·)
          let mut flags : List (Char × Nat) := []
          let mut negate := false
          for t in [j:stop] do
            let f := charAt a t
            if let some (_, first) := flags.find? (fun p => p.1 == f) then
              let msg := if f == '-' then "flag negation operator repeated" else "duplicate flag"
              throw ⟨first,1,msg,some (t,1)⟩
            if f == '-' then negate := true
            if f == 'x' then extended := !negate
            flags := (f,t) :: flags
          let close := charAt a stop
          if stop == a.size then throw ⟨stop,1,"expected flag but got end of regex",none⟩
          if close != ':' && close != ')' then throw ⟨stop,1,"unrecognized flag",none⟩
          if charAt a (stop-1) == '-' then throw ⟨stop-1,1,"dangling flag negation operator",none⟩
          if close == ')' then groups := groups.tail
          skip := stop+1
    else if c == ')' then
      if groups.isEmpty then throw ⟨i,1,"unopened group",none⟩
      extended := groups.head!.2
      groups := groups.tail
      hasAtom := true
    else if c == '|' then hasAtom := false
    else if c == '*' || c == '+' || c == '?' || c == '{' then
      if !hasAtom then throw ⟨i,1,"repetition operator missing expression",none⟩
      if c == '{' then
        if extended then return ()
        skip ← countEnd a i
    else hasAtom := true
  if let cl :: _ := classes then throw ⟨cl.start,cl.width,"unclosed character class",none⟩
  if let (start,_) :: _ := groups then throw ⟨start,1,"unclosed group",none⟩

private def times (n : Nat) (c : Char) := String.ofList (List.replicate n c)

private def describe (s : String) (p : Problem) : String := Id.run do
  let lines := s.splitOn "\n"
  let head := "regex parse error:\n"
  let tail := "\nerror: " ++ p.message
  let marks := (p.atPos, max 1 p.width) :: p.second.toList
  if lines.length ≤ 1 then
    let mut line := ""
    for (start, width) in marks do
      line := line ++ times (start - line.length) ' ' ++ times width '^'
    return head ++ "    " ++ s ++ "\n    " ++ line ++ tail
  let ls := if lines.getLast? == some "" then lines.dropLast else lines
  let bar := times 79 '~'
  let w := (toString ls.length).length
  let mut offset := 0
  let mut out := head ++ bar
  for (line,i) in ls.zipIdx do
    let n := toString (i+1)
    out := out ++ "\n" ++ times (w - n.length) ' ' ++ n ++ ": " ++ line
    let mut under := ""
    for (start,width) in marks do
      if offset ≤ start && start ≤ offset+line.length then
        under := under ++ times (start-offset-under.length) ' ' ++ times (max 1 (min width (offset+line.length-start))) '^'
    if !under.isEmpty then out := out ++ "\n" ++ times (w+2) ' ' ++ under
    offset := offset + line.length + 1
  return out ++ "\n" ++ bar ++ tail

def problem? (pattern : String) : Option String :=
  match checkExpr pattern.toList.toArray with
  | .ok _ => none
  | .error p => some (describe pattern p)

end Ag.CliRegex
