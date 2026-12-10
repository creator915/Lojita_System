import LojitaCtx.Posix.Types
namespace Repeat.HereDoc

private abbrev Chars := List Char
private inductive Q where | bare | single | double
  deriving BEq

private def blank (c : Char) := c == ' ' || c == '\t'
private def sep (c : Char) := blank c || "\n;&|()<>".toList.contains c
private def dqEscape (c : Char) := c == '"' || c == '\\' || c == '$' || c == '`'

-- Copy a substitution/arithmetic region verbatim, including its own quote syntax.
private def region (atWord : Bool) : Chars → List Char → String → String × Chars
  | xs, [], s => (s, xs)
  | [], _, s => (s, [])
  | c :: cs, k :: ks, s =>
    let s := s.push c
    if c == k then region (k == '\n') cs ks s
    else if k == '\'' || k == '\n' then region false cs (k :: ks) s
    else if c == '#' && atWord && (k == ')' || k == '`') then
      region false cs ('\n' :: k :: ks) s
    else match c, cs with
    | '\\', d :: ds => region (atWord && d == '\n') ds (k :: ks) (s.push d)
    | '$', '(' :: ds => region true ds (')' :: k :: ks) (s.push '(')
    | '$', '{' :: ds => region false ds ('}' :: k :: ks) (s.push '{')
    | d, ds =>
      if d == '`' || (k != '"' && (d == '"' || d == '\'')) then
        region (d == '`') ds (d :: k :: ks) s
      else if d == '(' && k == ')' then region true ds (k :: k :: ks) s
      else region (sep d) ds (k :: ks) s

private def subst? (c : Char) (cs : Chars) (s : String) : Option (String × Chars) :=
  match c, cs with
  | '$', '(' :: ds => some (region true ds [')'] (s ++ "$("))
  | '$', '{' :: ds => some (region true ds ['}'] (s ++ "${"))
  | '`', ds => some (region true ds ['`'] (s.push '`'))
  | _, _ => none

private def gap (blanks : Bool) : Chars → String → String × Chars
  | '\\' :: '\n' :: xs, s => gap blanks xs (s ++ "\\\n")
  | c :: xs, s => if blanks && blank c then gap blanks xs (s.push c) else (s, c :: xs)
  | [], s => (s, [])

-- Quote removal only: no field splitting or expansion of the delimiter word.
private def delim : Nat → Chars → Q → String → Bool → Option (String × Bool × Chars)
  | 0, _, _, _, _ => none
  | _+1, [], q, s, lit =>
    if q == .bare && (lit || !s.isEmpty) then some (s, lit, []) else none
  | n+1, c :: cs, q, s, lit =>
    if q == .single then
      if c == '\'' then delim n cs .bare s true else delim n cs q (s.push c) true
    else if c == '"' then delim n cs (if q == .bare then .double else .bare) s true
    else if c == '\'' && q == .bare then delim n cs .single s true
    else if q == .bare && sep c then
      if lit || !s.isEmpty then some (s, lit, c :: cs) else none
    else match c, cs with
    | '\\', '\n' :: ds => delim n ds q s lit
    | '\\', d :: ds =>
      if q == .bare || dqEscape d then delim n ds q (s.push d) true
      else delim n cs q (s.push c) lit
    | _, _ => match subst? c cs s with
      | some (s', ds) => delim n ds q s' lit
      | none => delim n cs q (s.push c) lit

private structure Doc where
  before : String
  name : String
  literal : Bool
  tabs : Bool

-- Test whole logical lines. Only an unquoted body's unescaped backslash-LF joins lines.
private def body (d : Doc) : Chars → String → String → String × Chars
  | [], line, s => (if line == d.name then s else s ++ line, [])
  | '\n' :: cs, line, s =>
    if line == d.name then (s, cs) else body d cs "" ((s ++ line).push '\n')
  | '\t' :: cs, line, s =>
    body d cs (if d.tabs && line.isEmpty then line else line.push '\t') s
  | '\\' :: c :: cs, line, s =>
    if d.literal then body d (c :: cs) (line.push '\\') s
    else if c == '\n' then body d cs line s
    else body d cs ((line.push '\\').push c) s
  | c :: cs, line, s => body d cs (line.push c) s

private def expanding : Nat → Chars → String → String
  | 0, _, s | _+1, [], s => s.push '"'
  | n+1, '\\' :: c :: cs, s =>
    if c == '\\' || c == '$' || c == '`' then expanding n cs ((s.push '\\').push c)
    else expanding n (c :: cs) (s ++ "\\\\")
  | n+1, c :: cs, s =>
    match subst? c cs s with
    | some (s', ds) => expanding n ds s'
    | none => expanding n cs (if c == '"' then s ++ "\\\"" else if c == '\\' then s ++ "\\\\" else s.push c)

private def encode (lit : Bool) (s : String) : String :=
  if lit then
    (s.toList.foldl (fun a c => if c == '\'' then a ++ "'\\''" else a.push c) "'").push '\''
  else expanding (s.length + 1) s.toList "\""

private def fill : List Doc → Chars → List String → Chars × List String
  | [], xs, out => (xs, out)
  | d :: ds, xs, out =>
    let (s, rest) := body d xs "" ""
    fill ds rest (encode d.literal s :: d.before :: out)

private def comment : Chars → String → String × Chars
  | [], s => (s, [])
  | '\n' :: cs, s => (s, '\n' :: cs)
  | c :: cs, s => comment cs (s.push c)

private structure Scan where
  buf : String := ""
  docs : List Doc := []     -- reversed open slots on this command line
  out : List String := []   -- reversed completed chunks
  q : Q := .bare
  atWord : Bool := true     -- at the start of a token, where # can introduce a comment
  stop : Option Char := none
  depth : Nat := 0

private def finish (a : Scan) := String.join (a.buf :: (fill a.docs.reverse [] a.out).2).reverse

-- Each scan step consumes at least one source character; generated words are never rescanned.
private def scan : Nat → Chars → Scan → String × Chars
  | 0, xs, a => (finish a, xs)
  | _+1, [], a => (finish a, [])
  | n+1, c :: cs, a => Id.run do
    let next := scan n
    let b := a.buf.push c
    if a.q == .single then
      return next cs {a with buf := b, q := if c == '\'' then .bare else .single}
    if c == '"' then
      return next cs {a with buf := b, atWord := false, q := if a.q == .bare then .double else .bare}
    if c == '\'' && a.q == .bare then
      return next cs {a with buf := b, atWord := false, q := .single}
    if a.q == .bare && a.stop == some c && a.depth == 0 then
      return (finish {a with buf := b}, cs)
    let nest := fun ds op k =>
      let (cmd, rest) := next ds {buf := op, stop := some k}
      next rest {a with buf := a.buf ++ cmd, atWord := false}
    match c, cs with
    | '\\', d :: ds =>
      return next ds {a with buf := b.push d, atWord := a.atWord && d == '\n'}
    | '$', '(' :: '(' :: ds =>
      let (s, rs) := region true ds [')', ')'] (b ++ "((")
      return next rs {a with buf := s, atWord := false}
    | '$', '(' :: ds => return nest ds "$(" ')'
    | '$', '{' :: ds =>
      let (s, rs) := region true ds ['}'] (b.push '{')
      return next rs {a with buf := s, atWord := false}
    | '`', ds => return nest ds "`" '`'
    | _, _ => pure ()
    if a.q == .double then return next cs {a with buf := b}
    match c, cs with
    | '#', _ =>
      if a.atWord then
        let (s, rest) := comment cs b
        return next rest {a with buf := s}
    | '\n', _ =>
      let (rest, out) := fill a.docs.reverse cs a.out
      return next rest {a with buf := b, docs := [], out := out, atWord := true}
    | '(', '(' :: ds =>
      let (s, rs) := region true ds [')', ')'] (b.push '(')
      return next rs {a with buf := s, atWord := true}
    | '(', _ => return next cs {a with buf := b, depth := a.depth + 1, atWord := true}
    | ')', _ => return next cs {a with buf := b, depth := a.depth - 1, atWord := true}
    | '<', _ =>
      let (one, rest) := gap false cs "<"
      let '<' :: rs := rest | return next rest {a with buf := a.buf ++ one, atWord := true}
      let (two, rest) := gap false rs (one.push '<')
      if let '<' :: ds := rest then
        return next ds {a with buf := a.buf ++ two.push '<', atWord := true}
      let (tabs, op, ds) := match rest with
        | '-' :: ds => (true, two.push '-', ds)
        | _ => (false, one.push '<', rs)
      let (space, ds) := gap true ds ""
      if ds.head? != some '#' then
        if let some (name, lit, rest) := delim n ds .bare "" false then
          let pre := a.buf ++ (if tabs then "<<-" else "<<") ++ (if space.isEmpty then " " else space)
          return next rest {a with buf := "", docs := ⟨pre, name, lit, tabs⟩ :: a.docs, atWord := false}
      return next ds {a with buf := a.buf ++ op ++ space, atWord := true}
    | _, _ => pure ()
    return next cs {a with buf := b, atWord := sep c}

/-- Replace each here-document delimiter word by a single quoted word holding its body. -/
def prepare (script : String) : String :=
  if script.contains "<<" || script.contains "<\\\n" then
    let cs := script.toList
    (scan (cs.length + 1) cs {}).1
  else script

end Repeat.HereDoc
