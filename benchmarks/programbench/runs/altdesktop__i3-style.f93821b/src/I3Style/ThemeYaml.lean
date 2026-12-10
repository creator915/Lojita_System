import I3Style.ThemeSyntax
namespace I3Style.ThemeYaml
open I3Style.ThemeSyntax

private structure Line where
  no : Nat
  col : Nat
  ts : List Tok

private abbrev Raw := Nat × String

private def atLine {α : Type} (no : Nat) (r : Result α) : Result α :=
  r.mapError fun e => "line " ++ toString no ++ ": " ++ e

private def colOf (s : String) : Nat :=
  (s.toList.takeWhile (fun c => c == ' ' || c == '\t')).length

private def blank (s : String) : Bool := s.trimAscii.isEmpty

-- Join physical lines of a flow collection before splitting its fields.
private def joinFlow (rev : List Tok) (depth : Nat) (rs : List Raw) :
    Result (List Tok × List Raw) := do
  if depth == 0 then return (trim rev.reverse, rs)
  match rs with
  | [] => throw "unclosed flow collection"
  | (no, s) :: rest =>
    let ts ← atLine no (tokens s)
    joinFlow (ts.reverse ++ .sym ' ' :: rev) (ts.foldl depthStep depth) rest

private def blockHeader? (ts : List Tok) : Option (String × List Tok) := do
  let .word m :: before := ts.reverse | none
  if !(["|","|-","|+",">",">-",">+"].contains m) then none else
    match before.dropWhile space with
    | .sym ':' :: _ | .word "-" :: _ => some (m, before.reverse)
    | .word a :: _ => if a.startsWith "&" then some (m, before.reverse) else none
    | _ => none

private def blockText (mark : String) (body : List Raw) : String :=
  let lines := body.map Prod.snd
  let indent := ((lines.filter fun s => !blank s).map colOf).min?.getD 0
  let values := lines.map fun s => if blank s then "" else (s.drop indent).toString
  let raw := if mark.startsWith "|" then String.intercalate "\n" values
    else
      let lf (n : Nat) := String.ofList (List.replicate n '\n')
      let (blanks, _, rev) := values.foldl (init := (0, false, ([] : List String))) fun (n, more, acc) v =>
        if v.isEmpty then (n+1, more, acc) else
          let indented := colOf v > 0
          let between := if acc.isEmpty then lf n else if more || indented then lf (n+1)
            else if n == 0 then " " else lf n
          (0, indented, v :: between :: acc)
      String.join rev.reverse ++ lf (if rev.isEmpty then blanks - 1 else blanks)
  let stripped := String.ofList ((raw.toList.reverse.dropWhile (· == '\n')).reverse)
  if mark.endsWith "-" || values.isEmpty then stripped
  else if mark.endsWith "+" then raw ++ "\n" else if stripped.isEmpty then "" else stripped ++ "\n"

private def layout : Nat → List Raw → Result (List Line)
  | _, [] => .ok []
  | 0, _ :: _ => .error "invalid theme layout"
  | f + 1, (no, s) :: rest => do
    let neat := s.trimAscii.toString
    if neat.isEmpty || neat.startsWith "#" || neat == "---" || neat == "..." ||
        neat.startsWith "%YAML " then return ← layout f rest
    let col := colOf s
    let ts := trim (← atLine no (tokens neat))
    let (line, tail) ← match blockHeader? ts with
      | some (mark, before) => do
        let (body, after) := rest.span fun (_, x) => blank x || colOf x > col
        pure (before ++ [.lit (blockText mark body)], after)
      | none => atLine no (joinFlow ts.reverse (ts.foldl depthStep 0) rest)
    return ⟨no, col, line⟩ :: (← layout f tail)

private def item? (l : Line) : Option Line := do
  let .word "-" :: rest := l.ts | none
  let (gap, tail) := rest.span space
  return ⟨l.no, l.col + 1 + gap.length, tail⟩

-- Group each entry with its indented continuation. A block map can own an
-- indentless sequence; it ends at the next map key at the same column.
private def groups (col : Nat) (seq : Bool) (ls : List Line) :
    Result (List (Line × List Line)) := do
  let rev ← ls.foldlM (init := []) fun acc l => do
    if l.col < col then
      atLine l.no (.error "inconsistent indentation")
    else if l.col > col || (!seq && (item? l).isSome) then
      let (h, nested) :: tail := acc | atLine l.no (.error "unexpected indentation")
      pure ((h, l :: nested) :: tail)
    else pure ((l, []) :: acc)
  return rev.reverse.map fun (h, ns) => (h, ns.reverse)

private def flowStart : List Tok → Bool
  | .sym '[' :: _ | .sym '{' :: _ => true
  | _ => false

private def tree : Nat → List Line → Env → Result (Value × Env)
  | _, [], _ => .error "empty YAML document"
  | 0, _ :: _, _ => .error "invalid block nesting"
  | f + 1, l :: ls, env => do
    let val (ts : List Tok) (nested : List Line) (e : Env) : Result (Value × Env) := do
      if nested.isEmpty then return ← inlineValue ts e
      let (mark, rest) := anchor ts
      unless rest.isEmpty do throw "unexpected indentation after a value"
      let (v, e') ← tree f nested e
      return (v, bindAnchor mark v e')
    let isSeq := (item? l).isSome
    if !isSeq && (flowStart l.ts || (pair? l.ts).isNone) then
      return ← atLine l.no (val l.ts ls env)
    let parts ← groups l.col isSeq (l :: ls)
    if isSeq then
      let (rev, e) ← parts.foldlM (init := ([], env)) fun (acc, e) (h, ns) => atLine h.no do
        let some i := item? h | throw "cannot mix sequence items and mapping keys"
        let (mark, rest) := anchor i.ts
        let (v, e') ← if !flowStart rest && ((pair? rest).isSome || (item? {i with ts := rest}).isSome) then do
          let (v, e') ← tree f ({i with ts := rest} :: ns) e
          pure (v, bindAnchor mark v e')
        else val i.ts ns e
        pure (v :: acc, e')
      return (.seq rev.reverse, e)
    else
      let (rev, e) ← parts.foldlM (init := ([], env)) fun (acc, e) (h, ns) => atLine h.no do
        let some (k, ts) := pair? h.ts | throw "expected a mapping key followed by ':'"
        let (v, e') ← val ts ns e
        pure ((k, v) :: acc, e')
      return (← objectValue rev.reverse, e)

def parse (s : String) : Result Value := do
  let s := if s.toList.head? == some (Char.ofNat 0xfeff) then (s.drop 1).toString else s
  let lines := s.splitOn "\n"
  let lines := if lines.getLast? == some "" then lines.dropLast else lines
  let raw := lines.zipIdx.map fun (x, i) =>
    (i + 1, if x.endsWith "\r" then (x.dropEnd 1).toString else x)
  let ls ← layout raw.length raw
  -- A line can introduce more than one level, e.g. "- - - value".
  let bound := ls.foldl (fun n l => n + l.ts.length + 1) 1
  return (← tree bound ls []).1

end I3Style.ThemeYaml
