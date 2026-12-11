import Cheat.Types
import Cheat.Encoding
import Cheat.SheetYaml
namespace Cheat.Frontmatter
open Cheat.SheetYaml

structure Metadata where
  syntaxName : String := ""
  tags : List String := []
  deriving Repr, Inhabited

private structure Row where
  ln : Nat
  raw : String
  hasNewline : Bool
  deriving Inhabited

private def Row.ind (r : Row) := (r.raw.toList.takeWhile (· == ' ')).length
private def Row.val (r : Row) := (r.raw.drop r.ind).toString

private def makeRows (ln : Nat) : List String → List Row
  | [] => []
  | s::ss => ⟨ln,s,!ss.isEmpty⟩ :: makeRows (ln+1) ss

private def blank (s : String) := let t := trim s; t == "" || t.startsWith "#"
private def nextRows (ls : List Row) := ls.dropWhile (fun r => !r.val.startsWith "\t" && blank r.raw)
private def endDoc (v : String) := (trim v == "...") || v.startsWith "... #" || v.startsWith "...\t#"

private def isDash (s : String) := s == "-" || s.startsWith "- " || s.startsWith "-\t"

private def colonHere : List Char → Bool
  | [] => true
  | c::_ => c == ' ' || c == '\t'

/-- Find the mapping separator, not a colon inside a quoted key or URL. -/
private def splitKeyAux (acc : List Char) (inside : Option Char) (ws : Bool) :
    List Char → Option (String × String)
  | [] => none
  | c::cs =>
    match inside with
    | some q =>
      if c == q then splitKeyAux (c::acc) none false cs
      else if q == '"' && c == '\\' then match cs with
        | [] => none
        | e::es => splitKeyAux (e::c::acc) inside false es
      else splitKeyAux (c::acc) inside false cs
    | none =>
      if c == '#' && ws then none
      else if c == ':' && colonHere cs then some (trim (String.ofList acc.reverse), String.ofList cs)
      else if (c == '\'' || c == '"') && acc.isEmpty then splitKeyAux (c::acc) (some c) false cs
      else splitKeyAux (c::acc) none c.isWhitespace cs

private def splitKey (s : String) := splitKeyAux [] none true s.toList

private def flowFirst (s : String) :=
  s.startsWith "[" || s.startsWith "{" || s.startsWith "'" || s.startsWith "\"" ||
  s.startsWith "*" || s.startsWith "&" || s.startsWith "!"

private def quoteKey (k : String) (ln : Nat) : Except String String := do
  match k.toList with
  | c :: _ =>
    if c == '\'' || c == '"' then
      let (name,q) ← quoted ⟨k.toList,ln⟩ c
      if !(trim (String.ofList q.cs)).isEmpty then throw (yamlError (ln-1) "did not find expected key")
      return name
    return k
  | [] => return ""

private def inline (row : Row) (s : String) (more : List Row) :
    Except String (Node × List Row) := do
  let text := if flowFirst s && !more.isEmpty then
    s ++ "\n" ++ "\n".intercalate (more.map (·.raw)) else s
  let cs := text.toList
  let (v,p) ← inlineVal (cs.length*3+16) ⟨cs,row.ln⟩ false
  let trailing := trim (String.ofList (p.cs.takeWhile (· != '\n')))
  if !blank trailing then
    if trailing.startsWith ":" then throw (tokenError p.line "mapping values are not allowed in this context")
    throw (yamlError (p.line-1) "did not find expected key")
  return (v, more.drop (p.line-row.ln))

private def plainLine (ln : Nat) (ws : Bool) (acc : List Char) :
    List Char → Except String (String × Bool)
  | [] => .ok (trim (String.ofList acc.reverse),false)
  | c::cs =>
    if ws && c == '#' then .ok (trim (String.ofList acc.reverse),true)
    else if c == ':' && colonHere cs then
      .error (tokenError ln "mapping values are not allowed in this context")
    else plainLine ln c.isWhitespace (c::acc) cs

private def foldedTail (minInd : Nat) (s : String) (blanks : Nat) :
    List Row → Except String (String × List Row)
  | [] => .ok (s,[])
  | r::rs => do
    if r.ind < minInd && r.val.startsWith "\t" then
      throw (tokenError r.ln "found a tab character that violates indentation")
    if (trim r.raw).isEmpty then return ← foldedTail minInd s (blanks+1) rs
    if r.ind < minInd || r.val.trimAsciiStart.toString.startsWith "#" || endDoc r.val then return (s, r::rs)
    let (part,comment) ← plainLine r.ln true [] r.val.toList
    let joiner := if blanks == 0 then " " else String.ofList (List.replicate blanks '\n')
    let combined := s ++ joiner ++ part
    if comment then return (combined,rs)
    foldedTail minInd combined 0 rs

private structure FoldState where
  acc : String := ""
  baseIndent : Bool := false
  prevNL : Bool := false
  blanks : Nat := 0

private def newlines (n : Nat) := String.ofList (List.replicate n '\n')

private def foldRow (ind : Nat) (st : FoldState) (r : Row) : FoldState :=
  let line := (r.raw.drop ind).toString
  if line.isEmpty then
    {st with blanks := st.blanks + (if r.hasNewline then 1 else 0)}
  else
    let sep := if st.prevNL && st.baseIndent && r.ind == ind && st.blanks == 0 then " "
      else if st.prevNL && !(st.baseIndent && r.ind == ind) then newlines (st.blanks+1)
      else newlines st.blanks
    ⟨st.acc ++ sep ++ line, r.ind == ind, r.hasNewline, 0⟩

private def literal (row : Row) (s : String) (minInd : Nat) (more : List Row) :
    Except String (Node × List Row) := do
  let head := trim ((s.splitOn "#").headD s)
  let mods := (head.drop 1).toString.toList
  if !mods.all (fun c => c == '+' || c == '-' || ('1' ≤ c && c ≤ '9')) || mods.length > 2 then
    throw (tokenError row.ln "did not find expected comment or line break")
  let first := more.find? (fun r => !(trim r.raw).isEmpty)
  let ind := match mods.find? Char.isDigit with
    | some c => minInd - 1 + (c.toNat - '0'.toNat)
    | none => max minInd ((first.map Row.ind).getD minInd)
  let part := more.takeWhile (fun r => (trim r.raw).isEmpty || r.ind >= ind)
  let text := if head.startsWith ">" then
      let st := part.foldl (foldRow ind) {}
      st.acc ++ newlines (st.blanks + (if st.prevNL then 1 else 0))
    else String.join (part.map fun r => (r.raw.drop ind).toString ++ (if r.hasNewline then "\n" else ""))
  let bare := String.ofList ((text.toList.reverse.dropWhile (· == '\n')).reverse)
  let out := if mods.contains '+' then text else
    if mods.contains '-' || bare.isEmpty || !text.endsWith "\n" then bare else bare ++ "\n"
  return (.atom row.ln out "str", more.drop part.length)

private abbrev Parsed := Except String (Node × List Row)

private structure Readers where
  block : List Row → Parsed
  fields : Nat → Nat → List Row → List (Nat × String × Node) → Parsed
  items : Nat → Nat → Bool → List Row → List Node → Parsed
  fieldValue : Row → String → Nat → Bool → List Row → Parsed

private def blockF (next : Readers) (ls : List Row) : Parsed := do
  match nextRows ls with
  | [] => return (nullNode 1, [])
  | r::rs =>
    let s := r.val
    if s.startsWith "\t" then throw (tokenError r.ln "found character that cannot start any token")
    if endDoc s then return (nullNode r.ln, [])
    if isDash s then return ← next.items r.ind r.ln false (r::rs) []
    if !s.startsWith "[" && !s.startsWith "{" && (splitKey s).isSome then
      return ← next.fields r.ind r.ln (r::rs) []
    next.fieldValue r s r.ind false rs

private def fieldsF (next : Readers) (ind ln : Nat) (ls : List Row) (acc : List (Nat × String × Node)) : Parsed := do
  match nextRows ls with
  | [] => return (.mapn ln acc.reverse, [])
  | r::rs =>
    if r.ind < ind || endDoc r.val then return (.mapn ln acc.reverse, r::rs)
    if r.val.startsWith "\t" then throw (tokenError r.ln "found character that cannot start any token")
    if r.ind > ind || isDash r.val then
      throw (yamlError (if ln == 1 then r.ln-1 else ln-1) "did not find expected key")
    let some (k,s) := splitKey r.val | throw (yamlError r.ln "could not find expected ':'")
    let key ← quoteKey k r.ln
    let (v,rem) ← next.fieldValue r s (ind+1) true rs
    next.fields ind ln rem ((r.ln,key,v)::acc)

private def itemsF (next : Readers) (ind ln : Nat) (indentless : Bool) (ls : List Row) (acc : List Node) : Parsed := do
  match nextRows ls with
  | [] => return (.seqn ln acc.reverse, [])
  | r::rs =>
    if r.ind < ind || endDoc r.val then return (.seqn ln acc.reverse, r::rs)
    if r.ind != ind || !isDash r.val then
      if indentless then return (.seqn ln acc.reverse, r::rs)
      throw (yamlError (if ln == 1 then r.ln-1 else ln-1) "did not find expected '-' indicator")
    let raw := (r.val.drop 1).toString
    let s := raw.trimAsciiStart.toString
    let vInd := ind + 1 + (raw.length-s.length)
    let (v,rem) ←
      if !s.startsWith "[" && !s.startsWith "{" && (isDash s || (splitKey s).isSome) then
        let fake : Row := {r with raw := String.ofList (List.replicate vInd ' ') ++ s}
        next.block (fake::rs)
      else next.fieldValue r s (ind+1) false rs
    next.items ind ln indentless rem (v::acc)

private def valueF (next : Readers) (row : Row) (raw : String) (minInd : Nat) (seqAtSame : Bool) (more : List Row) : Parsed := do
  let s := raw.trimAsciiStart.toString
  if blank s then
    match nextRows more with
    | r::rs =>
      if seqAtSame && r.ind+1 == minInd && isDash r.val then
        return ← next.items r.ind r.ln true (r::rs) []
      if !endDoc r.val && r.ind >= minInd then return ← next.block (r::rs)
    | [] => pure ()
    return (nullNode row.ln, more)
  if s.startsWith "|" || s.startsWith ">" then return ← literal row s minInd more
  match s.toList with
  | c::cs =>
    if c == '&' || c == '!' then
      let (name, rest) := sigilName cs
      if !name.isEmpty && (rest.isEmpty || rest.head?.any Char.isWhitespace) then
        let (v,rem) ← next.fieldValue row (String.ofList rest) minInd seqAtSame more
        return (if c == '&' then .anchored row.ln name v else setTag ("!"++name) v, rem)
  | [] => pure ()
  if !flowFirst s && isDash s then throw (tokenError row.ln "block sequence entries are not allowed in this context")
  let (v, rem) ← inline row s more
  if !flowFirst s then match v with
    | .atom l t _ =>
      if t != trim s then return (v, rem)
      let (t, rem) ← foldedTail minInd t 0 rem
      return (.atom l t (resolvedTag t), rem)
    | _ => pure ()
  return (v, rem)

private def readers : Nat → Readers
  | 0 => ⟨fun _ => .error "yaml: exceeded maximum nesting",
          fun _ _ _ _ => .error "yaml: exceeded maximum nesting",
          fun _ _ _ _ _ => .error "yaml: exceeded maximum nesting",
          fun _ _ _ _ _ => .error "yaml: exceeded maximum nesting"⟩
  | n+1 =>
    let next := readers n
    ⟨blockF next, fieldsF next, itemsF next, valueF next⟩

private abbrev Anchors := List (String × Node)

/-- Resolve aliases as references to earlier nodes. Directory walking and alias
    resolution do not use host-language recursion outside the total calculus. -/
private def resolve : Nat → Node → Anchors → Except String (Node × Anchors)
  | 0, _, _ => .error "yaml: exceeded maximum nesting"
  | n+1, nd, env => do
    match nd with
    | .atom .. => return (nd,env)
    | .anchored _ name v =>
      let (v,env) ← resolve n v env
      return (v,(name,v)::env)
    | .refn _ name =>
      if let some (_,v) := env.find? (fun e => e.1 == name) then return (v,env)
      throw ("yaml: unknown anchor '" ++ name ++ "' referenced")
    | .seqn ln xs =>
      let mut env' := env
      let mut ys := []
      for x in xs do
        let (v,e) ← resolve n x env'
        env' := e
        ys := v :: ys
      return (.seqn ln ys.reverse,env')
    | .mapn ln fs =>
      let mut env' := env
      let mut gs := []
      for (l,k,x) in fs do
        let (v,e) ← resolve n x env'
        env' := e
        gs := (l,k,v) :: gs
      return (.mapn ln gs.reverse,env')

private abbrev YField := Nat × String × Node

private def duplicates : List YField → List String
  | [] => []
  | (ln,k,_)::fs =>
    let errs := fs.filterMap fun (l,k',_) =>
      if k == k' then some ("line " ++ toString l ++ ": mapping key " ++ reprStr k ++
        " already defined at line " ++ toString ln) else none
    errs ++ duplicates fs

private def mismatch (nd : Node) (target : String) : List String := Id.run do
  if let .mapn _ fs := nd then
    let errs := duplicates fs
    if !errs.isEmpty then return errs
  let description := match nd with
    | .atom _ s tag =>
      let shown := if s.utf8ByteSize > 10 then (s.take 7).toString ++ "..." else s
      "!!" ++ tag ++ " `" ++ shown ++ "`"
    | .seqn .. => "!!seq"
    | _ => "!!map"
  return ["line " ++ toString nd.line ++ ": cannot unmarshal " ++ description ++ " into " ++ target]

private def mergedFields : Nat → List YField → Except String (List YField)
  | 0, _ => .error "yaml: exceeded maximum nesting"
  | n+1, fields => do
    let mut fs := fields.filter (fun f => f.2.1 != "<<")
    if let some (_,_,merge) := fields.find? (fun f => f.2.1 == "<<") then
      let maps := match merge with | .seqn _ xs => xs | m => [m]
      for m in maps do
        let .mapn _ more := m | throw "yaml: map merge requires map or sequence of maps as the value"
        for f in ← mergedFields n more do
          if !(fs.any fun old => old.2.1 == f.2.1) then fs := fs ++ [f]
    return fs

private def extract (nd : Node) : Except String Metadata := do
  let mut ans : Metadata := {}
  let mut errs : List String := []
  match nd with
  | .atom _ _ "null" => pure ()
  | .mapn _ fs =>
    errs := duplicates fs
    if errs.isEmpty then
      for (_,k,v) in ← mergedFields 64 fs do
        match k, v with
        | _, .atom _ _ "null" => pure ()
        | "syntax", .atom _ value _ => ans := {ans with syntaxName := value}
        | "syntax", _ => errs := errs ++ mismatch v "string"
        | "tags", .seqn _ xs =>
          let mut ts := []
          for x in xs do
            match x with
            | .atom _ _ "null" => pure ()
            | .atom _ t _ => ts := t :: ts
            | _ => errs := errs ++ mismatch x "string"
          ans := {ans with tags := ts.reverse}
        | "tags", _ => errs := errs ++ mismatch v "[]string"
        | _, _ => pure ()
  | _ => errs := mismatch nd "sheet.frontmatter"
  if !errs.isEmpty then throw ("yaml: unmarshal errors:\n  " ++ "\n  ".intercalate errs)
  return ans

def parseYaml (s : String) : Except String Metadata := do
  let s ← (Encoding.yamlText (Types.bytes s)).mapError ("yaml: " ++ ·)
  let rows := makeRows 1 ((s.replace "\r\n" "\n").splitOn "\n")
  let (nd,_) ← (readers (rows.length*8+64)).block rows
  let (v,_) ← resolve (s.length+8) nd []
  extract v

/-- Return decoded metadata and the exact body slice. Delimiters use the file's
    newline convention and include their terminating newline. -/
def parse (raw : String) : Except String (Metadata × String) := do
  let delim := if raw.contains "\r\n" then "---\r\n" else "---\n"
  if !raw.startsWith delim then return ({},raw)
  let rest := (raw.drop delim.length).toString
  match rest.splitOn delim with
  | header :: b :: bs =>
    let m ← (parseYaml header).mapError ("failed to unmarshal frontmatter: " ++ ·)
    return (m,delim.intercalate (b::bs))
  | _ => throw "failed to delimit frontmatter"

end Cheat.Frontmatter
