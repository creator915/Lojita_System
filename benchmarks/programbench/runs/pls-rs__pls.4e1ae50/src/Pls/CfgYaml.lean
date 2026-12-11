import LojitaCtx.Posix.Types
namespace Pls.CfgYaml

/-- Data used by the configuration schema. No interpretation of patterns or
icon names takes place at the YAML layer. -/
inductive Value where
  | nil
  | boolean (b : Bool)
  | integer (i : Int)
  | number (text : String)
  | string (s : String)
  | seq (items : List Value)
  | obj (fields : List (String × Value))
  | anchored (name : String) (value : Value)
  | alias (name : String)
  deriving Inhabited

private def trim (s : String) : String := s.trimAscii.toString

private structure Scan where
  quote : Char := '\x00'
  escape : Bool := false
  bracket : Nat := 0
  prevSpace : Bool := true
  deriving Inhabited

private def scan (st : Scan) (c : Char) : Scan :=
  if st.escape then { st with escape := false, prevSpace := false }
  else if st.quote != '\x00' then
    { st with escape := st.quote == '"' && c == '\\',
              quote := if c == st.quote then '\x00' else st.quote, prevSpace := false }
  else
    { quote := if c == '"' || c == '\'' then c else '\x00'
      bracket := if c == '[' || c == '{' then st.bracket+1
        else if c == ']' || c == '}' then st.bracket-1 else st.bracket
      prevSpace := c.isWhitespace }

private def noCommentAux : List Char → Scan → List Char → String
  | [], _, acc => String.ofList acc.reverse
  | c :: cs, st, acc =>
    if c == '#' && st.quote == '\x00' && st.prevSpace then String.ofList acc.reverse
    else noCommentAux cs (scan st c) (c::acc)

private def splitAux (sep : Char) (colonSpace : Bool) :
    List Char → Scan → List Char → List String → List String
  | [], _, acc, parts => (String.ofList acc.reverse :: parts).reverse
  | c :: cs, st, acc, parts =>
    let spl := c == sep && st.quote == '\x00' && st.bracket == 0 &&
      (!colonSpace || (cs.head?.map Char.isWhitespace).getD true)
    if spl then splitAux sep colonSpace cs {} [] (String.ofList acc.reverse :: parts)
    else splitAux sep colonSpace cs (scan st c) (c :: acc) parts

private def split (s : String) (sep : Char) (colonSpace := false) :=
  splitAux sep colonSpace s.toList {} [] []

private def pair? (s : String) (block : Bool) : Option (String × String) :=
  match split s ':' block with
  | k :: v :: vs => some (trim k, trim (String.intercalate ":" (v::vs)))
  | _ => none

private def hexVal (c : Char) : Option Nat :=
  let n := c.toLower.toNat
  if '0'.toNat ≤ n && n ≤ '9'.toNat then some (n - '0'.toNat)
  else if 'a'.toNat ≤ n && n ≤ 'f'.toNat then some (n - 'a'.toNat + 10) else none

private def hex (xs : List Char) : Option Nat :=
  xs.foldlM (fun a c => do return 16*a+(←hexVal c)) 0

private def unescape : Nat → List Char → List Char → Except String String
  | _, [], acc => .ok (String.ofList acc.reverse)
  | 0, _, _ => .error "invalid escape"
  | n+1, '\\' :: c :: rest, acc => do
    let k := if c == 'x' then 2 else if c == 'u' then 4 else if c == 'U' then 8 else 0
    if k != 0 then
      let some u := hex (rest.take k) | throw "invalid hexadecimal escape"
      if rest.length < k then throw "invalid hexadecimal escape"
      unescape n (rest.drop k) (Char.ofNat u :: acc)
    else
      let d ← match c with
        | 'n' => pure '\n' | 'r' => pure '\r' | 't' => pure '\t'
        | 'b' => pure '\x08' | 'f' => pure '\x0c' | '0' => pure '\x00'
        | 'a' => pure '\x07' | 'v' => pure '\x0b' | 'e' => pure '\x1b'
        | 'N' => pure (Char.ofNat 0x85) | '_' => pure (Char.ofNat 0xa0)
        | 'L' => pure (Char.ofNat 0x2028) | 'P' => pure (Char.ofNat 0x2029)
        | '"' | '\\' | '/' | ' ' => pure c
        | _ => throw "found unknown escape character"
      unescape n rest (d :: acc)
  | n+1, c :: cs, acc => unescape n cs (c::acc)

private def inner (s : String) := String.ofList ((s.toList.drop 1).dropLast)

private def stringVal (s : String) : Except String String :=
  if s.startsWith "'" && s.endsWith "'" && s.length ≥ 2 then .ok ((inner s).replace "''" "'")
  else if s.startsWith "\"" && s.endsWith "\"" && s.length ≥ 2 then
    unescape (s.length+1) (inner s).toList []
  else .ok s

private def scalar (s : String) : Except String Value := do
  if s.startsWith "'" || s.startsWith "\"" then return .string (←stringVal s)
  if s.isEmpty || s == "~" || s == "!" || s == "null" || s == "Null" || s == "NULL" then return .nil
  if s == "true" || s == "True" || s == "TRUE" then return .boolean true
  if s == "false" || s == "False" || s == "FALSE" then return .boolean false
  if let some i := s.toInt? then return .integer i
  if s.startsWith "0x" then
    if let some u := hex (s.toList.drop 2) then return .integer (Int.ofNat u)
  if let [a,b] := s.splitOn "." then
    if a.toInt?.isSome && b.toNat?.isSome then return .number s
  return .string s

private structure Line where
  number : Nat
  indent : Nat
  body : String
  deriving Inhabited

private def rawLines (s : String) : List Line :=
  ((s.splitOn "\n").zipIdx.filterMap fun (raw,i) =>
    let t := noCommentAux raw.toList {} []
    let n := (t.toList.takeWhile (· == ' ')).length
    let val := trim t
    if val.isEmpty then none else some ⟨i+1,n,val⟩)

private def coalesceAux : List Line → Option (Line × Scan) → List Line → List Line
  | [], none, acc => acc.reverse
  | [], some (p,_), acc => (p::acc).reverse
  | l :: ls, pend, acc =>
    let (p,st) := match pend with
      | none => (l, ({} : Scan))
      | some (r,q) => ({ r with body := r.body ++ " " ++ l.body },q)
    let st' := l.body.toList.foldl scan st
    if st'.bracket == 0 && st'.quote == '\x00' then coalesceAux ls none (p::acc)
    else coalesceAux ls (some (p,st')) acc

private def anchorPart? (s : String) : Option (String × String) := do
  if !s.startsWith "&" then none else
    let rest := s.toList.drop 1
    let name := rest.takeWhile (fun c => !c.isWhitespace && !",[]{}".contains c)
    if name.isEmpty then none else some (String.ofList name, trim (String.ofList (rest.drop name.length)))

private structure EndPos where
  line : Nat
  col : Nat
  flowLine : Nat

private def escapedEnd (q : Char) (s : String) : Bool :=
  q == '"' && (((s.toList.dropLast.reverse.takeWhile (· == '\\')).length % 2) == 1)

private def escapeSite : List Char → Nat → Nat
  | [], i => i
  | '\\' :: c :: cs, i =>
    let n := if c == 'x' then 2 else if c == 'u' then 4 else if c == 'U' then 8 else 0
    if n > 0 then
      if (cs.take n).length < n || (hex (cs.take n)).isNone then i+2
      else escapeSite cs (i+2)
    else if "bnrft0aveN_LP\"\\/ ".contains c then escapeSite cs (i+2) else i
  | _ :: cs, i => escapeSite cs (i+1)

private def quoted (s : String) (q : Char) (pos : Line) (endPos : EndPos) : Except String Value := do
  let startCol := pos.indent + 1
  let site := if pos.number == 1 && startCol == 1 then "" else s!" at line {pos.number} column {startCol}"
  if s.length < 2 || s.toList.getLast? != some q || escapedEnd q s then
    throw s!"found unexpected end of stream at line {endPos.line} column {endPos.col}, while scanning a quoted scalar{site}"
  match stringVal s with
  | .ok v => return .string v
  | .error msg =>
    let idx := escapeSite (inner s).toList 1
    let msg := if msg == "invalid hexadecimal escape" then "did not find expected hexadecimal number" else msg
    throw s!"{msg} at line {pos.number} column {startCol+idx}, while parsing a quoted scalar{site}"

private def parseInline (endPos : EndPos) (pos : Line) : Nat → String → Except String Value
  | 0, _ => .error "invalid nested flow collection"
  | fuel+1, raw => do
    let s := trim raw
    if let some q := s.toList.head? then
      if q == '\'' || q == '"' then return ← quoted s q pos endPos
    if let some (name, v) := anchorPart? s then
      return .anchored name (← parseInline endPos pos fuel v)
    if s.startsWith "*" then return .alias ((s.drop 1).toString)
    let seq := s.startsWith "["
    if !(seq || s.startsWith "{") then return ←scalar s
    if !(s.endsWith (if seq then "]" else "}")) then
      if (s.toList.drop 1).isEmpty || s.endsWith "["
          || s.endsWith "{" || s.endsWith "," || s.endsWith ":" then
        throw s!"did not find expected node content at line {endPos.flowLine} column 1, while parsing a flow node"
      let note := if seq then "did not find expected ',' or ']'" else "did not find expected ',' or '}'"
      let what := if seq then "sequence" else "mapping"
      throw s!"{note} at line {endPos.flowLine} column 1, while parsing a flow {what} at line {pos.number} column {pos.indent+1}"
    let members := (split (inner s) ',').filter fun a => !(trim a).isEmpty
    if seq then return .seq (←members.mapM (parseInline endPos pos fuel))
    let items ← members.mapM fun m => do
      let (k,v) := (pair? m false).getD (trim m, "")
      return (←stringVal k, ←parseInline endPos pos fuel v)
    return .obj items

private def isItem (s : String) := s == "-" || s.startsWith "- "

/-- Partition a block into its fields/items, retaining indented values and
indentless sequence values. The second list in each group is source order. -/
private def group (newGroup : Line → Bool) (ls : List Line) : List (Line × List Line) :=
  let rev := ls.foldl (init := ([] : List (Line × List Line))) fun acc l =>
    match acc with
    | [] => [(l,[])]
    | (h,sub)::more => if newGroup l then (l,[])::acc else (h,l::sub)::more
  rev.reverse.map fun (h,sub) => (h,sub.reverse)

private def parseBlock (endPos : EndPos) : Nat → List Line → Except String Value
  | _, [] => .ok .nil
  | 0, _ => .error "invalid indentation in YAML input"
  | fuel+1, l :: ls => do
    if let some (name, body) := anchorPart? l.body then
      let sub := if body.isEmpty then ls else {l with body} :: ls
      return .anchored name (← parseBlock endPos fuel sub)
    if isItem l.body then
      let gs := group (fun e => e.indent == l.indent && isItem e.body) (l :: ls)
      let items ← gs.mapM fun (a,sub) => do
        let v := trim (String.ofList (a.body.toList.drop 1))
        let children := if v.isEmpty then sub else
          { a with body := v, indent := a.indent + 1 + (a.body.toList.drop 1 |>.takeWhile (· == ' ')).length } :: sub
        parseBlock endPos fuel children
      return .seq items
    if (pair? l.body true).isSome then
      let gs := group (fun e => e.indent == l.indent && !(isItem e.body)) (l :: ls)
      let fields ← gs.mapM fun (a,sub) => do
        let some (k,v) := pair? a.body true
          | throw "did not find expected key, while parsing a block mapping"
        if k.isEmpty then throw "did not find expected key, while parsing a block mapping"
        let pos := { a with indent := a.indent + a.body.length - v.length }
        let val ← if v.isEmpty then parseBlock endPos fuel sub
          else if let some (name, body) := anchorPart? v then do
            let children := if body.isEmpty then sub else {pos with body} :: sub
            pure (.anchored name (← parseBlock endPos fuel children))
          else if v == "|" || v == ">" || v == "|-" || v == ">-" then
            pure (.string ((String.intercalate (if v.startsWith ">" then " " else "\n") (sub.map (·.body))) ++
              (if v.endsWith "-" then "" else "\n")))
          else
            let s := String.intercalate " " (v :: sub.map (·.body))
            parseInline endPos pos (s.length+1) s
        return (←stringVal k, val)
      return .obj fields
    let s := String.intercalate " " ((l::ls).map (·.body))
    parseInline endPos l (s.length+1) s

private def aliasError (source name : String) : String := Id.run do
  let needle := "*" ++ name
  for (line,num) in (source.splitOn "\n").zipIdx do
    if line.contains needle then
      let col := (line.splitOn needle).headD ""
      return s!"unknown anchor at line {num+1} column {col.length+1}"
  return "unknown anchor"

private abbrev Anchors := List (String × Value)

-- YAML aliases refer to earlier events in this document, not to rules in
-- another configuration file. Keep their values shared rather than replaying
-- the defining text, and resolve collections in source order.
private def resolveValue (source : String) : Nat → Value → Anchors → Except String (Value × Anchors)
  | 0, _, _ => .error "invalid nesting in configuration"
  | k+1, .anchored key val, defs => do
    let (val',defs') ← resolveValue source k val defs
    return (val', (key,val') :: defs')
  | _, .alias key, defs => do
    let some v := defs.lookup key | throw (aliasError source key)
    return (v, defs)
  | k+1, .seq vals, defs => do
    let (rev,defs') ← vals.foldlM (init := (([] : List Value), defs)) fun (acc,d) v => do
      let (x,d') ← resolveValue source k v d
      return (x :: acc, d')
    return (.seq rev.reverse, defs')
  | k+1, .obj fields, defs => do
    let (rev,defs') ← fields.foldlM (init := (([] : List (String × Value)), defs)) fun (acc,d) (n,v) => do
      let (x,d') ← resolveValue source k v d
      return ((n,x) :: acc, d')
    return (.obj rev.reverse, defs')
  | _, v, defs => .ok (v,defs)

/-- Decode the block and flow collection syntax used by pls configuration
files. In particular quoted regular expressions remain strings. -/
def parse (s : String) : Except String Value := do
  let ls := rawLines s
  let ls := match ls with | [] => [] | h::t => if h.body == "---" then t else ls
  if ls.any (fun l => l.body == "---") then
    throw "deserializing from YAML containing more than one document is not supported"
  let ls := coalesceAux (ls.takeWhile (·.body != "...")) none []
  if ls.isEmpty then return .obj []
  let sourceLines := s.splitOn "\n"
  let eof : EndPos := ⟨sourceLines.length, (sourceLines.getLast?.getD "").length + 1,
    sourceLines.length + (if s.endsWith "\n" then 0 else 1)⟩
  let depth := ls.length*2 + s.length + 2
  let doc ← parseBlock eof depth ls
  return (← resolveValue s depth doc []).1

end Pls.CfgYaml
