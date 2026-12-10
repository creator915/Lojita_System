import Style.Types
namespace Style.ThemeFile
open Style.Types

private inductive Value where
  | atom (s : String)
  | obj (xs : List (String × Value))
  | seq (xs : List Value)
  | mark (key : String) (v : Value)
  deriving Inhabited

private abbrev Chars := List Char
private def trim (s : String) := s.trimAscii.toString
private def spaces (cs : Chars) := cs.dropWhile Char.isWhitespace

private def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then some (10 + c.toLower.toNat - 'a'.toNat)
  else none

private def hexEscape (cs : Chars) (n : Nat) : Except String Char := do
  let ds := cs.take n
  if ds.length != n then throw "short hex escape"
  let some v := ds.foldlM (fun a c => (hexDigit c).map (fun d => 16*a+d)) 0
    | throw "invalid hex escape"
  if v > 0x10ffff || (0xd800 ≤ v && v ≤ 0xdfff) then throw "invalid Unicode scalar"
  return Char.ofNat v

private def escapeChar (c : Char) : Option Char :=
  match c with
  | '0' => some (Char.ofNat 0) | 'n' => some '\n' | 't' => some '\t' | 'r' => some '\r'
  | 'b' => some (Char.ofNat 8) | 'f' => some (Char.ofNat 12)
  | '"' | '\\' | '/' | ' ' => some c
  | _ => none

private def quoted (q : Char) : Nat → Chars → Chars → Except String (String × Chars)
  | 0, _, _ | _, [], _ => .error "unterminated quoted scalar"
  | n+1, c::cs, acc => do
    if c == q then
      if q == '\'' && cs.head? == some q then return ← quoted q n (cs.drop 1) (q::acc)
      return (String.ofList acc.reverse, cs)
    if q == '"' && c == '\\' then
      let e::rest := cs | throw "trailing backslash"
      let k := if e == 'x' then 2 else if e == 'u' then 4 else if e == 'U' then 8 else 0
      if k != 0 then
        let d ← hexEscape rest k
        return ← quoted q n (rest.drop k) (d::acc)
      let some d := escapeChar e | throw "unsupported escape"
      return ← quoted q n rest (d::acc)
    quoted q n cs (c::acc)

private def quoteText (s : String) : String := "\"" ++ String.join (s.toList.map fun c =>
  match c with
  | '\\' => "\\\\" | '"' => "\\\"" | '\n' => "\\n" | '\r' => "\\r" | '\t' => "\\t"
  | _ => if c.toNat < 32 || (0x7f ≤ c.toNat && c.toNat ≤ 0x9f) then
            let hex := "0123456789abcdef".toList
            String.ofList ['\\','x', hex[c.toNat / 16]?.getD '0', hex[c.toNat % 16]?.getD '0']
         else String.singleton c) ++ "\""

-- A bare #RGB[A] or #RRGGBB[AA] token in a value is accepted as a color.
private def hexTail (cs : Chars) : Bool :=
  let (ds, rest) := cs.span (fun c => (hexDigit c).isSome)
  [3,4,6,8].contains ds.length &&
    (rest.head?.all fun c => c.isWhitespace || [',',']','}'].contains c)

private def scanLine (q : Option Char) (gap : Bool) (depth : Int) (acc : Chars) : Chars → String × Int
  | [] => (trim (String.ofList acc.reverse), depth)
  | '\\'::d::cs =>
    if q == some '"' then scanLine q false depth (d::'\\'::acc) cs
    else scanLine q false depth ('\\'::acc) (d::cs)
  | '\''::'\''::cs =>
    if q == some '\'' || (q.isNone && gap) then scanLine q false depth ('\''::'\''::acc) cs
    else scanLine q false depth ('\''::acc) ('\''::cs)
  | c::cs =>
    if q.isSome then scanLine (if q == some c then none else q) false depth (c::acc) cs
    else if c == '#' && gap && !hexTail cs then (trim (String.ofList acc.reverse), depth)
    else scanLine (if gap && (c == '"' || c == '\'') then some c else none)
      (c.isWhitespace || [':',',','[','{','-'].contains c)
      (if c == '[' || c == '{' then depth+1 else if c == ']' || c == '}' then depth-1 else depth)
      (c::acc) cs

private def clean (s : String) (depth : Int := 0) : String × Int :=
  let t := trim s
  if depth == 0 && t.startsWith "#" then ("", depth) else scanLine none true depth [] t.toList

private def splitKey (cs : Chars) (inner : Bool := false) : Except String (Option (String × Chars)) := do
  let (key, tail) ← match cs with
    | q::rest => if q == '"' || q == '\'' then quoted q (rest.length+1) rest []
                 else pure ((String.ofList (cs.takeWhile (· != ':'))),
                            cs.dropWhile (· != ':'))
    | [] => pure ("", [])
  if inner && !cs.head?.any (fun c => c == '"' || c == '\'') &&
      key.toList.any (fun c => [',','[',']','{','}'].contains c) then throw "invalid flow key"
  match spaces tail with
  | ':'::rest => if (trim key).isEmpty then throw "empty mapping key" else return some (trim key, spaces rest)
  | _ => return none

private def anchorOf (cs : Chars) : Option (String × Chars) :=
  match cs with
  | '&'::rest =>
    let (name, tail) := rest.span (fun c => !c.isWhitespace && ![',','[',']','{','}'].contains c)
    some (String.ofList name, spaces tail)
  | _ => none

private def flowPlain (brace : Bool) (acc : Chars) : Chars → String × Chars
  | [] => (trim (String.ofList acc.reverse), [])
  | '$'::'{'::cs => flowPlain true ('{'::'$'::acc) cs
  | c::cs =>
    if brace && c == '}' then flowPlain false (c::acc) cs
    else if [',',']','}'].contains c then (trim (String.ofList acc.reverse), c::cs)
    else flowPlain brace (c::acc) cs

private abbrev Parsed := Except String (Value × Chars)

mutual
  private def flow : Nat → Bool → Chars → Parsed
    | 0, _, _ => .error "incomplete flow value"
    | n+1, inner, cs => do
      if let some (key, tail) := anchorOf cs then
        if key.isEmpty then throw "empty anchor"
        let (v, rest) ← flow n inner tail
        return (.mark key v, rest)
      match cs with
      | '['::tail => arrayVals n (spaces tail) []
      | '{'::tail => objectVals n (spaces tail) []
      | q::tail =>
        if q == '\'' || q == '"' then
          let (s, rest) ← quoted q (tail.length+1) tail []
          return (.atom s, spaces rest)
        if !inner then return (.atom (trim (String.ofList cs)), [])
        let (s, rest) := flowPlain false [] cs
        if s.isEmpty then throw "missing flow value"
        if s.contains ": " || s.contains ":\t" then throw "expected comma before mapping entry"
        return (.atom s, rest)
      | [] => if inner then throw "missing flow value" else return (.atom "", [])

  private def arrayVals : Nat → Chars → List Value → Parsed
    | _, ']'::rest, acc => .ok (.seq acc.reverse, spaces rest)
    | 0, _, _ => .error "unclosed sequence"
    | n+1, cs, acc => do
      let (v, tail) ← flow n true cs
      match tail with
      | ','::rest => arrayVals n (spaces rest) (v::acc)
      | ']'::rest => return (.seq (v::acc).reverse, spaces rest)
      | _ => throw "expected ',' or ']'"

  private def objectVals : Nat → Chars → List (String × Value) → Parsed
    | _, '}'::rest, acc => .ok (.obj acc.reverse, spaces rest)
    | 0, _, _ => .error "unclosed mapping"
    | n+1, cs, acc => do
      let some (key, tail) ← splitKey cs true | throw "expected mapping key with ':'"
      let (v, rest) ← flow n true tail
      match rest with
      | ','::more => objectVals n (spaces more) ((key,v)::acc)
      | '}'::more => return (.obj ((key,v)::acc).reverse, spaces more)
      | _ => throw "expected ',' or '}'"
end

private def inlineVal (cs : Chars) : Except String Value := do
  let (v, []) ← flow (2*cs.length+4) false cs | throw "unexpected text after value"
  return v

private structure Row where
  num : Nat
  col : Nat
  body : String
  deriving Inhabited

private def row (s : String) (i : Nat) : Row :=
  let line := (s.dropSuffix "\r").toString
  let (pad,cs) := line.toList.span (· == ' ')
  ⟨i+1,pad.length,String.ofList cs⟩

private def dash? (s : String) : Option Chars :=
  match s.toList with
  | '-'::cs => if cs.head?.all Char.isWhitespace then some (spaces cs) else none
  | _ => none

private def blockText (style : String) (rs : List Row) : String := Id.run do
  let nonempty := rs.filter (fun r => !r.body.isEmpty)
  let col := nonempty.foldl (fun i r => min i r.col) (nonempty.head?.map (·.col) |>.getD 0)
  let ss := rs.map fun r => if r.body.isEmpty then "" else String.ofList (List.replicate (r.col-col) ' ') ++ r.body
  let folded := style.startsWith ">"
  let mut parts := []
  let mut prev := ""
  for s in ss do
    let sep := if parts.isEmpty then "" else if !folded || prev.startsWith " " || s.startsWith " " then "\n"
               else if s.isEmpty then "\n" else if prev.isEmpty then "" else " "
    parts := s :: sep :: parts
    prev := s
  let raw := if ss.isEmpty then "" else String.join parts.reverse ++ "\n"
  let clipped := String.ofList ((raw.toList.reverse.dropWhile (· == '\n')).reverse)
  if style.endsWith "+" then return raw
  if style.endsWith "-" || clipped.isEmpty then return clipped
  return clipped ++ "\n"

private def flowStart (s : String) : Bool := Id.run do
  let cs := (dash? s).getD s.toList
  let openFlow := fun (xs : Chars) => xs.head?.any (fun c => c == '[' || c == '{')
  if openFlow cs then return true
  let v := ((splitKey cs).toOption.join.map Prod.snd).getD cs
  return openFlow (((anchorOf v).map Prod.snd).getD v)

private def joinFlow (depth : Int) (parts : List String) : List Row → Except String (String × List Row)
  | [] => .error "unclosed flow collection"
  | r::rs => do
    let (s,d) := clean r.body depth
    if d ≤ 0 then return (String.intercalate " " (s::parts).reverse, rs)
    joinFlow d (s::parts) rs

private def prepare : Nat → List Row → Except String (List Row)
  | _, [] => pure []
  | 0, _ => .error "incomplete document"
  | n+1, r::rs => do
    let (body,depth) := clean r.body
    if body == "" then return ← prepare n rs
    if r.body.startsWith "\t" then throw s!"line {r.num}: tab in indentation"
    if depth > 0 && flowStart body then
      let (s, rest) ← (joinFlow depth [body] rs).mapError fun e => s!"line {r.num}: {e}"
      return {r with body := s} :: (← prepare n rest)
    if let .ok (some (k,cs)) := splitKey body.toList then
      let h := String.ofList cs
      if ["|", "|-", "|+", ">", ">-", ">+"].contains h then
        let (kids, rest) := rs.span fun l => l.body.isEmpty || l.col > r.col
        let rest' ← prepare n rest
        return {r with body := quoteText k ++ ": " ++ quoteText (blockText h kids)} :: rest'
    return {r with body} :: (← prepare n rs)

private def block : Nat → List Row → Except String Value
  | _, [] => pure (.obj [])
  | 0, _ => .error "incomplete block"
  | n+1, r::rs => do
    let ds := dash? r.body
    let cs := ds.getD r.body.toList
    let mapping ← if ds.isSome || cs.head?.any (fun c => c == '[' || c == '{') then pure none
                  else (splitKey cs).mapError fun e => s!"line {r.num}: {e}"
    let val := mapping.map Prod.snd |>.getD cs
    let anchor := anchorOf val
    if anchor.any (fun x => x.1.isEmpty) then throw s!"line {r.num}: empty anchor"
    let content := anchor.map Prod.snd |>.getD val
    let (kids, rest) := rs.span fun l => l.col > r.col ||
      (l.col == r.col && mapping.isSome && content.isEmpty && (dash? l.body).isSome)
    if rest.head?.any (fun l => l.col != r.col) then throw s!"line {r.num}: inconsistent indentation"
    let itemMap := ds.isSome && !cs.head?.any (fun c => ['{','[','&'].contains c) &&
      ((splitKey cs).toOption.join.isSome)
    let v ← if itemMap then block n ({r with col := r.col+2, body := String.ofList cs}::kids)
            else if content.isEmpty && !kids.isEmpty then block n kids
            else if kids.isEmpty then (inlineVal content).mapError fun e => s!"line {r.num}: {e}"
            else throw s!"line {r.num}: scalar cannot have nested fields"
    let v := match anchor with | some (k,_) => Value.mark k v | none => v
    if mapping.isNone && ds.isNone then
      if !rest.isEmpty then throw s!"line {r.num}: expected key: value"
      return v
    let tail ← block n rest
    match mapping, tail with
    | some (k,_), .obj xs => return .obj ((k,v)::xs)
    | none, .seq xs => return .seq (v::xs)
    | none, .obj [] => return .seq [v]
    | _, _ => throw s!"line {r.num}: mixed mapping and sequence"

private def syntaxTree (src : String) : Except String Value := do
  let s := (src.dropPrefix (String.singleton (Char.ofNat 0xfeff))).toString
  let ls := s.splitOn "\n"
  let ls := if s.endsWith "\n" then ls.dropLast else ls
  let rows ← prepare (ls.length+1) (ls.zipIdx.map (fun (l,i) => row l i))
  let rows := if rows.head?.any (fun r => r.col == 0 && r.body == "---") then rows.drop 1 else rows
  let rows := if rows.getLast?.any (fun r => r.col == 0 && r.body == "...") then rows.dropLast else rows
  if rows.any (fun r => r.col == 0 && (r.body == "---" || r.body == "...")) then throw "expected one theme document"
  if rows.isEmpty then throw "empty theme"
  block (2*rows.length+2) rows

private abbrev Env := List (String × Value)
private def norm (s : String) := (trim s).toLower.replace "-" "_"
private def palettes := ["palette", "palettes", "color_palette", "colour_palette", "colors", "colours", "vars", "variables", "base", "definitions"]
private def wrappers := ["theme", "style", "i3", "metadata", "meta"]
private def clients := ["client", "clients", "window", "windows", "client_colors", "window_colors"]
private def bars := ["bar", "bars", "i3bar", "bar_colors"]

-- Some palettes and section lists use {name: ..., value: ...} records.
private def namedItem (v : Value) : Value := Id.run do
  let .obj xs := v | return v
  let some (tag, .atom key) := xs.find? (fun x => ["name","key","class","state"].contains x.1)
    | return v
  match xs.filter (fun x => x.1 != tag) with
  | [] => return v
  | [(k,x)] => return .obj [(key, if ["value","color","colors","values"].contains k then x else .obj [(k,x)])]
  | rest => return .obj [(key,.obj rest)]

private def varName (s : String) : String :=
  if s.startsWith "${" && s.endsWith "}" then ((s.drop 2).dropEnd 1).toString
  else if ["$", "*", "@"].any (fun p => s.startsWith p) then (s.drop 1).toString else s

-- Gather anchors anywhere and symbolic names under palette/variables maps. Lookups are
-- order-independent, so palette declarations can follow the colors that use them.
private def symbols : Nat → Bool → Option String → Value → Env → Env
  | 0, _, _, _, acc => acc
  | n+1, top, pre, .mark k v, acc => symbols n top pre v (("*" ++ k,v)::acc)
  | n+1, top, pre, .seq vs, acc => vs.foldl (fun e v => symbols n top pre (if pre.isSome then namedItem v else v) e) acc
  | n+1, top, pre, .obj xs, acc => xs.foldl (fun e (key,v) => Id.run do
      let k := varName key
      let sub := pre.map fun p => if p.isEmpty then k else p ++ "." ++ k
      let mut e := e
      if let some p := sub then e := (p,v)::e
      else if top && !(["name","description"] ++ clients ++ bars ++ wrappers ++ palettes).contains (norm key) then
        if let .atom _ := v then e := (k,v)::e
      return symbols n (top && wrappers.contains (norm key))
        (if top && palettes.contains (norm key) then some "" else sub) v e) acc
  | _, _, _, .atom _, acc => acc

private def words (s : String) : List String :=
  ((String.ofList (s.toList.map fun c => if c.isWhitespace then ' ' else c)).splitOn " ").filter (!·.isEmpty)

private def findRef (env : Env) (s : String) : Option (String × Value) := do
  let k := varName s
  if s.startsWith "*" then
    if let some v := env.lookup s then return (s,v)
  if let some v := env.lookup k then return (k,v)
  if let some v := env.lookup ("*" ++ k) then return ("*" ++ k,v)
  let ns::ks := k.splitOn "." | none
  if !palettes.contains (norm ns) || ks.isEmpty then none else
    let p := String.intercalate "." ks
    (env.lookup p).map fun v => (p,v)

private def setPair {α : Type} (k : String) (v : α) : List (String × α) → List (String × α)
  | [] => [(k,v)]
  | x::xs => if x.1 == k then (k,v)::xs else x::setPair k v xs

private def ordered {α : Type} (order : List String) (xs : List (String × α)) : List (String × α) :=
  order.flatMap (fun k => (xs.lookup k).toList.map ((k, ·))) ++ xs.filter (fun x => !order.contains x.1)

private def clientOrder := ["focused","focused_inactive","unfocused","urgent"]
private def barOrder := ["separator","background","statusline","focused_workspace","active_workspace","inactive_workspace","urgent_workspace"]
private def slotOrder := ["border","background","text","indicator","child_border"]
private def slot (k : String) : String :=
  match (norm k).replace "_" "" with
  | "bordercolor" => "border"
  | "bg" | "back" | "bgcolor" | "backgroundcolor" => "background"
  | "fg" | "foreground" | "color" | "textcolor" | "foregroundcolor" => "text"
  | "ind" | "indicatorcolor" => "indicator"
  | "childborder" | "childbordercolor" | "child" => "child_border"
  | _ => norm k

private abbrev ReadM := StateT Nat (Except String)
private def spend (cost : Nat := 1) : ReadM Unit := do
  let budget ← get
  if cost > budget then throw "theme expansion too large"
  set (budget - cost)

-- Accept mapping sequences as well as mappings (including YAML << merges).
private def bindings (env : Env) : Nat → List String → Value → ReadM Env
  | 0, _, _ => throw "mapping nesting too deep"
  | n+1, seen, node => do
    spend
    match node with
    | .mark _ v => bindings env n seen v
    | .obj xs =>
      if !(xs.any (fun x => x.1 == "<<")) then return xs
      let mut merged := []
      for (_,v) in xs.filter (fun x => x.1 == "<<") do
        let base ← bindings env n seen v
        -- Earlier members of a YAML merge sequence have priority.
        for (k,x) in base do
          if (merged.lookup k).isNone then merged := (k,x)::merged
      return (xs.filter (fun x => x.1 != "<<")).foldl (fun a (k,x) => setPair k x a) merged.reverse
    | .seq vs =>
      if let .atom k :: more := vs then
        if (words k).length == 1 && !k.startsWith "*" && !more.isEmpty then return [(k,.seq more)]
      return (← vs.mapM (fun x => bindings env n seen (namedItem x))).flatten
    | .atom s =>
      if let some (k,v) := findRef env s then
        if seen.contains k then throw ("cyclic mapping: " ++ k)
        return ← bindings env n (k::seen) v
      match words s with
      | [] => return []
      | k::v::vs => return [(k, .atom (String.intercalate " " (v::vs)))]
      | _ => throw ("expected mapping, got: " ++ s)

private def resolve (env : Env) : Nat → List String → Value → ReadM (List String)
  | 0, _, _ => throw "color nesting too deep"
  | n+1, seen, node => do
    spend
    match node with
    | .mark _ v => resolve env n seen v
    | .atom s =>
      spend (s.length+1)
      return (← (words s).mapM fun w => do
        if let some (k,v) := findRef env w then
          if let .atom a := v then
            if a == k && k == w then return [w]
          if seen.contains k then throw ("cyclic color reference: " ++ k)
          return ← resolve env n (k::seen) v
        if w.startsWith "*" then throw ("unknown color alias: " ++ w)
        return [w]).flatten
    | .obj _ =>
      let xs ← bindings env (n+1) seen node
      let bySlot := xs.foldl (fun a (k,v) => setPair (slot k) v a) []
      return (← (ordered slotOrder bySlot).mapM fun (_,v) => resolve env n seen v).flatten
    | .seq vs =>
      if !vs.isEmpty && vs.all (fun | .obj _ => true | _ => false) then
        return ← resolve env n seen (.obj (← bindings env n seen node))
      return (← vs.mapM (resolve env n seen)).flatten

private inductive Scope where | root | colorRoot | client | bar | workspaces
  deriving BEq

private structure Gather where
  name : String := ""
  description : String := ""
  client : Env := []
  bar : Env := []
  recognized : Bool := false

private def dots (key : String) (v : Value) : String × Value :=
  match key.splitOn "." with
  | [] => ("", v)
  | k::ks => (norm k, ks.foldr (fun s x => .obj [(s,x)]) v)

private def addField (k : String) (v : Value) (fields : Env) : Env :=
  -- Dotted assignments such as client.focused.text merge into the same group.
  match fields.lookup k, v with
  | some (.obj a), .obj b => setPair k (.obj (a++b)) fields
  | _, _ => setPair k v fields

private def metadata : Value → Except String String
  | .atom s => .ok s
  | .mark _ v => metadata v
  | _ => .error "metadata must be a string"

private def isContainer : Value → Bool
  | .mark _ v => isContainer v
  | .atom _ => false
  | _ => true

private def walk (env : Env) : Nat → Scope → Value → Gather → ReadM Gather
  | 0, _, _, _ => throw "theme nesting too deep"
  | n+1, scope, v, init => do
    let mut g := init
    for (key, rhs) in ← bindings env (n+1) [] v do
      let (k,x) := dots key rhs
      if scope == .root || scope == .colorRoot then
        if scope == .colorRoot && !isContainer x then continue
        if scope == .root && (k == "name" || k == "description") then
          let s ← liftM (metadata x)
          g := if k == "name" then {g with name := s, recognized := true}
               else {g with description := s, recognized := true}
        else if clients.contains k then g ← walk env n .client x {g with recognized := true}
        else if bars.contains k then g ← walk env n .bar x {g with recognized := true}
        else if scope == .root && wrappers.contains k then g ← walk env n .root x g
        else if ["colors","colours"].contains k then
          if let .obj _ := x then g ← walk env n .colorRoot x g
      else if k == "colors" || k == "colours" ||
              (scope == .client && clients.contains k) || (scope == .bar && bars.contains k) then
        g ← walk env n scope x g
      else if scope == .bar && ["workspaces","workspace"].contains k then
        g ← walk env n .workspaces x g
      else if scope == .client then g := {g with client := addField k x g.client}
      else
        let field := if scope == .workspaces && !k.endsWith "_workspace" then k ++ "_workspace" else k
        g := {g with bar := addField field x g.bar}
    return g

-- Theme authors may spell a literal six- or eight-digit RGB[A] value without '#'.
private def i3Color (s : String) : String :=
  if [6,8].contains s.length && s.toList.all (fun c => (hexDigit c).isSome) then "#" ++ s else s

private def project (env : Env) (depth : Nat) (v : Value) : ReadM Theme := do
  let g ← walk env depth .root v {}
  if !g.recognized then throw "no theme metadata, client, or bar section"
  let fields := fun (order : List String) (xs : Env) => (ordered order xs).mapM fun (k,x) => do
    let colors ← resolve env depth [] x
    return (k, String.intercalate " " (colors.map i3Color))
  return {name := g.name, description := g.description, client := ← fields clientOrder g.client,
          bar := ← fields barOrder g.bar}

/-- Parse a theme document. Colors are flattened to i3's positional argument order. -/
def parse (src : String) : Except String Theme := do
  let tree ← syntaxTree src
  let depth := 2*src.length+8
  let env := symbols depth true none tree []
  return (← (project env depth tree).run (32*src.length+256)).1

private def fieldKey (k : String) : String :=
  if !k.isEmpty && k.toList.all (fun c => c.isAlphanum || c == '_' || c == '-') then k else quoteText k

private def renderSection (sectionName : String) (order : List String) (fields : Fields) : String :=
  if fields.isEmpty then sectionName ++ ": {}\n"
  else sectionName ++ ":\n" ++ String.join ((ordered order fields).map fun (k,v) =>
    let val := match words v with
               | a::b::bs => "[" ++ String.intercalate ", " ((a::b::bs).map quoteText) ++ "]"
               | _ => quoteText v
    "  " ++ fieldKey k ++ ": " ++ val ++ "\n")

/-- Emit ordinary YAML: quoted single colors, flow sequences for positional groups. -/
def render (th : Theme) : String :=
  "name: " ++ quoteText th.name ++ "\ndescription: " ++ quoteText th.description ++ "\n" ++
    renderSection "bar" barOrder th.bar ++ renderSection "client" clientOrder th.client

end Style.ThemeFile
