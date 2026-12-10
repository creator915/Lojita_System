import I3Style.ThemeSyntax
import I3Style.ThemeYaml
import I3Style.Types
namespace I3Style.ThemeCodec
open I3Style.ThemeSyntax I3Style.Types

private def norm (k : String) : String :=
  k.trimAscii.toString.toLower.map fun c => if c == '-' || c.isWhitespace then '_' else c

private def compact (k : String) : String := (norm k).replace "_" ""

private def clientSection (k : String) : Bool :=
  ["client","clients","window","windows","decorations","windowdecorations",
   "clientcolors","clientcolours","windowcolors","windowcolours","windowdecorationcolors","windowstyles"].contains (compact k)

private def barSection (k : String) : Bool :=
  ["bar","bars","i3bar","barcolors","barcolours","i3barcolors"].contains (compact k)

private def colorGroup (k : String) : Bool :=
  ["colors","colours"].contains (norm k)

private def paletteGroup (k : String) : Bool :=
  ["palette","colormap","colourmap","variables","vars","definitions","defs"].contains (compact k)

private def wrapper (k : String) : Bool := ["theme","i3","i3wm","config","style"].contains (norm k)

private def metaGroup (k : String) : Bool := ["meta","metadata","info"].contains (norm k)

private abbrev Palette := List (String × String)

private def paletteEntries : Value → Palette
  | .obj ps => ps.filterMap fun (k, v) => v.text?.map (k, ·)
  | _ => []

private def palette : Nat → Value → Palette
  | f+1, .obj ps => ps.flatMap fun (k, v) =>
    if paletteGroup k || colorGroup k then paletteEntries v
    else if wrapper k then palette f v else []
  | _, _ => []

private def wordsAndGaps (s : String) : List String := Id.run do
  let mut rev := []
  let mut buf := []
  for c in s.toList do
    if c.isWhitespace then
      unless buf.isEmpty do rev := String.ofList buf.reverse :: rev
      rev := String.singleton c :: rev
      buf := []
    else buf := c :: buf
  unless buf.isEmpty do rev := String.ofList buf.reverse :: rev
  return rev.reverse

private def withHash (w : String) : String :=
  let x := if w.toLower.startsWith "0x" then (w.drop 2).toString else w
  if [6, 8].contains x.length && x.toList.all (fun c =>
      c.isDigit || ('a' ≤ c.toLower && c.toLower ≤ 'f')) then "#" ++ x
  else w

private def refName (w : String) : String :=
  if w.startsWith "${" && w.endsWith "}" then ((w.drop 2).dropEnd 1).toString
  else if w.startsWith "$" || w.startsWith "@" || w.startsWith "*" then (w.drop 1).toString
  else if w.startsWith "palette." then (w.drop 8).toString
  else if w.startsWith "colors." then (w.drop 7).toString
  else w

private def resolveWord (p : Palette) : Nat → Bool → String → Result String
  | fuel, addHash, w => do
    if w.isEmpty || w.startsWith "#" || w.toList.all Char.isWhitespace then return w
    let some s := (findKey p w).orElse fun _ => findKey p (refName w)
      | return if addHash then withHash w else w
    match fuel with
    | 0 => throw ("cyclic palette reference: " ++ w)
    | f+1 => return String.join (← (wordsAndGaps s).mapM (resolveWord p f true))

private def resolve (p : Palette) (addHash : Bool) (s : String) : Result String := do
  return String.join (← (wordsAndGaps s).mapM (resolveWord p p.length addHash))

-- Component order is i3 argument order, never mapping insertion order.
private def component (k : String) : Option Nat :=
  match (compact k).replace "colour" "color" with
  | "border" | "bordercolor" | "frame" => some 0
  | "background" | "backgroundcolor" | "bg" | "bgcolor" => some 1
  | "text" | "foreground" | "font" | "textcolor" | "foregroundcolor" | "fg" | "fgcolor" => some 2
  | "indicator" | "indicatorcolor" => some 3
  | "childborder" | "childbordercolor" | "child" => some 4
  | _ => none

private def render (p : Palette) : Nat → Bool → Value → Result String
  | _, _, .scalar s => resolve p true s
  | _, components, .literal s => resolve p components s
  | f+1, _, .seq vs => do return String.intercalate " " (← vs.mapM (render p f true))
  | f+1, _, .obj ps => do
    if let some (_, v) := ps.find? fun (k, _) =>
        ["colors","colours","color","colour","values","value","args","arguments","components"].contains (norm k) then
      return ← render p f true v
    let vs := (List.range 5).filterMap fun i => (ps.find? fun (k, _) => component k == some i).map Prod.snd
    if vs.isEmpty then throw "expected border, background, text, or indicator in color mapping"
    return String.intercalate " " (← vs.mapM (render p f true))
  | 0, _, _ => .error "invalid color nesting"

private def clientKey (k : String) : String :=
  match compact k with
  | "focused" | "focus" => "focused"
  | "focusedinactive" | "inactive" => "focused_inactive"
  | "unfocused" | "unfocus" => "unfocused"
  | "focusedtabtitle" => "focused_tab_title"
  | _ => norm k

private def knownClient (k : String) : Bool :=
  ["focused","focused_inactive","unfocused","urgent","placeholder","focused_tab_title"].contains (clientKey k)

private def workKey (k : String) : String :=
  match compact k with
  | "focused" | "focusedworkspace" | "workspacefocused" => "focused_workspace"
  | "active" | "activeworkspace" | "workspaceactive" => "active_workspace"
  | "inactive" | "inactiveworkspace" | "workspaceinactive" => "inactive_workspace"
  | "urgent" | "urgentworkspace" | "workspaceurgent" => "urgent_workspace"
  | "binding" | "bindingmode" | "mode" => "binding_mode"
  | _ => norm k

private def knownBar (k : String) : Bool :=
  ["background","separator","statusline","focused_separator","focused_background","focused_statusline",
   "focused_workspace","active_workspace","inactive_workspace","urgent_workspace","binding_mode"].contains (workKey k)

private inductive Area where | root | client | bar | ws | about
  deriving BEq

private structure State where
  theme : Theme := {}
  bodySeen : Bool := false

private def emit (area : Area) (p : Palette) (n : Nat) (k : String) (v : Value) (s : State) :
    Result State := do
  let isClient := area == .client || (area == .root && knownClient k)
  unless isClient || area == .bar || area == .ws || (area == .root && knownBar k) do return s
  let x ← (render p n false v).mapError fun e => k ++ ": " ++ e
  if isClient then
    let key := "client." ++ clientKey k
    return ⟨{s.theme with client := (key, x) :: s.theme.client}, true⟩
  else
    return ⟨{s.theme with bar := (workKey k, x) :: s.theme.bar}, true⟩

private def keyValue? (ps : Env) : Option (String × Value) := do
  let (name, v) ← ps.find? fun (k, _) => ["name","directive","key","state"].contains (norm k)
  let k ← v.text?
  return (k, .obj (ps.filter fun (x, _) => x != name))

private def pairArea (a : Area) (k : String) : Option Area :=
  if a == .about then none
  else if clientSection k then some .client
  else if barSection k then some .bar
  else if ["workspaces","workspace","workspacecolors","workspacecolours"].contains (compact k) then some .ws
  else if colorGroup k || wrapper k then some a
  else if metaGroup k then some .about
  else none

-- Dotted keys and indented maps share the same section handling.
private def undot (k : String) (v : Value) : String × Value :=
  match k.splitOn "." with
  | h :: h' :: t =>
    if (pairArea .root h).isSome then
      (h, (h' :: t).foldr (fun i x => .obj [(i, x)]) v)
    else (k, v)
  | _ =>
    if (pairArea .root k).isSome then (k, v) else
      let key := norm k
      if key.startsWith "client_" then ("client", .obj [((key.drop 7).toString, v)])
      else if key.startsWith "window_" then ("client", .obj [((key.drop 7).toString, v)])
      else if key.startsWith "bar_" then ("bar", .obj [((key.drop 4).toString, v)])
      else (k, v)

private def walk (p : Palette) (bound : Nat) : Nat → Area → Value → State → Result State
  | 0, _, _, _ => .error "invalid section nesting"
  | f+1, a, node, s => do
    let pair (key : String) (v : Value) (st : State) : Result State := do
      let (k, x) := undot key v
      if (a == .root || a == .about) && ["description","desc"].contains (norm k) then
        if let some d := x.text? then return {st with theme.description := d}
        throw "description must be a string"
      if let some next := pairArea a k then
        let body := st.bodySeen || next == .client || next == .bar || next == .ws
        -- A top-level colors map often contains anchors/variables, not directives.
        if a == .root && colorGroup k then
          if let .obj ps := x then
            let explicitBody := match node with
              | .obj siblings => siblings.any fun (key, y) =>
                let sectionName := (undot key y).1
                clientSection sectionName || barSection sectionName
              | _ => false
            let allDirectives := ps.all fun (z, _) => knownClient z || knownBar z
            let entries := ps.filter fun (z, y) =>
              (pairArea .root (undot z y).1).isSome ||
                (!explicitBody && allDirectives && (knownClient z || knownBar z))
            return ← walk p bound f a (.obj entries) st
          return st
        return ← walk p bound f next x {st with bodySeen := body}
      if paletteGroup k || a == .about then return st
      return ← emit a p bound k x st
    match node with
    | .obj ps =>
      if a == .client || a == .bar || a == .ws then
        if let some (k, v) := keyValue? ps then return ← pair k v s
      ps.foldlM (fun acc (k, v) => pair k v acc) s
    | .seq vs =>
      if let first :: tail := vs then
        if let some k := first.text? then
          if !tail.isEmpty && !k.toList.any Char.isWhitespace &&
              (knownClient k || knownBar k || k.startsWith "client.") then
            return ← pair k (.seq tail) s
      vs.foldlM (fun acc x => walk p bound f a x acc) s
    | .scalar line | .literal line =>
      if line.isEmpty then return s
      let (key, rest) := line.toList.span fun c => !c.isWhitespace
      if rest.isEmpty then throw "expected directive name followed by its colors"
      pair (String.ofList key) (.literal (String.ofList (rest.dropWhile Char.isWhitespace))) s

def decode (contents : String) : Except String Theme := do
  let root ← I3Style.ThemeYaml.parse contents
  let bound := contents.length + 2
  let st ← walk (palette bound root) bound bound .root root {}
  unless st.bodySeen do throw "no client or bar directives in theme"
  return {st.theme with client := st.theme.client.reverse, bar := st.theme.bar.reverse}

private def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then '0'.toNat + n else 'A'.toNat + n - 10)

private def escapeChar (c : Char) : String :=
  if c == '"' then "\\\"" else if c == '\\' then "\\\\"
  else if c == '\n' then "\\n" else if c == '\r' then "\\r" else if c == '\t' then "\\t"
  else if c.toNat < 32 || c.toNat == 127 then
    String.ofList ['\\','x',hexDigit (c.toNat / 16),hexDigit (c.toNat % 16)]
  else String.singleton c

private def quoted (x : String) : String := "\"" ++ String.join (x.toList.map escapeChar) ++ "\""

private def showKey (k : String) : String :=
  if !k.isEmpty && k.toList.all (fun c => c.isAlphanum || c == '_') then k else quoted k

private def emitSection (head : String) (ps : List (String × String)) : String :=
  if ps.isEmpty then head ++ ": {}\n" else
  let keys := ps.map Prod.fst
  let pad := if keys.eraseDups.length == keys.length then "  " else "  - "
  head ++ ":\n" ++ String.join (ps.map fun (k, v) => pad ++ showKey k ++ ": " ++ quoted v ++ "\n")

def encode (t : Theme) : String :=
  let clients := t.client.map fun (k, v) =>
    (if k.startsWith "client." then (k.drop 7).toString else k, v)
  "description: " ++ quoted t.description ++ "\n" ++ emitSection "client" clients ++ emitSection "bar" t.bar

end I3Style.ThemeCodec
