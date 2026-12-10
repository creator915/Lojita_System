import CapsLog.Types
namespace CapsLog.View.Theme
open CapsLog.Types

-- These strings are numeric SGR parameters, never escape sequences. All
-- configuration passes through the color/flag parsers before reaching a span.
abbrev Ink := String

def combine (a b : Ink) : Ink := if a == "" then b else if b == "" then a else a ++ ";" ++ b

private def number (s : String) (limit : Nat) : Option Nat := do
  let v := s.trimAscii.toString
  if v.length > 3 then none else
    let n ← v.toNat?
    if n <= limit then some n else none

private def args (s f : String) : Option (List String) :=
  if s.startsWith (f ++ "(") && s.endsWith ")" then
    some (((s.drop (f.length+1)).dropEnd 1).toString.splitOn ",")
  else none

private def hexVal (c : Char) : Option Nat :=
  if '0' <= c && c <= '9' then some (c.toNat - '0'.toNat)
  else if 'a' <= c && c <= 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

private def hexPair (a b : Char) : Option Nat := do
  return (← hexVal a) * 16 + (← hexVal b)

private def ansiNames := ["black", "red", "green", "yellow", "blue", "magenta", "cyan", "white",
  "brightblack", "brightred", "brightgreen", "brightyellow", "brightblue", "brightmagenta",
  "brightcyan", "brightwhite"]

private def code16 (s : String) (bg : Bool) : Option Ink := do
  let s := s.trimAscii.toString
  let n ← (number s 15).orElse fun _ =>
    let idx := ansiNames.idxOf s
    if idx < 16 then some idx else none
  let base := if bg then 40 else 30
  return toString (if n < 8 then base+n else base+60+n-8)

def color (value : String) (bg : Bool := false) : Option Ink := do
  let s := value.trimAscii.toString.toLower
  let ext := if bg then "48" else "38"
  let rgb (r g b : Nat) := ext ++ ";2;" ++ toString r ++ ";" ++ toString g ++ ";" ++ toString b
  if s == "default" then return if bg then "49" else "39"
  if let ['#', a, b, c, d, e, f] := s.toList then
    return rgb (← hexPair a b) (← hexPair c d) (← hexPair e f)
  if let some [n] := args s "ansi256" then return ext ++ ";5;" ++ toString (← number n 255)
  if let some [v] := args s "ansi16" then return ← code16 v bg
  if let some [r, g, b] := args s "rgb" then
    return rgb (← number r 255) (← number g 255) (← number b 255)
  if let some [r, g, b, a] := args s "rgba" then
    let _ ← number a 255
    return rgb (← number r 255) (← number g 255) (← number b 255)
  none

private def property (cfg : Config) (view key : String) : Option String :=
  let path := view ++ "-view.theme." ++ key
  (cfg.theme.lookup ("view." ++ path)).orElse fun _ =>
    (cfg.theme.lookup path).orElse fun _ => cfg.theme.lookup key

private def colorAt (cfg : Config) (view key fallback : String) (bg := false) : Ink :=
  ((property cfg view key).bind (color · bg)).getD fallback

private def flag (s : String) : Option Bool :=
  match s.trimAscii.toString.toLower with
  | "true" | "1" | "yes" | "on" => some true
  | "false" | "0" | "no" | "off" => some false
  | _ => none

private def flags := [("italic","3"), ("bold","1"), ("underlined","4"), ("dim","2"),
  ("inverted","7"), ("strikethrough","9"), ("blink","5")]

private def dateInk (cfg : Config) (role fg : String) (on : List String) : Ink :=
  let key := role ++ "-date."
  let base := combine (colorAt cfg "annual" (key ++ "fgcolor") fg)
    (colorAt cfg "annual" (key ++ "bgcolor") "" true)
  flags.foldl (init := base) fun acc (name, code) =>
    if ((property cfg "annual" (key ++ name)).bind flag).getD (on.contains name)
    then combine acc code else acc

inductive Border | light | dashed | heavy | double | rounded | empty
  deriving BEq, Inhabited

private def borderAt (cfg : Config) (view key : String) (fallback := Border.light) : Border :=
  match (property cfg view key).map (·.trimAscii.toString.toLower) with
  | some "light" => .light
  | some "dashed" => .dashed
  | some "heavy" => .heavy
  | some "double" => .double
  | some "rounded" => .rounded
  | some "empty" => .empty
  | _ => fallback

structure Markdown where
  headings : Array Ink
  list : Ink
  quote : Ink
  code : Ink

private def markdown (cfg : Config) (view pane : String) : Markdown :=
  let get (k fallback : String) := colorAt cfg view (pane ++ ".markdown-theme." ++ k) fallback
  let hs := (List.range 6).map fun i =>
    combine "1" (get ("header" ++ toString (i+1)) (if i < 2 then "36" else "34"))
  ⟨hs.toArray, get "list" "34", get "quote" "35", get "code-fg" "90"⟩

structure Annual where
  log : Ink
  empty : Ink
  hit : Ink
  weekend : Ink
  event : Ink
  today : Ink
  calendar : Border
  month : Border
  sections : Border
  tags : Border
  events : Border
  preview : Border
  md : Markdown

def annual (cfg : Config) : Annual := {
  log := dateInk cfg "log" "36" ["bold"]
  empty := dateInk cfg "empty" "39" []
  hit := dateInk cfg "highlighted" "33" ["bold"]
  weekend := dateInk cfg "weekend" "34" []
  event := dateInk cfg "event" "32" ["bold"]
  today := dateInk cfg "todays" "96" ["underlined"]
  calendar := borderAt cfg "annual" "calendar-border" .rounded
  month := borderAt cfg "annual" "calendar-month-border"
  sections := borderAt cfg "annual" "sections-menu.border"
  tags := borderAt cfg "annual" "tags-menu.border"
  events := borderAt cfg "annual" "events-list.border"
  preview := borderAt cfg "annual" "log-entry-preview.border" .rounded
  md := markdown cfg "annual" "log-entry-preview"
}

structure Pad where
  menu : Border
  preview : Border
  md : Markdown

def scratch (cfg : Config) : Pad :=
  ⟨borderAt cfg "scratchpad" "menu.border",
   borderAt cfg "scratchpad" "preview.border" .rounded,
   markdown cfg "scratchpad" "preview"⟩

end CapsLog.View.Theme
