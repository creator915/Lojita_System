import CapsLog.Types
namespace CapsLog.ScreenTheme

open CapsLog.Types

private def args? (kind s : String) : Option (List String) :=
  if s.startsWith (kind ++ "(") && s.endsWith ")" then
    some (((String.ofList ((s.toList.drop (kind.length+1)).take (s.length-kind.length-2))).splitOn ",").map
      (fun x => x.trimAscii.toString))
  else none

private def byte? (s : String) : Option Nat := s.toNat?.filter (· ≤ 255)

private def hex? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none

private def pair? (a b : Char) : Option Nat := do
  return 16*(← hex? a) + (← hex? b)

private def ansi16Index (s : String) : Option Nat :=
  let names := ["black","red","green","yellow","blue","magenta","cyan","white",
                "brightblack","brightred","brightgreen","brightyellow","brightblue",
                "brightmagenta","brightcyan","brightwhite"]
  let key := String.ofList (s.toList.filter fun c => c != '-' && c != '_' && c != ' ')
  if key == "gray" || key == "grey" then some 8
  else s.toNat?.filter (· < 16) <|> ((List.range 16).find? fun i => names[i]? == some key)

/-- No raw config string becomes a control sequence. Only bounded integers
    reconstructed in decimal and fixed SGR separators leave this parser. -/
def color (bg : Bool) (input : String) : Option String := do
  let s := input.trimAscii.toString.toLower
  let base := if bg then 48 else 38
  let rgb := fun (r g b : Nat) => String.intercalate ";" [toString base,"2",toString r,toString g,toString b]
  if s == "default" then return if bg then "49" else "39"
  if let ['#',a,b,c,d,e,f] := s.toList then return rgb (← pair? a b) (← pair? c d) (← pair? e f)
  if let some [r,g,b] := args? "rgb" s then return rgb (← byte? r) (← byte? g) (← byte? b)
  if let some [r,g,b,a] := args? "rgba" s then
    let _ ← byte? a
    return rgb (← byte? r) (← byte? g) (← byte? b)
  if let some [x] := args? "ansi256" s then return toString base ++ ";5;" ++ toString (← byte? x)
  if let some [x] := args? "ansi16" s then
    let i ← ansi16Index x
    return toString ((if bg then 40 else 30) + (if i ≥ 8 then 60 else 0) + i%8)
  none

inductive Border where
  | light | dashed | heavy | double | rounded | empty
  deriving Inhabited, BEq

private def border? (s : String) : Option Border :=
  match s.trimAscii.toString.toLower with
  | "light" => some .light | "dashed" => some .dashed | "heavy" => some .heavy
  | "double" => some .double | "rounded" => some .rounded | "empty" => some .empty
  | _ => none

abbrev Lookup := String → Option String

private def lookup (pairs : List (String × String)) (mode : String) : Lookup :=
  let findKey := fun k => (pairs.find? (fun x => x.1 == k)).map Prod.snd
  fun k => findKey ("view." ++ mode ++ ".theme." ++ k) <|>
           findKey (mode ++ ".theme." ++ k) <|> findKey ("theme." ++ k) <|> findKey k

private def parseFlag? (s : String) : Option Bool :=
  match s.trimAscii.toString.toLower with
  | "true" | "yes" | "on" | "1" => some true
  | "false" | "no" | "off" | "0" => some false
  | _ => none

private def flags : List (String × String) :=
  [("bold","1"),("dim","2"),("italic","3"),("underlined","4"),("blink","5"),
   ("inverted","7"),("strikethrough","9")]

private def face (lk : Lookup) (role defaultFG : String) (onFlags : List String) : String :=
  let get := fun k => lk (role ++ "." ++ k)
  let fg := (((get "fgcolor").bind (color false)).getD defaultFG)
  let bg := (get "bgcolor").bind (color true)
  let styles := flags.filterMap (fun (k,code) =>
    if ((get k).bind parseFlag?).getD (onFlags.contains k) then some code else none)
  String.intercalate ";" ([fg] ++ bg.toList ++ styles)

structure Markdown where
  headings : List String
  listColor : String
  quote : String
  code : String

private def markdown (lk : Lookup) (path : String) : Markdown :=
  let get := fun k fallback => ((lk (path ++ ".markdown-theme." ++ k)).bind (color false)).getD fallback
  let headings := (([220,150,115,110,117,109] : List Nat).zipIdx).map (fun (n,i) =>
    get ("header" ++ toString (i+1)) ("38;5;" ++ toString n) ++ ";1")
  ⟨headings, get "list" "34", get "quote" "35", get "code-fg" "90"⟩

structure Palette where
  logFace : String
  emptyFace : String
  hitFace : String
  weekendFace : String
  eventFace : String
  todayFace : String
  calendar : Border
  month : Border
  tags : Border
  sections : Border
  events : Border
  preview : Border
  scratchMenu : Border
  scratchPreview : Border
  annualMarkdown : Markdown
  scratchMarkdown : Markdown

def palette (c : Config) : Palette :=
  let pairs := c.theme.map (fun (k,v) => (k.trimAscii.toString.toLower, v))
  let lk := lookup pairs "annual-view"
  let sk := lookup pairs "scratchpad-view"
  let border := fun (lookupFn : Lookup) k fallback => ((lookupFn k).bind border?).getD fallback
  { logFace := face lk "log-date" "97" ["bold"]
    emptyFace := face lk "empty-date" "90" []
    hitFace := face lk "highlighted-date" "33" ["bold"]
    weekendFace := face lk "weekend-date" "94" []
    eventFace := face lk "event-date" "32" ["bold"]
    todayFace := face lk "todays-date" "96" ["underlined"]
    calendar := border lk "calendar-border" .light
    month := border lk "calendar-month-border" .rounded
    tags := border lk "tags-menu.border" .light
    sections := border lk "sections-menu.border" .light
    events := border lk "events-list.border" .light
    preview := border lk "log-entry-preview.border" .rounded
    scratchMenu := border sk "menu.border" .light
    scratchPreview := border sk "preview.border" .rounded
    annualMarkdown := markdown lk "log-entry-preview"
    scratchMarkdown := markdown sk "preview" }

end CapsLog.ScreenTheme
