import Caps.Types
namespace Caps.Render
open Caps.Types

def rep (c : Char) (n : Nat) := String.ofList (List.replicate n c)
def pad2 (n : Nat) := (if n < 10 then "0" else "") ++ toString n
def trim (s : String) := s.trimAscii.toString
def leap (y : Nat) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)
def days (year month : Nat) : Nat :=
  if month == 2 then (if leap year then 29 else 28)
  else if [4,6,9,11].contains month then 30 else 31
def yearDay (d : Date) : Nat :=
  ((List.range (min 12 (d.month-1))).map (fun i => days d.year (i+1))).sum + d.day
def weekday (d : Date) : Nat :=
  let y := d.year - 1
  (y + y/4 - y/100 + y/400 + yearDay d) % 7
def formatDate (d : Date) (full : Bool) : String :=
  pad2 d.day ++ ". " ++ pad2 d.month ++ ". " ++
  (if full then toString d.year else pad2 (d.year % 100)) ++ "."

structure State where
  opts : Options
  today : Date
  entries : List Entry
  cols : Nat
  rows : Nat
  selected : Date
  focus : Nat := 0
  secIndex : Nat := 0
  tagIndex : Nat := 0
  scratch : Bool := false
  pads : Pairs := []
  padTimes : Pairs := []
  padIndex : Nat := 0
  padFocus : Nat := 0
  padVisited : Bool := false
  modal : String := ""
  button : Nat := 0
  input : String := ""
  scroll : Nat := 0
  padScroll : Nat := 0
  eventScroll : Nat := 0
  deriving Inhabited, Repr

def init (o : Options) (today : Date) (entries : List Entry) (cols rows : Nat) : State :=
  { opts := o, today, selected := today, entries, cols, rows }

def currentEntries (s : State) : List Entry := s.entries.filter (·.date.year == s.selected.year)
def bodyAt (s : State) := (s.entries.find? (·.date == s.selected)).map Entry.body |>.getD ""

structure Marks where
  sections : List String := []
  tags : List (String × String) := []
  current : String := "<root section>"
  deriving Inhabited, Repr

def tagName (s : String) : Option String := do
  let cs := (trim s).toList
  let core := cs.takeWhile (fun c => c != '(' && c != ':')
  let name := trim (String.ofList core)
  if name.isEmpty || !(name.toList.all (fun c => c.isAlphanum || c == '-' || c == ' ')) then none else
    let tailChars := cs.drop core.length
    match tailChars with
    | '(' :: xs =>
        let remain := xs.dropWhile (· != ')')
        if remain.isEmpty then none else
          let tailStr := trim (String.ofList (remain.drop 1))
          if tailStr == "" || tailStr.startsWith ":" then some name.toLower else none
    | _ => some name.toLower

def markLine (m : Marks) (line : String) : Marks :=
  match (trim line).toList with
  | '#' :: c :: cs =>
    if c.isWhitespace then
      let name := (trim (String.ofList cs)).toLower
      if name == "" then m else { m with current := name, sections := name :: m.sections }
    else m
  | '*' :: c :: cs =>
    if c.isWhitespace then
      match tagName (String.ofList cs) with
      | some tag => { m with sections := m.current :: m.sections, tags := (m.current,tag) :: m.tags }
      | none => m
    else m
  | _ => m

def marks (o : Options) (e : Entry) : Marks :=
  let ls := e.body.splitOn "\n"
  let skipTitle := !o.firstSection && (trim (ls.headD "")).startsWith "#"
  (if skipTitle then ls.drop 1 else ls).foldl markLine {}
def distinctNames (ls : List String) := ls.eraseDups.mergeSort (· ≤ ·)
def sectionNames (ms : List Marks) : List String := distinctNames (ms.flatMap Marks.sections)
def selectedName (names : List String) (idx : Nat) : String :=
  if idx == 0 then "" else names[idx-1]?.getD ""
def tagNames (ms : List Marks) (sectionName : String) : List String :=
  distinctNames (ms.flatMap (fun m => m.tags.filterMap (fun (sec,t) =>
    if sectionName == "" || sectionName == sec then some t else none)))
def hasMark (m : Marks) (sectionName tag : String) : Bool :=
  if tag == "" then sectionName == "" || m.sections.contains sectionName
  else m.tags.any (fun (sec,t) => (sectionName == "" || sectionName == sec) && tag == t)

structure Event where
  group : String
  name : String
  month : Nat
  day : Nat
  deriving Inhabited, Repr

def events (s : State) : List Event :=
  let allEv := s.opts.ini.filterMap (fun (key,name) => do
    let "calendar-events" :: rest := key.splitOn "." | none
    let some "name" := rest.getLast? | none
    let grp :: _ :: _ := rest | none
    let val ← lookup s.opts.ini (String.intercalate "." (["calendar-events"] ++ rest.dropLast ++ ["date"]))
    let dd :: mm :: _ := (trim val).splitOn "." | none
    let day ← dd.toNat?
    let month ← mm.toNat?
    if month < 1 || month > 12 || day < 1 || day > days s.today.year month then none else
      some ({ group := grp, name, day, month } : Event))
  allEv.mergeSort (fun a b => a.group < b.group || (a.group == b.group && a.name ≤ b.name))

def onDay (evs : List Event) (d : Date) := evs.filter (fun e => e.month == d.month && e.day == d.day)
def dayDist (d : Date) (e : Event) : Int :=
  (yearDay { d with month := e.month, day := e.day } : Int) - (yearDay d : Int)
def recent (s : State) (evs : List Event) : List Event :=
  let win := ((lookup s.opts.ini "calendar-events.recent-events-window").bind String.toNat?).getD 14
  evs.filter (fun e => (dayDist s.today e).natAbs ≤ win)

def normKey (key : String) : String :=
  if key == "\x1b[A" || key == "\x1bOA" then "k"
  else if key == "\x1b[B" || key == "\x1bOB" then "j"
  else if key == "\x1b[C" || key == "\x1bOC" then "l"
  else if key == "\x1b[D" || key == "\x1bOD" then "h"
  else if key == "\r" || key == "\n" then "enter"
  else if key == "\t" then "tab"
  else if key == "\x1b[Z" then "backtab"
  else key

inductive Action where
  | none | quit | editLog (d : Date) | deleteLog (d : Date) | editPad (name : String) | deletePad (name : String)
  deriving Inhabited, Repr

def sortedPads (s : State) := s.pads
def padAt (s : State) : String × String :=
  if s.padIndex == 0 then ("","") else ((sortedPads s)[s.padIndex-1]?).getD ("","")

def action (s : State) (key : String) : Action :=
  let k := normKey key
  if k == "\x03" then .quit
  else if s.modal == "delete" then
    if k == "enter" && s.button == 0 then
      if s.scratch then .deletePad (padAt s).1 else .deleteLog s.selected
    else .none
  else if s.modal == "new" then
    if k == "enter" && s.input != "" then .editPad (if s.input.endsWith ".md" then s.input else s.input ++ ".md") else .none
  else if k == "q" then .quit
  else if k == "enter" then
    if s.scratch then (if s.padIndex != 0 then .editPad (padAt s).1 else .none)
    else if s.focus == 2 then .editLog s.selected else .none
  else .none

def moveDate (d : Date) (back : Bool) (n : Nat) : Date :=
  let maxDay := days d.year d.month
  if back then
    if d.day > n then { d with day := d.day - n }
    else { d with month := max 1 (d.month - 1), day := 1 }
  else if d.day + n ≤ maxDay then { d with day := d.day + n }
  else if d.month < 12 then { d with month := d.month + 1, day := 1 }
  else d

def step (s : State) (key : String) : State :=
  let k := normKey key
  if s.modal == "delete" then
    if k == "enter" then { s with modal := "" }
    else if k == "tab" || k == "backtab" || k == "h" || k == "l" then { s with button := 1 - s.button }
    else s
  else if s.modal == "new" then
    if k == "enter" || k == "\x1b" then { s with modal := "" }
    else if k == "tab" || k == "backtab" then {s with button := 1-s.button}
    else if k == "\x7f" || k == "\x08" then { s with input := String.ofList s.input.toList.dropLast }
    else if s.button == 0 && key.length == 1 && key.toList.all (fun c => c.toNat ≥ 32) then { s with input := s.input ++ key }
    else s
  else if k == "s" then { s with scratch := !s.scratch, padFocus := 0, padIndex := 0, padScroll := 0, padVisited := false }
  else if s.scratch then
    if k == "tab" || k == "backtab" then
      let n := s.pads.length + 1
      let idx := (s.padIndex + (if k == "tab" then 1 else n-1)) % n
      {s with padIndex := idx, padVisited := s.padVisited || idx != s.padIndex, padScroll := 0}
    else if k == "d" && s.padIndex != 0 then {s with modal := "delete", button := 0}
    else if k == "enter" && s.padIndex == 0 then {s with modal := "new", input := "", button := 0}
    else if k == "j" || k == "k" then
      if s.padFocus == 0 then
        let idx := if k == "j" then min s.pads.length (s.padIndex+1) else s.padIndex-1
        {s with padIndex := idx, padVisited := s.padVisited || idx != s.padIndex, padScroll := 0}
      else {s with padScroll := if k == "j" then s.padScroll+1 else s.padScroll-1}
    else s
  else if k == "+" || k == "-" then
    let y := if k == "+" then s.selected.year + 1 else s.selected.year - 1
    {s with selected := {s.selected with year := y, day := min s.selected.day (days y s.selected.month)}, secIndex := 0, tagIndex := 0, scroll := 0}
  else if k == "tab" || k == "backtab" then
    let seq := if (recent s (events s)).isEmpty then [0,1,2,3] else [0,1,2,4,3]
    let i := seq.idxOf s.focus
    let n := seq.length
    {s with focus := seq[(i + (if k == "tab" then 1 else n-1)) % n]?.getD 0}
  else if k == "d" && s.entries.any (·.date == s.selected) then { s with modal := "delete", button := 0 }
  else if s.focus == 2 && ["j","k","l","h"].contains k then
    {s with selected := moveDate s.selected (k == "k" || k == "h") (if k == "j" || k == "k" then 7 else 1), scroll := 0}
  else if k == "j" || k == "k" then
    let ms := (currentEntries s).map (marks s.opts)
    let secs := sectionNames ms
    let inc := fun (i lim : Nat) => if k == "j" then min (i+1) lim else i-1
    if s.focus == 0 then {s with secIndex := inc s.secIndex secs.length, tagIndex := 0}
    else if s.focus == 1 then {s with tagIndex := inc s.tagIndex (tagNames ms (selectedName secs s.secIndex)).length}
    else if s.focus == 4 then {s with eventScroll := inc s.eventScroll ((events s).length*2)}
    else {s with scroll := inc s.scroll ((bodyAt s).splitOn "\n").length}
  else s

abbrev RGB := Nat × Nat × Nat
def palette16 : List RGB :=
  [(0,0,0), (128,0,0), (0,128,0), (128,128,0), (0,0,128), (128,0,128),
   (0,128,128), (192,192,192), (128,128,128), (255,0,0), (0,255,0), (255,255,0),
   (0,0,255), (255,0,255), (0,255,255), (255,255,255)]
def rgbOf (i : Nat) : RGB :=
  if i < 16 then palette16[i]?.getD (0,0,0)
  else if i < 232 then
    let n := i - 16
    let comp := fun x => if x == 0 then 0 else x*40+55
    (comp (n/36), comp ((n/6)%6), comp (n%6))
  else let x := (i-232)*10+8; (x,x,x)
def diffSq (a b : Nat) : Nat := let n := (a-b)+(b-a); n*n
def rgbDist (a b : RGB) : Nat :=
  diffSq a.1 b.1 + diffSq a.2.1 b.2.1 + diffSq a.2.2 b.2.2
def nearest (rgb : RGB) (lo count : Nat) : Nat :=
  ((List.range count).foldl (fun (best : Nat × Nat) i =>
    let n := i+lo
    let d := rgbDist rgb (rgbOf n)
    if d < best.2 then (n,d) else best) (lo,1000000)).1
def ansi16 (n : Nat) (bg : Bool) :=
  toString ((if bg then 40 else 30) + (if n < 8 then n else n + 52))
def rgbLevel (o : Options) : Nat :=
  let ct := ((lookup o.env "COLORTERM").getD "").toLower
  let term := ((lookup o.env "TERM").getD "").toLower
  if ct == "truecolor" || ct == "24bit" || term.contains "truecolor" then 3
  else if term.contains "256" then 2 else 1
def paletteCode (level n : Nat) (bg : Bool) :=
  if level == 1 then ansi16 (nearest (rgbOf n) 0 16) bg
  else (if bg then "48;5;" else "38;5;") ++ toString n
def rgbCode (level : Nat) (rgb : RGB) (bg : Bool) :=
  if level ≥ 3 then (if bg then "48;2;" else "38;2;") ++
    String.intercalate ";" [toString rgb.1, toString rgb.2.1,toString rgb.2.2]
  else if level == 1 then ansi16 (nearest rgb 0 16) bg
  else paletteCode level (nearest rgb 16 240) bg
def hexVal (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none
def hex2 (a b : Char) : Option Nat := do return (← hexVal a)*16 + (← hexVal b)
def parseHex (s : String) : Option RGB := do
  let ['#',a,b,c,d,e,f] := s.toList | none
  return (← hex2 a b, ← hex2 c d, ← hex2 e f)
def arguments (label s : String) : Option String :=
  if s.startsWith (label ++ "(") && s.endsWith ")" then
    some (trim (String.ofList ((s.toList.drop (label.length+1)).dropLast)))
  else none
def named16 (s : String) : Option Nat := do
  let names := ["black","red","green","yellow","blue","magenta","cyan","white"]
  if let some n := s.toNat? then if n < 16 then some n else none
  else
    let bright := s.startsWith "bright"
    let dimName := if bright then String.ofList (s.toList.drop 6) else s
    let i := names.idxOf dimName
    if i < 8 then some (i + (if bright then 8 else 0)) else none
def color (o : Options) (val : String) (bg : Bool := false) : String := Id.run do
  let s := (trim val).toLower
  let level := rgbLevel o
  if let some rgb := parseHex s then return rgbCode level rgb bg
  if let some name := arguments "ansi16" s then
    if let some n := named16 name then return ansi16 n bg
  if let some arg := arguments "ansi256" s then
    if let some n := arg.toNat? then
      if n < 256 then return paletteCode level n bg
  if let some arg := (arguments "rgb" s).orElse (fun _ => arguments "rgba" s) then
    let vals := (arg.splitOn ",").mapM (fun st => (trim st).toNat?)
    if let some (r :: g :: b :: rest) := vals then
      if rest.length ≤ 1 && (r::g::b::rest).all (· < 256) then return rgbCode level (r,g,b) bg
  return ""

structure Face where
  bold : Bool := false
  dim : Bool := false
  blink : Bool := false
  inv : Bool := false
  underline : Bool := false
  italic : Bool := false
  strike : Bool := false
  fg : String := ""
  bg : String := ""
  deriving Inhabited, BEq, Repr

def plain : Face := {}
def meld (a b : Face) : Face :=
  { bold := a.bold || b.bold, dim := a.dim || b.dim, blink := a.blink || b.blink,
    inv := a.inv || b.inv, underline := a.underline || b.underline, italic := a.italic || b.italic,
    strike := a.strike || b.strike, fg := if b.fg == "" then a.fg else b.fg,
    bg := if b.bg == "" then a.bg else b.bg }
def annualTheme := "view.annual-view.theme."
def padTheme := "view.scratchpad-view.theme."
def readFace (o : Options) (key : String) (base : Face) : Face :=
  let p := annualTheme ++ key ++ "."
  if !o.ini.any (fun kv => kv.1.startsWith p) then base
  else
    let val := fun k => (lookup o.ini (p++k)).getD ""
    let flag := fun k => ["true","1","yes","on"].contains ((trim (val k)).toLower)
    {fg := color o (val "fgcolor"), bg := color o (val "bgcolor") true,
     bold := flag "bold", dim := flag "dim", blink := flag "blink", underline := flag "underlined",
     inv := flag "inverted", italic := flag "italic", strike := flag "strikethrough"}
structure DayTheme where
  logDate : Face
  emptyDate : Face
  hiDate : Face
  weekend : Face
  event : Face
  today : Face
  deriving Inhabited
def dayTheme (o : Options) : DayTheme :=
  { logDate := readFace o "log-date" {underline := true},
    emptyDate := readFace o "empty-date" {dim := true},
    hiDate := readFace o "highlighted-date" {fg := "33"},
    weekend := readFace o "weekend-date" {fg := "34"},
    event := readFace o "event-date" {fg := "32"},
    today := readFace o "todays-date" {fg := "31"} }

structure Cell where
  c : Char := ' '
  st : Face := {}
  deriving Inhabited, Repr
abbrev Row := List Cell
abbrev Picture := List Row
def ch (c : Char) (st : Face := {}) : Cell := ⟨c,st⟩
def txt (s : String) (st : Face := {}) : Row :=
  s.toList.map (fun c => ch (if c.toNat < 32 || c.toNat == 127 then ' ' else c) st)
def blanks (w : Nat) (st : Face := {}) : Row := List.replicate w (ch ' ' st)
def fit (r : Row) (w : Nat) (st : Face := {}) : Row := r.take w ++ blanks (w-r.length) st
def middle (r : Row) (w : Nat) (st : Face := {}) : Row :=
  fit (blanks ((w-r.length)/2) st ++ r) w st
def setFace (r : Row) (st : Face) : Row := r.map (fun a => {a with st := meld a.st st})
def sgr (p : String) := "\x1b[" ++ p ++ "m"
def changed (a b : Bool) (on off : String) : String :=
  if a == b then "" else sgr (if b then on else off)
def styleChange (a b : Face) : String :=
  let weight :=
    if a.bold == b.bold && a.dim == b.dim then ""
    else (if (a.bold && !b.bold) || (a.dim && !b.dim) then sgr "22" else "") ++
      (if b.bold then sgr "1" else "") ++ (if b.dim then sgr "2" else "")
  weight ++ changed a.underline b.underline "4" "24" ++ changed a.blink b.blink "5" "25" ++
    changed a.inv b.inv "7" "27" ++ changed a.italic b.italic "3" "23" ++
    changed a.strike b.strike "9" "29" ++
    (if a.fg == b.fg && a.bg == b.bg then "" else
      sgr (if b.fg == "" then "39" else b.fg) ++ sgr (if b.bg == "" then "49" else b.bg))
def emitRow (r : Row) : String :=
  let z := r.foldl (fun (z : String × Face) p =>
    ((if z.2 == p.st then z.1 else z.1 ++ styleChange z.2 p.st).push p.c, p.st)) ("",plain)
  z.1 ++ styleChange z.2 plain

structure Border where
  tl : Char
  tr : Char
  bl : Char
  br : Char
  hz : Char
  vt : Char
  deriving Inhabited
def border (o : Options) (key : String) : Border :=
  match ((lookup o.ini key).getD "").toLower with
  | "light" => ⟨'┌','┐','└','┘','─','│'⟩
  | "double" => ⟨'╔','╗','╚','╝','═','║'⟩
  | "dashed" => ⟨'┏','┓','┗','┛','╍','╏'⟩
  | "heavy" => ⟨'┏','┓','┗','┛','━','┃'⟩
  | "empty" => ⟨' ',' ',' ',' ',' ',' '⟩
  | _ => ⟨'╭','╮','╰','╯','─','│'⟩
def framed (b : Border) (title : String) (w h : Nat) (base : Face) (body : Picture) : Picture :=
  let inner := w-2
  let top := [ch b.tl base] ++ ((txt title base ++ List.replicate inner (ch b.hz base)).take inner) ++ [ch b.tr base]
  let bot := [ch b.bl base] ++ List.replicate inner (ch b.hz base) ++ [ch b.br base]
  (List.range h).map (fun i =>
    if w < 2 || h < 2 then blanks w base
    else if i == 0 then top
    else if i+1 == h then bot
    else [ch b.vt base] ++ fit (body[i-1]?.getD []) inner base ++ [ch b.vt base])
def sideBySide (a b : Picture) (h aw bw : Nat) (ast bst : Face) : Picture :=
  (List.range h).map (fun i => fit (a[i]?.getD []) aw ast ++ fit (b[i]?.getD []) bw bst)
def ceilDiv (a b : Nat) := (a + b - 1) / b
def share (space item total : Nat) := min item (ceilDiv (space*item) total)

structure RectImage where
  rows : Picture := []
  x : Nat := 0
  y : Nat := 0
  deriving Inhabited
def overlayStyle (p : Cell) (st : Face) := {p with st := meld p.st st}
def monthName (m : Nat) : String :=
  ["January","February","March","April","May","June","July","August","September","October","November","December"][m-1]?.getD ""
def monthOffset (s : State) (m : Nat) :=
  let dw := weekday {year := s.selected.year, month := m, day := 1}
  (dw + (if s.opts.sunday then 0 else 6)) % 7
def monthsPerRow (s : State) : Nat := max 1 (min 4 (s.cols / 34))
def monthGroups (s : State) (nc : Nat) : List (List Nat) :=
  (List.range (ceilDiv 12 nc)).map (fun g =>
    (List.range (min nc (12-g*nc))).map (fun c => g*nc+c+1))
def monthHeight (s : State) (m : Nat) := 3 + ceilDiv (monthOffset s m + days s.selected.year m) 7
def groupHeight (s : State) (ms : List Nat) := ms.foldl (fun a m => max a (monthHeight s m)) 0

def displayDay (s : State) (th : DayTheme) (evs : List Event) (dated : List (Date × Bool)) (d : Date) (blankStyle : Face) : Row :=
  let mark := dated.find? (·.1 == d)
  let base := if mark.isSome then th.logDate else th.emptyDate
  let dow := weekday d
  let a := if dow == 0 || dow == 6 then meld base th.weekend else base
  let a := if (mark.map Prod.snd).getD false then meld a th.hiDate else a
  let a := if (onDay evs d).isEmpty then a else meld a th.event
  let a := if d == s.today then meld a th.today else a
  let a := if d == s.selected && s.focus == 2 then {a with inv := true} else a
  (if d.day < 10 then blanks 1 blankStyle else []) ++ txt (toString d.day) (meld blankStyle a) ++ blanks 1 blankStyle

def monthTile (s : State) (m h : Nat) (th : DayTheme) (evs : List Event) (dated : List (Date × Bool)) : Picture :=
  let base := { dim := s.focus != 2 : Face }
  let week := if s.opts.sunday then " S  M  T  W  T  F  S " else " M  T  W  T  F  S  S "
  let offset := monthOffset s m
  let n := days s.selected.year m
  let offset := if offset == 0 && h-3 > ceilDiv n 7 then 7 else offset
  let ws := (List.range (h-3)).map (fun w =>
    (List.range 7).flatMap (fun k =>
      let pos := w*7+k
      if pos < offset || pos ≥ offset+n then blanks 3 base else
        displayDay s th evs dated {year := s.selected.year, month := m, day := pos-offset+1} base))
  framed (border s.opts (annualTheme++"calendar-month-border")) (monthName m) 23 h base
    (txt week {base with underline := true} :: ws)

def horizontalStroke (c : Char) := "─━═╍".toList.contains c
def verticalStroke (c : Char) := "│┃║╏".toList.contains c
def joinBar (c : Char) (fromDir : Nat) (inner : Char) :=
  let ds := inner == '═' || inner == '║'
  let heavy := inner == '━' || inner == '┃'
  match fromDir with
  | 0 => if c == '═' then (if ds then '╦' else '╤') else if ds then '╥' else if c == '━' then (if heavy then '┳' else '┯') else if heavy then '┰' else '┬'
  | 1 => if c == '═' then (if ds then '╩' else '╧') else if ds then '╨' else if c == '━' then (if heavy then '┻' else '┷') else if heavy then '┸' else '┴'
  | 2 => if c == '║' then (if ds then '╠' else '╟') else if ds then '╞' else if c == '┃' then (if heavy then '┣' else '┠') else if heavy then '┝' else '├'
  | _ => if c == '║' then (if ds then '╣' else '╢') else if ds then '╡' else if c == '┃' then (if heavy then '┫' else '┨') else if heavy then '┥' else '┤'
def mergedFrame (frame : Picture) (w h : Nat) : Picture :=
  frame.zipIdx.map (fun (r,y) =>
    r.zipIdx.map (fun (p,x) =>
      if (y == 0 || y+1 == h) && x > 0 && x+1 < w && horizontalStroke p.c then
        let c := ((frame[if y == 0 then 1 else y-1]?.getD [])[x]?.getD {}).c
        if verticalStroke c then {p with c := joinBar p.c (if y == 0 then 0 else 1) c} else p
      else if (x == 0 || x+1 == w) && y > 0 && y+1 < h && verticalStroke p.c then
        let c := (r[if x == 0 then 1 else x-1]?.getD {}).c
        if horizontalStroke c then {p with c := joinBar p.c (if x == 0 then 2 else 3) c} else p
      else p))

def calendar (s : State) (g : List (List Nat)) (nc w h : Nat) (evs : List Event) (dated : List (Date × Bool)) : RectImage :=
  let th := dayTheme s.opts
  let grid := g.flatMap (fun grp =>
    let gh := groupHeight s grp
    let tiles := grp.map (fun m => monthTile s m gh th evs dated)
    (List.range gh).map (fun i => tiles.flatMap (fun t => t[i]?.getD [])))
  let base := {dim := s.focus != 2 : Face}
  let iw := w-3
  let ih := h-2
  let m := s.selected.month - 1
  let targetX := m%nc*23 + 2
  let targetY := ((g.take (m/nc)).map (groupHeight s)).sum + 2
  let x0 := min (23*nc-iw) (targetX - (iw+1)/2)
  let y0 := min (grid.length-ih) (targetY - (ih+1)/2)
  let content := ((grid.drop y0).take ih).map (fun r => (r.drop x0).take iw)
  let b := border s.opts (annualTheme ++ "calendar-border")
  let fr := framed b (toString s.selected.year) (w-1) h base content
  let rs := (mergedFrame fr (w-1) h).map (fun r => fit r w base)
  {rows := rs, x := targetX+2-x0, y := targetY+2-y0}

def numberLabel (cnt : Nat) (name : String) : String :=
  let v := toString cnt
  rep ' ' (3-v.length) ++ v ++ " │ " ++ name

def scrollbarChar (full shown sc i : Nat) : Char :=
  if full ≤ shown || shown == 0 then ' '
  else
    let total := 2*shown
    let span := max 1 (ceilDiv (total*shown) full)
    let start := min (total-span) (sc*total/full)
    let top := i*2
    let bot := top+1
    let first := start ≤ top && top < start+span
    let second := start ≤ bot && bot < start+span
    if first && second then '┃' else if first then '╹' else if second then '╻' else ' '

def menu (s : State) (key title : String) (labels : List String) (sel w h : Nat) (active : Bool) : RectImage :=
  let base := {dim := !active : Face}
  let iw := w-2
  let ih := h-2
  let natWidth := labels.foldl (fun a l => max a (l.length+3)) 0
  let textW := max (iw-1) natWidth
  let shX := min (textW+1-iw) (((labels[sel]?.getD "").length+3)/2 - (iw+1)/2)
  let shY := min (labels.length-ih) (sel - ih/2)
  let body := (List.range ih).map (fun i =>
    let j := i+shY
    let r := match labels[j]? with
      | none => blanks iw base
      | some l =>
        let st := if j == sel then {base with bold := true, inv := active} else base
        let line := fit (txt ((if j == sel then "> " else "  ") ++ l) st) textW st
        ((line.drop shX).take (iw-(if labels.length > ih then 1 else 0)))
    if labels.length > ih then fit r (iw-1) base ++ [ch (scrollbarChar labels.length ih shY i) base]
    else fit r iw base)
  {rows := framed (border s.opts key) title w h base body,
   x := textW - shX, y := 1+sel-shY}

def eventRows (s : State) (evs : List Event) (iw : Nat) (st : Face) : Picture := Id.run do
  let mut last := ""
  let mut result := #[]
  for e in evs do
    if last != e.group then
      last := e.group
      let grp := {st with bold := true, underline := true}
      result := result.push (fit (txt e.group grp) iw grp)
    let dist := dayDist s.today e
    let relat := if dist == 0 then "today" else if dist < 0 then toString dist.natAbs ++ " days ago" else "in " ++ toString dist ++ " days"
    result := result.push (txt (" - " ++ e.name ++ " " ++ pad2 e.month ++ "." ++ pad2 e.day ++ ". (" ++ relat ++ ")") st)
  return result.toList

def eventBox (s : State) (evs : List Event) (w h : Nat) : Picture :=
  let dimmed := {dim := s.focus != 4 : Face}
  let rs := eventRows s evs (w-2) dimmed
  let off := min s.eventScroll (rs.length - (h-2))
  let body := if rs.length > h-2 then ((rs.drop off).take (h-2)).zipIdx.map (fun (r,i) =>
    fit r (w-3) dimmed ++ [ch (scrollbarChar rs.length (h-2) off i) dimmed]) else rs
  framed (border s.opts (annualTheme++"events-list.border")) ("Recent & upcoming events (" ++ toString evs.length ++ ")") w h dimmed body

structure MdTheme where
  headers : List String
  bullet : String
  quote : String
  code : String
  deriving Inhabited
def mdTheme (o : Options) (p : String) : MdTheme :=
  let get := fun k v => match lookup o.ini (p ++ ".markdown-theme." ++ k) with
    | some val => color o val
    | none => v
  let hdr := [100,107,108,74,117,109].zipIdx.map (fun (n,i) =>
    get ("header" ++ toString (i+1)) (paletteCode (rgbLevel o) n false))
  {headers := hdr, bullet := get "list" "34", quote := get "quote" (paletteCode (rgbLevel o) 129 false),
   code := get "code-fg" "37"}

def inlineMd (base : Face) (code : String) (active : Face) : List Char → Row
  | [] => []
  | '*' :: '*' :: cs =>
    [ch '*' base, ch '*' base] ++ inlineMd base code {active with bold := !active.bold} cs
  | '_' :: '_' :: cs =>
    [ch '_' base, ch '_' base] ++ inlineMd base code {active with bold := !active.bold} cs
  | '~' :: '~' :: cs =>
    [ch '~' base, ch '~' base] ++ inlineMd base code {active with strike := !active.strike} cs
  | c :: cs =>
    if c == '`' then ch c base :: inlineMd base code {active with fg := if active.fg == code then "" else code} cs
    else if (c == '*' || c == '_') && active.fg != code then ch c base :: inlineMd base code {active with italic := !active.italic} cs
    else ch (if c.toNat < 32 then ' ' else c) (meld base active) :: inlineMd base code active cs

def markdown (o : Options) (p text : String) (w : Nat) (base : Face) : Picture := Id.run do
  let theme := mdTheme o p
  let mut fenced := false
  let mut result := #[]
  for raw in text.splitOn "\n" do
    let line := raw.replace "\r" ""
    let chars := line.toList
    let depth := (chars.takeWhile (· == '#')).length
    let mut row : Row := []
    if line.startsWith "```" || fenced then
      if line.startsWith "```" then fenced := !fenced
      let st := {base with fg := theme.code}
      row := fit (txt line st) w st
    else if depth > 0 && depth ≤ 6 && (chars[depth]? == some ' ' || depth == chars.length) then
      let st := {base with bold := depth ≤ 2, fg := theme.headers[depth-1]?.getD ""}
      row := fit (inlineMd st theme.code {} chars) w st
    else
      let indent := (chars.takeWhile (· == ' ')).length
      let rest := chars.drop indent
      let isQuote := rest[0]? == some '>'
      let nd := (rest.takeWhile Char.isDigit).length
      let count := if isQuote then (if rest[1]? == some ' ' then 2 else 1)
        else if ['*','-','+'].contains (rest[0]?.getD ' ') && rest[1]? == some ' ' then 2
        else if nd > 0 && rest[nd]? == some '.' && rest[nd+1]? == some ' ' then nd+2 else 0
      let mark := (rest.take count).map (fun c => ch c {base with bold := !isQuote, fg := if isQuote then theme.quote else theme.bullet})
      row := fit (blanks indent base ++ mark ++ inlineMd base theme.code {} (rest.drop mark.length)) w base
    result := result.push row
  return result.toList

def preview (s : State) (heading text : String) (w h offset : Nat) (active pad : Bool) : Picture :=
  let p := if pad then padTheme ++ "preview" else annualTheme ++ "log-entry-preview"
  let base := {dim := !active : Face}
  let titleStyle := {base with bold := true}
  let title := middle (txt heading {titleStyle with underline := true}) (w-2) titleStyle
  let md := markdown s.opts p text (w-2) base
  let start := min offset (md.length - (h-3))
  framed (border s.opts (p ++ ".border")) "" w h base (title :: (md.drop start))

def footer := "hjkl/arrow keys - navigation | d - delete log | s - see scratchpads | tab - move focus between menus and calendar"
def annual (s : State) : RectImage :=
  let nc := monthsPerRow s
  let groups := monthGroups s nc
  let yearEnt := currentEntries s
  let ms := yearEnt.map (marks s.opts)
  let secs := sectionNames ms
  let selectedSection := selectedName secs s.secIndex
  let tags := tagNames ms selectedSection
  let selectedTag := selectedName tags s.tagIndex
  let counts := fun (names : List String) (isTag : Bool) =>
    "<select none>" :: names.map (fun name =>
      numberLabel (ms.countP (fun v =>
        if isTag then hasMark v selectedSection name else v.sections.contains name)) name)
  let dated := (yearEnt.zip ms).map (fun (e,m) =>
    (e.date, (selectedSection != "" || selectedTag != "") && hasMark m selectedSection selectedTag))
  let evs := events s
  let todayEv := (onDay evs s.today).getLast?
  let header := "Today is: " ++ formatDate s.today true ++ " " ++
    (todayEv.map (fun e => e.group ++ " - " ++ e.name)).getD "" ++ " | There are " ++
    toString yearEnt.length ++ " log entries for year " ++ toString s.selected.year ++ "."
  let mainW := 53 + 23*nc
  let mw := min s.cols mainW
  let areaW := min s.cols (max header.length (max mainW footer.length))
  let left := (s.cols-areaW)/2
  let lw := share mw 50 mainW
  let secW := ceilDiv lw 2
  let tagW := lw - secW
  let cw := mw-lw
  let naturalH := (groups.map (groupHeight s)).sum + 2
  let fullH := naturalH + 16
  let ah := min s.rows fullH
  let top := (s.rows-ah)/2
  let bottomMain := share ah (naturalH+1) fullH
  let chh := bottomMain-1
  let previewH := share ah (fullH-1) fullH - bottomMain
  let showFooter := ah > bottomMain + previewH
  let ev := recent s evs
  let evH := min 10 (2 + ev.length + (distinctNames (ev.map Event.group)).length)
  let mh := share chh 20 (20+evH)
  let eh := min evH (chh-mh)
  let sections := menu s (annualTheme++"sections-menu.border") "Sections" (counts secs false) s.secIndex secW mh (s.focus == 0)
  let tagMenu := menu s (annualTheme++"tags-menu.border") "Tags" (counts tags true) s.tagIndex tagW mh (s.focus == 1)
  let menus := sideBySide sections.rows tagMenu.rows mh secW tagW {} {}
  let leftCol := menus ++ eventBox s ev lw eh
  let cal := calendar s groups nc cw chh evs dated
  let mainRows := sideBySide leftCol cal.rows chh lw cw {} {}
  let todayEvents := (onDay evs s.selected).map (fun e => e.group ++ ": " ++ e.name)
  let title := "log preview for " ++ formatDate s.selected false ++ " " ++
    (if todayEvents.isEmpty then "" else " - " ++ String.intercalate "; " todayEvents)
  let rs := [middle (txt header {bold := true, underline := true}) areaW] ++ mainRows ++
    preview s title (bodyAt s) areaW previewH s.scroll (s.focus == 3) false ++
    (if showFooter then [middle (txt footer {dim := true}) areaW] else [])
  let blockRows := rs.map (fun r => fit (blanks left ++ r) s.cols)
  let finalRows := List.replicate top (blanks s.cols) ++ blockRows ++
    List.replicate (s.rows-ah-top) (blanks s.cols)
  let cursor := if s.focus == 1 then (secW+tagMenu.x,tagMenu.y+1)
    else if s.focus == 2 then (lw+cal.x,cal.y+1)
    else if s.focus == 4 then (lw-3, mh+2) else (sections.x,sections.y+1)
  {rows := finalRows.take s.rows, x := left+cursor.1, y := top+cursor.2}

def scratchScreen (s : State) : RectImage :=
  let w := s.cols; let h := s.rows
  let mw := if s.pads.isEmpty then 53 else 61
  let a := ceilDiv (w*mw) (w+mw)
  let b := w-a
  let ps := sortedPads s
  let padLabels := "Make new scratchpad" :: ps.map (fun p =>
    p.1 ++ rep ' ' (32 - p.1.length) ++ ((lookup s.padTimes p.1).getD (pad2 (s.today.year%100) ++ "-" ++ pad2 s.today.month ++ "-" ++ pad2 s.today.day)))
  let keys := menu s (padTheme++"menu.border") "Scratchpads" padLabels s.padIndex a (h-2) (s.padFocus == 0)
  let p := padAt s
  let title := if s.padIndex != 0 then p.1 else if s.padVisited then "Create a new scratchpad" else "Select a scratchpad"
  let body := if s.padIndex == 0 then "No scratchpad selected" else p.2
  let right := preview s title body b (h-2) s.padScroll (s.padFocus != 0) true
  let hd := {bold := true : Face}
  {rows := ([middle (txt "Scratchpad Manager" hd) w hd, List.replicate w (ch '─')] ++
    sideBySide keys.rows right (h-2) a b {} {}).take h, x := keys.x, y := keys.y+2}

def centeredOverlay (s : State) (outer : RectImage) (pop : Picture) (cx cy : Nat) : RectImage :=
  let pw := (pop.head?.getD []).length
  let ph := pop.length
  let ox := (s.cols-pw)/2; let oy := (s.rows-ph)/2
  let shade := paletteCode (rgbLevel s.opts) 59 false
  let under := outer.rows.map (fun r => r.map (fun p =>
    {p with st := {p.st with dim := true, inv := false, fg := if p.st.fg == "" then shade else p.st.fg}}))
  let outerChar := fun y x => (((under[y]?.getD [])[x]?.getD {}).c)
  let rows := under.zipIdx.map (fun (r,i) => if oy ≤ i && i < oy+ph then
      let iq := i-oy
      let bar := (pop[iq]?.getD []).zipIdx.map (fun (p,k) =>
        let up := iq == 0 && oy > 0
        let down := iq+1 == ph && i+1 < s.rows
        let v := outerChar (if up then i-1 else i+1) (ox+k)
        let lft := k == 0 && ox > 0
        let rgt := k+1 == pw && k+ox+1 < s.cols
        let l := outerChar i (if lft then ox-1 else ox+k+1)
        if (up || down) && horizontalStroke p.c && verticalStroke v then {p with c := joinBar p.c (if up then 1 else 0) v}
        else if (lft || rgt) && verticalStroke p.c && horizontalStroke l then {p with c := joinBar p.c (if lft then 3 else 2) l}
        else p)
      fit (r.take ox ++ bar ++ r.drop (ox+pw)) s.cols
    else r)
  {rows, x := ox+cx, y := oy+cy}

def dialog (s : State) (outer : RectImage) : RectImage :=
  let confirm := s.modal == "delete"
  let msg := if confirm then
      if s.scratch then "Are you sure you want to delete the scratchpad \"" ++ (padAt s).1 ++ "\"?"
      else "Are you sure you want to delete a log file?"
    else "Enter the name of the scratchpad to open:"
  let w := min s.cols (msg.length+2)
  let b : Border := ⟨'╭','╮','╰','╯','─','│'⟩
  let iw := w-2
  let btn := fun (label : String) (sel : Bool) =>
    let st := {inv := sel : Face}
    [txt ("┌"++rep '─' label.length++"┐") st, txt ("│"++label++"│") st, txt ("└"++rep '─' label.length++"┘") st]
  let bs := if confirm then sideBySide (btn "Yes" (s.button == 0)) (btn "No" (s.button == 1)) 3 5 4 {} {}
    else btn "Submit" (s.button == 1)
  let editW := max 8 (s.input.length+1)
  let editSt := if s.button == 0 then {inv := true, fg := "97" : Face} else plain
  let inputs := if confirm then [] else [middle (fit (txt s.input editSt) editW editSt) iw]
  let body := [txt msg, List.replicate iw (ch '─')] ++ inputs ++ bs.map (fun r => middle r iw)
  let box := mergedFrame (framed b "" w (body.length+2) {} body) w (body.length+2)
  let bx := if confirm then 1+(iw-9)/2+(if s.button == 0 then 4 else 8)
    else if s.button == 1 then 1+(iw-8)/2+7 else 1+(iw-editW)/2+s.input.length
  let byy := if !confirm && s.button == 0 then 3 else body.length
  centeredOverlay s outer box bx byy

def scene (s : State) : RectImage :=
  let base := if s.scratch then scratchScreen s else annual s
  if s.modal == "" then base else dialog s base

def renderPicture (p : Picture) : String := String.intercalate "\r\n" (p.map emitRow)
def render (s : State) : String := renderPicture (scene s).rows
def startup := "\x00\x1bP$q q\x1b\\\x1b[?1049h\x1b[?7l\x1b[?1000h\x1b[?1003h\x1b[?1015h\x1b[?1006h\x00"
def moveEsc (n : Nat) (code : String) := if n == 0 then "" else "\x1b["++toString n++code
def rpos (s : State) (p : RectImage) (rev : Bool) :=
  moveEsc (s.rows-1-p.y) (if rev then "B" else "A") ++ moveEsc (s.cols-1-p.x) (if rev then "C" else "D")
def frame (previous : Option State) (s : State) : String :=
  let sc := scene s
  let lead := match previous with
    | none => "\r\x1b[2K"
    | some p => rpos p (scene p) true ++ "\r" ++ String.join (List.replicate (p.rows-1) "\x1b[1A")
  lead ++ renderPicture sc.rows ++ rpos s sc false ++
    (if s.modal == "new" && s.button == 0 then "\x1b[?25h\x1b[5 q" else "\x1b[?25l") ++ "\x00"

def suspend (s : State) :=
  rpos s (scene s) true ++ "\x1b[?1006l\x1b[?1015l\x1b[?1003l\x1b[?1000l\x1b[?7h\x1b[?1049l\x1b[?25h\x1b[1 q\x00"

def cleanup (s : State) := suspend s ++ "\r"

end Caps.Render
