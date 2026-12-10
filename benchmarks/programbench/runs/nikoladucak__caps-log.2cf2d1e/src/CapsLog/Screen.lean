import CapsLog.Types
import CapsLog.Calendar
import CapsLog.LogIndex
import CapsLog.ScreenTheme
import CapsLog.Frame
namespace CapsLog.Screen

open CapsLog.Types CapsLog.Calendar CapsLog.LogIndex CapsLog.ScreenTheme CapsLog.Frame

private def prevKey (k : String) := ["up","left","k","h"].contains k
private def nextKey (k : String) := ["down","right","j","l"].contains k

private def advance (i last : Nat) (forward : Bool) : Nat :=
  let i := min i last
  if forward then min last (i+1) else i-1

private def cycleFocus (f : Focus) (back : Bool) : Focus :=
  match f, back with
  | .calendar, false | .tags, true => .sections
  | .sections, false | .calendar, true => .tags
  | _, _ => .calendar

/-- Indexes in edit/delete actions always refer to the input lists. Moving
    a section immediately changes the tag menu and clears its old selection. -/
def handle (c : Config) (entries : List Entry) (notes : List Note)
    (v : View) (key : String) : View × Action := Id.run do
  if key == "quit" || key == "q" then return (v,.quit)
  if key == "s" then return ({v with scratch := !v.scratch, noteIndex := min v.noteIndex notes.length},.stay)
  if v.scratch then
    let i := min v.noteIndex notes.length
    let v := {v with noteIndex := i}
    if key == "escape" then return ({v with scratch := false},.stay)
    if key == "n" || key == "+" then return (v,.newNote)
    if key == "enter" then return (v,if i < notes.length then .editNote else .newNote)
    if key == "d" then return (v,if i < notes.length then .deleteNote else .stay)
    if prevKey key || nextKey key then
      return ({v with noteIndex := advance i notes.length (nextKey key)},.stay)
    return (v,.stay)
  if key == "escape" then
    return if v.focus == .calendar then (v,.quit) else ({v with focus := .calendar},.stay)
  if key == "enter" then return (v,.editDay)
  if key == "d" && v.focus == .calendar && entries.any (fun e => e.date == v.cursor) then
    return (v,.deleteDay)
  if key == "tab" || key == "backtab" then
    return ({v with focus := cycleFocus v.focus (key == "backtab")},.stay)
  if key == "+" || key == "-" then
    let y := if key == "+" then v.cursor.year + 1 else v.cursor.year - 1
    return ({v with cursor := changeYear v.cursor y},.stay)
  if key == "r" then return ({v with cursor := v.today},.stay)
  if !(prevKey key || nextKey key) then return (v,.stay)
  let forward := nextKey key
  match v.focus with
  | .calendar =>
    let n := if ["up","down","k","j"].contains key then 7 else 1
    return ({v with cursor := moveDays v.cursor forward n},.stay)
  | .sections =>
    let m := model c entries v
    let i := advance v.sectionIndex (m.sectionItems.length-1) forward
    return ({v with sectionIndex := i, tagIndex := if i == v.sectionIndex then v.tagIndex else 0},.stay)
  | .tags =>
    let m := model c entries v
    return ({v with tagIndex := advance v.tagIndex (m.tagItems.length-1) forward},.stay)

private def itemLines (items : List String) (idx height : Nat) (active : Bool) : Block :=
  let i := min idx (items.length-1)
  let start := min (items.length-height) (i - height/2)
  (((items.drop start).take height).zipIdx).map (fun (name,j) =>
    if start+j == i then ink (if active then "7;1" else "1") ("› " ++ name) else plain ("  " ++ name))

private def sectionMenu (p : Palette) (m : Model) (v : View) (w h : Nat) : Block :=
  let title := if h < 3 then "Sections: " ++ m.chosenSection.label else "Sections"
  box p.sections title (v.focus == .sections) w h
    (itemLines (m.sectionItems.map Section.label) v.sectionIndex (h-2) (v.focus == .sections))

private def tagMenu (p : Palette) (m : Model) (v : View) (w h : Nat) : Block :=
  let title := if h < 3 then "Tags: " ++ tagLabel m.tag else "Tags"
  box p.tags title (v.focus == .tags) w h
    (itemLines (m.tagItems.map tagLabel) v.tagIndex (h-2) (v.focus == .tags))

private def eventLine (p : Palette) (width : Nat) (e : Nearby) : Line :=
  let unit := if e.distance == 1 then " day" else " days"
  let dt := if e.distance == 0 then "Today" else if e.future then "in " ++ toString e.distance ++ unit
            else toString e.distance ++ unit ++ " ago"
  let brief := if e.distance == 0 then "Today" else if e.future then "in " ++ toString e.distance ++ "d"
               else toString e.distance ++ "d ago"
  let dt := if dt.length + 3 + e.name.length ≤ width then dt else brief
  ink p.eventFace dt ++ plain (" · " ++ e.name)

private def eventList (p : Palette) (events : List Nearby) (w h : Nat) : Block :=
  let body := if events.isEmpty then [ink "2" "No events nearby"] else (events.take (h-2)).map (eventLine p (w-2))
  box p.events "Events" false w h body

private def inlineCode (base code : String) : List String → Bool → Line → Line
  | [], _, acc => acc.reverse
  | s::rest, inside, acc =>
    let acc := ⟨s,if inside then code else base⟩ :: acc
    if rest.isEmpty then acc.reverse else inlineCode base code rest (!inside) (⟨"`",code⟩ :: acc)

private def mdLine (md : Markdown) (raw : String) (fenced : Bool) : Line := Id.run do
  if fenced || raw.startsWith "    " || raw.startsWith "\t" then return ink md.code raw
  let cs := raw.trimAsciiStart.toString.toList
  let depth := (cs.takeWhile (· == '#')).length
  let heading := depth ≥ 1 && depth ≤ 6 && ((cs.drop depth).head?.all (fun c => c == ' ' || c == '\t'))
  let role := if heading then md.headings[depth-1]?.getD "1"
    else if cs.head? == some '>' then md.quote
    else if (['*','-','+'].contains (cs.head?.getD ' ')) &&
      ((cs.drop 1).head?.any (fun c => c == ' ' || c == '\t')) then md.listColor
    else ""
  return inlineCode role md.code (raw.splitOn "`") false []

private def mdRows (md : Markdown) (width : Nat) : List String → Nat → Option Fence → Block
  | [], _, _ => []
  | _::_, 0, _ => []
  | raw::rest, n+1, f =>
    let s := raw.trimAsciiEnd.toString
    let next := nextFence f s
    let visible := String.ofList (s.toList.take (width*(n+1)*4 + 32))
    let here := wrap width (n+1) (mdLine md visible (f.isSome || next.isSome))
    here ++ mdRows md width rest (n+1-here.length) next

def markdownRows (md : Markdown) (width height : Nat) (text : String) : Block :=
  mdRows md width (text.splitOn "\n") height none

private def previewBox (md : Markdown) (b : Border) (title : String) (body : Option String)
    (hint : String) (w h : Nat) : Block := Id.run do
  if w < 3 || h < 3 then return box b title false w h []
  let content := match body with
    | none => wrap (w-2) (h-2) (ink "2" hint)
    | some s => if s.isEmpty then [ink "2" "(empty)"] else markdownRows md (w-2) (h-2) s
  return box b title false w h content

private def entryPreview (p : Palette) (e : Option Entry) (w h : Nat) : Block :=
  let title := "Log Entry Preview" ++ (e.map (fun x => " · " ++ x.name)).getD ""
  previewBox p.annualMarkdown p.preview title (e.map Entry.body) "No log entry. Enter to write." w h

def dateFace (p : Palette) (marks : Marks) (v : View) (d : Date) (wd : Nat) : String :=
  let i := slot d.month d.day
  let hit := marks.highlighted.testBit i
  let event := marks.events.testBit i
  let face := if d == v.today then p.todayFace
    else if event then p.eventFace
    else if hit then p.hitFace
    else if marks.logged.testBit i then p.logFace
    else if wd == 0 || wd == 6 then p.weekendFace else p.emptyFace
  face ++ (if hit && (event || d == v.today) then ";4" else "") ++ (if d == v.cursor then ";7" else "")

private def weekLine (p : Palette) (marks : Marks) (c : Config) (v : View)
    (m first count week : Nat) : Line := Id.run do
  let mut line : Line := []
  for j in List.range 7 do
    if j != 0 then line := line ++ plain " "
    let k := week*7+j
    if k < first || k-first ≥ count then line := line ++ plain "  "
    else
      let day := k-first+1
      let d : Date := ⟨v.cursor.year,m,day⟩
      let wd := (j + (if c.sundayStart then 0 else 1)) % 7
      line := line ++ ink (dateFace p marks v d wd) ((if day < 10 then " " else "") ++ toString day)
  return line

private def monthPanel (p : Palette) (marks : Marks) (c : Config) (v : View) (m w h : Nat) : Block :=
  let count := daysInMonth v.cursor.year m
  let first := (weekday ⟨v.cursor.year,m,1⟩ + (if c.sundayStart then 0 else 6)) % 7
  let active := m == v.cursor.month
  let nWeeks := min 6 (h-3)
  let start := if active then min (6-nWeeks) ((first+v.cursor.day-1)/7 - nWeeks/2) else 0
  let inset := plain (copies ((w-22)/2) ' ')
  let names := if c.sundayStart then "Su Mo Tu We Th Fr Sa" else "Mo Tu We Th Fr Sa Su"
  let weeks := (List.range nWeeks).map fun i => inset ++ weekLine p marks c v m first count (start+i)
  box p.month (monthName m) active w h ((inset ++ ink "2" names) :: weeks)

private def monthColumns (w : Nat) := max 1 (min 12 ((w-2)/22))

private def calPanel (p : Palette) (marks : Marks) (c : Config) (v : View) (w h : Nat) : Block := Id.run do
  let y := v.cursor.year
  let title := "Calendar " ++ toString y
  if w < 24 || h < 6 then
    let label := formatDate "%a %d %B" v.cursor
    let whenTooShort := if h ≤ 2 then label else title
    return box p.calendar whenTooShort (v.focus == .calendar) w h
      [ink (dateFace p marks v v.cursor (weekday v.cursor)) label,plain "←/→ day   ↑/↓ week"]
  let cw := w-2
  let nc := monthColumns w
  let nr := (12+nc-1)/nc
  let visible := min nr (max 1 ((h-2)/9))
  let mh := min 9 (h-2)
  let row0 := min (nr-visible) (((v.cursor.month-1)/nc/visible)*visible)
  let mut grid : Block := []
  for i in List.range visible do
    let mut line : Block := List.replicate mh []
    for j in List.range nc do
      let m := (row0+i)*nc+j+1
      let wj := cw/nc + (if j < cw%nc then 1 else 0)
      let panel := if m ≤ 12 then monthPanel p marks c v m wj mh else List.replicate mh (plain (copies wj ' '))
      line := line.zipWith (· ++ ·) panel
    grid := grid ++ line
  let legend := ink p.logFace "Log" ++ plain "  " ++ ink p.hitFace "Match" ++ plain "  " ++
    ink p.eventFace "Event" ++ plain "  " ++ ink p.todayFace "Today"
  return box p.calendar title (v.focus == .calendar) w h (grid ++ [legend])

private def sideMenus (p : Palette) (m : Model) (v : View) (w h : Nat) : Block :=
  if w < 28 then
    if v.focus == .tags then tagMenu p m v w h else sectionMenu p m v w h
  else
    beside (w/2) h (sectionMenu p m v (w/2) h) (tagMenu p m v (w-w/2) h)

private def annualBody (p : Palette) (marks : Marks) (c : Config) (m : Model) (v : View)
    (entry : Option Entry) (nearbyEvents : List Nearby) (w h : Nat) : Block := Id.run do
  if w ≥ 54 then
    let sw := min 38 (max 20 (w/4))
    let cw := w-sw
    if h < 13 then
      let left := match v.focus with
        | .calendar => entryPreview p entry sw h
        | .tags => tagMenu p m v sw h
        | .sections => sectionMenu p m v sw h
      return beside sw h left (calPanel p marks c v cw h)
    let nc := monthColumns cw
    let fullH := 2+9*((12+nc-1)/nc)
    let below := fullH+5 ≤ h
    let sidePreview := if below then 0 else max 4 (h/3)
    let eh := max 3 ((h-sidePreview)/3)
    let menuH := h-sidePreview-eh
    let sh := (menuH + (if v.focus == .sections then 1 else 0))/2
    let left := sectionMenu p m v sw sh ++ tagMenu p m v sw (menuH-sh) ++ eventList p nearbyEvents sw eh ++
      (if below then [] else entryPreview p entry sw sidePreview)
    let right := if below then calPanel p marks c v cw fullH ++ entryPreview p entry cw (h-fullH)
                 else calPanel p marks c v cw h
    return beside sw h left right
  if h < 8 then
    match v.focus with
    | .sections => return sectionMenu p m v w h
    | .tags => return tagMenu p m v w h
    | .calendar => return calPanel p marks c v w h
  let mh := if v.focus == .calendar then (if h ≥ 18 then 4 else 0) else min 8 (max 4 (h/3))
  let eh := if !nearbyEvents.isEmpty && h ≥ 16 then 3 else 0
  let avail := h-mh-eh
  let ph := if avail ≥ 10 then max 3 (avail/4) else 0
  return calPanel p marks c v w (avail-ph) ++ sideMenus p m v w mh ++
    eventList p nearbyEvents w eh ++ entryPreview p entry w ph

private def scratchBody (p : Palette) (notes : List Note) (v : View) (w h : Nat) : Block := Id.run do
  let i := min v.noteIndex notes.length
  let labels := notes.map Note.name ++ ["+ New note"]
  let selected := notes[i]?
  let menu := fun mw mh => box p.scratchMenu "Notes" true mw mh (itemLines labels i (mh-2) true)
  let title := "Preview" ++ (selected.map (fun n => " · " ++ n.name)).getD ""
  let hint := if notes.isEmpty then "No notes yet. Press n or Enter to create one." else "Enter to create a note."
  let preview := fun pw ph => previewBox p.scratchMarkdown p.scratchPreview title (selected.map Note.body) hint pw ph
  if w ≥ 52 then
    let mw := min 38 (max 18 (w/3))
    return beside mw h (menu mw h) (preview (w-mw) h)
  let mh := if h ≤ 5 then h else min (max 3 (h/3)) (labels.length+2)
  return menu w mh ++ preview w (h-mh)

private def annualHeader (p : Palette) (c : Config) (m : Model) (v : View) (w : Nat) : Line :=
  let date := formatDate (if w < 30 then "%F" else "%a %F") v.cursor
  let head := if w < 50 then ink "1" date else ink "96;1" "Caps-Log" ++ plain "  " ++ ink "1" date
  let names := c.events.filterMap (fun e => if e.month == v.cursor.month && e.day == v.cursor.day then some e.name else none)
  let events := if names.isEmpty then [] else ink p.eventFace ("  · " ++ String.intercalate ", " names)
  head ++ events ++ plain ("  │  " ++ m.chosenSection.label ++ " / " ++ tagLabel m.tag)

private def hintLine (w : Nat) (variants : List String) : Line :=
  ink "2" ((variants.find? (fun s => s.length ≤ w)).getD "")

/-- Render within the viewport. Paging is anchored to the cursor; menus
    window around their selection rather than dropping off-screen rows. -/
def render (c : Config) (entries : List Entry) (notes : List Note) (v : View) (cols rows : Nat) : String := Id.run do
  let w := min cols 600
  let h := min rows 200
  if w == 0 || h == 0 then return ""
  let p := palette c
  let footer := if h ≥ 5 then 1 else 0
  let bodyH := h-1-footer
  if v.scratch then
    let title := ink "96;1" "Scratchpad" ++ plain ("  │  Caps-Log  │  " ++ toString notes.length ++ " notes")
    let hint := hintLine w ["j/k select · Enter edit/create · n new · d delete · s back · q quit",
      "j/k move  Enter edit  n new  d del  s back  q quit", "Enter edit  n new  s back  q quit",
      "n new  s back", "s back", "s"]
    return encode w h ([title] ++ scratchBody p notes v w bodyH ++ (if footer == 1 then [hint] else []))
  let m := model c entries v
  let marks := yearMarks m c v.cursor.year
  let entry := entries.find? (fun e => e.date == v.cursor)
  let near := recentEvents c v.today
  let body := annualBody p marks c m v entry near w bodyH
  let hint := hintLine w ["Tab focus · hjkl/arrows move · Enter edit · s scratch · +/- year · r today · d delete · q quit",
    "Tab focus  hjkl move  Enter edit  s scratch  +/- year  r today  d del  q quit",
    "Tab focus  hjkl move  Enter edit  +/- year  s scratch  q quit",
    "Tab focus  Enter edit  s notes  q quit", "Tab focus  s notes  q quit", "Tab focus", "q"]
  return encode w h ([annualHeader p c m v w] ++ body ++ (if footer == 1 then [hint] else []))

end CapsLog.Screen
