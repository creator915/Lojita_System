import CapsLog.Types
import CapsLog.Calendar
import CapsLog.LogIndex
import CapsLog.ScreenTheme
import CapsLog.Frame
import CapsLog.Screen
namespace CapsLog.Annual
open CapsLog.Types CapsLog.Calendar CapsLog.LogIndex CapsLog.ScreenTheme CapsLog.Frame

/-- Wide terminal layout seen in the supplied demo: two filters over an events
list on the left, four months across on the right, and a full-width log preview. -/
def supported (v : View) (w h : Nat) := !v.scratch && w ≥ 120 && h ≥ 35

private def center (s : String) (w : Nat) : Line := plain (copies ((w - s.length) / 2) ' ' ++ s)

private def dayCell (p : Palette) (marks : Marks) (v : View) (month d : Nat) : Line :=
  let date : Date := ⟨v.cursor.year, month, d⟩
  let face := CapsLog.Screen.dateFace p marks v date (weekday date)
  ink face ((if d < 10 then " " else "") ++ toString d)

private def monthBox (c : Config) (p : Palette) (marks : Marks) (v : View) (m w h : Nat) : Block := Id.run do
  let first := (weekday ⟨v.cursor.year, m, 1⟩ + (if c.sundayStart then 0 else 6)) % 7
  let nd := daysInMonth v.cursor.year m
  let wk := if c.sundayStart then " S  M  T  W  T  F  S" else " M  T  W  T  F  S  S"
  let mut body := [ink "2" wk]
  for row in List.range 6 do
    let mut line : Line := []
    for i in List.range 7 do
      let k := row*7+i
      let day := k+1-first
      if i != 0 then line := line ++ plain " "
      line := line ++ (if k < first || nd < day then plain "  " else dayCell p marks v m day)
    body := body ++ [line]
  return box p.month (monthName m) false w h body

private def yearGrid (c : Config) (p : Palette) (marks : Marks) (v : View)
    (w h : Nat) : Block := Id.run do
  let wi := (w - 2) / 4
  let hi := (h - 2) / 3
  let mut rows := []
  for r in List.range 3 do
    let rh := if r == 2 then h - 2 - 2*hi else hi
    let mut gridRow := fillRows rh []
    for col in List.range 4 do
      let cw := if col == 3 then w - 2 - wi*3 else wi
      let b := monthBox c p marks v (r*4+col+1) cw rh
      gridRow := gridRow.zipWith (· ++ ·) b
    rows := rows ++ gridRow
  return box p.calendar (toString v.cursor.year) (v.focus == .calendar) w h rows

private def menu (names : List (Nat × String)) (index : Nat) (focused : Bool)
    (border : Border) (title : String) (w h : Nat) : Block := Id.run do
  let offset := min index (names.length - 1) + 1 - (h-2)
  let mut rows : Block := []
  for ((count,label), j) in ((names.drop offset).take (h-2)).zipIdx do
    let number := toString count
    let label := if offset+j == 0 then label else copies (4-number.length) ' ' ++ number ++ " │ " ++ label
    let face := if offset+j == index then (if focused then "7;1" else "7;2") else if focused then "" else "2"
    rows := rows ++ [ink face label]
  return box border title focused w h rows

private def filters (p : Palette) (m : Model) (v : View) (w h : Nat) : Block := Id.run do
  let sections := m.sectionItems.map fun s =>
    let count := (m.entries.filter fun x => matchesFilter x s none).length
    (count, if s == .all then "<select none>" else s.label)
  let tags := m.tagItems.map fun t =>
    let count := (m.entries.filter fun x => matchesFilter x m.chosenSection t).length
    (count, t.getD "<select none>")
  let half := w / 2
  return beside half h (menu sections v.sectionIndex (v.focus == .sections) p.sections "Sections" half h)
    (menu tags v.tagIndex (v.focus == .tags) p.tags "Tags" (w-half) h)

private def events (c : Config) (p : Palette) (today : Date) (w h : Nat) : Block :=
  let byGroup := c.events.map (·.groupName) |>.eraseDups
  let lines := byGroup.flatMap fun g =>
    let items := recentEvents {c with events := c.events.filter (fun e => e.groupName == g)} today
    let head := if items.isEmpty || g.isEmpty then [] else [ink "1" g]
    head ++ items.map fun e =>
      let when_ := if e.distance == 0 then "today" else if e.future then "in " ++ toString e.distance ++ " days"
                   else toString e.distance ++ " days ago"
      plain ("  - " ++ e.name ++ " " ++ formatDate "%m.%d." e.date ++ " (" ++ when_ ++ ")")
  box p.events "Events" false w h lines

def render (c : Config) (es : List Entry) (v : View) (w h : Nat) : String := Id.run do
  let p := palette c
  let model := model c es v
  let count := (es.filter fun e => e.date.year == v.cursor.year).length
  let title := "Today is: " ++ formatDate "%d. %m. %Y." v.today ++ "   -- There are " ++
    toString count ++ " log entries for year " ++ toString v.cursor.year ++ "."
  let topH := min (h-5) (max 29 ((h-1)*2/3))
  let right := max 90 (w*65/100)
  let left := w - right
  let listH := max 2 (topH*3/4)
  let leftBox := filters p model v left listH ++ events c p v.today left (topH-listH)
  let rightBox := yearGrid c p (yearMarks model c v.cursor.year) v right topH
  let mainPanel := beside left topH leftBox rightBox
  let text := ((es.find? fun e => e.date == v.cursor).map Entry.body).getD ""
  let bottomH := h - 1 - topH
  let preview := box p.preview ("Log preview for " ++ formatDate "%d. %m. %y." v.cursor) false w bottomH
    (CapsLog.Screen.markdownRows p.annualMarkdown (w-2) (bottomH-2) text)
  return encode w h ([center title w] ++ mainPanel ++ preview)

end CapsLog.Annual
