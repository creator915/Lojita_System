import CapsLog.Types
import CapsLog.View.Model
import CapsLog.View.Theme
import CapsLog.View.Canvas
namespace CapsLog.View.Panes
open CapsLog.Types CapsLog.View.Model CapsLog.View.Theme CapsLog.View.Canvas

private def inlineRuns (base code : Ink) : List String → Line
  | txt :: quoted :: rest@(_ :: _) =>
    ink base txt ++ ink code ("`" ++ quoted ++ "`") ++ inlineRuns base code rest
  | xs => ink base (String.intercalate "`" xs)

private def markdownInk (md : Markdown) (line : String) : Ink := Id.run do
  let s := line.trimAsciiStart.toString
  let n := (s.toList.takeWhile (· == '#')).length
  if 0 < n && n <= 6 && ((afterMarker s (rep '#' n)).isSome || s.length == n) then
    return md.headings[n-1]?.getD "1"
  if s.startsWith ">" then return md.quote
  if ["*", "-", "+"].any (fun k => (afterMarker s k).isSome) then return md.list
  return ""

private def mdRows (md : Markdown) (width height : Nat) (f : Option Fence) : List String → Block
  | [] => []
  | raw :: rest => Id.run do
    if height == 0 then return []
    let line := if raw.endsWith "\r" then (raw.dropEnd 1).toString else raw
    let (next, fenced) := fenceStep f line
    let pre := fenced || line.startsWith "    " || line.startsWith "\t"
    let code := if pre then md.code else markdownInk md line
    let rows := wrap width height line
    let painted := rows.map fun row => if pre then ink code row else inlineRuns code md.code (row.splitOn "`")
    return painted ++ mdRows md width (height-rows.length) next rest

def preview (b : Border) (md : Markdown) (w h : Nat) (title : String)
    (body : Option String) (missing emptyText : String) : Block :=
  let lines := match body with
    | none => [ink "2" missing]
    | some "" => [ink "2" emptyText]
    | some text => mdRows md (innerW b w h) (innerH b w h) none (text.splitOn "\n")
  panel b w h title lines

def entryPreview (a : Annual) (w h : Nat) (s : Screen) (logs : List Entry) : Block :=
  let entry := logs.find? (fun e => e.date == s.cursor)
  let d := s.cursor
  let title := "Log preview for " ++ padNum 2 d.day ++ ". " ++ padNum 2 d.month ++ ". " ++ padNum 2 (d.year%100) ++ "."
  preview a.preview a.md w h title (entry.map (·.body)) "No entry. Enter to write." "(Empty entry)"

def allSections := "All sections"
def allTags := "All tags"

private def countLabels (counts : List Nat) (names : List String) : List String :=
  if counts.length == names.length then List.zipWith (fun n label => toString n ++ "  " ++ label) counts names
  else names

def sectionMenu (a : Annual) (w h : Nat) (s : Screen) (m : Menus) : Block :=
  menu a.sections w h "Sections" ("<select none>" :: countLabels m.areaCounts (m.areas.map Area.label)) m.sectionIdx (s.focus == .sections)

def tagMenu (a : Annual) (w h : Nat) (s : Screen) (m : Menus) : Block :=
  menu a.tags w h "Tags" ("<select none>" :: countLabels m.tagCounts m.labels) m.tagIdx (s.focus == .tags)

private def whenText (n : Int) : String :=
  if n == 0 then "today" else
    let amount := toString n.natAbs ++ (if n.natAbs == 1 then " day" else " days")
    if n < 0 then amount ++ " ago" else "in " ++ amount

def eventList (a : Annual) (w h : Nat) (cfg : Config) (s : Screen) : Block := Id.run do
  let height := innerH a.events w h
  let nearestEvents := cfg.events.filterMap (nearest s.today)
  let groups := (nearestEvents.map fun n => n.event.group).eraseDups
  let near := nearEvents cfg s.today
  let chosen := if nearestEvents.length + groups.length > height && !near.isEmpty then near else nearestEvents
  let rows := groups.flatMap fun group =>
    let groupRows := (chosen.filter (fun x => x.event.group == group)).map fun e =>
      let label := e.event.name ++ " " ++ padNum 2 e.event.month ++ "." ++ padNum 2 e.event.day ++ "."
      let since := if e.delta.natAbs < cfg.recentEventsWindow then " (" ++ whenText e.delta ++ ")" else ""
      ink a.event ("  " ++ label) ++ plain since
    let heading := if group.isEmpty || groupRows.isEmpty then [] else [ink "1" group]
    heading ++ groupRows
  return panel a.events w h "Events" (if rows.isEmpty then [ink "2" "No annual events"] else rows)

def newScratch := "<new scratch>"

def scratchName (notes : List Scratch) (idx : Nat) : String :=
  (notes[idx]?.map (·.name)).getD newScratch

def scratchBody (t : Pad) (w h : Nat) (s : Screen) (notes : List Scratch) : Block := Id.run do
  let idx := min s.scratchIdx notes.length
  let opts := notes.map (·.name) ++ [newScratch]
  let note := notes[idx]?
  let left (w h : Nat) := menu t.menu w h "Scratches" opts idx true
  let right (w h : Nat) := preview t.preview t.md w h ("Preview · " ++ scratchName notes idx)
    (note.map (·.body)) "Enter to create a new scratch." "(Empty scratch)"
  if w >= 48 then
    let mw := min 38 (max 17 (w/3))
    return beside (left mw h) (right (w-mw) h)
  if h < 4 then return left w h
  let mh := min (h-2) (min (opts.length+2) (max 3 (h/2)))
  return left w mh ++ right w (h-mh)

end CapsLog.View.Panes
