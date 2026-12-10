import CapsLog.Types
import CapsLog.View.Model
import CapsLog.View.Theme
import CapsLog.View.Canvas
import CapsLog.View.Calendar
import CapsLog.View.Panes
namespace CapsLog.View
open CapsLog.Types
open Model Theme Canvas Calendar Panes

private def rotate (f : Focus) (back : Bool) : Focus :=
  match f, back with
  | .calendar, false | .tags, true => .sections
  | .sections, false | .calendar, true => .tags
  | _, _ => .calendar

private def indexKey (key : String) : Bool :=
  ["up","k","left","h","down","j","right","l","r"].contains key

private def moved (idx limit : Nat) (key : String) : Nat :=
  if key == "r" then 0
  else if ["down","j","right","l"].contains key then min limit (idx+1)
  else idx-1

def handle (cfg : Config) (logs : List Entry) (notes : List Scratch) (screen : Screen)
    (key : String) : Screen × Action := Id.run do
  let s := { screen with today := saneDate screen.today, cursor := saneDate screen.cursor,
                         scratchIdx := min screen.scratchIdx notes.length, message := "" }
  if key == "ctrl-c" || key == "q" then return (s, .quit)
  if key == "s" then return ({ s with scratch := !s.scratch }, .redraw)
  if key == "esc" then
    if s.scratch then return ({ s with scratch := false }, .redraw)
    return (s, .quit)
  if key == "enter" then return (s, .edit)
  if s.scratch then
    if indexKey key then return ({ s with scratchIdx := moved s.scratchIdx notes.length key }, .redraw)
    return (s, .redraw)
  if key == "tab" || key == "backtab" then
    return ({ s with focus := rotate s.focus (key == "backtab") }, .redraw)
  if key == "+" || key == "-" then
    return ({ s with cursor := shiftYear s.cursor (if key == "+" then 1 else -1) }, .redraw)
  if s.focus == .calendar then
    if key == "d" then return (s, .erase)
    let date := match key with
      | "left" | "h" => shiftDay s.cursor (-1)
      | "right" | "l" => shiftDay s.cursor 1
      | "up" | "k" => shiftDay s.cursor (-7)
      | "down" | "j" => shiftDay s.cursor 7
      | "r" => s.today
      | _ => s.cursor
    return ({ s with cursor := date }, .redraw)
  if indexKey key then
    let m := menus (index cfg logs) s
    if s.focus == .sections then
      let i := moved m.sectionIdx m.areas.length key
      return ({ s with sectionIdx := i, tagIdx := if i == m.sectionIdx then m.tagIdx else 0 }, .redraw)
    return ({ s with sectionIdx := m.sectionIdx, tagIdx := moved m.tagIdx m.labels.length key }, .redraw)
  return (s, .redraw)

-- Contract at the hand-off to the editor: even a stale menu index is
-- normalized to a real note or exactly the one-past-the-end "new" slot.
theorem enter_effect (cfg : Config) (logs : List Entry) (notes : List Scratch) (s : Screen) :
    let out := handle cfg logs notes s "enter"
    out.2 = .edit ∧ out.1.scratch = s.scratch ∧ out.1.scratchIdx = min s.scratchIdx notes.length :=
  ⟨rfl, rfl, rfl⟩

theorem delete_effect (cfg : Config) (logs : List Entry) (notes : List Scratch) (s : Screen) :
    (handle cfg logs notes s "d").2 =
      (if s.scratch then .redraw else if s.focus == .calendar then .erase else .redraw) := by
  obtain ⟨today, cursor, area, tag, focus, pad, idx, msg⟩ := s
  cases pad <;> cases focus <;> rfl

private def sidebar (cx : Context) (m : Menus) (w h : Nat) : Block := Id.run do
  let s := cx.screen
  let sec (n : Nat) := sectionMenu cx.theme w n s m
  let tags (n : Nat) := tagMenu cx.theme w n s m
  let events (n : Nat) := eventList cx.theme w n cx.cfg s
  if h < 8 then
    return match s.focus with
      | .calendar => events h
      | .sections => sec h
      | .tags => tags h
  let sh := (h+2)/3
  let th := (h+1)/3
  return sec sh ++ tags th ++ events (h-sh-th)

private def calendarBody (cx : Context) (logs : List Entry) (w h : Nat) (showEvents : Bool) : Block :=
  let eh := if showEvents && h >= 14 then min 6 (h/4) else 0
  let budget := h-eh
  let wantPreview := if budget >= 9 then 3 else 0
  let ch := preferredHeight cx.theme w (budget-wantPreview)
  yearGrid cx w ch ++
    (if eh > 0 then eventList cx.theme w eh cx.cfg cx.screen else []) ++
    entryPreview cx.theme w (budget-ch) cx.screen logs

private def annualBody (cx : Context) (m : Menus) (logs : List Entry) (w h : Nat) : Block := Id.run do
  let s := cx.screen
  let a := cx.theme
  if w >= 112 && h >= 15 then
    let left := min (w/3) (max 32 (w-94))
    let cw := w-left
    let ch := preferredHeight a cw (h-min 5 (h/4))
    let eh := min 8 (max 3 (ch/4))
    let mh := ch-eh
    let menus := beside (sectionMenu a (left/2) mh s m) (tagMenu a (left-left/2) mh s m)
    let side := menus ++ eventList a left eh cx.cfg s
    return beside side (yearGrid cx cw ch) ++ entryPreview a w (h-ch) s logs
  if w >= 48 then
    let left := min 38 (max 19 (w/4))
    return beside (sidebar cx m left h) (calendarBody cx logs (w-left) h false)
  if s.focus == .calendar then return calendarBody cx logs w h true
  let mh := if h < 9 then h else max 6 (2*h/3)
  let menus := if w >= 31 then
      beside (sectionMenu a (w/2) mh s m) (tagMenu a (w-w/2) mh s m)
    else if mh >= 6 then
      sectionMenu a w ((mh+1)/2) s m ++ tagMenu a w (mh/2) s m
    else if s.focus == .sections then sectionMenu a w mh s m else tagMenu a w mh s m
  return menus ++ entryPreview a w (h-mh) s logs

private def annualHeader (w : Nat) (s : Screen) (logs : List Entry) : Line :=
  let d := s.today
  let count := (logs.filter (fun e => e.date.year == s.cursor.year)).length
  let date := padNum 2 d.day ++ ". " ++ padNum 2 d.month ++ ". " ++ toString d.year ++ "."
  let year := toString s.cursor.year
  let label := if w >= 64 then "Today is: " ++ date ++ "  --  There are " ++ toString count ++ " log entries for year " ++ year ++ "."
    else "Caps-Log  " ++ isoDate s.cursor ++ "   " ++ toString count ++ " entries"
  plain (spaces ((w-label.length)/2)) ++ ink "1" label

private def footer (s : Screen) : Line :=
  if !s.message.isEmpty then ink "1;33" s.message
  else if s.scratch then ink "2" "Enter edit/new  ↑↓ select  s back  q quit"
  else ink "2" "Tab focus  hjkl move  r today  Enter edit  d delete  +/- year  s scratch  q quit"

-- A single addressed frame. The screen model, archive and config remain
-- immutable; editing/deleting is an Action interpreted outside this module.
def render (cfg : Config) (logs : List Entry) (notes : List Scratch) (screen : Screen)
    (cols rows : Nat) : String := Id.run do
  if cols == 0 || rows == 0 then return ""
  let w := min cols 512
  let h := min rows 200
  let s := { screen with cursor := saneDate screen.cursor, today := saneDate screen.today,
                         scratchIdx := min screen.scratchIdx notes.length }
  let foot := if h >= 4 then [footer s] else []
  let avail := h - 1 - foot.length
  if h == 1 && !s.message.isEmpty then return draw w h [footer s]
  if s.scratch then
    let head := ink "1;36" "Scratchpad  " ++ plain (scratchName notes s.scratchIdx)
    return draw w h (head :: (scratchBody (Theme.scratch cfg) w avail s notes ++ foot))
  let items := index cfg logs
  let m := countMenus items (menus items s)
  let cx : Context := ⟨cfg, Theme.annual cfg, s, dayKinds items m s.cursor.year⟩
  return draw w h (annualHeader w s logs :: (annualBody cx m logs w avail ++ foot))

end CapsLog.View
