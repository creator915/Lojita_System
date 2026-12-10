import CapsLog.Types
import CapsLog.View.Model
import CapsLog.View.Theme
import CapsLog.View.Canvas
namespace CapsLog.View.Calendar
open CapsLog.Types CapsLog.View.Model CapsLog.View.Theme CapsLog.View.Canvas

def monthName (m : Nat) : String :=
  #["January", "February", "March", "April", "May", "June", "July", "August",
    "September", "October", "November", "December"][m-1]?.getD "?"

private def wd (n : Nat) := #["Su","Mo","Tu","We","Th","Fr","Sa"][n%7]?.getD ""

private def eventDay (es : List Event) (d : Date) : Bool :=
  es.any fun e => e.day == d.day && e.month == d.month

structure Context where
  cfg : Config
  theme : Annual
  screen : Screen
  kinds : Array DayKind

private def dayCell (cx : Context) (d : Date) (withMark : Bool) : Line :=
  let k := dayKind cx.kinds d
  let ev := eventDay cx.cfg.events d
  let mark := if k == .hit then "*" else if k == .log then "·" else if ev then "+" else " "
  let label := (if withMark then mark else "") ++ (if d.day < 10 then " " else "") ++ toString d.day
  let a := cx.theme
  let code := if ev then a.event else if d == cx.screen.today then a.today else
    match k with
    | .hit => a.hit
    | .log => a.log
    | .empty => if weekday d == 0 || weekday d == 6 then a.weekend else a.empty
  ink (if d == cx.screen.cursor then combine code "7" else code) label

private def monthPanel (cx : Context) (m w h : Nat) : Block := Id.run do
  let y := cx.screen.cursor.year
  let focus := m == cx.screen.cursor.month
  let count := monthDays y m
  let target := if focus then cx.screen.cursor.day else 1
  let border := cx.theme.month
  let width := innerW border w h
  let height := innerH border w h
  let title := monthName m
  if width < 14 || height < 2 then
    let start := scrollStart count (target-1) height
    let list := (List.range (min count height)).map fun n =>
      let d : Date := ⟨y,m,start+n+1⟩
      dayCell cx d true ++ plain (" " ++ wd (weekday d))
    return panel border w h title list focus
  let stride := if width >= 21 then 3 else 2
  let margin := plain (spaces ((width - 7*stride) / 2))
  let first := if cx.cfg.sundayStart then 0 else 1
  let offset := (weekday ⟨y,m,1⟩ + 7 - first) % 7
  let weeks := (offset + count + 6) / 7
  let visibleWeeks := min (height-1) weeks
  let start := scrollStart weeks ((offset+target-1)/7) visibleWeeks
  let header := margin ++ ink "2" (String.join ((List.range 7).map fun i =>
    (if stride == 3 then " " else "") ++ wd (first+i)))
  let week (i : Nat) := margin ++ (List.range 7).flatMap fun j =>
    let pos := (start+i)*7+j
    let day := pos + 1 - offset
    if pos < offset || day > count then plain (spaces stride)
    else dayCell cx ⟨y,m,day⟩ (stride == 3)
  return panel border w h title (header :: (List.range visibleWeeks).map week) focus

-- Whole months are never clipped off the right edge. At intermediate sizes
-- the grid is a page of the year; every page includes the cursor's month.
private def columns (w : Nat) : Nat :=
  ([12,6,4,3,2].find? (fun n => 23*n <= w)).getD 1

private def monthHeight (t : Annual) := if t.month == .empty then 8 else 9

def preferredHeight (t : Annual) (w budget : Nat) : Nat :=
  let width := innerW t.calendar w budget
  let avail := innerH t.calendar w budget
  let mh := monthHeight t
  let bands := max 1 (min (12 / columns width) (avail / mh))
  min budget (budget - avail + bands * mh)

def yearGrid (cx : Context) (w h : Nat) : Block := Id.run do
  let s := cx.screen
  let a := cx.theme
  let width := innerW a.calendar w h
  let height := innerH a.calendar w h
  let title := "Calendar " ++ toString s.cursor.year
  if height < 3 then
    let summary := dayCell cx s.cursor true ++ plain (" " ++ wd (weekday s.cursor) ++ " · " ++ monthName s.cursor.month)
    return panel a.calendar w h title [summary] (s.focus == .calendar)
  let cols := columns width
  let bands := min (12 / cols) (max 1 (height / monthHeight a))
  let mh := min (monthHeight a) (height / bands)
  let count := cols*bands
  let start := min (12-count) (((s.cursor.month-1)/count)*count)
  let grid := (List.range bands).flatMap fun row =>
    let tile (col : Nat) := monthPanel cx (1+start+cols*row+col)
      (width/cols + (if col < width%cols then 1 else 0)) mh
    ((List.range (cols-1)).map fun i => tile (i+1)).foldl beside (tile 0)
  return panel a.calendar w h title grid (s.focus == .calendar)

end CapsLog.View.Calendar
