import Caps.Types
import Caps.Runtime
import Caps.UI
import Caps.Render
import Caps.Dates
namespace Caps.Front
open Caps.Types Caps.UI Caps.Runtime

def intent (s : Caps.Render.State) (key : String) : Intent :=
  match Caps.Render.action s key with
  | .none => .idle
  | .quit => .quit
  | .editLog d => if s.focus == 2 then .edit d else .idle
  | .deleteLog d => .erase d
  | .editPad n => .editPad (if s.modal == "new" && !n.endsWith ".md" then n ++ ".md" else n)
  | .deletePad n => .erasePad n

def next (s : Caps.Render.State) (key : String) : Caps.Render.State :=
  if key == "d" && !s.scratch && s.modal.isEmpty && !s.entries.any (·.date == s.selected) then s
  else Caps.Render.step s key

def display : Display Caps.Render.State where
  init := Caps.Render.init
  entries := fun s es ps ts => {s with entries := es, pads := ps, padTimes := ts, padIndex := min s.padIndex ps.length}
  resize := fun s w h => {s with cols := w, rows := h}
  year := fun s => s.selected.year
  next := next
  command := intent
  raw := Caps.Render.render
  startup := Caps.Render.startup
  frame := Caps.Render.frame
  cleanup := Caps.Render.cleanup

def daysIn (y : Nat) : List Date := (List.range 12).flatMap fun i =>
  (List.range (Caps.Dates.daysInMonth y (i+1))).map fun j => ⟨y, i+1, j+1⟩

def services (opener : Options → String → String → M Unit) : Services where
  dateAt := Caps.Dates.today
  dates := daysIn
  name := Caps.Dates.format
  header := Caps.Dates.header
  openEditor := opener

end Caps.Front
