import CapsLog.Types
import Std.Data.HashMap.Basic
namespace CapsLog.View.Model
open CapsLog.Types

inductive Area where
  | root
  | named (name : String)
  deriving BEq, Inhabited, Repr

def Area.label : Area → String
  | .root => "<root section>"
  | .named name => name

-- A header is a mention in its own right, even if no tags follow it.
structure Mention where
  area : Area
  tag : Option String
  deriving BEq, Repr

abbrev Fence := Char × Nat

-- The delimiter lines themselves are part of the fenced code block.
def fenceStep (f : Option Fence) (line : String) : Option Fence × Bool := Id.run do
  let chars := line.trimAscii.toString.toList
  let some c := chars.head? | return (f, f.isSome)
  if c != '`' && c != '~' then return (f, f.isSome)
  let n := (chars.takeWhile (· == c)).length
  match f with
  | some (ch, len) =>
    if c == ch && n >= len && n == chars.length then return (none, true)
    return (f, true)
  | none =>
    if n >= 3 then return (some (c, n), true)
    return (none, false)

def afterMarker (line marker : String) : Option String :=
  if line.startsWith (marker ++ " ") || line.startsWith (marker ++ "\t") then
    some ((line.drop marker.length).toString.trimAscii.toString)
  else none

def tagName (s : String) : String :=
  (String.ofList (s.toList.takeWhile fun c => c != '(' && c != ':')).trimAscii.toString

private structure Scan where
  area : Area := .root
  first : Bool := true
  fence : Option Fence := none
  rev : List Mention := []

def parse (firstLineSection : Bool) (body : String) : List Mention :=
  let step (st : Scan) (line : String) : Scan := Id.run do
    let (f, code) := fenceStep st.fence line
    let next := { st with first := false, fence := f }
    if code then return next
    if firstLineSection || !st.first then
      if let some name := afterMarker line "#" then
        if !name.isEmpty then
          let area := Area.named name
          return { next with area, rev := ⟨area, none⟩ :: st.rev }
    if let some text := afterMarker line "*" then
      let tag := tagName text
      if !tag.isEmpty then
        return { next with rev := ⟨st.area, some tag⟩ :: st.rev }
    return next
  ((body.splitOn "\n").foldl step {}).rev.reverse

structure Item where
  entry : Entry
  marks : List Mention

def index (cfg : Config) (logs : List Entry) : List Item :=
  logs.map fun e => ⟨e, parse cfg.firstLineSection e.body⟩

private def names (xs : List String) : List String :=
  let sorted := xs.mergeSort fun a b => decide (a ≤ b)
  (sorted.foldl (init := []) fun acc s =>
    if acc.head? == some s then acc else s :: acc).reverse

def sections (items : List Item) : List Area :=
  let marks := items.flatMap (·.marks)
  let named := names (marks.filterMap fun m =>
    match m.area with
    | .root => none
    | .named s => some s)
  (if marks.any (fun m => m.area == .root) then [.root] else []) ++ named.map .named

def inArea (scope : Option Area) (m : Mention) : Bool :=
  match scope with
  | none => true
  | some a => m.area == a

def tags (scope : Option Area) (items : List Item) : List String :=
  names (items.flatMap fun i => i.marks.filterMap fun m =>
    if inArea scope m then m.tag else none)

-- Menu slot zero is "all"; the first concrete value is in slot one.
def selected {α : Type} (options : List α) : Nat → Option α
  | 0 => none
  | n+1 => options[n]?

structure Menus where
  areas : List Area
  labels : List String
  sectionIdx : Nat
  tagIdx : Nat
  areaCounts : List Nat := []
  tagCounts : List Nat := []

def menus (items : List Item) (s : Screen) : Menus :=
  let areas := sections items
  let i := min s.sectionIdx areas.length
  let labels := tags (selected areas i) items
  {areas, labels, sectionIdx := i, tagIdx := min s.tagIdx labels.length}

private def areaKey : Area → String
  | .root => ""
  | .named n => n

private def addDays (freq : Std.HashMap String Nat) (keys : List String) : Std.HashMap String Nat :=
  keys.eraseDups.foldl (fun (acc : Std.HashMap String Nat) k => acc.insert k (acc.getD k 0 + 1)) freq

-- The counters in each menu count log days, not repeated bullets on a day.
def countMenus (items : List Item) (m : Menus) : Menus := Id.run do
  let region := selected m.areas m.sectionIdx
  let mut areas : Std.HashMap String Nat := {}
  let mut tags : Std.HashMap String Nat := {}
  for i in items do
    areas := addDays areas (i.marks.map (fun hit => areaKey hit.area))
    tags := addDays tags (i.marks.filterMap (fun hit => if inArea region hit then hit.tag else none))
  return {m with areaCounts := m.areas.map (fun a => areas.getD (areaKey a) 0), tagCounts := m.labels.map (fun t => tags.getD t 0)}

def hasMention (scope : Option Area) (tag : Option String) (i : Item) : Bool :=
  i.marks.any fun m => inArea scope m && (tag.isNone || m.tag == tag)

inductive DayKind | empty | log | hit
  deriving Inhabited, BEq

private def slot (d : Date) : Nat := (d.month - 1) * 31 + d.day - 1

-- Build one small year index, rather than rescanning the archive for every cell.
def dayKinds (items : List Item) (m : Menus) (year : Nat) : Array DayKind :=
  let area := selected m.areas m.sectionIdx
  let tag := selected m.labels m.tagIdx
  items.foldl (init := Array.replicate (12*31) .empty) fun a i => Id.run do
    let d := i.entry.date
    if d.year != year || !validDate d then return a
    let n := slot d
    let hit := (area.isSome || tag.isSome) && hasMention area tag i
    if hit then return a.setIfInBounds n .hit
    if a[n]? == some .empty then return a.setIfInBounds n .log
    return a

def dayKind (yearIndex : Array DayKind) (d : Date) : DayKind :=
  yearIndex[slot d]?.getD .empty

structure NearEvent where
  event : Event
  date : Date
  delta : Int
  deriving Repr

-- Include real leap days only. The longest Gregorian gap between leap days is
-- eight years (across an omitted century leap day). Ties prefer the future.
def nearest (around : Date) (e : Event) : Option NearEvent :=
  let lo := max 1 (around.year - 8)
  let hi := min 9999 (around.year + 8)
  (List.range (hi+1-lo)).foldl (init := none) fun best i => Id.run do
    let d := { year := lo+i, month := e.month, day := e.day : Date }
    if !validDate d then return best
    let delta := (serial d : Int) - (serial around : Int)
    if let some old := best then
      if old.delta.natAbs < delta.natAbs ||
          (old.delta.natAbs == delta.natAbs && old.delta >= delta) then return best
    return some ⟨e, d, delta⟩

def nearEvents (cfg : Config) (around : Date) : List NearEvent :=
  let near := cfg.events.filterMap fun e => do
    let x ← nearest around e
    if x.delta.natAbs < cfg.recentEventsWindow then some x else none
  near.mergeSort fun a b => decide (a.delta ≤ b.delta)

def saneDate (d : Date) : Date :=
  let y := max 1 (min 9999 d.year)
  let m := max 1 (min 12 d.month)
  ⟨y, m, max 1 (min (monthDays y m) d.day)⟩

end CapsLog.View.Model
