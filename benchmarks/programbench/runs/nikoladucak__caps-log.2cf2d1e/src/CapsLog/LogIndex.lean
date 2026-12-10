import CapsLog.Types
import CapsLog.Calendar
namespace CapsLog.LogIndex

open CapsLog.Types CapsLog.Calendar

/-- A filter is not a menu label: a heading literally named "all" (or
    "<root section>") remains selectable in its own right. -/
inductive Section where
  | all | root | named (name : String)
  deriving BEq, Inhabited

def Section.label : Section → String
  | .all => "<all sections>"
  | .root => "<root section>"
  | .named s => s

structure Info where
  entry : Entry
  headings : List String := []
  tags : List (Option String × String) := []
  deriving Inhabited

abbrev Fence := Char × Nat

def fenceMark (line : String) : Option Fence := do
  let chars := line.toList
  let spaces := (chars.takeWhile (· == ' ')).length
  if spaces > 3 then none else
    let cs := chars.drop spaces
    let k ← cs.head?
    let n := (cs.takeWhile (· == k)).length
    if (k == '`' || k == '~') && n ≥ 3 then some (k,n) else none

def nextFence (old : Option Fence) (line : String) : Option Fence :=
  match old, fenceMark line with
  | none, m => m
  | some (c,n), some (d,k) =>
    if c == d && k ≥ n && (line.trimAscii.toString.toList.all (· == c)) then none else old
  | _, _ => old

private structure Collect where
  info : Info
  first : Bool := true
  chosenSection : Option String := none
  fence : Option Fence := none

private def step (firstLineSection : Bool) (s : Collect) (line : String) : Collect := Id.run do
  let f := nextFence s.fence line
  let t := {s with first := false, fence := f}
  if s.fence.isSome || f.isSome then return t
  match line.toList with
  | '#' :: sep :: rest =>
    if (sep != ' ' && sep != '\t') || (s.first && !firstLineSection) then return t
    let name := (String.ofList rest).trimAscii.toString
    if name.isEmpty then return t
    return {t with chosenSection := some name, info := {s.info with headings := name :: s.info.headings}}
  | '*' :: sep :: rest =>
    if sep != ' ' && sep != '\t' then return t
    let tag := (String.ofList (rest.takeWhile fun c => c != '(' && c != ':')).trimAscii.toString
    if tag.isEmpty then return t
    return {t with info := {s.info with tags := (s.chosenSection,tag) :: s.info.tags}}
  | _ => return t

def inspect (firstLineSection : Bool) (e : Entry) : Info :=
  ((e.body.splitOn "\n").foldl (step firstLineSection) {info := {entry := e}}).info

private def uniqueNames (ss : List String) : List String :=
  ((ss.mergeSort (· ≤ ·)).foldl (fun (acc : List String) s =>
    if acc.head? == some s then acc else s :: acc) []).reverse

private def inSection (s : Section) (ctx : Option String) : Bool :=
  match s with
  | .all => true
  | .root => ctx.isNone
  | .named n => ctx == some n

def sections (xs : List Info) : List Section :=
  let root := xs.any (fun x => x.tags.any (fun p => p.1.isNone))
  [.all] ++ (if root then [.root] else []) ++
    (uniqueNames (xs.flatMap Info.headings)).map Section.named

def tagsFor (xs : List Info) (s : Section) : List (Option String) :=
  none :: (uniqueNames (xs.flatMap fun x =>
    x.tags.filterMap (fun (ctx,t) => if inSection s ctx then some t else none))).map some

def tagLabel (t : Option String) := t.getD "<all tags>"

def selectedAt {α : Type} [Inhabited α] (items : List α) (i : Nat) : α :=
  items[min i (items.length - 1)]?.getD default

structure Model where
  entries : List Info
  sectionItems : List Section
  tagItems : List (Option String)
  chosenSection : Section
  tag : Option String

def model (c : Config) (es : List Entry) (v : View) : Model :=
  let xs := es.map (inspect c.firstLineSection)
  let ss := sections xs
  let s := selectedAt ss v.sectionIndex
  let ts := tagsFor xs s
  ⟨xs, ss, ts, s, selectedAt ts v.tagIndex⟩

def matchesFilter (x : Info) (s : Section) (tag : Option String) : Bool :=
  match tag with
  | some t => x.tags.any (fun (ctx,n) => inSection s ctx && n == t)
  | none =>
    match s with
    | .all => false
    | .root => x.tags.any (fun p => p.1.isNone)
    | .named n => x.headings.contains n

/-- Three bit sets indexed by valid (month,day) within the displayed year.
    Day painting does not rescan the journal for each cell. -/
structure Marks where
  logged : Nat := 0
  highlighted : Nat := 0
  events : Nat := 0
  deriving Inhabited

def slot (m d : Nat) := (m - 1) * 31 + d - 1

def yearMarks (m : Model) (c : Config) (y : Nat) : Marks :=
  let a := m.entries.foldl (fun (a : Marks) x =>
    let d := x.entry.date
    if d.year == y && valid d then
      let bit := 1 <<< slot d.month d.day
      {a with logged := a.logged ||| bit,
              highlighted := if matchesFilter x m.chosenSection m.tag then a.highlighted ||| bit else a.highlighted}
    else a) {}
  let bits := c.events.foldl (fun bits e =>
    if valid ⟨y,e.month,e.day⟩ then bits ||| (1 <<< slot e.month e.day) else bits) 0
  {a with events := bits}

structure Nearby where
  name : String
  date : Date
  distance : Nat
  future : Bool

private def nearby (t : Date) (window : Nat) (e : AnnualEvent) : Option Nearby := Id.run do
  if window == 0 || !valid ⟨2000,e.month,e.day⟩ then return none
  let n := ordinal t
  -- At a non-leap century consecutive leap days can be eight years apart.
  let radius := if e.month == 2 && e.day == 29 then 8 else 1
  let start := max 1 (t.year - radius)
  let mut best : Option Nearby := none
  for i in List.range (t.year + radius + 1 - start) do
    let d : Date := ⟨start+i,e.month,e.day⟩
    if valid d then
      let k := ordinal d
      let delta := max n k - min n k
      if delta < window && (best.all (fun b => delta < b.distance || (delta == b.distance && n ≤ k))) then
        best := some ⟨e.name,d,delta,n ≤ k⟩
  return best

def recentEvents (c : Config) (t : Date) : List Nearby :=
  (c.events.filterMap (nearby t c.recentWindow)).mergeSort (fun a b => a.distance ≤ b.distance)

end CapsLog.LogIndex
