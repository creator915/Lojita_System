import Std.Data.HashMap
import Bahn.Types
import Bahn.Models
namespace Bahn.Graph
open Bahn.Types

abbrev Index := Std.HashMap String Nat

structure Lane where
  ref : Ref
  mergeAt : Option Nat := none
  rank : Nat := 0
  group : Nat := 0
  color : Nat := 7
  termName : String := "white"
  svgColor : String := "gray"
  start : Option Nat := none
  finish : Option Nat := none
  source : Option Nat := none
  target : Option Nat := none
  col : Nat := 99
  deriving Inhabited, Repr

structure Layout where
  history : History
  lanes : Array Lane
  owner : Array Nat
  index : Index
  width : Nat
  deriving Inhabited

def lane (g : Layout) (i : Nat) : Lane := g.lanes[g.owner[i]!]!

def makeIndex (cs : Array Commit) : Index := Id.run do
  let mut idx : Index := {}
  for i in [:cs.size] do idx := idx.insert cs[i]!.hash i
  return idx

def lookupColor (colors : Palette) (s : String) (i : Nat) : String :=
  let m := colors.matchesList.find? (fun kv => Bahn.Models.test kv.1 s)
  let choices := (m.map Prod.snd).getD colors.unknown
  choices[i % choices.length]?.getD "white"

def termColor (name : String) : Nat :=
  let base := ["black","red","green","yellow","blue","magenta","cyan","white"]
  let bright := name.startsWith "bright_"
  let key := if bright then (name.drop 7).toString else name
  let i := base.idxOf key
  if i < 8 then i + (if bright then 8 else 0) else name.toNat?.getD 256

def groupOf (patterns : List String) (s : String) : Nat :=
  patterns.findIdx fun pat => Bahn.Models.test pat s

def candidate (m : Model) (r : Ref) (n : Nat) (mergeAt : Option Nat := none) : Lane :=
  let name := if r.remote then String.intercalate "/" ((r.name.splitOn "/").drop 1) else r.name
  let termName := lookupColor m.term name n
  { ref := r
    termName
    mergeAt
    rank := if r.tag then m.persistence.length + 1 else groupOf m.persistence name
    group := groupOf m.order name
    color := termColor termName
    svgColor := lookupColor m.svg name n }

def mergeName (msg : String) : String := Id.run do
  let line := (msg.splitOn "\n").headD ""
  if line.startsWith "Merge pull request " then
    let name := ((line.splitOn " from ").getLast?.getD "").splitOn "/"
    if name.length > 1 then return String.intercalate "/" (name.drop 1)
  if line.startsWith "Merge branch '" then
    if let some name := (line.splitOn "'")[1]? then return name
  return "unknown"

-- Trace past a merge on the current first-parent chain to distinguish
-- a continuing branch from a same-named branch merged from a fork.
def descends (h : History) (idx : Index) (tip ancestor : String) : Bool := Id.run do
  let mut head := tip
  for _ in [:h.commits.size] do
    if head == ancestor then return true
    let some i := idx[head]? | break
    let some p := h.commits[i]!.parents.head? | break
    head := p
  return false

def candidates (h : History) (m : Model) (idx : Index) : Array Lane := Id.run do
  let mut refs := []
  let mut n := 0
  for r in h.refs do
    n := n+1
    if idx.contains r.hash then refs := candidate m r n :: refs
  let mut merges := []
  for i in [:h.commits.size] do
    let c := h.commits[i]!
    for parent in (c.parents.drop 1).take 1 do
      n := n+1
      if idx.contains parent then
        let name := mergeName c.message
        let same := h.refs.filter fun r => r.name == name && !r.tag
        if same.any fun r => if r.hash == parent then idx[parent]? == some (i+1) else descends h idx r.hash parent then continue
        let forked := same.any fun r => descends h idx r.hash c.hash
        let label := if forked then "fork/" ++ name else name
        let l := candidate m {name := label, hash := parent} n (some i)
        merges := {l with rank := groupOf m.persistence name} :: merges
  return ((merges.reverse ++ refs.reverse).mergeSort (fun a b => a.rank <= b.rank)).toArray

-- An assigned lane follows only the primary parent. At the first shared
-- ancestor it ends just *above* that ancestor. Secondary parent edges add
-- synthetic lanes, even for branches whose Git refs have been deleted.
def traceBranches (cs : Array Commit) (idx : Index) (initial : Array Lane) :
    Array Lane × Array Nat := Id.run do
  let mut lanes := initial
  let mut own := Array.replicate cs.size lanes.size
  let keys := List.range lanes.size
  let forked := fun k : Nat => lanes[k]!.mergeAt.isSome && lanes[k]!.ref.name.startsWith "fork/"
  let schedule := keys.mergeSort fun i j =>
    [lanes[i]!.rank, if forked i then 1 else 0] <= [lanes[j]!.rank, if forked j then 1 else 0]
  for k in schedule do
    let mut l := lanes[k]!
    let mut i := idx.getD l.ref.hash cs.size
    for _ in [:cs.size] do
      if i >= cs.size then break
      if own[i]! < lanes.size then
        if l.start.isSome then
          l := {l with finish := some (i-1), source := some lanes[own[i]!]!.group}
        break
      own := own.set! i k
      if l.start.isNone then l := {l with start := some i}
      let some p := cs[i]!.parents.head? |
        l := {l with finish := some i}
        break
      i := idx.getD p cs.size
    lanes := lanes.set! k l
  for i in [:cs.size] do
    let k := own[i]!
    if k >= lanes.size then continue
    for parent in (cs[i]!.parents.drop 1).take 1 do
      let some j := idx[parent]? | continue
      let u := own[j]!
      if u == k || u >= lanes.size then continue
      let l := lanes[u]!
      let main := lanes[k]!
      lanes := lanes.set! u {l with start := if l.mergeAt.isSome then some (min (i+1) (l.start.getD j)) else l.start, target := if l.mergeAt.isSome then some main.group else l.target}
      if main.source.isNone then lanes := lanes.set! k {main with source := some l.group}
  return (lanes,own)

def high (n : Nat) (l : Lane) := l.finish.getD n
def low (l : Lane) := l.start.getD 0

def sortKey (n : Nat) (l : Lane) :=
  [l.group, max (l.source.getD l.group) (l.target.getD l.group), high n l - low l, low l]

def overlap (n : Nat) (a b : Lane) : Bool :=
  low a <= high n b && low b <= high n a

def assignColumns (n : Nat) (initial : Array Lane) : Array Lane × Nat := Id.run do
  let live := (List.range initial.size).filter (fun k => initial[k]!.start.isSome)
  let order := live.mergeSort fun i j => sortKey n initial[i]! <= sortKey n initial[j]!
  let mut lanes := initial
  let mut occupied : Array (List Lane) := #[]
  for k in order do
    let l := lanes[k]!
    let col := occupied.findIdx (fun ls => ls.all fun x => x.group == l.group && !overlap n x l)
    if col >= occupied.size then occupied := occupied.push [l]
    else occupied := occupied.set! col (l :: occupied[col]!)
    lanes := lanes.set! k {l with col}
  return (lanes, max 1 occupied.size)

def layout (m : Model) (h : History) : Layout := Id.run do
  let idx := makeIndex h.commits
  let ls := candidates h m idx
  let (lanes,own) := traceBranches h.commits idx ls
  let mut filtered := #[]
  let mut owners := #[]
  for i in [:h.commits.size] do
    if own[i]! < lanes.size then
      filtered := filtered.push h.commits[i]!
      owners := owners.push own[i]!
  let h' := {h with commits := filtered}
  let idx' := makeIndex filtered
  let (effective, owners') := if filtered.size == h.commits.size then (lanes,owners)
    else traceBranches filtered idx' (candidates h' m idx')
  let (placed,width) := assignColumns filtered.size effective
  return ⟨h', placed, owners', idx', width⟩

def decorations (g : Layout) (color : Bool) (i : Nat) : String := Id.run do
  let h := g.history
  let c := h.commits[i]!
  let current := lane g i
  let mut head := ""
  let mut names := []
  let mut tags := []
  for l in g.lanes do
    if l.ref.hash != c.hash || l.mergeAt.isSome then continue
    if l.ref.tag then
      tags := ink color current.color (l.ref.name.drop 5).toString :: tags
    else
      let label := ink color l.color l.ref.name
      if l.ref.name == h.head && !l.ref.remote then head := ink color 14 "HEAD ->" ++ " " ++ label
      else names := label :: names
  let bs := (if head == "" then [] else [head]) ++ names.reverse
  let detached := if h.head == "" && h.headHash == c.hash then " " ++ ink color 14 "HEAD ->" else ""
  return detached ++ (if bs.isEmpty then "" else " (" ++ String.intercalate ", " bs ++ ")") ++
    (if tags.isEmpty then "" else " [" ++ String.intercalate ", " tags.reverse ++ "]")

def optText : Option Nat → String
  | some n => "Some(" ++ toString n ++ ")"
  | none => "None"

def diagnostics (g : Layout) : String :=
  String.join ((g.lanes.toList.filter fun l => l.mergeAt.isNone || l.start.isSome).map fun l =>
    l.ref.name ++ " (col " ++ toString l.col ++ ") ((" ++ optText l.start ++ ", " ++ optText l.finish ++
    ")) " ++ (if l.mergeAt.isSome then "m" else "") ++ " s: " ++ optText l.source ++ ", t: " ++
    optText l.target ++ "\n")

end Bahn.Graph
