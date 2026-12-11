import Ag.Types
import Ag.OtherYaml
namespace Ag.OtherSnapshot

open Ag.Types Ag.OtherYaml

structure Label where
  source : String
  style : String
  start : Nat
  stop : Nat
  message : Option String := none
  deriving Inhabited, BEq

structure Shot where
  fixed : Option String
  labels : List Label
  deriving Inhabited, BEq

def fromTree (v : Val) : Shot :=
  { fixed := (v.field? "fixed").bind (fun | .atom s => some s | _ => none)
    labels := (v.field "labels").items.map fun l => {
      source := l.get "source", style := l.get "style", start := (l.get "start").toNat?.getD 0,
      stop := (l.get "end").toNat?.getD 0, message := (l.field? "message").bind (fun | .atom s => some s | _ => none) } }

def spanLabel (src style : String) (sp : Span) (msg : Option String := none) : Label :=
  { source := slice src sp, style, start := sp.lo, stop := sp.hi, message := msg }

def fromHit (rule : Val) (src : String) (h : Hit) : Shot :=
  let sp := h.span
  let autoLabels := spanLabel src "primary" sp :: h.secondary.map (spanLabel src "secondary" ·)
  let labels := if rule.has "labels" then
      ((rule.field "labels").pairs.flatMap fun (k,v) =>
        let spans := if let some m := h.single.lookup k then [m] else (h.multi.lookup k).getD []
        spans.map (fun s => spanLabel src (v.get "style" "primary") s ((v.field? "message").map fun m => m.str)))
    else autoLabels
  { fixed := h.replacement.map fun r => slice src ⟨0,sp.lo⟩ ++ r ++ slice src ⟨sp.hi,src.utf8ByteSize⟩, labels }

def indentText (n : Nat) (s : String) := String.join ((lines s).map (fun line => spaces n ++ line ++ "\n"))

def yamlScalar (s : String) (level := 2) : String := Id.run do
  if s.contains "\t" || s.contains "\r" || s.contains "\x00" then return escape s
  if s.contains "\n" then
    let chomp := if s.endsWith "\n\n" then "+" else if s.endsWith "\n" then "" else "-"
    let body := String.intercalate "\n" ((lines s).map (fun l => if l == "" then "" else spaces level ++ l))
    return "|" ++ (if s.startsWith " " then "2" else "") ++ chomp ++ "\n" ++ body
  let f := s.toList.headD ' '
  let special := "&*!|>%@`{}[]#,\'\"".toList.contains f || s.startsWith "- " || s == "-" ||
    s.startsWith "? " || s == "?" || s.startsWith ": " || s.endsWith ":" || s.contains ": " ||
    s.contains " #" || s == "---" || s == "..." || trim s != s || s == ""
  let low := s.toLower
  let numeric := s.toInt?.isSome || (s.contains "." && (s.replace "." "").toInt?.isSome)
  if special || numeric || ["~","null","false","true",".nan",".inf","-.inf","+.inf"].contains low then
    return "'" ++ s.replace "'" "''" ++ "'"
  return s

def render (s : Shot) (level := 0) : String := Id.run do
  let ind := spaces level
  let mut out := (s.fixed.map (fun f => ind ++ "fixed: " ++ yamlScalar f (level+2) ++ "\n")).getD ""
  if s.labels.isEmpty then return out ++ ind ++ "labels: []\n"
  out := out ++ ind ++ "labels:\n"
  for l in s.labels do
    out := out ++ ind ++ "- source: " ++ yamlScalar l.source (level+4) ++ "\n" ++
      (l.message.map (fun m => ind ++ "  message: " ++ yamlScalar m (level+4) ++ "\n")).getD "" ++
      ind ++ "  style: " ++ l.style ++ "\n" ++ ind ++ "  start: " ++ toString l.start ++ "\n" ++ ind ++ "  end: " ++ toString l.stop ++ "\n"
  return out

def file (id : String) (entries : List (String × Shot)) : String := Id.run do
  let head := "id: " ++ yamlScalar id ++ "\nsnapshots:"
  if entries.isEmpty then return head ++ " {}\n"
  let mut out := head ++ "\n"
  for (key,v) in entries.mergeSort (fun a b => a.1 ≤ b.1) do
    let value := render v 4
    if key.contains "\n" then out := out ++ "  ? " ++ yamlScalar key 4 ++ "\n  : " ++ (value.drop 4).toString
    else out := out ++ "  " ++ yamlScalar key ++ ":\n" ++ value
  return out

def color (on : Bool) (code s : String) := if on && !code.isEmpty then "\x1b[" ++ code ++ "m" ++ s ++ "\x1b[0m" else s

-- Numbered line diff, grouped into patches with three lines of context.
structure Edit where
  i : Nat
  j : Nat
  mode : String
  line : String
  deriving Inhabited

def lcsTable (a b : Array String) : Array (Array Nat) := Id.run do
  let z := Array.replicate (b.size+1) 0
  let mut t := Array.replicate (a.size+1) z
  for k in [:a.size] do
    let i := a.size-1-k
    let next := t[i+1]?.getD z
    let mut row := z
    for h in [:b.size] do
      let j := b.size-1-h
      let v := if a[i]? == b[j]? then next[j+1]?.getD 0 + 1 else max (next[j]?.getD 0) (row[j+1]?.getD 0)
      row := row.setIfInBounds j v
    t := t.setIfInBounds i row
  return t

def edits (old new : List String) : List Edit := Id.run do
  let a := old.toArray
  let b := new.toArray
  let table := lcsTable a b
  let atN := fun i j => ((table[i]?.getD #[])[j]?).getD 0
  let mut i := 0
  let mut j := 0
  let mut es := []
  for _ in [:a.size+b.size] do
    if i >= a.size && j >= b.size then break
    if i < a.size && a[i]? == b[j]? then
      es := ⟨i,j," ",a[i]?.getD ""⟩ :: es
      i := i+1
      j := j+1
    else if i < a.size && (j >= b.size || atN (i+1) j >= atN i (j+1)) then
      es := ⟨i,j,"-",a[i]?.getD ""⟩ :: es
      i := i+1
    else
      es := ⟨i,j,"+",b[j]?.getD ""⟩ :: es
      j := j+1
  return es.reverse

def patch (es : List Edit) (w₁ w₂ : Nat) (on : Bool) : String := Id.run do
  let some e := es.head? | return ""
  let na := (es.filter (·.mode != "+")).length
  let nb := (es.filter (·.mode != "-")).length
  let mut out := color on "34" ("@@ -" ++ toString e.i ++ "," ++ toString na ++ " +" ++ toString e.j ++ "," ++ toString nb ++ " @@") ++ "\n"
  let pad := fun (s : String) w => s ++ spaces (w-s.length)
  for x in es do
    let col := if x.mode == "+" then "38;5;35" else if x.mode == "-" then "38;5;161" else ""
    let sty := color on col
    let p := if x.mode != "+" then toString (x.i+1) else ""
    let q := if x.mode != "-" then toString (x.j+1) else ""
    out := out ++ sty (pad p w₁) ++ " " ++ sty (pad q w₂) ++ "│" ++ sty x.mode ++ sty (x.line ++ "\n")
  return out

def diff (old new : Shot) (on : Bool) : String := Id.run do
  let a := lines (render old)
  let b := lines (render new)
  let e := edits a b
  let w₁ := (toString a.length).length
  let w₂ := (toString b.length).length
  let mut out := ""
  let mut group := []
  let es := e.toArray
  for (x,i) in e.zipIdx do
    if ((es.extract (i-3) (i+4)).any (·.mode != " ")) then group := x::group
    else if !group.isEmpty then
      out := out ++ patch group.reverse w₁ w₂ on
      group := []
  return out ++ patch group.reverse w₁ w₂ on

end Ag.OtherSnapshot
