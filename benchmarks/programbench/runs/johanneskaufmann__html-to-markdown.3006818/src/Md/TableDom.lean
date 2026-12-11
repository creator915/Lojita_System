import Md.Types
namespace Md.TableDom

open Md.Types

def isSection (t : String) : Bool := t == "thead" || t == "tbody" || t == "tfoot"

def isCell (n : Node) : Bool := n.tag == "td" || n.tag == "th"

/-- HTML table-insertion mode allows ASCII whitespace but foster-parents
    a non-whitespace character token in ordinary table/row content. -/
def isTableSpace (s : String) : Bool :=
  s.toList.all (fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r' || c.toNat == 12)

def retained (n : Node) : Bool :=
  match n with
  | .txt s => isTableSpace s
  | .el t a _ => ["script", "style", "template", "form", "noscript"].contains t ||
                   (t == "input" && (attr a "type").toLower == "hidden") ||
                   t.startsWith "#"

structure Acc where
  kept : List Node := []
  loose : List Node := []
  outside : List Node := []

def Acc.flush (s : Acc) : Acc :=
  if s.loose.isEmpty then s else {s with kept := Node.el "tr" [] s.loose.reverse :: s.kept, loose := []}

def Acc.add (s : Acc) (n : Node) : Acc := {s with kept := n :: s.kept}

def Acc.pair (s : Acc) : List Node × List Node :=
  (s.flush.kept.reverse, s.outside.reverse)

def repairRow (a : Attrs) (ns : List Node) : Node × List Node :=
  let (inside, outside) := ns.partition (fun n => isCell n || retained n)
  (.el "tr" a inside, outside)

def addRegular (s : Acc) (n : Node) : Acc :=
  match n with
  | .el "tr" a ns =>
    let (r, outside) := repairRow a ns
    let s := s.flush.add r
    { s with outside := outside.reverse ++ s.outside }
  | _ =>
    if isCell n || (retained n && !s.loose.isEmpty) then {s with loose := n :: s.loose}
    else if retained n then s.add n
    else {s with outside := n :: s.outside}

/-- Most HTML parsers already provide tbody/tr wrappers and foster parenting.
    This also accepts lightweight parsers which leave cells directly in a
    table/section, or stray character tokens directly under a row. -/
def repair (ns : List Node) : List Node × List Node :=
  let doneState := ns.foldl (fun (s : Acc) n => match n with
    | .el t a ks =>
      if isSection t then
        let (inner, outside) := (ks.foldl addRegular {}).pair
        let s := s.flush.add (.el t a inner)
        {s with outside := outside.reverse ++ s.outside}
      else if ["caption","colgroup","col"].contains t then s.flush.add n
      else addRegular s n
    | _ => addRegular s n) {}
  doneState.pair

structure Row where
  parents : List String
  inFirstHead : Bool
  cells : List Node

def collectRows (tableParents : List String) (ns : List Node) : List Row := Id.run do
  let mut seenHead := false
  let mut out := #[]
  for n in ns do
    if n.tag == "tr" then
      out := out.push ⟨"tr" :: tableParents, false, n.kids.filter isCell⟩
    else if isSection n.tag then
      let inHead := n.tag == "thead" && !seenHead
      if n.tag == "thead" then seenHead := true
      for r in n.kids do
        if r.tag == "tr" then
          out := out.push ⟨"tr" :: n.tag :: tableParents, inHead, r.kids.filter isCell⟩
  return out.toList

def headerIndex (rows : List Row) : Option Nat :=
  (rows.findIdx? Row.inFirstHead).orElse (fun _ =>
    rows.findIdx? (fun r => r.cells.any (fun n => n.tag == "th")))

def heading (t : String) : Bool := ["h1","h2","h3","h4","h5","h6"].contains t

/-- Nested tables cannot be expressed as cells in GFM. Nor can lists, rules,
    headings and quotations with their block interpretation. The inline
    contexts that flatten those blocks do not remove a nested table. -/
def unsupported (inlineOnly inAnchor : Bool) (n : Node) : Bool :=
  match n with
  | .txt _ => false
  | .el t _ ns =>
    let here := t == "table" ||
      (!inlineOnly && (heading t || ["blockquote","ol","ul","hr"].contains t)) ||
      (inAnchor && heading t)
    here || ns.any (unsupported
      (inlineOnly || ["b","strong","em","i","a","code","pre"].contains t) (inAnchor || t == "a"))
  termination_by sizeOf n

def inlineParent (t : String) : Bool :=
  ["a","strong","b","em","i","s","strike","del","pre","code"].contains t

end Md.TableDom
