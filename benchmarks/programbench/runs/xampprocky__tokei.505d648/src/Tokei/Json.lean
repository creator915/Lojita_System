import Tokei.Types
import Tokei.Catalog
import Tokei.JsonSyntax
import Tokei.JsonInput
namespace Tokei.Json

open Tokei.Types
open Tokei.JsonSyntax (quote)

private def arrayText (values : List String) : String :=
  "[" ++ String.intercalate "," values ++ "]"

private def objectText (fields : List (String × String)) : String :=
  "{" ++ String.intercalate "," (fields.map fun (key,v) => quote key ++ ":" ++ v) ++ "}"

private def ordered {α : Type} (stream : Bool) (xs : List (String × α)) : List (String × α) :=
  match xs with
  | [] | [_] => xs
  | _ =>
    if stream then xs.mergeSort (fun a b => a.1 ≤ b.1)
    else
      let tagged := xs.map (fun p => (Tokei.Catalog.rank p.1, p))
      (tagged.mergeSort (fun a b => a.1 ≤ b.1)).map Prod.snd

private def adjust {α : Type} (key : String) (init : α) (f : α → α) :
    List (String × α) → List (String × α)
  | [] => [(key, f init)]
  | (k,v) :: xs =>
    if k == key then (k, f v) :: xs else (k,v) :: adjust key init f xs

private def countFields (c : Counts) : String :=
  "\"blanks\":" ++ toString c.blanks ++ ",\"code\":" ++ toString c.code ++
    ",\"comments\":" ++ toString c.comments

private structure Encoded where
  json : String
  inclusive : Counts
  children : List (String × String)

private def statsNode (stream : Bool) (direct : Counts) (kids : List (String × Encoded)) : Encoded :=
  let children := kids.map (fun p => (p.1, p.2.json))
  let blobs := objectText children
  let json := if stream then
      "{\"blanks\":" ++ toString direct.blanks ++ ",\"blobs\":" ++ blobs ++
      ",\"code\":" ++ toString direct.code ++ ",\"comments\":" ++ toString direct.comments ++ "}"
    else "{" ++ countFields direct ++ ",\"blobs\":" ++ blobs ++ "}"
  { json, children, inclusive := kids.foldl (fun c p => c.add p.2.inclusive) direct }

-- Let roots of equal language share a subproblem. This also coalesces repeated
-- blob names, so an association list with two Python fences has one Python key.
-- Traversal uses the actual tree height, not a fixed limit on input depth.
mutual
  private def height : Stats → Nat
    | ⟨_,bs⟩ => childHeight bs
  termination_by s => sizeOf s
  private def childHeight : List (String × Stats) → Nat
    | [] => 0
    | (_,s) :: rest => max (height s + 1) (childHeight rest)
  termination_by bs => sizeOf bs
end

private def encodeLayer (stream : Bool) : Nat → List Stats → Encoded
  | 0, ss =>
    statsNode stream (ss.foldl (fun c s => c.add s.counts) ({} : Counts)) []
  | d+1, ss =>
    let direct := ss.foldl (fun (c : Counts) s => c.add s.counts) {}
    let forest := ss.foldl (init := ([] : List (String × List Stats))) fun acc s =>
      s.blobs.foldl (fun acc (k,v) => adjust k [] (v :: ·) acc) acc
    let kids := (ordered stream forest).map fun (k,nodes) => (k, encodeLayer stream d nodes)
    statsNode stream direct kids

private def encodeStats (stream : Bool) (s : Stats) : Encoded :=
  encodeLayer stream (height s) [s]

private def reportText (quotedName stats : String) : String :=
  "{\"stats\":" ++ stats ++ ",\"name\":" ++ quotedName ++ "}"

/-- One NDJSON record; failed reads do not produce streaming records. -/
def streamLine (r : Report) : String :=
  if r.inaccurate then ""
  else
    let e := encodeStats true r.stats
    "{\"language\":" ++ quote r.lang ++ ",\"stats\":{\"name\":" ++ quote r.name ++
      ",\"stats\":" ++ e.json ++ "}}\n"

private structure Group where
  direct : Counts := {}
  inclusive : Counts := {}
  reportsRev : List String := []
  childrenRev : List (String × List String) := []
  inaccurate : Bool := false

private def addReport (r : Report) (g : Group) : Group :=
  if r.inaccurate then { g with inaccurate := true }
  else
    let e := encodeStats false r.stats
    let name := quote r.name
    let kids := e.children.foldl (fun m (k,v) =>
      adjust k [] (reportText name v :: ·) m) g.childrenRev
    { direct := g.direct.add r.stats.counts, inclusive := g.inclusive.add e.inclusive,
      reportsRev := reportText name e.json :: g.reportsRev, childrenRev := kids,
      inaccurate := g.inaccurate }

private def summaryText (c : Counts) (reports children : String) (inaccurate : Bool) : String :=
  "{" ++ countFields c ++ ",\"reports\":" ++ reports ++ ",\"children\":" ++ children ++
    ",\"inaccurate\":" ++ toString inaccurate ++ "}"

private structure LanguageSection where
  key : String
  reports : String
  summary : String
  inclusive : Counts
  inaccurate : Bool

private def sectionOf (p : String × Group) : LanguageSection :=
  let (key,g) := p
  let reports := arrayText g.reportsRev.reverse
  let kids := objectText ((ordered false g.childrenRev).map (fun (k,v) => (k,arrayText v.reverse)))
  { key, reports, summary := summaryText g.direct reports kids g.inaccurate,
    inclusive := g.inclusive, inaccurate := g.inaccurate }

/-- Compact archive; no terminal LF. Language counts are direct, Total counts
are recursive, and Total.children points to complete top-level reports. -/
def render (rs : List Report) : String :=
  let groups := rs.foldl (fun m r => adjust r.lang {} (addReport r) m) []
  let sections := (ordered false groups).map sectionOf
  let children := objectText (sections.map (fun s => (s.key,s.reports)))
  let total := sections.foldl (fun (c : Counts) s => c.add s.inclusive) {}
  let totalText := summaryText total "[]" children (sections.any (fun s => s.inaccurate))
  objectText ((sections.map (fun s => (s.key,s.summary))) ++ [("Total",totalText)])

/-- Validate a prior snapshot with the CLI's import semantics. -/
def load (s : String) : Option (List Report) := Tokei.JsonInput.load s

end Tokei.Json
