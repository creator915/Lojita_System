import Std.Data.HashMap.Basic
import Tokei.Types
import Tokei.Catalog
namespace Tokei.Table
open Tokei.Types

private def fill (n : Nat) (c : Char := ' ') : String :=
  String.ofList (List.replicate n c)

private def padRight (w : Nat) (s : String) : String := s ++ fill (w - s.length)
private def padLeft (w : Nat) (s : String) : String := fill (w - s.length) ++ s

-- Starting on the right lets us group from the units digit regardless of length.
private def insertGroups (sep : Char) : List Char → List Char
  | a :: b :: c :: d :: rest => a :: b :: c :: sep :: insertGroups sep (d :: rest)
  | rest => rest

private def number (style : String) (n : Nat) : String :=
  let s := toString n
  let sep := match style with
    | "commas" => some ','
    | "dots" => some '.'
    | "underscores" => some '_'
    | _ => none
  match sep with
  | none => s
  | some c => String.ofList (insertGroups c s.toList.reverse).reverse

private def colored (on : Bool) (code val : String) : String :=
  if on then "\x1b[" ++ code ++ "m" ++ val ++ "\x1b[0m" else val

private def countFields (style : String) (blue : Bool) (c : Counts) : String :=
  let field := fun n => " " ++ colored blue "34" (padLeft 12 (number style n))
  field c.lines ++ field c.code ++ field c.comments ++ field c.blanks

def simpleHeader : String :=
  "# language" ++ fill 40 ++ "path" ++ fill 42 ++ "lines" ++ fill 9 ++
    "code" ++ fill 7 ++ "comments" ++ fill 6 ++ "blanks   \n" ++
    fill 10 '#' ++ " " ++ fill 80 '#' ++ String.join (List.replicate 4 (" " ++ fill 12 '#')) ++ "\n"

def simpleLine (r : Report) : String :=
  padLeft 10 r.lang ++ " " ++ padRight 80 r.name ++ countFields "plain" false r.stats.counts ++ "\n"


-- Aggregate each top-level report under its source language. Child totals roll
-- up all lower levels, while each report keeps its original (direct) counts.
mutual
  private def inclusiveCounts : Stats → Counts
    | ⟨c, blobs⟩ => c.add (sumBlobs blobs)

  private def sumBlobs : List (String × Stats) → Counts
    | [] => {}
    | (_, s) :: rest => (inclusiveCounts s).add (sumBlobs rest)
end

private structure Summary where
  files : Nat := 0
  counts : Counts := {}

private structure Group extends Summary where
  reportsRev : List Report := []
  children : Std.HashMap String Summary := {}
  inaccurate : Bool := false

private def addChild (children : Std.HashMap String Summary) (b : String × Stats) :
    Std.HashMap String Summary :=
  let prior := children.getD b.1 {}
  children.insert b.1 {files := prior.files + 1, counts := prior.counts.add (inclusiveCounts b.2)}

-- Association lists can also represent separate segments of one embedded
-- language. Count a child file only once and show a single row per language.
private def coalesceBlobs (bs : List (String × Stats)) : List (String × Stats) :=
  match bs with
  | _ :: _ :: _ =>
    (bs.foldl (fun (m : Std.HashMap String Stats) (k, s) =>
      let merged := match m[k]? with
        | none => s
        | some prev => {counts := prev.counts.add s.counts, blobs := s.blobs ++ prev.blobs}
      m.insert k merged) {}).toList
  | _ => bs

private def addReport (groups : Std.HashMap String Group) (r : Report) : Std.HashMap String Group :=
  let g := groups.getD r.lang {}
  if r.inaccurate && r.name.isEmpty then
    -- Flag from a failed read (no successful file report for that path).
    groups.insert r.lang {g with inaccurate := true}
  else
    let r := {r with stats := {r.stats with blobs := coalesceBlobs r.stats.blobs}}
    groups.insert r.lang {
      files := g.files + 1
      counts := g.counts.add r.stats.counts
      reportsRev := r :: g.reportsRev
      children := r.stats.blobs.foldl addChild g.children
      inaccurate := g.inaccurate || r.inaccurate }

private def groupTotal (g : Group) : Counts :=
  g.children.toList.foldl (fun t p => t.add p.2.counts) g.counts

private def enumOrder (ls : List (String × α)) : List (String × α) :=
  ls.mergeSort (fun a b => Tokei.Catalog.rank a.1 ≤ Tokei.Catalog.rank b.1)

private def sortValue (key : String) (files : Nat) (c : Counts) : Nat :=
  match key with
  | "files" => files
  | "lines" => c.lines
  | "code" => c.code
  | "comments" => c.comments
  | "blanks" => c.blanks
  | _ => 0

-- Stable for equal numeric values; --rsort reverses the enumeration tiebreak
-- as well. Embedded-language sections are printed after the plain sections.
private def orderGroups (o : Options) (gs : List (String × Group)) : List (String × Group) := Id.run do
  let mut gs := (enumOrder gs).filter fun (_, g) => g.counts.lines != 0 || !g.children.isEmpty
  if !o.sort.isEmpty then
    gs := gs.mergeSort (fun (_, a) (_, b) => sortValue o.sort a.files a.counts ≥ sortValue o.sort b.files b.counts)
    if o.reverseSort then gs := gs.reverse
  if !o.compact then
    let (plain, embedded) := gs.partition (fun p => p.2.children.isEmpty)
    gs := plain ++ embedded
  return gs

-- File names are sorted like Unix path components rather than raw strings
-- (e.g. a/b.c precedes a-long.c). Normalize redundant separators and dots.
private def pathComponents (name : String) : List (Nat × String) :=
  let parts := name.splitOn "/"
  let body := parts.filterMap (fun p =>
    if p.isEmpty || p == "." then none
    else if p == ".." then some (2, "") else some (3, p))
  if name.startsWith "/" then (0, "") :: body
  else if parts.head? == some "." then (1, "") :: body
  else body

private def componentsLE : List (Nat × String) → List (Nat × String) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a.1 != b.1 then a.1 < b.1
    else if a.2 != b.2 then a.2 < b.2
    else componentsLE as bs

private def orderFiles (o : Options) (g : Group) : List Report := Id.run do
  let mut rs := g.reportsRev.reverse
  if o.sort.isEmpty || o.sort == "files" then
    let pairs := rs.map (fun r => (pathComponents r.name, r))
    rs := (pairs.mergeSort (fun x y => componentsLE x.1 y.1)).map Prod.snd
  else
    rs := rs.mergeSort (fun a b => sortValue o.sort 1 a.stats.counts ≥ sortValue o.sort 1 b.stats.counts)
  if !o.compact then
    let (plain, embedded) := rs.partition (fun r => r.stats.blobs.isEmpty)
    rs := plain ++ embedded
  return rs


private structure Layout where
  w : Nat
  style : String
  color : Bool
  heavy : String
  thin : String

private def layout (o : Options) : Layout :=
  let w := max 81 o.columns
  { w, style := o.numFormat, color := o.color
    heavy := fill w '━' ++ "\n"
    thin := colored o.color "2" (fill w '─') ++ "\n" }

private def header (f : Layout) : String :=
  let hd := colored f.color "1;34"
  " " ++ hd (padRight (f.w - 69) "Language") ++ " " ++ hd (padLeft 14 "Files") ++
    String.join (["Lines", "Code", "Comments", "Blanks"].map (fun s => " " ++ hd (padLeft 12 s))) ++ "\n"

private def langLabel (f : Layout) (width : Nat) (name : String) (bad : Bool) : String :=
  let w := if bad then width - 3 else width
  let str := if name.length > w then String.ofList (name.toList.take (w - 1)) ++ "|"
             else colored f.color "1;35" (padRight w name)
  str ++ (if bad then "(!)" else "")

private def langRow (f : Layout) (name : String) (files : Option Nat) (c : Counts)
    (child := false) (bad := false) (total := false) : String :=
  let label := if child then " |- " ++ langLabel f (f.w - 66) name bad
               else " " ++ langLabel f (f.w - 63) name bad
  let fileStr := match files with | some n => number f.style n | none => ""
  label ++ " " ++ colored (total && f.color) "34" (padLeft 8 fileStr) ++
    countFields f.style (total && f.color) c ++ "\n"

-- Keep the longest suffix fitting the byte budget without splitting UTF-8.
-- Padding after clipping counts Unicode scalar values (as in the data rows).
private def suffixBytes (budget : Nat) (rev : List Char) (acc : List Char) : List Char :=
  match rev with
  | [] => acc
  | c :: cs =>
    if c.utf8Size ≤ budget then suffixBytes (budget - c.utf8Size) cs (c :: acc) else acc

private def clipPath (w : Nat) (name : String) : String :=
  if name.utf8ByteSize > w then
    "|" ++ String.ofList (suffixBytes (w - 1) name.toList.reverse [])
  else name

private def plainFileRow (f : Layout) (name : String) (c : Counts) : String :=
  let w := f.w - 54
  " " ++ padRight w (clipPath w name) ++ countFields "plain" false c ++ "\n"

private def subtotalRow (f : Layout) (label : String) (c : Counts) : String :=
  " " ++ padRight (f.w - 56) label ++ "  " ++ countFields f.style false c ++ "\n"

private def fileSection (f : Layout) (compact bad : Bool) (r : Report) (first : Bool) : String :=
  if compact || r.stats.blobs.isEmpty then plainFileRow f r.name r.stats.counts
  else
    let title := if first then " " ++ r.name ++ "\n"
                 else "-- " ++ r.name ++ " " ++ fill (f.w - 4 - r.name.utf8ByteSize) '-' ++ "\n"
    title ++ plainFileRow f ("|- " ++ r.lang) r.stats.counts ++
      String.join ((enumOrder r.stats.blobs).map fun (lang, b) => langRow f lang none b.counts true bad) ++
      subtotalRow f r.name r.stats.counts

private def groupSection (o : Options) (f : Layout) (lang : String) (g : Group) (first : Bool) : String :=
  let expanded := !o.compact && !g.children.isEmpty
  let sep := if !first && (o.files || expanded) then f.thin else ""
  let here := langRow f lang (some g.files) g.counts false g.inaccurate
  let children :=
    if !expanded then ""
    else
      String.join ((enumOrder g.children.toList).map fun (child, b) =>
        langRow f child (some b.files) b.counts true) ++
      subtotalRow f "(Total)" (groupTotal g)
  let files :=
    if !o.files then ""
    else f.thin ++ String.join ((orderFiles o g).zipIdx.map fun (r, i) =>
      fileSection f o.compact g.inaccurate r (i == 0))
  sep ++ here ++ children ++ files

def render (o : Options) (rs : List Report) : String :=
  let f := layout o
  let groups := (rs.foldl addReport {}).toList
  let grand := groups.foldl (fun (acc : Summary) (_, g) =>
    { files := acc.files + g.files, counts := acc.counts.add (groupTotal g) }) {}
  let bad := groups.any fun (_, g) => g.inaccurate
  let note := if bad then "Note: results can be inaccurate for languages marked with '(!)'\n" else ""
  let body := String.join ((orderGroups o groups).zipIdx.map fun ((lang, g), i) =>
    groupSection o f lang g (i == 0))
  note ++ f.heavy ++ header f ++ f.heavy ++ body ++ f.heavy ++
    langRow f "Total" (some grand.files) grand.counts false bad true ++ f.heavy

end Tokei.Table
