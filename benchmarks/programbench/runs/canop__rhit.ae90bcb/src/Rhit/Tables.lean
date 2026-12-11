import Std.Data.HashMap.Basic
import Rhit.Types
import Rhit.TableLayout
import Rhit.Days
import Rhit.Trend
import Rhit.Hist
namespace Rhit.Tables

open Rhit.Types Rhit.TableLayout

private inductive Field | method | status | ip | referrer | path
  deriving BEq

private def Field.ofName : String → Option Field
  | "method" => some .method
  | "status" => some .status
  | "ip" => some .ip
  | "ref" => some .referrer
  | "path" => some .path
  | _ => none

private def Field.heading : Field → String
  | .method => "method"
  | .status => "status"
  | .ip => "IP address"
  | .referrer => "referrer"
  | .path => "path"

private def Field.subject : Field → String
  | .method => "methods"
  | .status => "HTTP status codes"
  | .ip => "remote IP addresses"
  | .referrer => "referrers"
  | .path => "paths"

private def caption (c : Config) (f : Field) : String :=
  if f == .path && !c.all then "paths (excluding resources like images, css, etc.)" else f.subject

private def isEnum (f : Field) : Bool := f == .status || f == .method

private def resource (s : String) : Bool :=
  [".png",".jpg",".jpeg",".webp",".gif",".svg",".css",".js",".ico",".woff2"].any
    (fun ext => s.endsWith ext)

private def groupKey (c : Config) (h : Hit) : Field → Option String
  | .method => some h.method
  | .status => some h.status
  | .ip => some h.ip
  | .referrer => if h.referer == "-" || h.referer.isEmpty then none else some h.referer
  | .path => if !c.all && resource h.path then none else some h.path

private def byBytes (c : Config) : Bool := c.key == "bytes" || c.key == "b"

-- Round to nearest, ties to even (e.g. 1/16 hits is printed as 6.2%).
private def quotientRounded (a d : Nat) : Nat :=
  if d == 0 then 0 else
  let q := a / d
  let r := 2 * (a % d)
  if r > d || (r == d && q % 2 == 1) then q + 1 else q

private def tenths (n : Nat) : String := toString (n / 10) ++ "." ++ toString (n % 10)

def formatPercent (count total : Nat) : String :=
  tenths (quotientRounded (1000 * count) total) ++ "%"

private structure Group where
  label : String
  count : Nat := 0
  size : Nat := 0
  daily : Std.HashMap Nat Nat := {}

private structure Stats where
  totalsRev : List Nat := []
  groups : Std.HashMap String Group := {}

private def accumulate (c : Config) (f : Field) (d : Nat)
    (state : Nat × Std.HashMap String Group) (h : Hit) : Nat × Std.HashMap String Group :=
  let (sum, groups) := state
  let k := if byBytes c then h.bytes else 1
  let sum := sum + k
  match groupKey c h f with
  | none => (sum, groups)
  | some label =>
    let g := groups[label]?.getD {label}
    let daily := g.daily.insert d (g.daily[d]?.getD 0 + k)
    (sum, groups.insert label {g with count := g.count + 1, size := g.size + h.bytes, daily})

private def collect (c : Config) (f : Field) (bs : List Rhit.Days.Bin) : Stats :=
  bs.zipIdx.foldl (init := ({} : Stats)) fun st (bin,i) =>
    let (n,groups) := bin.hitsRev.foldl (accumulate c f i) (0,st.groups)
    ⟨n::st.totalsRev,groups⟩

private def weight (bytes : Bool) (g : Group) : Nat := if bytes then g.size else g.count

private def before (bytes : Bool) (a b : Group) : Bool :=
  let x := weight bytes a
  let y := weight bytes b
  if x == y then a.label <= b.label else x > y

private def rowLimit (c : Config) (f : Field) : Nat :=
  match f, c.length with
  | .path, 0 => 10
  | .path, k => 50 * k
  | .ip, 0 => 3
  | .ip, 1 => 5
  | .ip, k => 10*k
  | .referrer, 0 => 5
  | .referrer, 1 => 10
  | .referrer, k => 20*k
  | _, _ => 100

private def block : Nat → Char
  | 0 => ' '
  | 1 => '▁'
  | 2 => '▂'
  | 3 => '▃'
  | 4 => '▄'
  | 5 => '▅'
  | 6 => '▆'
  | _ => '▇'

private def timeline (values : List Nat) : String :=
  let vs := values.drop (values.length - 20)
  let peak := vs.foldl max 0
  if peak == 0 then String.ofList (List.replicate vs.length ' ') else
    String.ofList (vs.map fun n => block ((14*n + peak) / (2*peak)))

private structure Item where
  g : Group
  bars : String
  change : Option Float

private def rankedCols (c : Config) (f : Field) (long : Bool) : List Column := Id.run do
  let ranked := !long || !isEnum f
  let al : Align := if ranked then .left else .center
  let bytes := byBytes c
  let rank : List Column := if ranked then [{title := "#"}] else []
  let identity : Column := {title := f.heading, head := al, body := al, fit := .label}
  let hits : Column := {title := "hits", ink := if bytes then .plain else .selected}
  let percent : List Column := if !long || isEnum f then [{title := "%"}] else []
  let size : Column := {title := "bytes", ink := if bytes then .selected else .plain, fit := .softHeader}
  let extra : List Column := if long then [
    {title := "days", body := .right, fit := .days, ink := .selected},
    {title := "trend", body := .center, fit := .softHeader}] else []
  return rank ++ [identity,hits] ++ percent ++ [size] ++ extra

private def rowValues (total : Nat) (f : Field) (long : Bool)
    (index : Nat) (item : Item) : List String :=
  let g := item.g
  let rank := if !long || !isEnum f then [toString (index+1)] else []
  let pct := if !long || isEnum f then [formatPercent g.count total] else []
  let extra := if long then [item.bars, Rhit.Trend.arrow item.change] else []
  rank ++ [g.label, Rhit.Hist.fmt g.count] ++ pct ++ [Rhit.Hist.fmt g.size] ++ extra

private def rankedTable (c : Config) (f : Field) (total : Nat)
    (long : Bool) (items : List Item) : String :=
  table c (rankedCols c f long) (items.zipIdx.map fun (item,i) => rowValues total f long i item)

private def rankTitle (c : Config) (f : Field) (long : Bool) (n shown : Nat) : String :=
  let subject := caption c f
  if long && isEnum f then titleLine c [subject] else
  let start := [toString n, " ", subject]
  if shown < n && !isEnum f then titleLine c (start ++ [". ", toString shown ++ " most frequent:"])
  else if long then titleLine c [toString n ++ " " ++ subject] else titleLine c (start ++ [". ", ""])

private def changeSection (c : Config) (f : Field) (total : Nat)
    (items : List Item) (increasing : Bool) : String :=
  let chosen := items.filter fun item => item.change.isSome
  let name := (if increasing then "More popular " else "Less popular ") ++ caption c f
  if chosen.isEmpty then name ++ " : none\n" else
    let sorted := chosen.mergeSort fun a b =>
      let x := a.change.getD 1.0
      let y := b.change.getD 1.0
      if x == y then before (byBytes c) a.g b.g else if increasing then x > y else x < y
    titleLine c [name] ++ rankedTable c f total true (sorted.take (max 5 (10*c.length)))

private def statusSummary (c : Config) (hits : List Hit) : String :=
  let classes := [2,3,4,5]
  let cols := classes.map fun k => ({title := toString k ++ "xx", body := .center} : Column)
  let counts := hits.foldl (init := ((0,0,0,0) : Nat × Nat × Nat × Nat)) fun (a,b,d,e) h =>
    match h.status.toNat?.getD 0 / 100 with
    | 2 => (a+1,b,d,e)
    | 3 => (a,b+1,d,e)
    | 4 => (a,b,d+1,e)
    | _ => (a,b,d,e+1)
  let (a,b,d,e) := counts
  let n := hits.length
  titleLine c ["HTTP status codes:"] ++ table c cols [[a,b,d,e].map (fun x => formatPercent x n)]

-- The date axis is established by the date filter, before filtering by
-- method, response status, path or the other non-calendar fields.
def renderOn (c : Config) (calendar hits : List Hit) (field : String) : String :=
  match Field.ofName field with
  | none => ""
  | some f =>
    if f == .status && c.length == 0 then statusSummary c hits else
    let bs := Rhit.Days.bins calendar hits
    let stats := collect c f bs
    let days := List.range bs.length
    let totals := stats.totalsRev.reverse
    let long := bs.length >= 4
    let total := hits.length
    let sorted := (stats.groups.toList.map Prod.snd).mergeSort (before (byBytes c))
    let items := sorted.map fun g =>
      let vs := days.map fun d => g.daily[d]?.getD 0
      ({g, bars := if long then timeline vs else "",
        change := if long then Rhit.Trend.score vs totals g.count else none} : Item)
    let n := items.length
    let cap := rowLimit c f
    let shown := min n cap
    let more := if c.changes && long && !isEnum f && total > cap then
      changeSection c f total items true ++ changeSection c f total items false else ""
    let main := if n == 0 && long then "0 " ++ caption c f ++ " : none\n" else
      rankTitle c f long n shown ++ rankedTable c f total long (items.take shown)
    main ++ more

def renderField (c : Config) (hits : List Hit) (field : String) := renderOn c hits hits field

end Rhit.Tables
