import Xsv.Types
import Xsv.Csv
import Xsv.View
import Xsv.RegexVM
import Xsv.Regex
namespace Xsv.Transform
open Xsv.Types

inductive Job where
  | copy
  | resize (n : Nat)
  | projection (ks : List Nat)
  | search (ks : List Nat) (p : RegexVM.Program) (invert : Bool)
  | slice (lo : Nat) (hi : Option Nat)

structure Cursor where
  job : Job
  writer : Writer
  index : Nat := 0

abbrev Batch := Option Cursor × Output

def Cursor.accept (c : Cursor) (row : Row) : Option Row :=
  match c.job with
  | .copy => some row
  | .resize n => some (View.resizeRow n row)
  | .projection ks => some (project ks row)
  | .search ks p invert =>
    let r := row.toArray
    if (ks.any fun i => r[i]?.any p.matches) != invert then some row else none
  | .slice lo hi => if c.index >= lo && hi.all (c.index < ·) then some row else none

def Cursor.batch (c : Cursor) (rs : Rows) (pre : Rows := []) : Batch :=
  let (last, rev) := rs.foldl (fun (cur,rev) r =>
      let v := cur.accept r
      ({cur with index := cur.index + 1}, v.elim rev (· :: rev))) (c,pre.reverse)
  (some last, {out := csv rev.reverse c.writer})

def active (a : Args) (indexed : Bool) : Bool :=
  ["input","fmt","select","search"].contains a.cmd || (a.cmd == "fixlengths" && a.has "length") ||
  (a.cmd == "slice" && !indexed)

def bounds (a : Args) : Except String (Nat × Option Nat) := do
  if a.has "index" then
    if a.has "start" || a.has "len" || a.has "end" then throw "--index cannot be used with --start, --end or --len"
    return (a.num "index",some 1)
  let start := a.num "start"
  if a.has "end" then
    if a.has "len" then throw "--end and --len cannot be used at the same time."
    let last := a.num "end"
    if last < start then throw s!"The end of the range ({last}) must be greater than or\nequal to the start of the range ({start})."
    return (start,some (last-start))
  return (start, if a.has "len" then some (a.num "len") else none)

def encode (sel : Selector) (a : Args) (st : Option Cursor) (rows : Rows) (finish : Bool) : Batch := Id.run do
  if let some c := st then return c.batch rows
  if rows.isEmpty && !finish then return (none,{})
  let header := rows.headD []
  let body := if a.noHead then rows else rows.drop 1
  let outWriter : Writer := if a.cmd == "fmt" then View.fmtWriter a
    else {delim := if Csv.tabFile (a.val "output") then 9 else 44}
  let cur := fun job => Cursor.mk job outWriter 0
  match a.cmd with
  | "select" =>
    match sel (a.pos.headD "") header a.noHead with
    | .error msg => return (none, fail msg)
    | .ok keys => return (cur (.projection keys)).batch body (if a.noHead then [] else [project keys header])
  | "search" =>
    match Regex.compile (a.pos.headD "") (a.has "ignore-case") with
    | .error msg => return (none,fail msg)
    | .ok p =>
      match sel (a.val "select") header a.noHead with
      | .error msg => return (none,fail msg)
      | .ok keys => return (cur (.search keys p (a.has "invert-match"))).batch body (if a.noHead then [] else [header])
  | "slice" =>
    let pre := if a.noHead then [] else rows.take 1
    match bounds a with
    | .error msg => return (none,fail msg (csv pre outWriter))
    | .ok (k,l) => return (cur (.slice k (l.map (k+·)))).batch body pre
  | _ =>
    let job := if a.cmd == "fixlengths" then Job.resize (a.num "length") else .copy
    return (cur job).batch (if a.has "toggle-on" then rows.drop 1 else rows)

end Xsv.Transform
