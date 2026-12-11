import Xsv.Types
import Xsv.MultiUnicode
import Xsv.View
import LojitaCtx.Posix.Types
import Std.Data.HashMap.Basic
namespace Xsv.Multi

open Xsv.Types LojitaCtx.Posix

private def catRows (a : Args) (ds : List Data) : Output := Id.run do
  let w : Writer := {}
  let mut rev : List Bytes := []
  let mut width : Option Nat := none
  for (d, i) in ds.zipIdx do
    let rs := if i == 0 then d.rows else d.body a
    for r in rs do
      match width with
      | none => width := some r.length
      | some n =>
        if n != r.length then
          -- The writer checks the width after the fields, before the terminator.
          let frag := List.intercalate [w.delim] (r.map fun f => w.field f false)
          let msg := s!"CSV error: found record with {r.length} fields, but the previous record has {n} fields"
          return fail msg ((frag :: rev).reverse.flatten)
      rev := w.row r :: rev
    if !d.err.isEmpty then return fail d.err rev.reverse.flatten
  return {out := rev.reverse.flatten}

private def catColumns (a : Args) (ds : List Data) : Output := Id.run do
  let inputs := ds.map fun d => (d.rows.toArray, List.replicate d.header.length ([] : Field), d.err)
  let height := inputs.foldl (fun n t => max n t.1.size) 0
  let w : Writer := {}
  let pad := a.has "pad"
  let mut rev : List Bytes := []
  for i in [:height+1] do
    let mut used := false
    let mut parts : Rows := []
    for (rs, blank, err) in inputs do
      match rs[i]? with
      | some r =>
        used := true
        parts := r :: parts
      | none =>
        if !err.isEmpty then return fail err rev.reverse.flatten
        if !pad then return {out := rev.reverse.flatten}
        parts := blank :: parts
    if !used then break
    rev := w.row parts.reverse.flatten :: rev
  return {out := rev.reverse.flatten}

def cat (a : Args) (ds : List Data) : Output :=
  match a.pos.head? with
  | some "rows" => catRows a ds
  | some "columns" => catColumns a ds
  | _ => fail "Specify rows or columns."

def headers (a : Args) (ds : List Data) : Output := Id.run do
  let unique := a.has "intersect"
  let justNames := ds.length > 1 || a.has "just-names"
  let mut names : List Field := []
  let mut seen : Std.HashMap Field Unit := {}
  for d in ds do
    if d.rows.isEmpty && !d.err.isEmpty then return fail d.err
    for h in d.header do
      if !unique || !seen.contains h then
        names := h :: names
        if unique then seen := seen.insert h ()
  if justNames then return {out := names.reverse.flatMap fun h => h ++ [10]}
  let lines := names.reverse.zipIdx.map fun (h, i) =>
    b (toString (i+1)) ++ [9] ++ h ++ [10]
  return {out := Xsv.View.align lines.flatten 2 2}

private def keySpace (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 0x85 || n == 0xA0 || n == 0x1680 ||
    (0x2000 ≤ n && n ≤ 0x200A) || n == 0x2028 || n == 0x2029 || n == 0x202F ||
    n == 0x205F || n == 0x3000

private def trimWith {α : Type} (space : α → Bool) (xs : List α) : List α :=
  ((xs.dropWhile space).reverse.dropWhile space).reverse

private def normalize (foldCase : Bool) (f : Field) : Field :=
  if f.all (· < 128) then
    let trimmed := trimWith (fun x => x == 32 || (9 ≤ x && x ≤ 13)) f
    if foldCase then trimmed.map (fun x => if 65 ≤ x && x ≤ 90 then x + 32 else x) else trimmed
  else
    match String.fromUTF8? f.toByteArray with
    | none => f
    | some s =>
      let cs := trimWith keySpace s.toList
      b (String.ofList (if foldCase then Xsv.MultiUnicode.lowerText cs else cs))

private def joinKey (indices : List Nat) (foldCase nulls : Bool) (r : Row) : Option Row :=
  let key := indices.map fun i => normalize foldCase (r[i]?.getD [])
  if !nulls && key.any List.isEmpty then none else some key

private def crossJoin (a : Args) (l r : Data) (pre : List Bytes) : Output := Id.run do
  let w : Writer := {}
  let mut rev := pre
  let rb := r.body a
  for x in l.body a do
    for y in rb do rev := w.row (x ++ y) :: rev
    if !r.err.isEmpty then return fail r.err rev.reverse.flatten
  return finish rev.reverse.flatten l.err

-- Index the nondriving side. Reverse insertion makes each bucket retain input
-- order; output order never depends on hash-table iteration.
private def keyedJoin (a : Args) (driver indexed : Data) (driveCols idxCols : List Nat)
    (rightDriven keepDriver keepIndexed : Bool) (pre : List Bytes) : Output := Id.run do
  if !indexed.err.isEmpty then return fail indexed.err pre.reverse.flatten
  let foldCase := a.has "no-case"
  let nulls := a.has "nulls"
  let idxKey := joinKey idxCols foldCase nulls
  let ib := indexed.body a
  let mut ix : Std.HashMap Row Rows := {}
  for r in ib.reverse do
    if let some key := idxKey r then
      ix := ix.insert key (r :: ix.getD key [])
  let mut matched : Std.HashMap Row Unit := {}
  let mut rev := pre
  let w : Writer := {}
  let emit := fun (x y : Row) => w.row (if rightDriven then y ++ x else x ++ y)
  let padIdx := List.replicate indexed.header.length ([] : Field)
  for r in driver.body a do
    if let some k := joinKey driveCols foldCase nulls r then
      if let some matches_ := ix.get? k then
        for other in matches_ do rev := emit r other :: rev
        if keepIndexed then matched := matched.insert k ()
        continue
    if keepDriver then rev := emit r padIdx :: rev
  if !driver.err.isEmpty then return fail driver.err rev.reverse.flatten
  if keepIndexed then
    let padDrive := List.replicate driver.header.length ([] : Field)
    for r in ib do
      if let some k := idxKey r then
        if matched.contains k then continue
      rev := emit padDrive r :: rev
  return {out := rev.reverse.flatten}

def join (sel : Selector) (a : Args) (l r : Data) : Output := Id.run do
  let modes := ["left", "right", "full", "cross"].filter a.has
  if modes.length > 1 then return fail "Please pick exactly one join operation."
  let cl := sel (a.pos[0]?.getD "") l.header a.noHead
  let cr := sel (a.pos[2]?.getD "") r.header a.noHead
  match cl, cr with
  | .error msg, _ | _, .error msg => return fail msg
  | .ok il, .ok ir =>
    if il.length != ir.length then
      return fail s!"Column selections must have the same number of columns, but found column selections with {il.length} and {ir.length} columns."
    let w : Writer := {}
    let pre := if a.noHead then [] else [w.row (l.header ++ r.header)]
    if a.has "cross" then return crossJoin a l r pre
    if a.has "right" then return keyedJoin a r l ir il true true false pre
    return keyedJoin a l r il ir false (a.has "left" || a.has "full") (a.has "full") pre

private structure NameTemplate where
  before : String
  after_ : String

private def nameTemplate (a : Args) : Except String NameTemplate :=
  match (a.val "filename" "{}.csv").splitOn "{}" with
  | [p,q] => .ok ⟨p,q⟩
  | _ => .error "The --filename argument must contain one '{}'."

private def NameTemplate.path (t : NameTemplate) (dir tag : String) : String :=
  let name := t.before ++ tag ++ t.after_
  if name.startsWith "/" || dir.isEmpty then name
  else if dir.endsWith "/" then dir ++ name else dir ++ "/" ++ name

private def fileWriter (path : String) : Writer :=
  {delim := if path.endsWith ".tsv" || path.endsWith ".tab" then 9 else 44}

private def generated (dir : String) (files : List (String × Bytes)) (err : String := "") : Output :=
  {finish [] err with dirs := [dir], files}

private def splitFile (t : NameTemplate) (dir : String) (start : Nat) (pre rs : Rows) : String × Bytes :=
  let path := t.path dir (toString start)
  (path, csv (pre ++ rs) (fileWriter path))

private def splitRows (a : Args) (d : Data) (t : NameTemplate) : Output := Id.run do
  let size := a.num "size" 500
  if size == 0 then return fail "--size must be greater than 0."
  let dir := a.pos.headD ""
  if d.indexed && (d.body a).isEmpty && d.err.isEmpty then return {dirs := [dir]}
  let pre := if a.noHead then [] else [d.header]
  let mut files := []
  let mut start := 0
  let mut count := 0
  let mut rs := []
  for r in d.body a do
    if count == size then
      files := splitFile t dir start pre rs.reverse :: files
      start := start + count
      count := 0
      rs := []
    rs := r :: rs
    count := count + 1
  files := splitFile t dir start pre rs.reverse :: files
  return generated dir files.reverse d.err

def split (a : Args) (d : Data) : Output :=
  match nameTemplate a with
  | .error msg => fail msg
  | .ok t => splitRows a d t

-- Invalid bytes (including a truncated final UTF-8 scalar in a prefix key)
-- contribute no allowed filename characters. Keep other, valid scalars.
private def filenameChars (v : Bytes) : List Char :=
  match String.fromUTF8? v.toByteArray with
  | some s => s.toList
  | none =>
    let rec go : Nat → Bytes → List Char → List Char
      | 0, _, acc | _, [], acc => acc.reverse
      | fuel+1, x :: xs, acc =>
        let n := x.toNat
        if n < 128 then go fuel xs (Char.ofNat n :: acc)
        else
          let extra := if 0xC2 ≤ n && n ≤ 0xDF then 1 else if 0xE0 ≤ n && n ≤ 0xEF then 2
            else if 0xF0 ≤ n && n ≤ 0xF4 then 3 else 0
          match String.fromUTF8? (x :: xs.take extra).toByteArray with
          | none => go fuel xs acc
          | some s => go fuel (xs.drop extra) (s.toList.reverse ++ acc)
    go v.length v []

private def safeStem (k : Field) : String :=
  let name := String.ofList <| (filenameChars k).filter fun c =>
    Xsv.MultiUnicode.alphanumeric c || c == '_'
  if name.isEmpty then "empty" else name

private def uniqueStem (used : Std.HashMap String Unit) (stem : String) (serial : Nat) : String × Nat :=
  Id.run do
    let mut n := serial
    let mut name := stem
    -- At most used.size of these distinct candidates can already be taken.
    for _ in [:used.size+1] do
      if !used.contains name then break
      n := n + 1
      name := stem ++ "_" ++ toString n
    return (name, n)

private structure Part where
  path : String
  writer : Writer
  rev : List Bytes

private def partitionRows (a : Args) (d : Data) (t : NameTemplate) (dir : String) (col : Nat) : Output := Id.run do
  let truncate := if a.has "prefix-length" then some (a.num "prefix-length") else none
  let keep := fun (r : Row) => if a.has "drop" then r.eraseIdx col else r
  let mut groups : Std.HashMap Field Part := {}
  let mut used : Std.HashMap String Unit := {}
  let mut serial := 0
  let mut keys := []
  for r in d.body a do
    let val := r[col]?.getD []
    let key := match truncate with | some n => val.take n | none => val
    match groups.get? key with
    | some p =>
      groups := groups.insert key {p with rev := p.writer.row (keep r) :: p.rev}
    | none =>
      let (tag, n) := uniqueStem used (safeStem key) serial
      serial := n
      used := used.insert tag ()
      let path := t.path dir tag
      let w := fileWriter path
      let pre := if a.noHead then [] else [w.row (keep d.header)]
      groups := groups.insert key ⟨path, w, w.row (keep r) :: pre⟩
      keys := key :: keys
  let files := keys.reverse.filterMap fun k =>
    (groups.get? k).map fun p => (p.path, p.rev.reverse.flatten)
  return {generated dir files d.err with dirs := dir :: (files.map fun p => String.intercalate "/" ((p.1.splitOn "/").dropLast))}

def partition (sel : Selector) (a : Args) (d : Data) : Output :=
  match nameTemplate a with
  | .error msg => fail msg
  | .ok t =>
    let dir := a.pos[1]?.getD ""
    match sel (a.pos.headD "") d.header a.noHead with
    | .error msg => generated dir [] msg
    | .ok [col] => partitionRows a d t dir col
    | .ok _ => generated dir [] "can only partition on one column"

private def be64 (n : Nat) : Bytes :=
  [56,48,40,32,24,16,8,0].map fun shift => UInt8.ofNat (n >>> shift)

def index (a : Args) (d : Data) : Output :=
  let input := a.pos.headD d.path
  if input == "-" then fail "Cannot use <stdin> here"
  else
    let path := a.val "output" (input ++ ".idx")
    let footer := if d.err.isEmpty then be64 d.offsets.length else []
    {finish [] d.err with files := [(path, d.offsets.flatMap be64 ++ footer)]}

def run (sel : Selector) (a : Args) (ds : List Data) : Output :=
  let d := ds.headD {}
  match a.cmd with
  | "cat" => cat a ds
  | "headers" => headers a ds
  | "join" => join sel a d (ds[1]?.getD {})
  | "split" => split a d
  | "partition" => partition sel a d
  | "index" => index a d
  | _ => fail ("Unknown command: " ++ a.cmd)

end Xsv.Multi
