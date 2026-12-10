import Fblog.Types
import Std.Data.TreeMap.Basic
namespace Fblog.Normalize
open Fblog.Types

private def sortedFields (xs : List (String × α)) : List (String × α) :=
  xs.mergeSort (fun a b => decide (a.1 ≤ b.1))

-- Both projections of a log (flattened rows and colored context values) visit
-- object fields in key order, but keep arrays in their original order.
private structure Fold (α : Type) where
  scalar : J → α
  array : List α → α
  object : List (String × α) → α

mutual
  private def foldJ (f : Fold α) : J → α
    | .arr xs => f.array (foldElems f xs)
    | .obj ps => f.object (sortedFields (foldFields f ps))
    | j => f.scalar j
  termination_by structural j => j

  private def foldElems (f : Fold α) : List J → List α
    | [] => []
    | j :: js => foldJ f j :: foldElems f js
  termination_by structural xs => xs

  private def foldFields (f : Fold α) : List (String × J) → List (String × α)
    | [] => []
    | (k,j) :: ps => (k, foldJ f j) :: foldFields f ps
  termination_by structural ps => ps
end

private abbrev Row := String × String
private abbrev Rows := List Row

-- The optional path distinguishes the root from a field named "". The depth
-- counts consecutive array edges and resets on entering an object field.
private def flatFold : Fold (Option String → Nat → Rows) where
  scalar j path depth := match path with
    | none => []
    | some k =>
      if depth == 0 then
        match j with
        | .null => []
        | _ => [(k, j.asText)]
      else [(k, j.json)]
  array children path depth := children.zipIdx.flatMap fun (child, i) =>
    let k := path.getD "" ++ "[" ++ toString (i + min depth 1) ++ "]"
    child (some k) (depth + 1)
  object fields path _ := fields.flatMap fun (k, child) =>
    child (some (match path with | none => k | some p => p ++ " > " ++ k)) 0

private def flatRows (raw : J) : Rows := Id.run do
  let rs := foldJ flatFold raw none 0
  let mut values : Std.TreeMap String String := ∅
  let mut order : List String := []
  for (k,v) in rs do
    if !values.contains k then order := k :: order
    values := values.insert k v
  return order.reverse.map fun k => (k, values.getD k "")

private def lookup (xs : Rows) (k : String) : Option String :=
  (xs.find? (fun p => p.1 == k)).map Prod.snd

private def firstField (xs : Rows) (ks : List String) : Option String :=
  ks.findSome? (lookup xs)

-- A request for "a" selects "a", "a > x", and "a[0]", not "ab" or
-- "a.b". Index every selector once so that dumping a wide record need not
-- rescan all its rows for each key. Buckets retain encounter order.
private abbrev RowIndex := Std.TreeMap String Rows

private def addRow (m : RowIndex) (k : String) (r : Row) : RowIndex :=
  m.insert k (r :: m.getD k [])

private def indexPath (r : Row) (m : RowIndex) (p : String) : List Char → RowIndex
  | [] => addRow m p r
  | c :: cs =>
    let sep := c == '[' || (c == ' ' &&
      (match cs with | '>' :: ' ' :: _ => true | _ => false))
    indexPath r (if sep then addRow m p r else m) (p.push c) cs

def extras (o : Opts) (raw : J) : List (String × String) := Id.run do
  if o.additional.isEmpty && !o.dumpAll && o.excluded.isEmpty then return []
  let rows := flatRows raw
  let keys := if o.dumpAll || o.additional.isEmpty then
      rows.filterMap fun r => if o.excluded.contains r.1 then none else some r.1
    else o.additional
  let groups := rows.reverse.foldl (fun m r => indexPath r m "" r.1.toList) (∅ : RowIndex)
  return keys.flatMap (fun k => groups.getD k [])

private def pad (width n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (width - s.length) '0') ++ s

-- Proleptic Gregorian date from days relative to 1970-01-01. Starting an
-- era in March makes leap day the last day of a year. Euclidean division is
-- important here for dates before year zero.
private def civilDate (days : Int) : Int × Nat × Nat :=
  let z := days + 719468
  let era := z / 146097
  let d := (z % 146097).toNat
  let y := (d - d / 1460 + d / 36524 - d / 146096) / 365
  let doy := d - (365 * y + y / 4 - y / 100)
  let mp := (5 * doy + 2) / 153
  let dom := doy - (153 * mp + 2) / 5 + 1
  let mon := if mp < 10 then mp + 3 else mp - 9
  (era * 400 + Int.ofNat y + (if mon ≤ 2 then 1 else 0), mon, dom)

private def signedInt? (s : String) : Option Int :=
  match s.toList with
  | '+' :: ds => (String.ofList ds).toNat?.map Int.ofNat
  | _ => s.toInt?

private def timestamp (nowMs : Nat) (s : String) : String := Id.run do
  let some n := signedInt? s | return s
  let ms := if 0 ≤ n && n * 1001 < 2 * Int.ofNat nowMs then n * 1000 else n
  let (yr, mon, dom) := civilDate (ms / 86400000)
  if yr < -262143 || yr > 262142 then return s
  let clock := (ms % 86400000).toNat
  let y := (if yr < 0 then "-" else if yr > 9999 then "+" else "") ++ pad 4 yr.natAbs
  return y ++ "-" ++ pad 2 mon ++ "-" ++ pad 2 dom ++ "T" ++
    pad 2 (clock / 3600000) ++ ":" ++ pad 2 (clock / 60000 % 60) ++ ":" ++
    pad 2 (clock / 1000 % 60) ++ "." ++ pad 3 (clock % 1000) ++ "Z"

private def paint (sgr s : String) : String :=
  "\x1b[" ++ sgr ++ "m" ++ s ++ "\x1b[0m"

private def dim := paint "2"

private def colorFold : Fold String where
  scalar j := match j with
    | .str s => paint "1;33" s
    | .num s => paint "1;36" s
    | .bool b => if b then paint "1;32" "true" else paint "1;31" "false"
    | _ => paint "1" "null"
  array xs := dim "[" ++ String.intercalate (dim ", ") xs ++ dim "]"
  object ps :=
    let fields := ps.map fun (k, v) => paint "35" k ++ dim ": " ++ v
    dim "{" ++ String.intercalate (dim ", ") fields ++ dim "}"

private def isWord (c : Char) : Bool := c.isAlphanum || c == '_'

private structure Placeholder where
  before : List Char := ['{']
  after : List Char := ['}']
  accepts : Char → Bool := fun c => isWord c || c == '-'

private def stripChars : List Char → List Char → Option (List Char)
  | [], rest => some rest
  | x :: xs, y :: ys => if x == y then stripChars xs ys else none
  | _, [] => none

-- Match one placeholder, returning its key and the unconsumed original
-- message. Never pass inserted context text back through the matcher.
private def readKey (pat : Placeholder) (acc : List Char) : List Char → Option (String × List Char)
  | [] => if pat.after.isEmpty && !acc.isEmpty then some (String.ofList acc.reverse, []) else none
  | c :: cs =>
    let next := if pat.accepts c then readKey pat (c :: acc) cs else none
    match next with
    | some ret => some ret
    | none => if acc.isEmpty then none else
      (stripChars pat.after (c :: cs)).map fun tail => (String.ofList acc.reverse,tail)

private def substitution (pat : Placeholder) (ctx : J) (key : String) : String :=
  match ctx.get? key with
  | some v => foldJ colorFold v
  | none =>
    let punct := fun cs => dim (String.ofList cs)
    punct pat.before ++ paint "1;31" key ++ punct pat.after

private def replaceKeys (pat : Placeholder) (ctx : J) (message : String) : String :=
  let cs := message.toList
  go cs.length cs ""
where
  go : Nat → List Char → String → String
    | 0, rest, out => out ++ String.ofList rest
    | _+1, [], out => out
    | n+1, c :: cs, out =>
      match (stripChars pat.before (c :: cs)).bind (readKey pat []) with
      | none => go n cs (out.push c)
      | some (key, tail) => go n tail (out ++ substitution pat ctx key)

private def placeholder (fmt : Option String) : Placeholder :=
  let parts := (fmt.getD "{key}").splitOn "key"
  { before := (parts.headD "{").toList, after := (String.intercalate "key" (parts.drop 1)).toList }

private def logMessage (o : Opts) (raw : J) (message : String) : String :=
  if !o.substitute && o.contextKey.isNone && o.placeholderFormat.isNone then message
  else match raw.get? (o.contextKey.getD "context") with
    | some j => replaceKeys (placeholder o.placeholderFormat) j message
    | _ => message

def context (o : Opts) (pre : String) (raw : J) : J :=
  let rows := flatRows raw
  let msg := logMessage o raw ((firstField rows o.messageKeys).getD "")
  let level := (firstField rows o.levelKeys).getD "unknown"
  let reserved : List (String × J) :=
    [("fblog_message", .str msg),
     ("fblog_level", .str ((lookup o.levelMap level).getD level)),
     ("fblog_timestamp", .str (timestamp o.nowMillis ((firstField rows o.timeKeys).getD ""))),
     ("fblog_prefix", .str pre)]
  let fields := raw.pairs.filter fun (k, _) => !(reserved.any fun p => p.1 == k)
  .obj (sortedFields (fields ++ reserved))

end Fblog.Normalize
