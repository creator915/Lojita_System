import Ds.Types
import Ds.Dates
namespace Ds.Render
open Ds.Types

-- Match the string escaping used by Go's encoding/json.
private def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 87 + n)

private def escape (s : String) (c : Char) : String :=
  match c with
  | '"' => s ++ "\\\""
  | '\\' => s ++ "\\\\"
  | '\x08' => s ++ "\\b"
  | '\x0c' => s ++ "\\f"
  | '\n' => s ++ "\\n"
  | '\r' => s ++ "\\r"
  | '\t' => s ++ "\\t"
  | _ =>
    let n := c.toNat
    if n == 0x2028 then s ++ "\\u2028"
    else if n == 0x2029 then s ++ "\\u2029"
    else if n < 32 || c == '<' || c == '>' || c == '&' then
      ((s ++ "\\u00").push (hexDigit (n / 16))).push (hexDigit (n % 16))
    else s.push c

def quoted (s : String) : String :=
  (s.foldl escape "\"").push '"'

private def jsonStrings (xs : List String) : String :=
  if xs.isEmpty then "[]" else
    "[\n      " ++ String.intercalate ",\n      " (xs.map quoted) ++ "\n    ]"

private def jsonTask (t : Types.Task) : String :=
  let fields : List (String × String) :=
    [("uuid", quoted t.uuid),
     ("status", quoted t.status),
     ("id", toString t.id),
     ("summary", quoted t.summary),
     ("notes", quoted t.notes),
     ("tags", if t.tagsNull then "null" else jsonStrings t.tags),
     ("project", quoted t.project),
     ("priority", quoted t.priority)] ++
    [("created", quoted t.created),
     ("resolved", quoted t.resolved),
     ("due", quoted t.due)]
  let lines := fields.map fun (k, v) => "    \"" ++ k ++ "\": " ++ v
  "  {\n" ++ String.intercalate ",\n" lines ++ "\n  }"

def json (ts : List Types.Task) : String :=
  if ts.isEmpty then "[]" else
    "[\n" ++ String.intercalate ",\n" (ts.map jsonTask) ++ "\n]"

def notes (t : Task) : String :=
  if t.notes == "" then "" else "\nNotes on task " ++ toString t.id ++ ":\n\x1b[38;5;245m" ++ t.notes ++ "\x1b[0m\n\n"

def spaces (n : Nat) : String := String.ofList (List.replicate n ' ')
def padded (s : String) (n : Nat) : String :=
  if s.length > n then (s.take (n-1)).toString ++ " " else s ++ spaces (n - s.length)

def part (s : String) (i n : Nat) : Nat := (((s.drop i).take n).toString.toNat?).getD 0

def dayName (s : String) : String :=
  ["Mon","Tue","Wed","Thu","Fri","Sat","Sun"][Dates.absolute s / 86400 % 7]?.getD ""

def monthName (s : String) : String :=
  ["Jan","Feb","Mar","Apr","May","Jun","Jul","Aug","Sep","Oct","Nov","Dec"][part s 5 2 - 1]?.getD ""

def prettyDay (s : String) : String :=
  dayName s ++ " " ++ toString (part s 8 2) ++ " " ++ monthName s ++ " " ++ (s.take 4).toString

def dueDay (s now : String) : String :=
  if s == zeroTime then "" else
  let d := Dates.absolute s
  let n := Dates.absolute now
  if d == n then "today" else if d == n + 86400 then "tomorrow"
  else if d + 86400 == n then "yesterday"
  else if d > n && d < n + 604800 then dayName s ++ " " ++ toString (part s 8 2)
  else (if part s 8 2 < 10 then " " else "") ++ toString (part s 8 2) ++ " " ++ monthName s ++
    (if s.take 4 == now.take 4 then "" else " " ++ (s.take 4).toString)

def goTime (s : String) :=
  if s.endsWith "Z" then ((s.dropEnd 1).toString.replace "T" " ") ++ " +0000 UTC"
  else
    let tz := (s.takeEnd 6).toString.replace ":" ""
    (s.dropEnd 6).toString.replace "T" " " ++ " " ++ tz ++ " " ++ tz

def fgColor (pri : String) (active : Bool) : String :=
  if active then "233" else match pri with
  | "P0" => "160"
  | "P1" => "166"
  | "P3" => "245"
  | _ => "250"

def painted (s : String) (i : Nat) (fg := "250") (paused := false) : String :=
  let bg := if fg == "233" then "250" else if paused then "236" else if i%2 == 1 then "233" else "232"
  "\x1b[" ++ (if i == 0 then "4" else "0") ++ ";38;5;" ++ fg ++ ";48;5;" ++ bg ++ "m" ++ s ++ "\x1b[0m\n"

structure Row where
  cells : List String
  fg : String := "250"
  paused : Bool := false
  tailText : String := ""

def table (width : Nat) (header : List String) (rows : List Row) : String := Id.run do
  let allRows := ({cells := header} : Row) :: rows
  let mut widths := header.map String.length
  for r in rows do
    let v := r.cells.dropLast ++ [r.cells.getLast?.getD "" ++ r.tailText]
    widths := List.zipWith max widths (v.map String.length)
  -- Iteratively clip the widest cell column. Equal widths break left to right.
  widths := widths.map (min width)
  let available := width - (widths.length - 1) * 2
  for _ in [:widths.sum - available] do
    let n := widths.foldl max 0
    if n ≤ 1 then break
    widths := widths.set (widths.idxOf n) (n-1)
  let last := widths.getLast?.getD 0
  let mut res := ""
  for r in allRows, i in [:allRows.length] do
    let left := String.join (List.zipWith (fun cell n => padded cell n ++ "  ") r.cells.dropLast widths)
    let s := r.cells.getLast?.getD ""
    let right := if r.tailText.isEmpty || s.length ≥ last then padded s last else
      s ++ "\x1b[38;5;240m" ++ padded r.tailText (last - s.length) ++ "\x1b[38;5;" ++ r.fg ++ "m"
    res := res ++ painted (left ++ right) i r.fg r.paused
  return res

def detail (d : Display) (t : Task) : String :=
  let pairs := [["ID",toString t.id],["Priority",t.priority],["Summary",t.summary],
    ["Status",t.status],["Project",t.project],["Tags",String.intercalate ", " t.tags],
    ["UUID",t.uuid],["Created",goTime t.created]] ++
    (if t.due == zeroTime then [] else [["Due",goTime t.due]])
  table d.width ["Name","Value"] (pairs.map fun cells => {cells}) ++ notes t

def taskRow (now : String) (resolved : Bool) (t : Task) : Row :=
  let id := if resolved then dayName t.resolved ++ " " ++ toString (part t.resolved 8 2) else toString t.id
  let last := ((t.notes.trimAscii.toString.splitOn "\n").getLast?).getD ""
  let p := if t.due != zeroTime && Dates.instant t.due < Dates.instant now && t.priority > "P1"
    then "P1" else t.priority
  { cells := [id, t.priority, String.intercalate " " t.tags, dueDay t.due now, t.project, t.summary]
    fg := fgColor p (t.status == "active")
    paused := t.status == "paused"
    tailText := if last == "" then "" else " " ++ last ++ "  " }

def taskTable (d : Display) (ts : List Task) (resolved := false) : String :=
  table d.width [if resolved then "Resolved" else "ID","Priority","Tags","Due","Project","Summary"]
    (ts.map (taskRow d.now resolved))

def render (d : Display) (allTasks ts : List Task) : Output := Id.run do
  if !d.tty then return {out := json ts}
  let ctx := d.context
  if allTasks.isEmpty then return {out := ctx ++ "No tasks found. Run `dstask help` for instructions.\n"}
  if ts.isEmpty then return { (fail "No matching tasks in given context or filter.") with out := ctx }
  let outside := (allTasks.filter (fun t => t.priority == "P0")).length -
    (ts.filter (fun t => t.priority == "P0")).length
  let warn := if outside == 0 then "" else "\x1b[38;5;160m" ++ toString outside ++
    " critical task(s) outside this context! Use `dstask -- P0` to see them.\x1b[0m\n"
  let body := match ts with
    | [t] => detail d t
    | _ =>
      let shown := if d.cmd == "next" then ts.take (max 8 (d.height - 9)) else ts
      let footer := if shown.length == ts.length then toString ts.length ++ " tasks.\n"
                    else toString shown.length ++ "/" ++ toString ts.length ++ " tasks shown.\n"
      taskTable d shown ++ "\n" ++ footer
  return {out := ctx ++ body ++ warn}

end Ds.Render
