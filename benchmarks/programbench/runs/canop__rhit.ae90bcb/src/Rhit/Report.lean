import Rhit.Types
import Rhit.Load
import LojitaCtx.Posix.Types
namespace Rhit.Report
open Rhit.Types Rhit.Load LojitaCtx.Posix

def esc : String := "\x1b"

structure Ink where
  val : String
  before : String := ""
  after : String := ""
  blank : Bool := false
  deriving Inhabited

def ink (s : String) (c : Config) (code : String) (close : String := "[39m") : Ink :=
  if c.colored then ⟨s,esc ++ code,esc ++ close,false⟩ else ⟨s,"","",false⟩

def words (s : String) : List Ink :=
  (s.splitOn " ").map (fun w => {val := w}) |>.intersperse {val := " ", blank := true} |>.filter (fun i => !i.val.isEmpty)

def hl (c : Config) (s : String) : Ink := ink s c ("[38;5;11m" ++ esc ++ "[1m") "[0m"
def keyed (c : Config) (k s : String) : Ink :=
  if c.key == k then ink s c "[38;5;204m" else { val := s }

def chunk (n : Nat) (s : String) : List String := Id.run do
  let mut rs := []
  let mut cur := ""
  let mut k := 0
  for ch in s.toList do
    if k == n then
      rs := cur :: rs
      cur := ""
      k := 0
    cur := cur.push ch
    k := k + 1
  return (cur::rs).reverse

def wrap (width : Nat) (toks : List Ink) : String := Id.run do
  let w := max 1 width
  let mut s := ""
  let mut x := 0
  for t in toks do
    if t.val.isEmpty then continue
    let pieces := chunk w t.val
    for part in pieces do
      let len := part.length
      if len + x > w then
        s := s ++ "\n"
        x := 0
        if t.blank then continue
      s := s ++ t.before ++ part ++ t.after
      x := x + len
  return s ++ "\n"

def blanks (n : Nat) (ch : Char := ' ') : String := String.ofList (List.replicate n ch)

def bar (k n width : Nat) : String := Id.run do
  let v := (k * width * 16 + n) / (2*n)
  let q := min width (v/8)
  let part := (["","▏","▎","▍","▌","▋","▊","▉"] : List String)[v%8]?.getD ""
  return blanks q '█' ++ part ++ blanks (width-q-part.length)

def progressAt (k n : Nat) : String :=
  let count := toString k
  esc ++ "7" ++ esc ++ "[2K" ++ blanks (4-count.length) ++ count ++ " / " ++ toString n ++ " " ++
  esc ++ "[48;5;5m" ++ esc ++ "[38;5;11m" ++ bar k n 40 ++ esc ++ "[49m" ++ esc ++ "[39m" ++ esc ++ "8"

def progressEnd (cfg : Config) (n : Nat) : String :=
  let path := match roots cfg with
    | [p] => rustQuote p
    | ps => "[" ++ String.intercalate ", " (ps.map rustQuote) ++ "]"
  esc ++ "7" ++ esc ++ "[2K" ++ esc ++ "8I've read " ++ toString n ++ (if n == 1 then " file" else " files")
    ++ " in " ++ path ++ "\n"

def uncolor (s : String) : String :=
  let parts := s.splitOn (esc ++ "[")
  (parts.head?.getD "") ++ String.join (parts.tail.map fun p =>
    let first := p.toList.takeWhile fun c => c.isDigit || c == ';'
    let tail := String.ofList (p.toList.drop first.length)
    let code := String.ofList first
    if tail.startsWith "m" && (code.startsWith "38;" || code.startsWith "48;" || code == "39" || code == "49") then
      esc ++ "[" ++ tail
    else esc ++ "[" ++ p)

def percent2 (part n : Nat) : String :=
  let v := part*10000
  let q := v/n
  let r := v%n
  let rnd := if r*2 > n || (r*2 == n && q%2 == 1) then q+1 else q
  toString (rnd/100) ++ "." ++ pad2 (rnd%100) ++ "%"

structure Features where
  filter : Config → List Hit → Except String (Hit → Bool)
  fmt : Nat → String
  field : Config → List Hit → List Hit → String → String
  exportHits : String → List Hit → String

def criteria (c : Config) : List (String × Option String × (Config → Config)) := [
  ("date", c.dateFilter, fun b => {b with dateFilter := c.dateFilter}),
  ("remote address", c.ipFilter, fun b => {b with ipFilter := c.ipFilter}),
  ("method", c.methodFilter, fun b => {b with methodFilter := c.methodFilter}),
  ("path", c.pathFilter, fun b => {b with pathFilter := c.pathFilter}),
  ("referer", c.refFilter, fun b => {b with refFilter := c.refFilter}),
  ("status", c.statusFilter, fun b => {b with statusFilter := c.statusFilter}),
  ("time", c.timeFilter, fun b => {b with timeFilter := c.timeFilter})]

inductive Issue | ordinary | missingResult | missingOperand
  deriving BEq

structure Rule where
  field : String
  pattern : String
  test : Hit → Bool
  issue : Issue

def compileRules (impl : Features) (cfg : Config) (hits : List Hit) : Except String (List Rule) := do
  let mut rules := []
  for (f,pat,modify) in criteria cfg do
    if let some pattern := pat then
      match impl.filter (modify {}) hits with
      | .ok test => rules := ⟨f,pattern,test,.ordinary⟩ :: rules
      | .error "__empty_expr__" => rules := ⟨f,pattern,fun _ => false,.missingResult⟩ :: rules
      | .error "__incomplete_expr__" => rules := ⟨f,pattern,fun _ => false,.missingOperand⟩ :: rules
      | .error why => throw why
  return rules.reverse

def volume (hits : List Hit) := hits.foldl (fun n h => n + h.bytes) 0

def summary (cfg : Config) (fmt : Nat → String) (hs : List Hit) (rs : List Rule) : List Hit × String := Id.run do
  let total := hs.length
  let first := (hs.head?.getD default).date
  let last := (hs.getLast?.getD default).date
  let mut msg := wrap cfg.width ([keyed cfg "hits" (fmt total)] ++ words " hits and " ++
    [keyed cfg "bytes" (fmt (volume hs))] ++ words " from " ++ [hl cfg first] ++ words " to " ++ [hl cfg last])
  let mut hits := hs
  for r in rs do
    let n := hits.length
    hits := hits.filter r.test
    let pct := percent2 (n-hits.length) total
    msg := msg ++ wrap cfg.width (words ("Filtering by " ++ r.field ++ " on pattern ") ++ [ink r.pattern cfg "[38;5;11m"] ++
      words " removed " ++ [hl cfg pct] ++ words " of total lines")
  if !rs.isEmpty then
    msg := msg ++ wrap cfg.width (words " " ++ [hl cfg "==>"] ++ words " hits: " ++ [keyed cfg "hits" (fmt hits.length)] ++
      words ", bytes sent: " ++ [keyed cfg "bytes" (fmt (volume hits))])
  return (hits,msg)

abbrev Result := UInt32 × String × String

private def diagnostics (bs : List Batch) (rules : List Rule) : String × Option Nat := Id.run do
  let mut out := ""
  for (batch,i) in bs.zipIdx do
    for h in batch.hits do
      for r in rules do
        match r.issue with
        | .ordinary => if !r.test h then break
        | .missingOperand => return (out,some i)
        | .missingResult =>
          let val := if r.field == "path" then h.path else if r.field == "referer" then h.referer else h.ip
          out := out ++ "unexpected lack of expr result on " ++ rustQuote val ++ "\n"
          break
    if batch.readError.isSome then break
  return (out,none)

private def operError := "\nthread 'main' (7) panicked at src/filters/str_filter.rs:32:17:\nunexpected operator or operands\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n"

def render (impl : Features) (cfg : Config) (batches : List Batch) : Result := Id.run do
  let mut hsRev := []
  let mut err := ""
  let mut doneCount := 0
  for b in batches do
    hsRev := b.hits.reverse ++ hsRev
    if let some problem := b.readError then
      err := problem
      break
    doneCount := doneCount + 1
  let hs := hsRev.reverse
  let result := compileRules impl cfg hs
  if let .error why := result then return (1,"",why)
  let rules := result.toOption.getD []
  let (diag,failAt) := if rules.any (fun r => r.issue != .ordinary) then diagnostics batches rules else ("",none)
  if let some i := failAt then
    let pr := if cfg.silent then "" else String.join ((List.range (i+1)).map (fun j => progressAt j batches.length))
    let hdr := if cfg.output == "csv" then impl.exportHits "csv" [] else ""
    return (101,hdr ++ diag,pr ++ operError)
  let progress := if cfg.silent then "" else
    String.join ((List.range (doneCount+1)).map (fun j => progressAt j batches.length)) ++
    (if err.isEmpty then progressEnd cfg batches.length else "")
  if cfg.output != "tables" then
    let hits := hs.filter (fun h => rules.all (fun r => r.test h))
    let exported := impl.exportHits cfg.output hits
    let out := if diag.isEmpty then exported else if cfg.output == "csv" then exported ++ diag else diag ++ exported
    if err.isEmpty then return (0,out,progress)
    let part := if cfg.output != "json" then out else if hits.isEmpty then diag ++ "[\n" else (out.dropEnd 3).toString
    return (1,part,progress ++ err)
  if !err.isEmpty then return (1,diag,progress ++ err)
  let (hits,msg) := summary cfg impl.fmt hs rules
  let calendar := match rules.find? (fun r => r.field == "date") with
    | none => hs
    | some r => hs.filter r.test
  let tables := if hits.isEmpty then "" else String.join (cfg.fields.map (impl.field cfg calendar hits))
  return (0,diag ++ msg ++ tables,progress)

end Rhit.Report
