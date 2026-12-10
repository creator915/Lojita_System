import Tparse.Types
import Std.Data.HashMap
namespace Tparse.Model
open Tparse.Types

/-- Test2json emits these extra output records alongside the actual protocol
    actions. They don't establish a package, test, or elapsed time. -/
def isControlOutput (e : Event) : Bool :=
  e.action == "output" &&
    (e.output.startsWith "=== RUN   " || e.output.startsWith "=== PAUSE " ||
     e.output.startsWith "=== CONT  ")

def isPackageResult (e : Event) : Bool :=
  e.test.isEmpty && e.output.isEmpty && (e.action == "pass" || e.action == "fail")

def isPanicEvent (e : Event) : Bool :=
  e.importPath.isEmpty && e.action != "start" && !isControlOutput e &&
    (e.output.startsWith "panic: " || e.output.contains "runtime error:")

def hasDataRace (p : Package) : Bool :=
  p.events.any fun e => e.action != "start" && e.output.startsWith "WARNING: DATA RACE"

def isCacheLine (s : String) : Bool := s.startsWith "ok  \t" && s.contains "\t(cached)"

def noTestLabel (s : String) : String :=
  if s.startsWith "?   \t" && s.endsWith "[no test files]\n" then "[no test files]"
  else if !isCacheLine s && s.startsWith "ok  \t" && s.endsWith "[no tests to run]\n" then
    "[no tests to run]"
  else ""

/-- Find the first percentage matching one to three decimal digits, a dot,
    one decimal digit, then %. A longer integer part matches at its suffix. -/
private def findPercent (digits : Option Nat) : List Char → Option String
  | [] => none
  | c :: cs =>
    if c.isDigit then
      findPercent (some ((digits.getD 0 * 10 + (c.toNat - '0'.toNat)) % 1000)) cs
    else
      match digits, c, cs with
      | some n, '.', frac :: '%' :: _ =>
        if frac.isDigit then some (toString n ++ "." ++ String.singleton frac ++ "%")
        else findPercent none cs
      | _, _, _ => findPercent none cs

private def metadata (p : Package) (e : Event) : Package :=
  if isCacheLine e.output then { p with cached := true }
  else
    let label := noTestLabel e.output
    if !label.isEmpty then
      { p with name := e.pkg, action := "pass",
               noTest := if p.noTest == "[no test files]" then p.noTest else label }
    else if e.output.contains "coverage:" && e.output.contains "of statements" then
      match findPercent none e.output.toList with
      | none => p
      | some cover => { p with coverage := cover }
    else p

/-- UTC nanoseconds relative to 0001-01-01, for comparing Go event times.
    A missing time has Go's zero-time value. The JSON decoder validates input;
    this conversion works on RFC3339Nano values, including numeric offsets. -/
private def parseTimeKey (s : String) : Option Int := do
  let [date, rest] := s.splitOn "T" | none
  let [ys, ms, ds] := date.splitOn "-" | none
  let year ← ys.toInt?
  let month ← ms.toNat?
  let day ← ds.toNat?
  -- Use March as month zero, putting leap days at the end of the year.
  let y := if month ≤ 2 then year - 1 else year
  let m := if month ≤ 2 then month + 9 else month - 3
  let days : Int := 365*y + y/4 - y/100 + y/400 +
    Int.ofNat ((153*m + 2)/5 + day) - 307
  let body := rest.toList
  let clock := body.takeWhile (fun c => c != 'Z' && c != '+' && c != '-')
  let zone := body.drop clock.length
  let [hs, mins, secs] := (String.ofList clock).splitOn ":" | none
  let h ← hs.toNat?
  let minute ← mins.toNat?
  let secChars := secs.toList
  let whole := secChars.takeWhile Char.isDigit
  let sec ← (String.ofList whole).toNat?
  let fract := ((secChars.drop (whole.length + 1)).take 9)
  let nano := ((String.ofList fract).toNat?.getD 0) * 10^(9 - fract.length)
  let offset : Int ← match zone with
    | ['Z'] => some 0
    | sign :: digits => do
      let [oh, om] := (String.ofList digits).splitOn ":" | none
      let hours ← oh.toNat?
      let minutes ← om.toNat?
      let delta := Int.ofNat (hours * 3600 + minutes * 60)
      return if sign == '-' then -delta else delta
    | [] => none
  return (days * 86400 + Int.ofNat (h*3600 + minute*60 + sec) - offset) * 1000000000 +
    Int.ofNat nano

def timeLE (a b : Event) : Bool :=
  a.time == b.time || decide ((parseTimeKey a.time).getD 0 ≤ (parseTimeKey b.time).getD 0)

/-- Stable grouping without sorting the original event stream. A raw trace
    can start before the first semantically relevant event for its key. -/
private structure Bucket (A : Type) where
  live : Bool := false
  rev : List Event := []
  info : A

private structure Groups (A : Type) where
  namesRev : List String := []
  entries : Std.HashMap String (Bucket A) := {}

private def Groups.push {A : Type} (g : Groups A) (k : String) (e : Event)
    (live : Bool) (seed : A) (update : A → A) : Groups A :=
  let old := g.entries.getD k { info := seed }
  let names := if live && !old.live then k :: g.namesRev else g.namesRev
  let b : Bucket A := { live := old.live || live, rev := e :: old.rev,
                        info := if live then update old.info else old.info }
  { namesRev := names, entries := g.entries.insert k b }

private def Groups.collect {A B : Type} (g : Groups A)
    (f : String → A → List Event → B) : List B :=
  g.namesRev.foldl (fun acc k =>
    match g.entries.get? k with
    | some b => f k b.info b.rev.reverse :: acc
    | none => acc) []

private structure Verdict where
  terminal : Option Event := none
  elapsed : Float := 0

private def Verdict.update (v : Verdict) (e : Event) : Verdict :=
  let last := if e.action == "pass" || e.action == "skip" || e.action == "fail" then
    match v.terminal with
    | none => some e
    | some prev => if timeLE prev e then some e else v.terminal
    else v.terminal
  { terminal := last, elapsed := if e.elapsed > v.elapsed then e.elapsed else v.elapsed }

private structure Aggregation where
  pkg : Package
  tests : Groups Verdict := {}

/-- Keep raw events of named tests, including control records. Only live
    records establish a result or affect its action/elapsed. Package records
    never leak into the possible empty-name test group. -/
private def Aggregation.testEvent (s : Aggregation) (e : Event) (live : Bool) : Aggregation :=
  if live || !e.test.isEmpty then
    { s with tests := s.tests.push e.test e live {} (fun v => v.update e) }
  else s

private def consume (s : Aggregation) (e : Event) : Aggregation :=
  if e.action == "start" || isControlOutput e then s.testEvent e false
  else if s.pkg.action == "panic" || isPanicEvent e then
    let p := { s.pkg with name := e.pkg, action := "panic" }
    Aggregation.testEvent {s with pkg := p} e false
  else if isPackageResult e then
    { s with pkg := { s.pkg with name := e.pkg, action := e.action, elapsed := e.elapsed } }
  else
    let p := metadata s.pkg e
    Aggregation.testEvent {s with pkg := p} e (!e.test.isEmpty || e.action != "output")

private def finishPackage (key : String) (raw : List Event) : Package :=
  let s := raw.foldl consume { pkg := { key := key } }
  let tests := s.tests.collect fun name v es =>
    ({ name := name, pkg := key, action := (v.terminal.map Event.action).getD "fail",
       elapsed := v.elapsed, events := es } : TestResult)
  let p := { s.pkg with tests := tests, events := raw }
  tests.foldl (fun acc t =>
    if t.action == "pass" then { acc with passCount := acc.passCount + 1 }
    else if t.action == "skip" then { acc with skipCount := acc.skipCount + 1 }
    else { acc with failCount := acc.failCount + 1 }) p

/-- Package results and all test results (including subtests) in encounter
    order. ImportPath build-stream diagnostics do not belong to a package. -/
def packages (events : List Event) : List Package :=
  let streams : Groups Unit := events.foldl (fun g e =>
    if e.importPath.isEmpty then g.push e.pkg e (!isControlOutput e) () id else g) {}
  streams.collect fun key _ raw => finishPackage key raw

end Tparse.Model
