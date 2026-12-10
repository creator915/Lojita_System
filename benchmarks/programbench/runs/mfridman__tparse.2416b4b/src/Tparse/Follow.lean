import Tparse.Types
import Tparse.Model
import Std.Data.HashMap
namespace Tparse.Follow
open Tparse.Types

-- Follow drops some records from both the immediate output and the eventual report.
private def following (o : Options) : Bool :=
  o.follow || o.followVerbose || !o.followOutput.isEmpty

private def spaceRune (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 133 || n == 160 || n == 5760 ||
    (8192 ≤ n && n ≤ 8202) || n == 8232 || n == 8233 || n == 8239 || n == 8287 || n == 12288

def trimSpace (s : String) : String :=
  String.ofList (((s.toList.dropWhile spaceRune).reverse.dropWhile spaceRune).reverse)

def runMarker (s : String) : Bool :=
  s.startsWith "=== RUN   " || s.startsWith "=== PAUSE " || s.startsWith "=== CONT  "

/-- In follow mode this gate precedes build diagnostics and package aggregation. -/
def keepEvent (o : Options) (e : Event) : Bool :=
  if o.followVerbose || !following o || e.output.isEmpty then true
  else
    let s := trimSpace e.output
    !(runMarker s || s.startsWith "--- PASS: " || s.startsWith "--- SKIP: " ||
      (e.test.isEmpty && (s == "PASS" || s == "FAIL")))

private def beforeLast? (marker s : String) : Option String :=
  let pieces := s.splitOn marker
  match pieces with
  | _ :: _ :: _ => some (marker.intercalate pieces.dropLast)
  | _ => none

/-- Recognizes a legacy (non-JSON) build/setup failure in the preamble.
Called on a scanner token, not on a decoded Event.output. Returns package
and bracketed summary reason. Extra trailing text is ignored. -/
def legacyBuild? (line : String) : Option (String × String) :=
  if !line.startsWith "FAIL" then none
  else
    let s := (line.drop 4).toString
    let build := "[build failed]"
    let setup := "[setup failed]"
    match beforeLast? build s, beforeLast? setup s with
    | some b, some t =>
      if b.length > t.length then some (trimSpace b, build) else some (trimSpace t, setup)
    | some b, none => some (trimSpace b, build)
    | none, some t => some (trimSpace t, setup)
    | none, none => none

/-- The build diagnostics sink is independent of the follow stdout/file sink. -/
def buildStderr (o : Options) (events : List Event) : String :=
  String.join <| events.filterMap fun e =>
    if !e.importPath.isEmpty && keepEvent o e then some e.output else none

def isPanicEvent (e : Event) : Bool :=
  Tparse.Model.isPanicEvent e

-- A normalized timestamp is RFC3339 to whole seconds, retaining its original offset.
private def digits2 (n : Nat) : String :=
  (if n < 10 then "0" else "") ++ toString n

private def timestamp (s : String) : String := Id.run do
  let zeroTime := "0001-01-01T00:00:00Z"
  if s.isEmpty then return zeroTime
  let date := s.toList.takeWhile (· != 'T')
  let clock := s.toList.drop (date.length + 1)
  let hour := clock.takeWhile (· != ':')
  let mmss := clock.drop hour.length
  if date.length != 10 || mmss.length < 6 then return zeroTime
  let z := (mmss.drop 6).dropWhile fun c => c != '+' && c != '-' && c != 'Z'
  let head := String.ofList date ++ "T" ++ digits2 ((String.ofList hour).toNat?.getD 0) ++
    String.ofList (mmss.take 6)
  match z with
  | sign :: h₁ :: h₂ :: ':' :: m₁ :: m₂ :: _ =>
    let mins := ((String.ofList [h₁, h₂]).toNat?.getD 0) * 60 + ((String.ofList [m₁, m₂]).toNat?.getD 0)
    if mins == 0 then return head ++ "Z"
    return head ++ String.singleton sign ++ digits2 (mins / 60) ++ ":" ++ digits2 (mins % 60)
  | _ => return head ++ "Z"

def tint (code s : String) : String := "\x1b[" ++ code ++ "m" ++ s ++ "\x1b[0m"

private def statusText (o : Options) (act : String) : String :=
  if o.nocolor then act
  else if o.format == "markdown" then
    (if act == "SKIP" then "🟡 " else if act == "PASS" then "🟢 " else "🔴 ") ++ act
  else tint (if act == "SKIP" then "93" else if act == "PASS" then "92" else "91") act

-- The exact go-test summary prefixes (including spaces before the tab) matter.
private def noTestReason := Tparse.Model.noTestLabel

private structure ProgressPkg where
  reason : String := ""
  panicked : Bool := false
  deriving Inhabited

private structure StreamState where
  stdoutRev : List String := []
  fileRev : List String := []
  progressPkgs : Std.HashMap String ProgressPkg := {}

private def progressLine (o : Options) (e : Event) (reason : String) : String :=
  let status := statusText o (if reason.isEmpty then e.action.toUpper else "SKIP")
  let tm := fixed e.elapsed 2 ++ "s"
  "[" ++ status ++ "]\t" ++ repeatStr " " (10 - tm.length) ++ tm ++ "\t" ++
    e.pkg ++ (if reason.isEmpty then "" else " " ++ reason) ++ "\n"

private def observe (o : Options) (st : StreamState) (e : Event) : StreamState := Id.run do
  if !keepEvent o e then return st
  let mut now := st
  if following o && !e.output.isEmpty then
    let raw := (if o.includeTimestamp then timestamp e.time ++ " " else "") ++ e.output
    if o.followOutput.isEmpty then now := { now with stdoutRev := raw :: now.stdoutRev }
    else now := { now with fileRev := raw :: now.fileRev }
  if o.progress then
    let prev := now.progressPkgs.getD e.pkg {}
    if e.test.isEmpty && e.output.isEmpty && (e.action == "pass" || e.action == "fail") then
      now := { now with stdoutRev := progressLine o e prev.reason :: now.stdoutRev }
    if !prev.panicked && e.importPath.isEmpty && e.action != "start" then
      if isPanicEvent e then
        now := { now with progressPkgs := now.progressPkgs.insert e.pkg { prev with panicked := true } }
      else
        let reason := noTestReason e.output
        if !reason.isEmpty && prev.reason != "[no test files]" then
          now := { now with progressPkgs := now.progressPkgs.insert e.pkg { prev with reason := reason } }
  return now

/-- Returns (stdout up to the end of the stream, exact follow-output file contents).
Progress is always written to stdout, never the file. -/
def stream (o : Options) (events : List Event) : String × String :=
  if !following o && !o.progress then ("", "")
  else
    let st := events.foldl (observe o) {}
    (String.join st.stdoutRev.reverse, String.join st.fileRev.reverse)

-- A live cursor keeps progress metadata between reads but releases already
-- written strings. This makes follow and progress stream without an EOF wait.
abbrev LiveCursor := StreamState
def liveInit : LiveCursor := {}
def liveStep (o : Options) (st : LiveCursor) (e : Event) : LiveCursor × String × String :=
  let tick := observe o st e
  ({tick with stdoutRev := [], fileRev := []}, String.join tick.stdoutRev.reverse, String.join tick.fileRev.reverse)

end Tparse.Follow
