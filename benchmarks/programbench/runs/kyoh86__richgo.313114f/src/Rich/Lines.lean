import Rich.Types
namespace Rich.Lines
open Rich.Types

def labels (form : String) (k : Kind) : String :=
  if form == "long" then
    match k with
    | .start => "START| " | .pass => "PASS | " | .fail => "FAIL | " | .skip => "SKIP | "
    | .build => "BUILD| " | .covered | .uncovered => "COVER| " | .plain => "     | "
    | _ => ""
  else if form == "short" then
    match k with
    | .start => ">  " | .pass => "o  " | .fail => "x  " | .skip => "-  "
    | .build => "!! " | .covered | .uncovered => "%  " | .plain => "   "
    | _ => ""
  else ""

def paint (st : Style) (s : String) : String :=
  let codes := st.codes
  if codes == "" then s else codes ++ s ++ "\x1b[0m"

def trimOrdinarySpaces (s : String) := (s.dropWhile (· == ' ')).toString
def headerIndent (s : String) := (s.dropWhile fun c => c == ' ' || c == '\t').toString

def testBody (c : Config) (line tag : String) : String :=
  let name := ((trimOrdinarySpaces line).dropPrefix tag).toString
  let title := if c.leaveTestPrefix then name else (name.dropPrefix "Test").toString
  let indent := String.ofList (List.replicate ((line.toList.count '/')*2) ' ')
  indent ++ title

def testMarker (c : Config) (s : String) : Option (Kind × String) := Id.run do
  if s.startsWith "=== RUN   Test" then return some (.start, testBody c s "=== RUN   ")
  let clean := headerIndent s
  if clean.startsWith "--- PASS: Test" then return some (.pass, testBody c s "--- PASS: ")
  if clean.startsWith "--- FAIL: Test" then return some (.fail, testBody c s "--- FAIL: ")
  if clean.startsWith "--- SKIP: Test" then return some (.skip, testBody c s "--- SKIP: ")
  if s.startsWith "# " then
    let raw := (s.drop 2).toString
    match raw.splitOn " " with
    | [_] => return some (.build,raw ++ "\n")
    | [pkg,what] =>
      if !pkg.isEmpty && what.startsWith "[" && what.endsWith "]" && what.length > 2 &&
          what.toList.count '[' == 1 && what.toList.count ']' == 1 then
        return some (.build,raw)
    | _ => pure ()
  let bare := (s.dropEndWhile fun c => c == ' ' || c == '\t').toString
  if bare == "PASS" then return some (.passPackage,"PASS")
  if bare == "FAIL" then return some (.failPackage,"FAIL")
  return none

abbrev SummaryFn := Config → String → Option (Kind × String)
abbrev SpanFn := Config → String → String → String

def onlyBreaks (s : String) := s.toList.all (· == '\n')

/-- Each output descriptor owns its own continuation style. Coverage and standalone
    package-status lines are observations, not transitions of that stored style. -/
def transform (summary : SummaryFn) (spans : SpanFn) (erase : String → String)
    (c : Config) (prev : Kind) (line : String) : Kind × String := Id.run do
  if line.isEmpty then return (prev,"")
  match (testMarker c line).orElse fun _ => summary c line with
  | some (tag,body) =>
    let coverage := tag == .uncovered || tag == .covered
    let next := if coverage || tag == .failPackage || tag == .passPackage then prev else tag
    let st := c.style tag
    if st.hide then return (next,"")
    let content := labels c.labelType tag ++ spans c (c.style prev).codes body
    let nl := if body.contains '\n' then "" else if coverage then "\n\n" else "\n"
    let msg := erase (paint st content ++ nl)
    let msg := if coverage then (msg.dropSuffix "\n").toString else msg
    return (next, if onlyBreaks msg then "" else msg)
  | none =>
    let st := c.style prev
    if st.hide && prev != .start then return (prev,"")
    let msg := erase (spans c st.codes line ++ "\n")
    if onlyBreaks msg then return (prev,"")
    let tailNl := msg.endsWith "\n"
    let result := paint st (labels c.labelType .plain ++ (msg.dropSuffix "\n").toString)
    return (prev, if tailNl then result ++ "\n" else result)

end Rich.Lines
