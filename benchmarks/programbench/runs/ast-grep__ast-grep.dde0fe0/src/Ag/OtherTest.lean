import Ag.Types
import Ag.OtherBase
import Ag.OtherYaml
import Ag.OtherCases
import Ag.OtherSnapshot
namespace Ag.OtherTest

open Ag.Types Ag.OtherBase Ag.OtherYaml Ag.OtherCases Ag.OtherSnapshot

abbrev Matcher := Doc → Doc → List Hit

def extension (lang : String) := match lang.toLower with
  | "javascript" => "js" | "typescript" => "ts" | "csharp" => "cs"
  | "python" => "py" | "ruby" => "rb" | "rust" => "rs" | "kotlin" => "kt"
  | "haskell" => "hs" | "elixir" => "ex" | "solidity" => "sol" | "bash" => "sh"
  | "yaml" => "yml" | k => k

structure Result where
  status : String := "."
  details : String := ""
  deriving Inhabited

def reportSnippet (r : RuleInfo) (src : String) (isValid : Bool) (hits : List Hit) (on skip update : Bool)
    (baseline : Baseline) : Result × Option Shot := Id.run do
  let styled := color on
  let id := styled "1" r.id
  let label := fun k => "[" ++ styled "4" k ++ "] "
  let snippet := (if src.isEmpty then "" else indentText 2 src) ++ "\n"
  if isValid then
    if hits.isEmpty then return ({},none)
    return (⟨"N",label "Noisy" ++ "Expect " ++ id ++ " to report no issue, but some issues found in:\n\n" ++ snippet⟩,none)
  let some hit := hits.head? | return (⟨"M",label "Missing" ++ "Expect rule " ++ id ++ " to report issues, but none found in:\n\n" ++ snippet⟩,none)
  if skip then return ({},none)
  let s := fromHit r.tree src hit
  let old := baseline.lookup src
  if old == some s then return ({},some s)
  if update then return (⟨"U",label "Updated" ++ "Rule " ++ id ++ "'s snapshot baseline has been updated.\n\n" ++ snippet⟩,some s)
  let msg := match old with
    | none => "No " ++ id ++ " baseline found.\n" ++ styled "3" "Generated Snapshot:" ++ "\n" ++
        indentText 2 (render s)
    | some o => id ++ " snapshot is different from baseline.\n" ++ styled "3" "Diff:" ++ "\n" ++ diff o s on
  return (⟨"W",label "Wrong" ++ msg ++ styled "3" "For Code:" ++ "\n" ++ snippet⟩,none)

def interactiveErr (base : String) (r : Result) : Reply :=
  let prompt := if r.status == "W" then "Accept new snapshot? (Yes[y], No[n], Accept All[a], Quit[q])" else "Next[enter], Quit[q]"
  { out := base ++ "\x1b[?1049h\x1b[2J\x1b[1;1H" ++ r.details ++ prompt ++ "\x1b[?1049l",
    err := "Error: No such device or address (os error 6)\n", code := 1 }

def perform (matcher : Matcher) (o : Opts) (rs : List RuleInfo) (s : Suite) : Reply := Id.run do
  let skip := o.has "skip-snapshot-tests"
  let on := ["always","ansi"].contains (o.get "color")
  let interactive := o.has "interactive"
  let update := o.has "update-all" && !interactive
  let mut out := "Running " ++ toString s.tests.length ++ " tests\n"
  for t in s.tests do
    if !(rs.any (fun r => r.id == t.id)) then out := out ++ "Configuration not found! " ++ t.id ++ "\n"
  out := out ++ "\n----------- Case Details -----------\n"
  let mut summary := ""
  let mut writes := []
  let mut dirs := []
  let mut ok := 0
  let mut fail := 0
  let mut needPlayground := false
  for t in s.tests do
    let some r := rs.find? (fun r => r.id == t.id) | continue
    let mut marks := ""
    let base := (s.snaps.lookup t.id).getD []
    let mut shots := base
    for (valid,src) in t.valid.map (true,·) ++ t.invalid.map (false,·) do
      let input : Doc := { path := "stdin." ++ extension r.lang, src, lang := r.lang }
      let (res,shot?) := reportSnippet r src valid (matcher r.yaml input) on skip update base
      if interactive && res.status != "." then return interactiveErr out res
      marks := marks ++ res.status
      out := out ++ res.details
      if let some shot := shot? then shots := (src,shot) :: shots.filter (fun e => e.1 != src)
    let mismatch := marks.contains "N" || marks.contains "M"
    needPlayground := needPlayground || mismatch
    let failure := mismatch || marks.contains "W"
    if failure then fail := fail+1 else ok := ok+1
    let (col,word) := if failure then ("1;41;37","FAIL") else if marks.isEmpty then ("1;43;37","SKIP") else ("1;42;37","PASS")
    summary := summary ++ color on col word ++ " " ++ t.id ++ "  " ++ marks ++ "\n"
    if update then
      let dir := localPath o t.dir
      if !dirs.contains dir then dirs := dirs ++ [dir]
      writes := writes ++ [(localPath o (join t.dir (t.id ++ "-snapshot.yml")),file t.id shots)]
  let count := toString ok ++ " passed; " ++ toString fail ++ " failed;"
  out := out ++ summary ++ "\n"
  if fail == 0 then return { out := out ++ "test result: " ++ color on "32" "ok" ++ ". " ++ count ++ "\n", dirs, writes }
  let err := if needPlayground then
      fmtError 4 ("test failed. " ++ count) "You can use ast-grep playground to debug your rules and test cases." "playground.html"
    else fmtError 4 ("test failed. " ++ count)
        "Test failed due to mismatching snapshots. Run with `--update-all` to update all snapshots, or `--interactive` to update selectively." "guide/test-rule.html"
  return { err with out, dirs, writes }

def run (matcher : Matcher) (o : Opts) (files : List Doc) (p : Project) : Reply :=
  let result := do
    let rs ← rules o files p
    let s ← testCases o files p
    return perform matcher o rs s
  match result with | .error err => err | .ok reply => reply

end Ag.OtherTest
