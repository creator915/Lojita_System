import Rum.Types
import Rum.Args
import Rum.Catalog
import Rum.Config
import Rum.Paths
import Rum.Space
import Rum.Engine
import Rum.Links
import Rum.Output
namespace Rum.Reporter
open Rum.Types Rum.Args Rum.Engine

def structured (fmt : String) := ["json","sarif","gitlab","junit"].contains fmt

def mode (c : Cli) (env : Options) (cfg : Config.Data) :=
  get c.opts "output-format" (if get c.opts "output" == "json" then "json"
    else get env "RUMDL_OUTPUT_FORMAT" (get cfg.options "output-format" "text"))

def fixMode (c : Cli) : Bool := c.cmd == "fmt" || has c.opts "fix"
def diffMode (c : Cli) : Bool := has c.opts "diff" || (c.cmd == "fmt" && has c.opts "check")

def failureCode (c : Cli) (xs : List Issue) : UInt32 :=
  match get c.opts "fail-on" with
  | "never" => 0
  | "error" => if xs.any (·.severity == "error") then 1 else 0
  | "warning" => if xs.any (·.severity != "info") then 1 else 0
  | _ => if xs.isEmpty then 0 else 1

def verbosity (c : Cli) (cfg : Config.Data) :=
  if has c.opts "verbose" then
    "Enabled rules:\n" ++ String.join ((active c cfg "").map fun r => "  - " ++ r.code ++ " (" ++ r.summary ++ ")\n") ++ "\n"
  else ""

def diff (r : Report) : String := Id.run do
  if !r.changed then return ""
  let mut output := s!"--- {r.doc.path}\n+++ {r.doc.path} (fixed)\n"
  let a := r.doc.lines
  let b := r.finalDoc.lines
  let size := max a.size b.size
  let mut start : Option Nat := none
  let mut changes := false
  for i in [:size+1] do
    if a[i]?.map Line.text != b[i]?.map Line.text then
      if start.isNone then start := some i
    else if let some beginAt := start then
      start := none
      changes := true
      let lo := beginAt - 3
      let hi := min size (i+3)
      output := output ++ s!"@@ -{lo+1},{hi-lo} +{lo+1},{hi-lo} @@\n"
      for j in [lo:hi] do
        match a[j]?, b[j]? with
        | some x, some y =>
          output := output ++ if x.text == y.text then " " ++ x.text ++ "\n"
            else "-" ++ x.text ++ "\n+" ++ y.text ++ "\n"
        | some x, none => output := output ++ "-" ++ x.text ++ "\n"
        | none, some y => output := output ++ "+" ++ y.text ++ "\n"
        | _,_ => pure ()
  if !changes then output := output ++ "No changes\n"
  return output ++ "\n"

def stdinResult (c : Cli) (fmt : String) (color : Bool) (r : Report) : Result := Id.run do
  let silent := has c.opts "silent"
  let quiet := has c.opts "quiet"
  if fixMode c then
    let report := if silent || r.remaining.isEmpty then "" else
      Output.render fmt [(r.finalDoc,r.remaining)] false color 0 ++
      s!"\n{r.fixed} issue(s) fixed, {r.remaining.length} issue(s) remaining\n"
    return { out := r.finalDoc.src, err := report, code := if c.cmd == "fmt" then 0 else failureCode c r.remaining }
  let code := failureCode c r.issues
  if silent then return { code }
  let mut err := Output.render fmt [(r.doc,r.issues)] false color 0
  if !quiet && !structured fmt then
    if r.issues.isEmpty then err := s!"No issues found in {r.doc.path}\n"
    else err := err ++ s!"\nFound {r.issues.length} issue(s) in {r.doc.path}\n"
  return { code, err }

def pad (s : String) (len : Nat) := s ++ repeatStr " " (len-s.length)
def stats (xs : List Issue) : String := Id.run do
  if xs.isEmpty then return ""
  let sep := repeatStr "-" 50 ++ "\n"
  let mut msg := "\nRule Violation Statistics:\nRule     Violations   Fixable  Percentage\n" ++ sep
  let counts := (xs.map Issue.rule).eraseDups.map fun rule =>
    let same := xs.filter (·.rule == rule)
    (rule,same.length,(same.filter (·.fix.isSome)).length)
  for (rule,n,f) in counts.mergeSort (fun x y => x.2.1 > y.2.1 || (x.2.1 == y.2.1 && x.1 <= y.1)) do
    let pct := (1000*n + xs.length/2) / xs.length
    let num := s!"{pct/10}.{pct%10}%"
    msg := msg ++ pad (md rule) 9 ++ pad (toString n) 13 ++ pad (if f == 0 then "-" else toString f) (16-num.length) ++ num ++ "\n"
  return msg ++ sep ++ pad "Total" 9 ++ pad (toString xs.length) 13 ++ pad (toString (xs.filter (·.fix.isSome)).length) 10 ++ "100.0%\n"


-- Cross-document references are checked only when the destination is
-- part of this lint run. Build the heading index once, after local lint.
def fragmentIssues (r : Report) (index : List (String × List String)) : List Issue := Id.run do
  let mut out := #[]
  let dir := String.intercalate "/" (r.target.splitOn "/").dropLast
  let mask := inlineMask r.doc
  for l in r.doc.lines do
    if l.skip || !(l.text.contains "](" && l.text.contains '#') ||
        (mask[l.no]?.getD []).contains "MD051" then continue
    let a := l.text.toList.toArray
    let mut skip := 0
    let mut seen := []
    for i in [:a.size] do
      if i < skip then continue
      if Links.atC a i == '\u0060' then
        skip := Links.codeEnd a i
        continue
      if Links.atC a i != '[' || (i > 0 && Links.atC a (i-1) == '\\') then continue
      let j := Links.closeAt a i '[' ']'
      if Links.atC a (j+1) != '(' then continue
      let k := Links.closeAt a (j+1) '(' ')'
      if k == a.size then continue
      skip := k+1
      let url := Links.destination (strip (Links.part a (j+2) k))
      let path :: fragment :: _ := url.splitOn "#" | continue
      if fragment.isEmpty || !Paths.markdown path || seen.contains url then continue
      seen := url :: seen
      let key := Links.normalize (dir ++ "/" ++ path.replace "%20" " ")
      let some anchors := index.lookup key | continue
      if !anchors.contains (fragment.toLower.replace "%20" "-") then
        let col := if i > 0 && Links.atC a (i-1) == '!' then j+3 else i+1
        out := out.push (warn 51 l col s!"Link fragment '{fragment}' not found in '{path}'" none "error")
  return out.toList

def crossFile (r : Report) (index : List (String × List String)) : List Issue := Id.run do
  let mut missing := []
  let mut seen := []
  for i in r.issues do
    if i.rule != 57 then continue
    let path := ((i.msg.splitOn "'")[1]?).getD ""
    if !Paths.markdown path then continue
    let s := (r.doc.line i.line).text
    let tail := cut s (i.col-1)
    let frag := tail.startsWith (path ++ "#")
    let url := if frag then (tail.splitOn ")").headD "" else path
    if seen.contains (i.line,url) then continue
    seen := (i.line,url) :: seen
    let pre := firstN s (i.col-1)
    let col := pre.length - (pre.toList.reverse.takeWhile (· != '[')).length
    missing := (if frag && !index.isEmpty then {i with col} else i) :: missing
  let broken := if index.isEmpty then [] else fragmentIssues r index
  return broken ++ missing.reverse

def fileResults (c : Cli) (cfg : Config.Data) (fmt : String) (color : Bool) (rs : List Report) (ms : Nat) : Result := Id.run do
  let silent := has c.opts "silent"
  let quiet := has c.opts "quiet" || silent
  let fixing := fixMode c
  let preview := diffMode c
  if rs.isEmpty then return {out := if quiet then "" else "No markdown files found to check.\n"}
  let needIndex := rs.any fun r => r.doc.src.contains "](" && r.doc.src.contains '#'
  let index := if needIndex then rs.map (fun r => (r.target,(Links.indexDoc r.doc).anchors)) else []
  let extras := rs.filterMap fun r =>
    let useIndex := needIndex && (active c cfg r.target).any (·.code == "MD051")
    let xs := crossFile r (if useIndex then index else [])
    if xs.isEmpty then none else some (r.doc,xs)
  let groups := (rs.map fun r => (r.doc,r.issues)) ++ extras
  let all := groups.flatMap Prod.snd
  let total := all.length
  let num := rs.length
  let fixable := (all.filter (·.fix.isSome)).length
  let fixedCount := (rs.map Report.fixed).sum
  let affected := (groups.filter (!·.2.isEmpty)).length
  let changed := rs.filter Report.changed
  let writes := if fixing && !preview then changed.map fun r => (r.target,r.finalDoc.src) else []
  let code := if fixing then
      (if !changed.isEmpty && has c.opts "check" then 1
       else if c.cmd == "fmt" then 0 else failureCode c (rs.flatMap Report.remaining ++ extras.flatMap Prod.snd))
    else failureCode c all
  if silent then return {code,writes}
  let mut diag := ""
  if preview then
    for r in rs do
      if !fixing then
        diag := diag ++ Output.render fmt [(r.doc,r.issues.filter (·.fix.isNone))] false color ms
      diag := diag ++ diff r
    if !extras.isEmpty then diag := diag ++ Output.render fmt extras false color ms
  else diag := Output.render fmt groups fixing color ms
  let mut summary := ""
  if !quiet && !structured fmt then
    let fixedFiles := fixing && !changed.isEmpty
    let unit := if (if fixedFiles then changed.length else num) == 1 then "file" else "files"
    let count := if fixedFiles then toString changed.length else
      if affected == 0 || affected == num then toString num else s!"{affected}/{num}"
    let intro := if all.isEmpty then "Success: No issues found"
      else if fixing && !changed.isEmpty then s!"Fixed: Fixed {fixedCount}/{total} issues"
      else s!"Issues: Found {total} issues"
    summary := s!"\n{intro} in {count} {unit} ({ms}ms)\n"
    if !fixing && fixable > 0 then summary := summary ++ s!"Run `rumdl fmt` to automatically fix {fixable} of the {total} issues\n"
    if has c.opts "statistics" then summary := summary ++ stats all
  if has c.opts "stderr" then return {out := summary, err := diag, code,writes}
  return {out := diag ++ summary, code,writes}

def render (c : Cli) (cfg : Config.Data) (env : Options) (rs : List Report) (msg : String) (ms : Nat) : Result :=
  let fmt := mode c env cfg
  let color := get c.opts "color" == "always"
  let res := match c.stdin,rs with
    | true,r :: _ => stdinResult c fmt color r
    | _,_ => fileResults c cfg fmt color rs ms
  let detail := if has c.opts "verbose" && !c.stdin then "Exclude patterns: " ++ get cfg.raw "global.exclude" "[]" ++ "\n" else ""
  { res with out := verbosity c cfg ++ res.out, err := (if has c.opts "silent" then "" else warnings c cfg) ++ detail ++ msg ++ res.err }

end Rum.Reporter
