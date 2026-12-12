import Ck.Base
import Ck.World
import Ck.Inputs
import Ck.Match
import Ck.Pre
import Ck.Lint
import Ck.Registry
import Ck.Format
import Ck.Debug
import Ck.Sidecar
namespace Ck.Analyze
open Ck.Base Ck.World Ck.Inputs Ck.Match

def verbose (o : Opts) : String :=
  let defs := (o.values "D").map fun d => if d.contains '=' then d else d ++ "=1"
  let undefs := (o.values "U").eraseDups.mergeSort
  let incs := (o.values "I").map (" -I" ++ ·)
  "Defines:" ++ String.intercalate ";" defs ++ "\nUndefines:" ++
    String.intercalate ";" (undefs.map (" " ++ ·)) ++ "\nIncludes:" ++ String.join incs ++
    "\nPlatform:" ++ o.val "platform" "native" ++ "\n"

def checked (n count bytes total : Nat) : String :=
  let pct := if total == 0 then n*100/count else bytes*100/total
  toString n ++ "/" ++ toString count ++ " files checked " ++ toString pct ++ "% done\n"

def inlineMatch (fs : Files) (d : Diag) : Bool := Id.run do
  let some src := lookup fs d.file | return false
  let mut pending : List String := []
  let mut block := []
  for ln in (src.splitOn "\n").take d.line, n in [:d.line] do
    let last := n+1 == d.line
    if ln.contains "cppcheck-suppress" then
      let tail := clean (after ln "cppcheck-suppress")
      let ids := ((tail.map fun c => if "[],*/".contains c then ' ' else c).splitOn " ").filter (· != "")
      if tail.startsWith "-file " || tail.startsWith "-begin " then block := ids.tail ++ block
      else if tail.startsWith "-end " then block := block.filter (!ids.contains ·)
      else pending := pending ++ ids
    else if !last && !(clean ln).isEmpty && !(clean ln).startsWith "//" then pending := []
  return (pending ++ block).any fun s => glob s d.id

def critical (d : Diag) : Bool :=
  ["syntaxError","preprocessorErrorDirective","internalError","missingFile","preprocessorError"].contains d.id

def suppressed (o : Opts) (fs : Files) (d : Diag) : Bool :=
  (o.values "suppress").any (suppresses · d) || (o.has "inline-suppr" && inlineMatch fs d)

def unmatched (o : Opts) (fs : Files) (ds : List Diag) : List Diag := Id.run do
  let specs := o.values "suppress"
  if !o.isOn "information" || specs.contains "unmatchedSuppression" then return []
  let mut extra := []
  for spec in specs do
    let (k,p,n) := splitSupp spec
    if ["unmatchedSuppression","checkersReport"].contains k || ds.any (suppresses spec ·) then continue
    if n.isSome || (p != "" && !(fs.any fun (file,_) => pathMatch p file)) then continue
    let diag : Diag := {id := "unmatchedSuppression", file := p, line := 0, col := 0, msg := "Unmatched suppression: " ++ k, severity := "information"}
    extra := diag :: extra
  return extra.reverse

def isCpp (o : Opts) (path : String) : Bool :=
  if o.has "language" then o.val "language" == "c++" else !path.endsWith ".c"

def runFile (o : Opts) (b : Bundle) (p : String) : Preprocessed := Id.run do
  let some src := lookup b.fs p | return {diags := [{id := "missingFile", file := "", line := 0, col := 0, msg := "File is missing: " ++ p}]}
  if b.forceFiles.any (fun f => (lookup b.fs f).isNone) then
    return {diags := [{id := "internalError", file := p, line := 0, col := 0, msg := "Bailing out from analysis: Checking file failed: unexpected simplecpp::Output type 7"}]}
  return Pre.preprocess o b.fs p src

structure Output where
  log : String := ""
  units : List (String × List Tok) := []
  diagnostics : List Diag := []
  dumps : Files := []
  cpp : Bool := false
  active : Bool := false
  deriving Inhabited

def analyze (o : Opts) (b : Bundle) : Output := Id.run do
  let preprocess := o.has "E"
  let progress := !o.has "quiet" && !preprocess
  let total := (b.paths.map Prod.snd).sum
  let jobs := (o.val "j").toNat?.getD 1
  let count := b.paths.length
  let mut bytes := 0
  let mut out := ""
  let mut later := ""
  let mut results := []
  let mut dumps := []
  let mut units := []
  let mut cpp := false
  let mut active := false
  for (p,len) in b.paths, i in [:count] do
    if progress then
      out := out ++ "Checking " ++ p ++ " ...\n"
      if o.has "verbose" then out := out ++ verbose o
    let pp := runFile o b p
    if o.has "dump" then
      let filename := p ++ ".dump"
      let xml := Debug.dump o p ((lookup b.fs p).getD "") pp.configs
      dumps := (filename,xml) :: dumps
    for d in pp.diags do
      if d.id.startsWith "missingInclude" && !o.isOn "missingInclude" then continue
      if d.id == "preprocessorErrorDirective" && (preprocess || o.has "check-config") then continue
      results := d :: results
    if !o.has "check-config" then
      for cfg in pp.configs do
        if preprocess then
          out := out ++ cfg.output
          continue
        if progress && cfg.label != "" then
          out := out ++ "Checking " ++ p ++ ": " ++ cfg.label ++ "...\n"
        let messages := Lint.lint o p cfg.tokens
        out := out ++ Debug.display o p cfg (!messages.any critical)
        if !cfg.tokens.isEmpty && !messages.any critical then
          active := true
          if isCpp o p then cpp := true
          units := (p,cfg.tokens) :: units
        for d in messages do results := d :: results
      if o.has "debug-warnings" && o.val "check-level" "normal" != "exhaustive" && !preprocess then
        let d : Diag := {id := "normalCheckLevelConditionExpressions", severity := "debug", file := p, line := 0, col := 0, msg := "Analysis of condition expressions is disabled. Use --check-level=exhaustive to enable it."}
        results := d :: results
    bytes := bytes + len
    if count > 1 && progress then
      let ln := checked (i+1) count bytes total
      if jobs == 1 then out := out ++ ln else later := later ++ ln
  let whole := if jobs == 1 || o.has "cppcheck-build-dir" then Lint.unused o units.reverse else []
  return ⟨out ++ later,units.reverse,results.reverse ++ whole,dumps,cpp,active⟩

def finish (o : Opts) (b : Bundle) (a : Output) : Response := Id.run do
  let all := a.diagnostics
  let crit := String.intercalate ", " ((all.filter critical).map Diag.id).eraseDups
  let mut ds := all.filter (!suppressed o b.fs ·)
  ds := ds ++ unmatched o b.fs all
  let bad := ds.any fun d => !(o.values "exitcode-suppress").any (suppresses · d)
  let rc := if o.has "safety" && !crit.isEmpty then 1
    else if bad then (o.val "error-exitcode").toInt?.getD 0 else 0
  let checks := Registry.active o a.active a.cpp
  let report := o.val "checkers-report"
  if (o.isOn "information" || o.has "safety") && !(o.values "suppress").contains "checkersReport" then
    ds := ds ++ [Registry.summary o checks crit (Format.version o == "3")]
  let errors := Format.output o b.fs ds checks crit
  let mut writes := a.dumps ++ Sidecar.files o (b.paths.map Prod.fst) a.units ds checks
  if report != "" then writes := (report,Registry.report checks crit) :: writes
  let outFile := o.val "output-file"
  if outFile != "" then writes := (outFile,errors) :: writes
  return {code := UInt32.ofNat (rc % 256).toNat, out := a.log, err := if outFile == "" then errors else "", writes}

def run : Run Response := do
  let b ← gather
  let o ← options
  return finish o b (analyze o b)

end Ck.Analyze
