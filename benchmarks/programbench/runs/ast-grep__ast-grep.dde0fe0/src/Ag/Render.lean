import Std
import Ag.Types
import Ag.RenderBase
import Ag.RenderJson
import Ag.RenderDiff
import Ag.RenderDiag
namespace Ag.Render
open Ag.Types Ag.RenderBase

def subst (src tmpl : String) (h : Hit) : String := substitute src tmpl h

def nonOverlapping (hs : List Hit) : List Hit := Id.run do
  let mut rev := []
  let mut off := 0
  for h in ordered hs do
    if off ≤ h.span.lo then
      rev := h :: rev
      off := h.span.hi
  return rev.reverse

-- Each block is anchored at its first match. Adjacent or overlapping context
-- is displayed together, with all accepted highlights on the same source line.
def groups (s : Source) (hs : List Hit) (b a : Nat) : List (List Hit) := Id.run do
  let mut rev := []
  let mut cur : List Hit := []
  let mut limitLine := 0
  for h in nonOverlapping hs do
    if cur.isEmpty || s.line h.span.lo > limitLine then
      if !cur.isEmpty then rev := cur.reverse :: rev
      cur := []
      limitLine := s.line h.span.hi + b + a + 1
    cur := h :: cur
  if !cur.isEmpty then rev := cur.reverse :: rev
  return rev.reverse

def highlighted (s : Source) (w : Span) (hs : List Hit) (color : Bool) : String := Id.run do
  if !color then return s.view w
  let mut acc := ""
  let mut pos := w.lo
  for h in hs do
    let ls := Ag.RenderDiff.withEol (s.view h.span)
    let txt := String.join <| ls.map fun l =>
      if l.endsWith "\n" then paint true "1;31" (((l.dropEnd 1).toString.dropSuffix "\r").toString) ++ "\n"
      else paint true "1;31" l
    acc := acc ++ sub s pos h.span.lo ++ txt
    pos := h.span.hi
  return acc ++ sub s pos w.hi

def linesOutput (o : Opts) (f : Found) : String := Id.run do
  let path := displayPath o f.doc
  let s := source f.doc.src
  let head := showHeading o
  let color := showColor o
  let b := before o
  let a := after o
  let mut out := if head then heading color path else ""
  let mut prevWidth := 0
  for block in groups s f.hits b a do
    if let some first := block.head? then
      let last := block.getLast!
      let w := s.window ⟨first.span.lo, last.span.hi⟩ b a
      let rows := Ag.RenderDiag.logicalLines (highlighted s w block color)
      let start := s.line w.lo + 1
      let width := (toString (start+rows.length)).length
      if prevWidth > 0 && (a != 0 || b != 0) then
        out := out ++ (if head then times '╴' prevWidth ++ "┤\n" else "--\n")
      prevWidth := width
      let mut idx := start
      for row in rows do
        let num := toString idx
        let label := if head then paint color "2" (padRight num width) ++ "│"
          else path ++ ":" ++ num ++ ":"
        out := out ++ label ++ row ++ "\n"
        idx := idx+1
  return if head then out ++ "\n" else out

def limitScan (o : Opts) (files : List Found) : List Found := Id.run do
  let mut rem := (o.get "max-results").toNat?
  let mut rev := []
  for f in files do
    if let some 0 := rem then break
    let hits := f.hits.filter (fun h => h.severity != "off")
    let kept := rem.elim hits (fun n => hits.take n)
    rem := rem.map (· - kept.length)
    if !kept.isEmpty then rev := {f with hits := kept} :: rev
  return rev.reverse

def byRule (hs : List Hit) : List (List Hit) :=
  ((hs.map Hit.ruleId).eraseDups).map fun id => hs.filter (fun h => h.ruleId == id)

def scanError (n : Nat) (tty : Bool) : String := if n == 0 then "" else
  paint tty "31" "Error:" ++ " " ++ paint tty "1" (toString n ++ " error(s) found in code.") ++ "\n" ++
  paint tty "34" "Help:" ++ " Scan succeeded and found error level diagnostics in the codebase.\n\n"

def applied (n : Nat) : String := if n == 0 then "" else "Applied " ++ toString n ++ " changes\n"

def render (o : Opts) (files : List Found) : Reply := Id.run do
  let scan := o.cmd == "scan"
  let stdin := o.has "stdin"
  let updateAll := o.has "update-all"
  if stdin && o.has "interactive" && !updateAll then
    return {code := 7, err := "Error: Interactive mode is incompatible with parsing code from StdIn.\nHelp: `--interactive` needs StdIn, but it is used as source code. Please use files as input.\nSee also: https://ast-grep.github.io/guide/tooling-overview.html#parse-code-from-stdin\n\n"}
  let files := if scan then limitScan o files else files.filter (fun f => !f.hits.isEmpty)
  let errors := if scan then files.foldl (fun n f => n + (f.hits.filter (fun h =>
    h.severity == "error" && (stdin || !updateAll || h.replacement.isNone))).length) 0 else 0
  let code : UInt32 := if errors > 0 || (!scan && files.isEmpty) then 1 else 0
  let mut r : Reply := {code := code, err := scanError errors (onFlag o "tty")}
  if o.has "json" then return {r with out := Ag.RenderJson.json o files}
  if scan && o.get "format" == "sarif" then return {r with out := Ag.RenderJson.sarif o files}
  let mut count := 0
  let mut writes := []
  let terminalQuery := onFlag o "tty" && showColor o && !o.has "colorfgbg" && !o.has "files-with-matches" &&
    !(scan && o.get "format" == "github")
  let mut out := if terminalQuery then "\x1b]11;?\x07\x1b[5n" else ""
  for f in files do
    let path := displayPath o f.doc
    let s := source f.doc.src
    if scan && o.get "format" == "github" then
      out := out ++ String.join (f.hits.map (Ag.RenderDiag.github path s))
    else if o.has "files-with-matches" then
      let n := if scan then (byRule f.hits).length else 1
      for _ in [:n] do out := out ++ heading (showColor o) path
    else if updateAll then
      let batches := if scan && stdin then byRule f.hits else [f.hits]
      for hs in batches do
        let (v,n) := edits s hs
        if n > 0 then
          count := count+n
          if stdin then out := out ++ v ++ "\n" else writes := (f.doc.path,v) :: writes
    else if scan then
      for hs in byRule f.hits do
        let diffHs := hs.filter (fun h => h.replacement.isSome)
        for h in hs do
          if h.replacement.isNone then out := out ++ Ag.RenderDiag.diag o path s h
        for h in nonOverlapping diffHs do
          out := out ++ Ag.RenderDiag.fixDiag o path f.doc.src s h
    else if f.hits.any (fun h => h.replacement.isSome) then
      out := out ++ heading (showColor o) path ++ Ag.RenderDiff.diff o f.doc.src (edits s f.hits).1
    else out := out ++ linesOutput o f
  r := {r with out := out, writes := writes.reverse, err := applied count ++ r.err}
  return r

end Ag.Render
