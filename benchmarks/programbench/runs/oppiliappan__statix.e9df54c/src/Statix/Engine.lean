import Statix.Types
namespace Statix.Engine
open Statix.Types

structure Analyzer where
  parse : String → Node × List Report
  inspect : String → Node → List Node → List Report

mutual
  def visit (a : Analyzer) (s : String) (anc : List Node) : Node → List Report
    | .mk tag sp val kids =>
      let n := Node.mk tag sp val kids
      a.inspect s n anc ++ visitAll a s (n :: anc) kids
  def visitAll (a : Analyzer) (s : String) (anc : List Node) : List Node → List Report
    | [] => []
    | n :: ns => visit a s anc n ++ visitAll a s anc ns
end

def isDisabled (disabled : List String) (r : Report) : Bool :=
  match codeNames.lookup r.code with
  | some name => disabled.contains name
  | none => false

def analyze (a : Analyzer) (s : String) (disabled : List String) : List Report :=
  let (n, es) := a.parse s
  (visit a s [] n).filter (fun r => !(isDisabled disabled r)) ++ es

/-- Some constructors build a fresh syntax fragment rather than reusing an
    existing child node. Recheck those fragments when recovering from broken
    input; invalid generated syntax is a distinct diagnostic failure. -/
private def builtFragments (s : String) (n : Node) (r : Report) : List String := Id.run do
  let some e := r.edits.head? | return []
  match r.code with
  | 1 =>
    let a := n.kid 0
    let isLit := fun (x : Node) => x.tag == "id" && (x.val == "true" || x.val == "false")
    let v := (if isLit a then n.kid 1 else a).txt s
    if e.newText == v then return []
    if e.newText == "!(" ++ v ++ ")" then return ["(" ++ v ++ ")", e.newText]
    return [e.newText]
  | 5 => return [((e.newText.drop 1).dropEnd 6).toString, e.newText]
  | 18 => return [e.newText]
  | 19 =>
    let no := n.kid 2
    let nxt := no.txt s
    let sel := (n.kid 1).txt s ++ " or "
    if e.newText == sel ++ "(" ++ nxt ++ ")" then return ["(" ++ nxt ++ ")", e.newText]
    return [e.newText]
  | _ => return []

mutual
  private def badFragment (a : Analyzer) (s : String) (disabled : List String) (anc : List Node) :
      Node → Option String
    | .mk tag sp val kids =>
      let n := Node.mk tag sp val kids
      let pieces := (a.inspect s n anc).flatMap fun r =>
        if isDisabled disabled r then [] else builtFragments s n r
      match pieces.find? (fun p => !(a.parse p).2.isEmpty) with
      | some piece => some piece
      | none => badInList a s disabled (n :: anc) kids
  private def badInList (a : Analyzer) (s : String) (disabled : List String) (anc : List Node) :
      List Node → Option String
    | [] => none
    | n :: ns =>
      match badFragment a s disabled anc n with
      | some piece => some piece
      | none => badInList a s disabled anc ns
end

def generatedError? (a : Analyzer) (s : String) (disabled : List String) : Option String :=
  let (n, errors) := a.parse s
  if errors.isEmpty then none else badFragment a s disabled [] n

/-- Splice a collection of disjoint replacements against a single immutable
    snapshot. Advance both the character cursor and its unconsumed suffix. -/
def splice (s : String) (eds : List Edit) : String := Id.run do
  let mut suffix := s.toSlice
  let mut cursor := 0
  let mut acc := ""
  for e in eds.mergeSort (fun a b => a.sp.lo <= b.sp.lo) do
    if cursor <= e.sp.lo && e.sp.lo <= e.sp.hi then
      let before := e.sp.lo - cursor
      acc := acc ++ (suffix.take before).toString ++ e.newText
      suffix := suffix.drop (e.sp.hi - cursor)
      cursor := e.sp.hi
  return acc ++ suffix.toString

def pass (a : Analyzer) (disabled : List String) (s : String) : String := Id.run do
  let (n, errors) := a.parse s
  if !errors.isEmpty then return s
  let candidates := (visit a s [] n).flatMap fun r => if isDisabled disabled r then [] else r.edits
  let mut edits := []
  let mut cursor := 0
  -- Schedule by end offset. Earlier-ending suggestions win an overlap; for
  -- equal ends the tree walk's original lint order decides.
  for e in candidates.mergeSort (fun a b => a.sp.hi <= b.sp.hi) do
    if cursor <= e.sp.lo then
      edits := e :: edits
      cursor := e.sp.hi
  if edits.isEmpty then return s
  return splice s edits.reverse

/-- Each pass consumes detected syntax; remember visited snapshots so a cycle
    in suggestions cannot oscillate forever. -/
def iterateFix (a : Analyzer) (disabled : List String) :
    Nat → String → List String → String
  | 0, s, _ => s
  | k+1, s, seen =>
    let fixed := pass a disabled s
    if fixed == s || seen.contains fixed then s else iterateFix a disabled k fixed (s :: seen)

def fixAll (a : Analyzer) (s : String) (disabled : List String) :=
  iterateFix a disabled (2 * s.length + 10) s []

def streamText (raw : String) : String :=
  let s := raw.replace "\r\n" "\n"
  if s.endsWith "\n" then (s.dropEnd 1).toString else s

/-- Editor lines start at 1 and columns count UTF-8 bytes from zero. -/
def byteAtPos (s : String) (line col : Nat) : Option Nat := Id.run do
  let ls := s.splitOn "\n"
  let before := ls.take (line - 1)
  let off := before.foldl (fun k l => k + l.utf8ByteSize + 1) col
  return if off < s.utf8ByteSize then some off else none

def lineCol (pos : String) : Nat × Nat :=
  let parts := pos.splitOn ","
  (((parts[0]?.getD "").toNat?).getD 0, ((parts[1]?.getD "").toNat?).getD 0)

def single (a : Analyzer) (s pos : String) : Except String String := Id.run do
  let (line, col) := lineCol pos
  let some k := byteAtPos s line col | return .error ("single fix error: position out of bounds: line " ++ toString line ++ ", col " ++ toString col ++ "\n")
  let rs := analyze a s []
  for r in rs do
    if !r.edits.isEmpty && r.labels.any (fun e =>
        let start := (s.take e.sp.lo).toString.utf8ByteSize
        let stop := (s.take e.sp.hi).toString.utf8ByteSize
        start <= k && k < stop) then
      return .ok (splice s r.edits)
  return .error "single fix error: nothing to fix\n"

end Statix.Engine





