import Tparse.Types
import Tparse.Cells
namespace Tparse.Tables

open Tparse.Types Tparse.Cells

private abbrev Row := List String

private def rawLines (s : String) : List String :=
  (s.replace "\r\n" "\n").splitOn "\n"

private def fieldWidth (s : String) : Nat :=
  (rawLines s).foldl (fun w l => max w (cellWidth l)) 0

private def pad (w : Nat) (left : Bool) (s : String) : String :=
  let extra := w - cellWidth s
  let before := if left then 0 else extra / 2
  repeatStr " " before ++ s ++ repeatStr " " (extra - before)

-- The formatter sizes a row using tabs as separators, then expands each
-- tab to four spaces for display. Thus expanded content can run out of row
-- height even when the column width was determined by this very string.
private def wrapWords (w : Nat) (s : String) : List String := Id.run do
  let mut lines : Array String := #[]
  let mut acc := ""
  let mut used := 0
  let mut spaces := 0
  for word in s.splitOn " " do
    if !word.isEmpty then
      let len := cellWidth word
      if used + spaces + len > w && (used > 0 || spaces > 0) then
        lines := lines.push acc
        acc := word
        used := len
      else
        acc := acc ++ repeatStr " " spaces ++ word
        used := used + spaces + len
      spaces := 0
    spaces := spaces + 1
  return (lines.push acc).toList

private structure Column where
  width : Nat
  leftAlign : Bool
  height : Nat
  lines : Array String

private def column (w : Nat) (left : Bool) (s : String) : Column :=
  let ls := rawLines s
  if s.contains '\t' then
    let wrapped (replacement : String) := ls.flatMap fun l =>
      if l.contains '\t' then wrapWords w (l.replace "\t" replacement) else [l]
    ⟨w, left, (wrapped " ").length, (wrapped "    ").toArray⟩
  else ⟨w, left, ls.length, ls.toArray⟩

-- Tabs occupy four spaces after the grid measures the original cell.
-- Height is apportioned using the full column, then its padded contents
-- are word-wrapped within the narrower interior.
private def wrapFieldLine (w : Nat) (raw : String) : List String := Id.run do
  if !raw.contains '\t' then return [raw]
  let s := raw.replace "\t" "    "
  if cellWidth s ≤ w then return [s]
  let mut past : List String := []
  let mut line := ""
  let mut width := 0
  let mut gap := 0
  let mut first := true
  for word in s.splitOn " " do
    if !first then gap := gap + 1
    first := false
    if !word.isEmpty then
      let n := cellWidth word
      if width + gap + n > w && (width > 0 || gap > 0) then
        past := line :: past
        line := word
        width := n
      else
        line := line ++ repeatStr " " gap ++ word
        width := width + gap + n
      gap := 0
  if width + gap ≤ w then line := line ++ repeatStr " " gap
  return (line :: past).reverse

private def rowText (sep : String) (ws : List Nat) (left : List Bool) (row : Row) : String :=
  let cols := ws.zipIdx.map fun (w,i) =>
    let lines := rawLines (row[i]?.getD "")
    let height := lines.foldl (fun n x => n + (wrapFieldLine (w+2) x).length) 0
    (w, left[i]?.getD false, height, (lines.flatMap (wrapFieldLine w)).toArray)
  let height := cols.foldl (fun h c => max h c.2.2.1) 1
  String.join <| (List.range height).map fun j =>
    let fields := cols.map fun (w,align,_,ls) =>
      " " ++ pad w align (ls[j]?.getD "") ++ " "
    sep ++ String.intercalate sep fields ++ sep ++ "\n"

private def rule (start bar join finish : String) (ws : List Nat) : String :=
  start ++ String.intercalate join (ws.map fun w => repeatStr bar (w+2)) ++ finish ++ "\n"

-- All three formats use the same measured columns and alignment policy.
private def grid (fmt : String) (hdr : Row) (left : List Bool) (rows : List Row) : String :=
  let ws := rows.foldl (fun widths row =>
      widths.zipIdx.map fun (w,i) => max w (fieldWidth (row[i]?.getD ""))) (hdr.map fieldWidth)
  let basic := fmt == "basic"
  let md := fmt == "markdown"
  let sep := if basic then "│" else if md then "|" else " "
  let top := if basic then rule "╭" "─" "┬" "╮" ws else ""
  let middle := if basic then rule "├" "─" "┼" "┤" ws else rule sep (if md then "-" else " ") sep sep ws
  let bot := if basic then rule "╰" "─" "┴" "╯" ws else ""
  top ++ rowText sep ws [] hdr ++ middle ++ String.join (rows.map (rowText sep ws left)) ++ bot
-- The model keeps the result package distinct from the input map key.
-- In particular an incomplete result really does display an empty name.
private def resultName (p : Package) : String :=
  if (!p.noTest.isEmpty || p.action == "panic") && p.name.isEmpty then p.key else p.name

-- Coverage from go test is decimal percentage text. Compare tenths in the
-- ordinary one-decimal case while retaining exactness for other precisions.
private def ratio (cov : String) : Nat × Nat :=
  let t := (cov.dropSuffix "%").toString
  match t.splitOn "." with
  | [a, b] => let d := 10 ^ b.length
              (a.toNat?.getD 0 * d + b.toNat?.getD 0, d)
  | [a] => (a.toNat?.getD 0, 1)
  | _ => (0, 1)

private def ordered (o : Options) (pkgs : List Package) : List Package :=
  pkgs.mergeSort fun a b =>
    if o.sort == "elapsed" then a.elapsed ≥ b.elapsed
    else if o.sort == "cover" then
      let (an, ad) := ratio a.coverage
      let (bn, bd) := ratio b.coverage
      an * bd ≥ bn * ad
    else resultName a ≤ resultName b

private def ansi (code s : String) : String :=
  "\x1b[" ++ code ++ "m" ++ s ++ "\x1b[0m"

private def status (o : Options) (act : String) : String :=
  let label := act.toUpper
  let deco := match act with
    | "pass" => some ("92", "🟢")
    | "skip" | "notest" => some ("93", "🟡")
    | "fail" | "panic" => some ("91", "🔴")
    | _ => none
  if o.nocolor then label else
    match deco with
    | none => label
    | some (col, dot) =>
      if o.format == "markdown" then dot ++ " " ++ label else ansi col label

private def coverText (o : Options) (act cov delta : String) : String :=
  if cov.isEmpty then "--" else
    let (n,d) := ratio cov
    let pct := match (cov.dropSuffix "%").toString.splitOn "." with
      | [a,b] => toString (a.toNat?.getD 0) ++ "." ++ b ++ "%"
      | _ => cov
    let pct := pct ++ delta
    if act != "pass" || n == 0 || o.nocolor || o.format == "markdown" then pct
    else ansi (if n ≥ 80*d then "92" else if n > 50*d then "93" else "91") pct

private def sharedHeads : List String → List String → List String
  | a :: xs, b :: ys => if a == b then a :: sharedHeads xs ys else []
  | _, _ => []

private def commonDir (pkgs : List Package) : String :=
  match pkgs with
  | a :: b :: rest =>
    let dirs (p : Package) := ((resultName p).splitOn "/").dropLast
    let xs := rest.foldl (fun d p => sharedHeads d (dirs p)) (sharedHeads (dirs a) (dirs b))
    if xs.isEmpty then "" else String.intercalate "/" xs ++ "/"
  | _ => ""

private def versionTail : List Char → Bool
  | c :: cs => (c == 'v' && cs.head?.any Char.isDigit) || versionTail cs
  | [] => false

private def shortLeaf (s : String) : String :=
  match (s.splitOn "/").reverse with
  | leaf :: dirs =>
    if !versionTail leaf.toList then leaf else
      let root := s.startsWith "/"
      let parents := dirs.reverse.foldl (fun (st : List String) t =>
        if t == "" || t == "." then st
        else if t == ".." then
          match st with
          | h :: xs => if h == ".." then t :: st else xs
          | [] => if root then [] else [t]
        else t :: st) []
      let d := parents.head?.getD ""
      if d.isEmpty then leaf else d ++ "/" ++ leaf
  | _ => s

private def displayName (o : Options) (common s : String) : String :=
  let t := (s.dropPrefix o.trimpath).toString
  if !o.smallscreen then t else
    if common.isEmpty then shortLeaf t
    else (((t.dropPrefix common).toString).dropPrefix "/").toString

-- Reserve two columns for the continuation marker, preserving Unicode scalars.
private def narrowComponent (limit : Nat) (s : String) : String := Id.run do
  if s.utf8ByteSize ≤ limit then return s
  let mut res := ""
  let mut doneBytes := 0
  let mut current := 0
  for c in s.toList do
    if s.utf8ByteSize - doneBytes > limit && current + c.utf8Size > limit - 2 then
      res := res ++ " …\n  "
      doneBytes := doneBytes + current
      current := 0
    res := res.push c
    current := current + c.utf8Size
  return res

private def splitParts (limit : Nat) (s : String) : String :=
  if s.utf8ByteSize > limit then
    match s.splitOn "/" with
    | top :: subs => top ++ String.join (subs.map fun t => "\n /" ++ narrowComponent limit t)
    | [] => s
  else s

-- A long list of tied durations has an observable order even though the
-- comparison itself only uses elapsed time. Match the pivot/partition order
-- of the reference; insertion sort alone would preserve different ties.
private abbrev Tests := Array TestResult

private def precedes (xs : Tests) (i j : Nat) : Bool :=
  (xs[i]?.getD {}).elapsed > (xs[j]?.getD {}).elapsed

private def shiftLeft (xs : Tests) (lo : Nat) : Nat → Tests
  | 0 => xs
  | j+1 =>
    if lo ≤ j && precedes xs (j+1) j then shiftLeft (xs.swapIfInBounds (j+1) j) lo j else xs

private def insertRange (xs : Tests) (lo hi : Nat) : Tests := Id.run do
  let mut ys := xs
  for i in [lo+1:hi] do ys := shiftLeft ys lo i
  return ys

private def orderTwo (xs : Tests) (i j : Nat) : Nat × Nat × Nat :=
  if precedes xs j i then (j,i,1) else (i,j,0)

private def middleOf (xs : Tests) (i j k : Nat) : Nat × Nat :=
  let (l, h, u) := orderTwo xs i j
  let (v, _, w) := orderTwo xs h k
  let (_, m, z) := orderTwo xs l v
  (m, u+w+z)

private def pivotOf (xs : Tests) (a n : Nat) : Nat × Nat :=
  let q := n / 4
  let pick (p : Nat) := if n < 50 then (p,0) else middleOf xs (p-1) p (p+1)
  let (i,s) := pick (a+q)
  let (j,t) := pick (a+2*q)
  let (k,u) := pick (a+3*q)
  let (m,w) := middleOf xs i j k
  (m,s+t+u+w)

private def reverseSpan (xs : Tests) (a b : Nat) : Tests := Id.run do
  let mut ys := xs
  for k in [: (b-a)/2] do ys := ys.swapIfInBounds (a+k) (b-1-k)
  return ys

private def scatter (xs : Tests) (a n : Nat) : Tests := Id.run do
  let mut ys := xs
  let mut x := n.toUInt64
  let m := 2 ^ (n.log2+1)
  for j in [:3] do
    x := x ^^^ (x <<< 13)
    x := x ^^^ (x >>> 17)
    x := x ^^^ (x <<< 5)
    let k := x.toNat % m
    ys := ys.swapIfInBounds (a + 2*(n/4) - 1 + j) (a + (if k ≥ n then k-n else k))
  return ys

private def firstInversion (xs : Tests) (i : Nat) : Nat → Nat
  | 0 => i
  | k+1 => if precedes xs i (i-1) then i else firstInversion xs (i+1) k

private def shiftRight (xs : Tests) (i : Nat) : Nat → Tests
  | 0 => xs
  | k+1 =>
    if precedes xs i (i-1) then shiftRight (xs.swapIfInBounds i (i-1)) (i+1) k else xs

private def closeToSorted (xs : Tests) (a b : Nat) : Tests × Bool := Id.run do
  let mut ys := xs
  let mut i := a+1
  for _ in [:5] do
    i := firstInversion ys i (b-i)
    if i == b then return (ys,true)
    if b-a < 50 then return (ys,false)
    ys := ys.swapIfInBounds i (i-1)
    ys := shiftLeft ys a (i-1)
    ys := shiftRight ys (i+1) (b-(i+1))
  return (ys,false)

-- Each comparison pass moves at least one of the two cursors inward.
private def cutRange (xs : Tests) (lo hi pivot : Nat) (eqPart : Bool) : Tests × Nat × Bool :=
  let rec scan (ys : Tests) (l r : Nat) (clean : Bool) : Nat → Tests × Nat × Bool
    | 0 => if eqPart then (ys,l,clean) else (ys.swapIfInBounds lo r,r,clean)
    | fuel+1 =>
      if l > r then
        if eqPart then (ys,l,clean) else (ys.swapIfInBounds lo r,r,clean)
      else if (if eqPart then !(precedes ys lo l) else precedes ys l lo) then
        scan ys (l+1) r clean fuel
      else if (if eqPart then precedes ys lo r else !(precedes ys r lo)) then
        scan ys l (r-1) clean fuel
      else scan (ys.swapIfInBounds l r) (l+1) (r-1) false fuel
  scan (xs.swapIfInBounds lo pivot) (lo+1) (hi-1) true (hi-lo)

private def sift (xs : Tests) (off root hi : Nat) : Nat → Tests
  | 0 => xs
  | depth+1 =>
    let l := 2*root+1
    if l ≥ hi then xs else
      let c := if l+1 < hi && precedes xs (off+l) (off+l+1) then l+1 else l
      if precedes xs (off+root) (off+c) then
        sift (xs.swapIfInBounds (off+root) (off+c)) off c hi depth
      else xs

private def heapRange (xs : Tests) (lo hi : Nat) : Tests := Id.run do
  let n := hi-lo
  let h := n.log2+1
  let mut ys := xs
  for i in [:n/2] do ys := sift ys lo (n/2-1-i) n h
  for j in [:n] do
    let i := n-1-j
    ys := sift (ys.swapIfInBounds lo (lo+i)) lo 0 i h
  return ys

-- The recursion bound here is just the initial interval length plus one:
-- every recursive branch strictly excludes a pivot (or its whole equal run).
private def orderRange (xs : Tests) (a b quota : Nat) (balanced partitioned : Bool) : Nat → Tests
  | 0 => heapRange xs a b
  | fuel+1 => Id.run do
    let n := b-a
    if n ≤ 12 then return insertRange xs a b
    if quota == 0 then return heapRange xs a b
    let mut ys := if balanced then xs else scatter xs a n
    let limit := if balanced then quota else quota-1
    let (k, exchanges) := pivotOf ys a n
    let mut p := k
    if exchanges == 12 then
      ys := reverseSpan ys a b
      p := b-1-(p-a)
    if balanced && partitioned && (exchanges == 0 || exchanges == 12) then
      let (zs, done_) := closeToSorted ys a b
      if done_ then return zs
      ys := zs
    if a > 0 && !(precedes ys (a-1) p) then
      let (zs,i,_) := cutRange ys a b p true
      return orderRange zs i b limit balanced partitioned fuel
    let (zs,i,orderedPart) := cutRange ys a b p false
    let left := i-a
    let right := b-i
    if left < right then
      let us := orderRange zs a i limit true true fuel
      return orderRange us (i+1) b limit (left ≥ n/8) orderedPart fuel
    else
      let us := orderRange zs (i+1) b limit true true fuel
      return orderRange us a i limit (right ≥ n/8) orderedPart fuel

private def slowestFirst (ts : List TestResult) : List TestResult :=
  let xs := ts.toArray
  (orderRange xs 0 xs.size (xs.size.log2+1) true true (xs.size+1)).toList

private def selected (o : Options) (p : Package) : List TestResult :=
  let passes := if o.all || o.pass then
      let candidates := slowestFirst (p.tests.filter fun t => t.action == "pass")
      if o.slow > 0 then candidates.take o.slow.toNat else candidates
    else []
  let skips := if o.all || o.skip then p.tests.filter fun t => t.action == "skip" else []
  let fails := p.tests.filter fun t => t.action != "pass" && t.action != "skip"
  passes ++ skips ++ fails

private def testRows (o : Options) (common : String) (p : Package) : List Row :=
  (selected o p).map fun t =>
    let act := if t.action == "pass" || t.action == "skip" then t.action else "fail"
    let r := [status o act, fixed t.elapsed 2, if o.smallscreen then splitParts 32 t.name else t.name]
    if o.format == "markdown" then r else
      let nm := displayName o common t.pkg
      r ++ [if o.smallscreen && !common.isEmpty then splitParts 16 nm else nm]

private def markdownTests (o : Options) (common : String) (p : Package) : String :=
  if !p.noTest.isEmpty || p.action == "panic" then "" else
    let rs := testRows o common p
    if rs.isEmpty then "\n" else
      let counts := "Tests: ✓ " ++ toString p.passCount ++ " passed | " ++ toString p.skipCount
        ++ " skipped | " ++ toString p.failCount ++ " failed\n"
      let note := if 0 < o.slow && o.slow.toNat < p.passCount then
          "↓ Slowest " ++ toString o.slow ++ " passed tests shown (of " ++ toString p.passCount ++ ")\n"
        else ""
      "## 📦 Package **\x60" ++ p.name ++ "\x60**\n\n" ++ counts ++ note ++
        "\n<details>\n\n<summary>Click for test summary</summary>\n\n" ++
        grid o.format ["Status","Elapsed","Test"] [false,false,true] rs ++ "</details>\n\n\n"

-- Blank rows separate packages, not just visible results. A hidden NOTEST
-- package adds no rows, but an earlier package may still end with a spacer.
private def textTests (o : Options) (common : String) (ps : List Package) : String :=
  let per : List Package → List Row :=
    let rec collect : List Package → List Row
      | [] => []
      | p :: rest =>
        if !p.noTest.isEmpty || p.action == "panic" then collect rest
        else testRows o common p ++ (if rest.isEmpty then [] else [[]]) ++ collect rest
    collect
  let rs := per ps
  if rs.isEmpty then "" else
    grid o.format ["Status","Elapsed","Test","Package"] [false,false,true,true] rs

/-- Render the optional listing before failure diagnostics. -/
def testTables (o : Options) (pkgs : List Package) : String :=
  if !(o.all || o.pass || o.skip) then "" else
    let common := if o.smallscreen then commonDir pkgs else ""
    let ps := ordered o pkgs
    if o.format == "markdown" then String.join (ps.map (markdownTests o common))
    else textTests o common ps

private def summaryRow (o : Options) (common : String) (p : Package) : Row :=
  let t := if p.cached then "(cached)" else fixed p.elapsed 2 ++ "s"
  let name := displayName o common (resultName p)
  if p.action == "panic" then
    [status o "panic", t, name, "--", "--", "--", "--"]
  else if !p.buildProblem.isEmpty then
    [status o "fail", t, name ++ "\n" ++ p.buildProblem, "--", "--", "--", "--"]
  else if p.noTest.isEmpty then
    [status o p.action, t, name, coverText o p.action p.coverage p.compareDelta,
      toString p.passCount, toString p.failCount, toString p.skipCount]
  else
    [status o "notest", t, name ++ "\n" ++ p.noTest, "--", "--", "--", "--"]

/-- Render reported packages; an explicit no-test row can be hidden without
removing the header, but a zero-coverage package with no results is absent. -/
def summaryTable (o : Options) (pkgs : List Package) : String :=
  let kept := pkgs.filter fun p =>
    !p.buildProblem.isEmpty || p.action == "panic" || !p.noTest.isEmpty || p.coverage != "0.0%" || !p.tests.isEmpty
  if kept.isEmpty then "" else
    let common := if o.smallscreen then commonDir pkgs else ""
    let (special, rest) := (ordered o kept).partition fun p => !p.buildProblem.isEmpty || p.action == "panic"
    let (regular, emptyPkgs) := rest.partition fun p => p.noTest.isEmpty
    let visible := special ++ regular ++ (if o.notests || rest.length == 1 then emptyPkgs else [])
    grid o.format ["Status","Elapsed","Package","Cover","Pass","Fail","Skip"]
      [false,false,true,false,false,false,false] (visible.map (summaryRow o common))

end Tparse.Tables
