import Rg.Types
import Rg.RenderLines
import Rg.RenderFmt
import LojitaCtx.Posix.Types
namespace Rg.Render
open LojitaCtx.Posix Rg.Types Rg.RenderLines Rg.RenderFmt

inductive Mode where
  | standard | lines | occurrences | withMatch | withoutMatch
  deriving BEq, Inhabited

def modeOf (o : Opts) : Mode :=
  match o.last ["count","count-matches","files-with-matches","files-without-match"] with
  | "count" => if o.on "only-matching" then .occurrences else .lines
  | "count-matches" => .occurrences
  | "files-with-matches" => .withMatch
  | "files-without-match" => .withoutMatch
  | _ => .standard

def ctxSize (o : Opts) (key : String) : Nat :=
  o.num key (o.num "context")

structure Policy where
  invert : Bool
  limit : Option Nat
  before : Nat
  afterN : Nat
  pass : Bool
  stopNonmatch : Bool
  keepParts : Bool
  contexts : Bool
  deriving Inhabited

def policyOf (o : Opts) (standard short : Bool) : Policy :=
  let pass := o.last ["passthru","no-passthru","after-context","before-context","context"] == "passthru"
  let before := if pass || !standard then 0 else ctxSize o "before-context"
  let afterN := if pass || !standard then 0 else ctxSize o "after-context"
  let lim := o.num? "max-count"
  { invert := o.on "invert-match"
    limit := if short then some (min 1 (lim.getD 1)) else lim
    before := before
    afterN := afterN
    pass := pass
    stopNonmatch := o.on "stop-on-nonmatch"
    keepParts := standard
    contexts := standard && (pass || before > 0 || afterN > 0) }

inductive Part where
  | selected (bk : Block)
  | contextLine (l : Line) (hits : List Hit)
  deriving Inhabited

structure Plan where
  parts : List Part := []
  ranges : List (Nat × Nat) := []
  numHits : Nat := 0
  numLines : Nat := 0
  lastNum : Nat := 0
  bytesSeen : Nat := 0
  deriving Inhabited

def addRange (lo hi : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(lo,hi)]
  | (x,y) :: ws =>
    if lo ≤ y+1 then (x,max y hi) :: ws else (lo,hi) :: (x,y) :: ws

def addSelected (p : Policy) (s : Plan) (bk : Block) : Plan :=
  let l := bk.lines.headD default
  let r := bk.lines.getLastD default
  let n := bk.lines.length
  let bk := {bk with hits := bk.hits.filter (fun h => h.start < r.stop)}
  { parts := if p.keepParts then .selected bk :: s.parts else s.parts
    ranges := if p.contexts && !p.pass then addRange (l.num-p.before) (r.num+p.afterN) s.ranges else s.ranges
    numHits := s.numHits + (if p.invert then n else bk.hits.length)
    numLines := s.numLines + n
    lastNum := r.num
    bytesSeen := r.stop }

def addContext (p : Policy) (s : Plan) (ls : List Line) (hs : List Hit := []) : Plan :=
  let ps := if p.contexts then ls.foldl (fun a l => .contextLine l (hs.filter (fun h => h.start >= l.lo && h.start < l.stop)) :: a) s.parts else s.parts
  {s with parts := ps, bytesSeen := (ls.getLast?.map (·.stop)).getD s.bytesSeen}

-- ready is identity for already located multiline blocks. Otherwise it runs
-- the line finder on demand: -m, quiet and file-list modes need not search
-- every later line just to produce the trailing context.
def collect (p : Policy) (ready : Block → Block) : List Block → Plan → Plan
  | [], s => s
  | bk :: rest, s =>
    if p.limit.any (s.numLines ≥ ·) then
      if s.numLines == 0 || p.afterN == 0 then s
      else
        let lastCtx := s.lastNum + p.afterN
        let extra := bk.lines.takeWhile (fun l => l.num ≤ lastCtx)
        let cur := ready bk
        let s' := if !extra.isEmpty && cur.hits.isEmpty == p.invert then
          let s1 := addSelected p s {cur with lines := extra, hits := cur.hits.filter (fun h => h.start < extra.getLast!.stop)}
          {s1 with lastNum := s.lastNum, ranges := s.ranges}
          else addContext p s extra cur.hits
        if extra.isEmpty || (bk.lines.getLastD default).num ≥ lastCtx then s'
        else collect p ready rest s'
    else
      let cur := ready bk
      if cur.hits.isEmpty == p.invert then collect p ready rest (addSelected p s cur)
      else if p.stopNonmatch && s.numLines > 0 then {s with bytesSeen := (cur.lines.headD default).stop}
      else collect p ready rest (addContext p s cur.lines cur.hits)

def gather (f : Format) (p : Policy) (multi : Bool) (buf : ByteArray) (data : Bytes)
    (finder : Finder) : Plan :=
  let ls := linesOf data f.nul f.crlf
  if multi then collect p id (groupMulti ls (finder data)) {}
  else
    let bs := ls.map (fun l => (⟨[l],[]⟩ : Block))
    collect p (fun x => searchLine buf finder (x.lines.headD default)) bs {}

def pendingAt (hs : List Hit) (lo : Nat) : List Hit :=
  hs.dropWhile (fun h => h.start < lo && h.stop ≤ lo)

def lineCol (hs : List Hit) (l : Line) : Nat :=
  match hs with
  | h :: _ => if h.start ≤ l.hi then h.start - l.lo + 1 else 1
  | [] => 1

-- Associate output rows to source lines, including the continuation of a
-- multiline hit. Keep synthetic offsets only for extra replacement rows.
def richRows (f : Format) (perHit : Bool) :
    List DecorLine → List Line → List Hit → Nat → Nat → List Bytes → List Bytes
  | [], _, _, _, _, chunks => chunks
  | row :: rows, ls, hits, n, fallback, chunks =>
    let l := ls.headD ⟨n, fallback, fallback, fallback⟩
    let hs := pendingAt hits l.lo
    let col := if f.column || !f.linkFmt.isEmpty then some (lineCol hs l) else none
    let off := if perHit || f.vim then max l.lo ((hs.head?.map (·.start)).getD l.lo) else l.lo
    let line := printLine f true n col off row
    let blankInside := f.only && perHit && row.ps.all (fun x => x.data.isEmpty) && hs.head?.any (fun h => h.start < h.stop) && f.repl.isNone
    richRows f perHit rows (ls.drop 1) hs (n+1)
      (l.lo + row.ps.foldl (fun a frag => a + frag.data.length) row.term.length) (if blankInside then chunks else line :: chunks)

def plainBlock (f : Format) (buf : ByteArray) :
    List Line → List Hit → List Bytes → List Bytes
  | [], _, chunks => chunks
  | l :: ls, hits, chunks =>
    let hs := pendingAt hits l.lo
    let col := if f.column || !f.linkFmt.isEmpty then some (lineCol hs l) else none
    plainBlock f buf ls hs (printLine f true l.num col l.lo (original f buf l) :: chunks)

def onlyRows (f : Format) (buf : ByteArray) (h : Hit) : List DecorLine :=
  let text := material f buf h h.start h.stop
  cutRows f [⟨text,true⟩] f.eol false

def onePerHit (f : Format) (buf : ByteArray) :
    List Hit → List Line → List Bytes → List Bytes
  | [], _, chunks => chunks
  | h :: hs, ls, chunks =>
    let lines := ls.dropWhile (fun l => l.stop ≤ h.start && l.hi < l.stop)
    let l := lines.headD default
    let rows := if f.only then onlyRows f buf h else
      let t := originTerm buf l
      let ps := fragments f buf l.lo l.hi [h]
      (cutRows f ps t true).take 1
    let rows := if f.vim then rows.take 1 else rows
    let acc := richRows f f.only rows lines [h] l.num l.lo chunks
    onePerHit f buf hs lines acc

private def flatPerHit (f : Format) (buf : ByteArray) (l : Line) (hs : List Hit) (acc : List Bytes) : List Bytes := Id.run do
  let all := if f.only then [] else fragments f buf l.lo l.hi hs
  let t := originTerm buf l
  let term := if t.isEmpty then f.eol else t
  let mut out := acc
  let mut source := l.lo
  let mut dest := l.lo
  let mut idx := 0
  for h in hs do
    let pos := dest + (h.start-source)
    let rep := material f buf h h.start h.stop
    let col := if f.column || !f.linkFmt.isEmpty then some (pos-l.lo+1) else none
    let fmt := if f.only then f else {f with focus := some idx}
    let row := if f.only then (⟨[⟨rep,true⟩],f.eol,f.eol.length⟩ : DecorLine) else ⟨all,term,t.length⟩
    out := printLine fmt true l.num col pos row :: out
    source := h.stop
    dest := pos + rep.length
    idx := idx + 1
  return out

def matchBlock (f : Format) (buf : ByteArray) (bk : Block) (chunks : List Bytes) : List Bytes :=
  if bk.hits.isEmpty then
    bk.lines.foldl (fun a l => printLine f true l.num none l.lo (original f buf l) :: a) chunks
  else if f.only || f.vim then
    match bk.lines with
    | [l] =>
      if (f.repl.isNone || !(bk.hits.any fun h => (material f buf h h.start h.stop).contains (recordSep f.nul))) &&
          bk.hits.all (fun h => h.stop ≤ l.hi) then
        flatPerHit f buf l bk.hits chunks
      else onePerHit f buf bk.hits bk.lines chunks
    | _ => onePerHit f buf bk.hits bk.lines chunks
  else if f.repl.isNone && f.matchInk.isEmpty && (f.maxCol == 0 || !f.tracksHits) then
    plainBlock f buf bk.lines bk.hits chunks
  else
    let l := bk.lines.headD default
    let r := bk.lines.getLastD default
    let ps := fragments f buf l.lo r.hi bk.hits
    let rows := cutRows f ps (originTerm buf r) true
    richRows f false rows bk.lines bk.hits l.num l.lo chunks

def startGroup (f : Format) (groups : Bool) (num : Nat) (prev : Option Nat)
    (chunks : List Bytes) : List Bytes :=
  match prev with
  | none => if f.headings then (labelOf f ++ pathEnd f f.eol) :: chunks else chunks
  | some n =>
    if groups && n+1 < num then
      match f.groupSep with
      | none => chunks
      | some sep => (sep ++ f.eol) :: chunks
    else chunks

def writeParts (p : Policy) (f : Format) (buf : ByteArray) :
    List Part → List (Nat × Nat) → Option Nat → List Bytes → List Bytes
  | [], _, _, acc => acc
  | .selected bk :: ps, ws, prev, acc =>
      let start := (bk.lines.headD default).num
      let acc := startGroup f (p.contexts && !p.pass) start prev acc
      writeParts p f buf ps ws (some (bk.lines.getLastD default).num) (matchBlock f buf bk acc)
  | .contextLine l hs :: ps, ws, prev, acc =>
    let ranges := ws.dropWhile (fun w => w.2 < l.num)
    if p.pass || ranges.head?.any (fun w => w.1 ≤ l.num) then
      let acc := startGroup f (!p.pass) l.num prev acc
      let cf := {f with matSep := f.ctxSep, ctxRow := true}
      writeParts p f buf ps ranges (some l.num) (matchBlock cf buf ⟨[l],hs⟩ acc)
    else writeParts p f buf ps ranges prev acc

def zeroAt : Bytes → Nat → Option Nat
  | [], _ => none
  | x :: xs, pos => if x == 0 then some pos else zeroAt xs (pos+1)

def binaryMsg (f : Format) (off : Nat) (stopped : Bool := false) : Bytes :=
  let label := if f.showPath then labelOf f ++ [58, 32] else []
  let kind := if stopped then "WARNING: stopped searching binary file after match" else "binary file matches"
  label ++ b (kind ++ " (found \"\\0\" byte around offset " ++ toString off ++ ")\n")

def summary (f : Format) (n : Nat) : Bytes :=
  (if f.showPath then labelOf f ++ pathEnd f f.matSep else []) ++ b (toString n) ++ f.eol

private def searchCore (o : Opts) (findHits : Finder) (path : String) (showPath direct : Bool)
    (data : Bytes) (z : Option Nat) : FileResult := Id.run do
  let f := mkFormat o path showPath
  let mode := modeOf o
  let quiet := o.on "quiet"
  let action := o.last ["text","no-text","binary","no-binary"]
  let binary := direct || action == "binary"
  let skip := z.isSome && !binary
  let standard := !quiet && mode == .standard && z.isNone
  let short := (z.isSome && mode == .standard) || (!o.on "stats" && (quiet || mode == .withMatch || mode == .withoutMatch))
  let p := policyOf o standard short
  let mapped := o.on "mapped"
  let data' := if z.isSome && !skip && !mapped then data.map (fun x => if x == 0 then (10 : UInt8) else x) else data
  let buf := data'.toByteArray
  let plan : Plan := if skip then {bytesSeen := (z.getD 0)} else
    gather f p (o.on "multiline") buf data' findHits
  let anyMatch := plan.numLines > 0
  let yes := if mode == .withoutMatch && !quiet then !anyMatch else anyMatch
  let out := if quiet || skip then [] else
    match mode with
    | .lines | .occurrences =>
      let n := if mode == .lines then plan.numLines else plan.numHits
      if yes || o.on "include-zero" then summary f n else []
    | .withMatch | .withoutMatch =>
      if yes then labelOf f ++ pathEnd f f.eol else []
    | .standard =>
      match z with
      | some off => if anyMatch then binaryMsg f off else []
      | none => (writeParts p f buf plan.parts.reverse plan.ranges.reverse none []).reverse.flatten
  let capped := o.on "stats" && p.limit.any (plan.numLines >= ·) &&
    (p.afterN == 0 || ((linesOf data' f.nul f.crlf).getLastD default).num >= plan.lastNum + p.afterN)
  let searched := if mapped then min (z.getD plan.bytesSeen) plan.bytesSeen else if capped && !o.on "multiline" then
    let history := if plan.parts.any (fun | .selected bk => (bk.lines.headD default).stop <= 3 | _ => false) then 0 else max p.before p.afterN
    committed data' (recordSep f.nul) plan.bytesSeen history
    else if z.isSome && mode == .standard && anyMatch then 0 else plan.bytesSeen
  return {
    out := out
    selected := yes
    matchCount := if p.invert then 0 else plan.numHits
    matchedLines := plan.numLines
    bytesSearched := searched
  }

-- Generic readers check an entire input block before yielding its complete lines.
-- Mapped readers sniff their first block, then inspect the slices visited by the
-- matcher. A late marker must not retroactively suppress output already written.
private def complete (data : Bytes) (lim : Nat) : Nat := scan data lim 0 0
where
  scan : Bytes → Nat → Nat → Nat → Nat
    | _, 0, _, last => last
    | [], _, _, last => last
    | x :: xs, n+1, pos, last => scan xs n (pos+1) (if x == 10 then pos+1 else last)

private def mappedMark (o : Opts) (finder : Finder) (data : Bytes) (off : Nat) : Option (Nat × Nat) :=
  let buf := data.toByteArray
  (linesOf data false (o.on "crlf")).findSome? fun l =>
    if l.stop <= off then none else
      let recBytes := slice buf l.lo l.hi
      match zeroAt recBytes l.lo with
      | some pos => if (finder recBytes).isEmpty == o.on "invert-match" then some (l.lo,pos) else none
      | none => none

def search (o : Opts) (findHits : Finder) (path : String) (showPath direct : Bool)
    (data : Bytes) : FileResult := Id.run do
  let go := searchCore o findHits path showPath direct
  let f := mkFormat o path showPath
  let action := o.last ["text","no-text","binary","no-binary"]
  if f.nul || action == "text" then return go data none
  let some zero := zeroAt data 0 | return go data none
  let prior := if zero < 65536 then (if zero < 3 || o.on "mapped" then 0 else 3) else (zero / 65536)*65536
  if prior == 0 then return go data (some zero)
  let some (cut, off) := if o.on "mapped" then mappedMark o findHits data zero else
      some (complete data prior,zero) | return go data none
  if cut == 0 then return go data (some off)
  let early := go (data.take cut) none
  let mode := modeOf o
  let short := !o.on "stats" && (o.on "quiet" || mode == .withMatch)
  if (short && early.matchedLines != 0) || (o.num? "max-count").any (early.matchedLines >= ·) then return early
  let binary := direct || action == "binary"
  if mode != .standard then return go data (some off)
  let late := if binary then go (data.drop cut) (some (off-cut)) else ({} : FileResult)
  let yes := early.selected || late.selected
  let suffix := if yes && !o.on "quiet" then binaryMsg f off (!binary) else []
  return {
    out := early.out ++ suffix, selected := yes,
    matchedLines := early.matchedLines + late.matchedLines, matchCount := early.matchCount + late.matchCount,
    bytesSearched := cut + late.bytesSearched
  }

end Rg.Render
