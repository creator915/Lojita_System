import Rg.Types
import Rg.Width
import Rg.Links
import Rg.RenderLines
import LojitaCtx.Posix.Types
namespace Rg.RenderFmt
open Rg.Types Rg.RenderLines LojitaCtx.Posix

structure Face where
  fg : String := ""
  bg : String := ""
  bold : Bool := false
  dim : Bool := false
  italic : Bool := false
  underline : Bool := false
  intense : Bool := false
  deriving Inhabited

def Face.change (f : Face) : List String → Face
  | ["none"] => {}
  | ["fg", s] => { f with fg := s }
  | ["bg", s] => { f with bg := s }
  | ["style", "bold"] => { f with bold := true }
  | ["style", "nobold"] => { f with bold := false }
  | ["style", "dim"] => { f with dim := true }
  | ["style", "nodim"] => { f with dim := false }
  | ["style", "italic"] => { f with italic := true }
  | ["style", "noitalic"] => { f with italic := false }
  | ["style", "underline"] => { f with underline := true }
  | ["style", "nounderline"] => { f with underline := false }
  | ["style", "intense"] => { f with intense := true }
  | ["style", "nointense"] => { f with intense := false }
  | _ => f

def channelNum (v : String) : Option Nat :=
  if v.startsWith "0x" then
    let ds := (b v).drop 2
    if ds.isEmpty then none else
      ds.foldlM (fun n x => (digit16 x).map (fun d => 16*n+d)) 0
  else v.toNat?

def basicColor : String → Option Nat
  | "black" => some 0 | "red" => some 1 | "green" => some 2
  | "yellow" => some 3 | "blue" => some 4 | "magenta" => some 5
  | "cyan" => some 6 | "white" => some 7 | _ => none

def esc (s : String) : Bytes := [27, 91] ++ b s ++ [109]

def channel (fg intense : Bool) (v : String) : Bytes :=
  match basicColor v with
  | some n =>
    let base := if fg then (if intense then 90 else 30) else (if intense then 100 else 40)
    esc (toString (base+n))
  | none =>
    let prefixCode := if fg then "38" else "48"
    match (v.splitOn ",").mapM channelNum with
    | some [i] => esc (prefixCode ++ ";5;" ++ toString i)
    | some [r,g,bl] =>
      esc (prefixCode ++ ";2;" ++ toString r ++ ";" ++ toString g ++ ";" ++ toString bl)
    | _ => []

def faceSeq (f : Face) : Bytes :=
  let styles := (if f.bold then esc "1" else []) ++ (if f.dim then esc "2" else []) ++
    (if f.italic then esc "3" else []) ++ (if f.underline then esc "4" else [])
  let seq := styles ++ channel true f.intense f.fg ++ channel false f.intense f.bg
  if seq.isEmpty then [] else esc "0" ++ seq

def paint (seq bs : Bytes) : Bytes :=
  if seq.isEmpty || bs.isEmpty then bs else seq ++ bs ++ esc "0"

def inkFor (specs : List (List String)) (tag : String) (base : Face) : Bytes :=
  faceSeq (specs.foldl (fun f spec => match spec with
    | key :: xs => if key == tag then f.change xs else f
    | [] => f) base)

structure Format where
  focus : Option Nat := none
  linkFmt : String
  host : String
  absPath : String
  lineBase : Nat := 0
  byteBase : Nat := 0
  ctxRow : Bool := false
  label : Bytes
  showPath : Bool
  headings : Bool
  nullPath : Bool
  number : Bool
  column : Bool
  byteOffset : Bool
  only : Bool
  vim : Bool
  lineInk : Bytes
  colInk : Bytes
  matchInk : Bytes
  matSep : Bytes
  ctxSep : Bytes
  groupSep : Option Bytes
  nul : Bool
  crlf : Bool
  eol : Bytes
  trim : Bool
  maxCol : Nat
  preview : Bool
  tracksHits : Bool
  repl : Option (List Token)
  deriving Inhabited

def mkFormat (o : Opts) (path : String) (showPath : Bool) : Format := Id.run do
  let useColor := ["always", "ansi"].contains (o.get "color")
  let specs := (o.all "colors").map (fun s => s.splitOn ":")
  let ink := fun tag face =>
    if !useColor then [] else
    let code := inkFor specs tag face
    if tag != "match" && code.isEmpty then esc "0" else code
  let mi := ink "match" { bold := true, fg := "red" }
  let vim := o.on "vimgrep"
  let col := o.on "column" vim
  let only := o.on "only-matching"
  let repl := (o.get? "replace").map template
  let nul := o.on "null-data"
  let crlf := !nul && o.on "crlf"
  let g := o.pick ["no-context-separator","context-separator"]
  let gs := match g with
    | some ("no-context-separator",_) => none
    | some (_,v) => some (separator v)
    | none => some (b "--")
  return {
    linkFmt := if showPath && useColor then o.get "hyperlink-format" else ""
    host := o.get "host-name"
    absPath := o.get "link-absolute"
    lineBase := o.num "line-base"
    byteBase := o.num "offset-base"
    label := paint (ink "path" { fg := "magenta" }) (b path)
    showPath := showPath
    headings := showPath && !vim && o.on "heading"
    nullPath := o.on "null"
    number := o.on "line-number" (vim || col)
    column := col
    byteOffset := o.on "byte-offset"
    only := only
    vim := vim
    lineInk := ink "line" { fg := "green" }
    colInk := ink "column" {}
    matchInk := mi
    matSep := separator (o.get "field-match-separator" ":")
    ctxSep := separator (o.get "field-context-separator" "-")
    groupSep := gs
    nul := nul
    crlf := crlf
    eol := endBytes nul crlf
    trim := o.on "trim"
    maxCol := o.num "max-columns"
    preview := o.on "max-columns-preview"
    tracksHits := !mi.isEmpty || col || only || vim || repl.isSome || o.on "stats"
    repl := repl
  }

def link (f : Format) (n c : Nat) (bs : Bytes) : Bytes :=
  if f.linkFmt.isEmpty || f.absPath.isEmpty || bs.isEmpty then bs else
    Rg.Links.span f.linkFmt f.host f.absPath n c bs
def labelOf (f : Format) := link f 1 1 f.label

def pathEnd (f : Format) (dflt : Bytes) : Bytes :=
  if f.nullPath then [0] else dflt

def fields (f : Format) (isMatch : Bool) (line : Nat) (col : Option Nat) (offset : Nat) : Bytes :=
  let sep := if isMatch then f.matSep else f.ctxSep
  let items : List (Bytes × Bytes) :=
    (if f.showPath && !f.headings then [(f.label, pathEnd f sep)] else []) ++
    (if f.number then [(paint f.lineInk (b (toString (f.lineBase+line))),sep)] else []) ++
    (if f.column then (col.map (fun c => (paint f.colInk (b (toString c)),sep))).toList else []) ++
    (if f.byteOffset then [(paint f.colInk (b (toString (f.byteBase+offset))),sep)] else [])
  if f.linkFmt.isEmpty || (f.headings && !Rg.Links.hasLine f.linkFmt) then items.flatMap fun (bs,s) => bs ++ s
  else match items.reverse with
    | [] => []
    | (tail,lastSep) :: rev =>
      let mid := (rev.reverse.flatMap fun (bs,s) => bs ++ s) ++ tail
      link f (if f.number then f.lineBase+line else 1) (col.getD 1) mid ++ lastSep

-- Styling is carried separately from bytes until after trimming, splitting
-- and width limits. Escape sequences thus never count toward byte columns.
structure Frag where
  data : Bytes
  mark : Bool
  deriving Inhabited, Repr

def white (x : UInt8) : Bool := x == 32 || (x ≥ 9 && x ≤ 13)

def trimStart : List Frag → List Frag
  | [] => []
  | f :: fs =>
    let rest := f.data.dropWhile white
    if rest.isEmpty then trimStart fs else { f with data := rest } :: fs

def display (ink : Bytes) (ps : List Frag) : Bytes :=
  ps.flatMap (fun p => if p.mark then paint ink p.data else p.data)

def showFocused (ink : Bytes) (which : Option Nat) (xs : List Frag) : Bytes :=
  match which with
  | none => display ink xs
  | some n => (xs.foldl (fun (acc : Nat × List Bytes) p =>
      let v := if p.mark && n == acc.1 then paint ink p.data else p.data
      (acc.1 + (if p.mark then 1 else 0), v :: acc.2)) (0,[])).2.reverse.flatten

def cropped : List Frag → Nat → List Frag → List Frag × Nat
  | [], _, acc => (acc.reverse, 0)
  | p :: ps, room, acc =>
    if room == 0 then (acc.reverse, ((p :: ps).filter (·.mark)).length)
    else if room < p.data.length then
      (({ p with data := p.data.take room } :: acc).reverse, (ps.filter (·.mark)).length)
    else cropped ps (room-p.data.length) (p :: acc)

def howMany (n : Nat) : String := toString n ++ " matches"

def formatText (f : Format) (mat : Bool) (ps : List Frag) (termCost : Nat) : Bytes :=
  let xs := if f.trim then trimStart ps else ps
  if f.maxCol == 0 || xs.foldl (fun n p => n + p.data.length) termCost ≤ f.maxCol then
    showFocused f.matchInk f.focus xs
  else if f.preview then
    let (retained, skipped) := cropped xs (Rg.Width.budget (xs.flatMap Frag.data) f.maxCol) []
    let note := if f.tracksHits && skipped > 0 then
      " [... " ++ toString skipped ++ (if skipped == 1 then " more match]" else " more matches]")
      else " [... omitted end of long line]"
    showFocused f.matchInk f.focus retained ++ b note
  else
    let n := (ps.filter (·.mark)).length
    if f.tracksHits && n > 0 then b ("[Omitted long line with " ++ howMany n ++ "]")
    else if !mat then b "[Omitted long context line]" else b "[Omitted long matching line]"

structure DecorLine where
  ps : List Frag
  term : Bytes
  cost : Nat
  deriving Inhabited

def printLine (f : Format) (mat : Bool) (n : Nat) (col : Option Nat) (offset : Nat)
    (row : DecorLine) : Bytes :=
  fields f mat n col offset ++ formatText f (mat && !f.ctxRow) row.ps row.cost ++ row.term

def originTerm (buf : ByteArray) (l : Line) : Bytes := slice buf l.hi l.stop

def original (f : Format) (buf : ByteArray) (l : Line) : DecorLine :=
  let t := originTerm buf l
  ⟨[⟨slice buf l.lo l.hi,false⟩], if t.isEmpty then f.eol else t, t.length⟩

def material (f : Format) (buf : ByteArray) (h : Hit) (lo hi : Nat) : Bytes :=
  match f.repl with
  | none => slice buf (max h.start lo) (min hi h.stop)
  | some t => expand buf t h

def addRaw (lo hi : Nat) (buf : ByteArray) (acc : List Frag) : List Frag :=
  if lo < hi then ⟨slice buf lo hi, false⟩ :: acc else acc

-- Make highlighted and replaced output in a single ordered pass.
def fragments (f : Format) (buf : ByteArray) (lo hi : Nat) (hs : List Hit) : List Frag :=
  let (pos, rev) := hs.foldl (fun (p : Nat × List Frag) h =>
    let acc := addRaw p.1 (min h.start hi) buf p.2
    (max p.1 h.stop, ⟨material f buf h lo hi, true⟩ :: acc)) (lo, [])
  (addRaw pos hi buf rev).reverse

def addFrag (rev : Bytes) (mark : Bool) (ps : List Frag) : List Frag :=
  if rev.isEmpty then ps else ⟨rev.reverse, mark⟩ :: ps

def atSep (sep : UInt8) (crlf : Bool) (rev : List Frag) : DecorLine :=
  match rev with
  | p :: ps =>
    if crlf && p.data.getLast? == some 13 then
      ⟨({p with data := p.data.dropLast} :: ps).reverse, [13,10], 2⟩
    else ⟨rev.reverse, [sep], 1⟩
  | [] => ⟨[], [sep], 1⟩

def cutFrag (sep : UInt8) (crlf mark : Bool) :
    Bytes → Bytes → List Frag → List DecorLine → List Frag × List DecorLine
  | [], rev, ps, rows => (addFrag rev mark ps, rows)
  | x :: xs, rev, ps, rows =>
    if x == sep then
      cutFrag sep crlf mark xs [] [] (atSep sep crlf (addFrag rev mark ps) :: rows)
    else cutFrag sep crlf mark xs (x :: rev) ps rows

-- keepTail after a delimiter is true for a block with its last *source*
-- terminator removed; false for an entire -o match which may end in LF.
def cutRows (f : Format) (ps : List Frag) (lastTerm : Bytes) (keepTail : Bool) : List DecorLine :=
  let sep := recordSep f.nul
  let eol := if lastTerm.isEmpty then f.eol else lastTerm
  if !ps.any (fun p => p.data.contains sep) then [⟨ps,eol,lastTerm.length⟩]
  else
    let (rev, rows) := ps.foldl (fun (p : List Frag × List DecorLine) frag =>
      cutFrag sep f.crlf frag.mark frag.data [] p.1 p.2) ([], [])
    if !keepTail && rev.isEmpty then rows.reverse
    else (⟨rev.reverse, eol, lastTerm.length⟩ :: rows).reverse

end Rg.RenderFmt
