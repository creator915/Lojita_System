import Tuc.Types
import Tuc.RegexUnicode
import Tuc.RegexVM
import Tuc.RegexSyntax
import Tuc.RegexClass
namespace Tuc.Regex
open Tuc.RegexSyntax Tuc.RegexVM

private def fill (n : Nat) (c : Char) : String := String.ofList (List.replicate n c)

private def underline (d : Diag) (base width : Nat) : Option String := Id.run do
  let spans := (d.start, d.stop) :: d.other.toList
  let ranges := spans.filterMap fun (s, e) =>
    if s <= base+width && base < max e (s+1) then
      some (s-base, max (s-base+1) (min (max e (s+1) - base) width))
    else none
  if ranges.isEmpty then return none
  let n := ranges.foldl (fun t (_, e) => max t e) 0
  return some (String.ofList ((List.range n).map fun j =>
    if ranges.any (fun (s, e) => s <= j && j < e) then '^' else ' '))

private def showLines (d : Diag) (pad : Nat) :
    List String → Nat → Nat → List String
  | [], _, _ => []
  | s :: ss, line, base =>
    let num := toString line
    let row := fill (pad-num.length) ' ' ++ num ++ ": " ++ s ++ "\n"
    let mark := (underline d base s.length).map (fun m => fill (pad+2) ' ' ++ m ++ "\n")
    (row ++ mark.getD "") :: showLines d pad ss (line+1) (base+s.length+1)

private def diagnostic (pattern : String) (d : Diag) : String :=
  let hdr := "tuc: runtime error. The regular expression is malformed. regex parse error:\n"
  let body := if !pattern.contains '\n' then
      "    " ++ pattern ++ "\n    " ++ (underline d 0 pattern.length).getD "^" ++ "\n"
    else
      let lines := pattern.splitOn "\n"
      let rule := fill 79 '~' ++ "\n"
      rule ++ String.join (showLines d (toString lines.length).length lines 1 0) ++ rule
  hdr ++ body ++ "error: " ++ d.message ++ "\n"

private def setFlag (f : Flags) (v : Bool) : Char → Option Flags
  | 'i' => some {f with insensitive := v}
  | 'm' => some {f with multiline := v}
  | 's' => some {f with dotall := v}
  | 'U' => some {f with swapGreed := v}
  | 'u' => some {f with unicode := v}
  | 'x' => some {f with verbose := v}
  | 'R' => some {f with crlf := v}
  | _ => none

private structure Name where
  val : String
  start : Nat
  stop : Nat

private inductive Opening where
  | inner (f : Flags) (capturing : Bool) (name : Option Name)
  | directive (f : Flags)

private def flagList (cs : Chars) (start : Nat) :
    Nat → Nat → Flags → Option Nat → List (Char × Nat) → Result (Opening × Nat)
  | 0, i, _, _, _ => err start i "unclosed flag group"
  | fuel+1, i, f, minusPos, seen => do
    let c := atC cs i
    if i >= cs.size then return ← err start i "unclosed flag group"
    if c == ':' || c == ')' then
      if let some j := minusPos then
        if i == j+1 then return ← err j (j+1) "dangling flag negation operator"
      if c == ':' then return (.inner f false none, i+1)
      if seen.isEmpty then return ← err (start+1) (start+2) "repetition operator missing expression"
      return (.directive f, i+1)
    else if c == '-' then
      if let some j := minusPos then
        return ← .error { start := i, stop := i+1, message := "duplicate flag negation operator", other := some (j, j+1) }
      flagList cs start fuel (i+1) f (some i) seen
    else
      let some f := setFlag f minusPos.isNone c | err i (i+1) "unrecognized flag"
      if let some (_, p) := seen.find? (fun (tag, _) => tag == c) then
        return ← .error { start := i, stop := i+1, message := "duplicate flag", other := some (p, p+1) }
      flagList cs start fuel (i+1) f minusPos ((c, i) :: seen)

private def nameStart (c : Char) : Bool := c == '_' || asciiAlpha c.toNat ||
  (c.toNat >= 128 && ((Tuc.RegexUnicode.property "Alphabetic").getD (fun _ => false)) c.toNat)

private def nameRest (c : Char) : Bool :=
  nameStart c || Tuc.RegexUnicode.decimal c.toNat || c == '.' || c == '[' || c == ']'

private def opening (cs : Chars) (f : Flags) (i : Nat) : Result (Opening × Nat) := do
  if atC cs (i+1) != '?' then return (.inner f true none, i+1)
  let c := atC cs (i+2)
  let next := atC cs (i+3)
  if c == '=' || c == '!' || (c == '<' && (next == '=' || next == '!')) then
    let stop := if c == '<' then i+4 else i+3
    return ← err i stop "look-around, including look-ahead and look-behind, is not supported"
  if c == '<' || (c == 'P' && next == '<') then
    let j := if c == '<' then i+3 else i+4
    if j >= cs.size then return ← err j j "unclosed capture group name"
    if atC cs j == '>' then return ← err j j "empty capture group name"
    if !nameStart (atC cs j) then return ← err j (j+1) "invalid capture group character"
    let e := skipWhile cs nameRest (j+1)
    if e >= cs.size then return ← err j e "unclosed capture group name"
    if atC cs e != '>' then return ← err e (e+1) "invalid capture group character"
    return (.inner f true (some ⟨slice cs j e, j, e⟩), e+1)
  flagList cs i (cs.size-i+1) (i+2) f none []

private def skipSpace (cs : Chars) (f : Flags) (i : Nat) : Nat :=
  skip cs f (skipWhile cs (fun c => Tuc.RegexUnicode.white c.toNat) i)

private def readDecimal (cs : Chars) (i : Nat) : Result (Nat × Nat) := do
  let j := skipWhile cs Char.isDigit i
  if j == i then return ← err i j "repetition quantifier expects a valid decimal"
  let n : Nat := (cs.extract i j).foldl (fun v c => min 4294967296 (v*10 + c.toNat-48)) 0
  if n > 4294967295 then return ← err i j "decimal literal invalid"
  return (n, j)

private def counted (cs : Chars) (f : Flags) (i : Nat) : Result (Nat × Option Nat × Nat) := do
  let j := skipSpace cs f (i+1)
  let msg := "unclosed counted repetition"
  if j >= cs.size then return ← err i j msg
  let (lo, e) ← readDecimal cs j
  let k := skipSpace cs f e
  if atC cs k == '}' then return (lo, some lo, k+1)
  if atC cs k != ',' then return ← err i k msg
  let u := skipSpace cs f (k+1)
  if atC cs u == '}' then return (lo, none, u+1)
  if u >= cs.size then return ← err i u msg
  let (hi, v) ← readDecimal cs u
  let close := skipSpace cs f v
  if atC cs close != '}' then return ← err i close msg
  if hi < lo then return ← err i (close+1) "invalid repetition count range, the start must be <= the end"
  return (lo, some hi, close+1)

private def quant (cs : Chars) (f : Flags) (i : Nat) (body : Expr) : Result (Expr × Nat) := do
  let (lo, hi, j) ← match atC cs i with
    | '*' => pure (0, none, i+1)
    | '+' => pure (1, none, i+1)
    | '?' => pure (0, some 1, i+1)
    | _ => counted cs f i
  let j := skip cs f j
  let lazyQ := atC cs j == '?'
  let greedy := f.swapGreed == lazyQ
  let result := match body with
    | .eps => .eps
    | _ => if hi == some 0 then .eps else if lo == 1 && hi == some 1 then body
      else .rep body lo hi greedy
  return (result, if lazyQ then j+1 else j)

-- Balanced concatenations/choices keep long flat patterns shallow.
private def pairs (op : Expr → Expr → Expr) : List Expr → List Expr
  | a :: b :: rest => op a b :: pairs op rest
  | xs => xs

private def tree (op : Expr → Expr → Expr) (rev : List Expr) : Expr :=
  go (rev.length.log2+2) rev.reverse
where
  go : Nat → List Expr → Expr
    | _, [] => .eps
    | _, [a] => a
    | 0, a::_ => a
    | n+1, xs => go n (pairs op xs)

private structure Frame where
  flags : Flags
  terms : List Expr := []
  branches : List Expr := []
  canRepeat : Bool := false

private def Frame.add (frame : Frame) (e : Expr) : Frame :=
  {frame with terms := e :: frame.terms, canRepeat := true}

private def Frame.finish (a : Frame) : Expr :=
  tree .alt (tree .seq a.terms :: a.branches)

private def ordinary (cs : Chars) (f : Flags) (i : Nat) : Result (Expr × Nat) := do
  let c := atC cs i
  match c with
  | '\\' =>
    let (a, j) ← escape cs f i
    return (a.expr f, j)
  | '[' =>
    let (p, j) ← Tuc.RegexClass.parse cs f i
    return (.atom f.unicode p, j)
  | '.' => return (.atom f.unicode (fun n => f.dotall || (n != 10 && (!f.crlf || n != 13))), i+1)
  | '^' => return (.guard (.bol f.multiline f.crlf), i+1)
  | '$' => return (.guard (.eol f.multiline f.crlf), i+1)
  | _ => return (Leaf.expr f (.literal c.toNat), i+1)

private structure Groups where
  count : Nat := 0
  named : List (Name × Nat) := []

private structure Parent where
  openPos : Nat
  capture : Option Nat
  frame : Frame

private def parseFrames (cs : Chars) (tagged : Bool) :
    Nat → Nat → Frame → List Parent → Groups → Result (Expr × Groups)
  | 0, i, _, _, _ => err i i "pattern nesting limit exceeded"
  | fuel+1, pos, a, parents, groups => do
    let i := skip cs a.flags pos
    if i >= cs.size then
      if let p::_ := parents then return ← err p.openPos (p.openPos+1) "unclosed group"
      return (a.finish, groups)
    match atC cs i with
    | '(' =>
      let (o, j) ← opening cs a.flags i
      match o with
      | .directive f => parseFrames cs tagged fuel j {a with flags := f, canRepeat := false} parents groups
      | .inner f capturing nm =>
        -- Number by opening parenthesis, *before* parsing nested groups.
        let count := if capturing then groups.count+1 else groups.count
        let mut named := groups.named
        if let some n := nm then
          if let some (old, _) := named.find? (fun (z, _) => z.val == n.val) then
            return ← .error { start := n.start, stop := n.stop, message := "duplicate capture group name", other := some (old.start, old.stop) }
          named := (n,count)::named
        let parent := Parent.mk i (if tagged && capturing then some count else none) a
        parseFrames cs tagged fuel j {flags := f} (parent::parents) ⟨count, named⟩
    | ')' =>
      let p::rest := parents | err i (i+1) "unopened group"
      let body := a.finish
      let e := match p.capture with | none => body | some n => .capture n body
      parseFrames cs tagged fuel (i+1) (p.frame.add e) rest groups
    | '|' =>
      parseFrames cs tagged fuel (i+1) {flags := a.flags, branches := tree .seq a.terms :: a.branches} parents groups
    | '*' | '+' | '?' | '{' =>
      let msg := "repetition operator missing expression"
      if !a.canRepeat then return ← err i (i+1) msg
      let x :: xs := a.terms | err i (i+1) msg
      let (e, j) ← quant cs a.flags i x
      parseFrames cs tagged fuel j {a with terms := e :: xs} parents groups
    | _ =>
      let (e, j) ← ordinary cs a.flags i
      parseFrames cs tagged fuel j (a.add e) parents groups

private def program (pattern : String) (tagged : Bool) : Except String (Program × Groups) := do
  let cs := pattern.toList.toArray
  match parseFrames cs tagged (cs.size+2) 0 {flags := {}} [] {} with
  | .error d => throw (diagnostic pattern d)
  | .ok (e, gs) => return (← compile e, gs)

def parse : Tuc.Types.RegexParser := fun pattern => do
  let (p, _) ← program pattern false
  return matcher p

-- Replacement templates operate on bytes. Unbraced names are greedy ASCII
-- identifiers; braced names need only be UTF-8 up to the next closing brace.
private inductive Part where
  | literal (lo hi : Nat)
  | group (index : Nat)

private def resolve (gs : Groups) (name : String) : Option Nat :=
  let digits := match name.toList with | '+' :: cs => cs | cs => cs
  if !digits.isEmpty && digits.all Char.isDigit then
    let n := digits.foldl (fun (v : Nat) c => min (gs.count+1) (v*10+c.toNat-48)) 0
    if n <= gs.count then some n else none
  else (gs.named.find? (fun (d, _) => d.val == name)).map Prod.snd

private def byteRun (bs : ByteArray) (test : Nat → Bool) (i : Nat) : Nat :=
  go (bs.size-i) i
where
  go : Nat → Nat → Nat
    | 0, j => j
    | k+1, j => if test (bs[j]?.getD 0).toNat then go k (j+1) else j

private def addText (rev : List Part) (lo hi : Nat) : List Part :=
  if lo < hi then .literal lo hi :: rev else rev

private def templateParts (gs : Groups) (b : ByteArray) : List Part :=
  scan (b.size+1) 0 0 [] true
where
  scan : Nat → Nat → Nat → List Part → Bool → List Part
    | 0, _, lit, rev, _ => (addText rev lit b.size).reverse
    | k+1, i, lit, rev, canBrace =>
      if i >= b.size then (addText rev lit b.size).reverse
      else if b[i]? != some 36 then scan k (i+1) lit rev canBrace
      else if b[i+1]? == some 36 then
        -- "$$": include the first dollar in the literal and skip the second.
        scan k (i+2) (i+2) (addText rev lit (i+1)) canBrace
      else
        let brace := b[i+1]? == some 123
        let j := if brace then i+2 else i+1
        let e := if brace then
                   if canBrace then byteRun b (· != 125) j else b.size
                 else byteRun b Tuc.RegexUnicode.asciiWord j
        if brace && e >= b.size then
          -- No closing brace in the remaining template. This dollar is raw.
          scan k (i+1) lit rev false
        else if !brace && e == j then scan k (i+1) lit rev canBrace
        else match String.fromUTF8? (b.extract j e) with
        | none => scan k (i+1) lit rev canBrace
        | some name =>
          let rev := addText rev lit i
          let rev := match resolve gs name with
            | some n => .group n :: rev
            | none => rev
          let next := if brace then e+1 else e
          scan k next next rev canBrace

-- Append only the requested byte range to the reversed output. No slicing
-- or decoding of either matched or unmatched haystack bytes is required.
private def copyRev (b : ByteArray) (lo hi : Nat) (rev : Tuc.Types.B) : Tuc.Types.B :=
  go (min b.size hi - lo) lo rev
where
  go : Nat → Nat → Tuc.Types.B → Tuc.Types.B
    | 0, _, acc => acc
    | k+1, i, acc => go k (i+1) ((b[i]?.getD 0)::acc)

private def replaceAll (p : Program) (groups : Groups) (input tmpl : Tuc.Types.B) : Tuc.Types.B :=
  let s := input.toByteArray
  let t := tmpl.toByteArray
  let parts := templateParts groups t
  let result := foldCaptures p groups.count s (fun (prev : Option (Nat × Tuc.Types.B)) c =>
    let (cursor, acc) := prev.getD (0, [])
    let acc := copyRev s cursor c.lo acc
    let out := parts.foldl (fun rev part => match part with
      | .literal lo hi => copyRev t lo hi rev
      | .group id => match c.span id with
        | some (lo,hi) => copyRev s lo hi rev
        | none => rev) acc
    some (c.hi, out)) none
  match result with
  | none => input
  | some (cursor, rev) => (copyRev s cursor s.size rev).reverse

def replacer (pattern : String) : Except String (Tuc.Types.B → Tuc.Types.B → Tuc.Types.B) := do
  let (p, groups) ← program pattern true
  return replaceAll p groups

end Tuc.Regex
