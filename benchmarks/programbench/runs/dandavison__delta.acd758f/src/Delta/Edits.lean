import Delta.Types
namespace Delta.Edits
open Delta.Types

-- A regex match is one token. Characters between matches are still
-- significant: each forms its own token, including punctuation and spaces.
private def space (x : Char) : Bool :=
  let n := x.toNat
  x.isWhitespace || n == 11 || n == 12 || n == 0x85 || n == 0xa0 ||
  n == 0x1680 || (0x2000 <= n && n <= 0x200a) || n == 0x2028 ||
  n == 0x2029 || n == 0x202f || n == 0x205f || n == 0x3000

private def word (x : Char) : Bool :=
  let n := x.toNat
  x.isAlphanum || x == '_' ||
    (n >= 0xc0 && !space x && n != 0xd7 && n != 0xf7 &&
      !(0x2000 <= n && n < 0x2c00) && !(0x3000 <= n && n < 0x3040) &&
      !(0x1f000 <= n && n <= 0x1faff))

private abbrev Pred := Char → Bool

private def escapePred : Char → Pred
  | 's' => space
  | 'S' => fun x => !space x
  | 'w' => word
  | 'W' => fun x => !word x
  | 'd' => Char.isDigit
  | 'D' => fun x => !x.isDigit
  | 't' => (· == '\t')
  | 'n' => (· == '\n')
  | 'r' => (· == '\r')
  | c => (· == c)

private def readClass (acc : List Pred) : List Char → List Pred × List Char
  | [] => (acc, [])
  | ']' :: xs => (acc, xs)
  | '\\' :: c :: xs => readClass (escapePred c :: acc) xs
  | a :: '-' :: ']' :: xs => ((· == a) :: (· == '-') :: acc, xs)
  | a :: '-' :: b :: xs => readClass ((fun x => a <= x && x <= b) :: acc) xs
  | c :: xs => readClass ((· == c) :: acc) xs

private def readAtom : List Char → Pred × List Char
  | '.' :: xs => (fun _ => true, xs)
  | '[' :: '^' :: xs =>
    let (ps, rest) := readClass [] xs
    (fun c => !ps.any (· c), rest)
  | '[' :: xs =>
    let (ps, rest) := readClass [] xs
    (fun c => ps.any (· c), rest)
  | '\\' :: c :: xs => (escapePred c, xs)
  | c :: xs => ((· == c), xs)
  | [] => (fun _ => false, [])

private structure Atom where
  test : Pred
  lo : Nat := 1
  hi : Option Nat := some 1

private def quantify (p : Pred) : List Char → Atom × List Char
  | '+' :: xs => (⟨p, 1, none⟩, xs)
  | '*' :: xs => (⟨p, 0, none⟩, xs)
  | '?' :: xs => (⟨p, 0, some 1⟩, xs)
  | '{' :: xs =>
    let spec := xs.takeWhile (· != '}')
    let rest := xs.drop (spec.length + 1)
    match (String.ofList spec).splitOn "," with
    | [n] => (⟨p, n.toNat?.getD 1, n.toNat?⟩, rest)
    | [a,b] => (⟨p, a.toNat?.getD 0, b.toNat?⟩, rest)
    | _ => ({test := p}, xs)
  | xs => ({test := p}, xs)

private abbrev Pattern := List (List Atom)

-- Compile the common word-regex forms (alternatives of concatenated,
-- optionally quantified characters or classes) once for the entire block.
private def compilePattern (s : String) : Pattern := Id.run do
  let s := (s.replace "[:alnum:]" "a-zA-Z0-9").replace "[:alpha:]" "a-zA-Z"
  let s := (s.replace "[:space:]" "\\s").replace "[:digit:]" "0-9"
  let s := (s.replace "[:lower:]" "a-z").replace "[:upper:]" "A-Z"
  let s := (s.replace "[:word:]" "\\w").replace "\\p{L}" "[a-zA-Z]"
  let s := (s.replace "(?:" "(").replace "\\b" ""
  let mut rest := s.toList
  let mut alts := []
  let mut seq := []
  for _ in [:s.length] do
    match rest with
    | [] => break
    | '(' :: xs | ')' :: xs => rest := xs
    | '|' :: xs =>
      alts := seq.reverse :: alts
      seq := []
      rest := xs
    | _ =>
      let (p, more) := readAtom rest
      let (a, xs) := quantify p more
      seq := a :: seq
      rest := xs
  return (seq.reverse :: alts).reverse

private def matchSeq (cs : Array Char) (i : Nat) : List Atom → Option Nat
  | [] => some i
  | a :: tail => Id.run do
    let limit := min cs.size (i + a.hi.getD cs.size)
    let mut j := i
    for k in [i:limit] do
      if !a.test cs[k]! then break
      j := k+1
    if j < i+a.lo then return none
    return matchSeq cs j tail

-- Suffix feasibility table for commit detection. For each repetition,
-- keep the nearest viable end, so a greedy match need not discard the
-- following literal (e.g. .*:). Each atom takes one sweep of the line.
private def matchesSequence (cs : Array Char) (atoms : List Atom) (start stop : Bool) : Bool := Id.run do
  let n := cs.size
  let mut suffixOK := (Array.replicate (n+1) (!stop)).set! n true
  for a in atoms.reverse do
    let mut row := Array.replicate (n+1) false
    let mut reach := n
    let mut nearest := n+1
    for i in [:n+1] do
      let j := n-i
      if j < n && !(a.test cs[j]!) then reach := j
      if j+a.lo <= n && suffixOK[j+a.lo]! then nearest := j+a.lo
      if nearest <= min reach (j + a.hi.getD n) then row := row.set! j true
    suffixOK := row
  return if start then suffixOK[0]! else suffixOK.contains true

def regexTest (pat line : String) : Bool :=
  let fold := pat.startsWith "(?i)"
  let pat := if fold then (drop pat 4).toLower else pat
  let line := if fold then line.toLower else line
  let start := pat.startsWith "^"
  let stop := pat.endsWith "$" && !pat.endsWith "\\$"
  let pat := if start then drop pat 1 else pat
  let pat := if stop then take pat (pat.length-1) else pat
  let cs := line.toList.toArray
  let pats := match pat.splitOn "(" with
    | [pre,rest] =>
      match rest.splitOn ")" with
      | [grp,after] => (grp.splitOn "|").map fun g => pre ++ g ++ after
      | _ => [pat]
    | _ => [pat]
  pats.any fun p => (compilePattern p).any fun seq => matchesSequence cs seq start stop

private structure Token where
  value : String
  len : Nat
  weight : Nat
  deriving Inhabited

private structure Line where
  raw : String
  ts : Array Token
  deriving Inhabited

private def tokenize (pat : Pattern) (s : String) : Line := Id.run do
  let cs := s.toList.toArray
  let mut ts := #[]
  let mut i := 0
  for _ in [:cs.size] do
    if i >= cs.size then break
    let mut j := i+1
    for seq in pat do
      if let some stop := matchSeq cs i seq then
        if stop > i then
          j := stop
          break
    let xs := (cs.extract i j).toList
    let w := xs.foldl (fun n x => if space x then n else n+1) 0
    ts := ts.push (Token.mk (String.ofList xs) (j-i) w)
    i := j
  return ⟨s, ts⟩

-- Token-level minimum edit alignment. Charge an extra unit for starting
-- a run, so ties favor coherent spans rather than scattered edits.
private structure Cost where
  score : Nat
  inRun : Bool
  deriving Inhabited

private def extendCost (x : Cost) := x.score + if x.inRun then 1 else 2

-- Keep only two rows of scores. The traceback uses one byte per cell:
-- 0 = diagonal (unchanged), 1 = remove, 2 = insert.
private def directions (a b : Array Token) : ByteArray := Id.run do
  let mut prev := #[Cost.mk 0 false]
  for j in [:b.size] do
    prev := prev.push ⟨j+2, true⟩
  let mut back := ByteArray.empty
  for i in [:a.size] do
    let mut row := #[Cost.mk (i+2) true]
    let x := a[i]!.value
    for j in [:b.size] do
      let del := extendCost prev[j+1]!
      let ins := extendCost row[j]!
      let diag := prev[j]!.score
      if x == b[j]!.value && diag <= min del ins then
        back := back.push 0
        row := row.push ⟨diag, false⟩
      else if del < ins then
        back := back.push 1
        row := row.push ⟨del, true⟩
      else
        back := back.push 2
        row := row.push ⟨ins, true⟩
    prev := row
  return back

private structure Edits where
  left : List Bool
  right : List Bool
  changed : Nat
  shared : Nat

private def alignMiddle (a b : Array Token) : Edits := Id.run do
  let back := directions a b
  let mut i := a.size
  let mut j := b.size
  let mut l := []
  let mut r := []
  let mut changed := 0
  let mut shared := 0
  for _ in [:i+j] do
    if i == 0 && j == 0 then break
    let dir := if i == 0 then 2 else if j == 0 then 1
               else back[(i-1)*b.size + (j-1)]!
    if dir != 2 then
      i := i-1
      l := (dir == 1) :: l
      if dir == 1 then
        changed := changed + a[i]!.weight
      else
        shared := shared + a[i]!.weight
    if dir != 1 then
      j := j-1
      r := (dir == 2) :: r
      if dir == 2 then
        changed := changed + b[j]!.weight
  return ⟨l, r, changed, shared⟩

-- Shared ends lie outside the matrix, important for long lines with
-- small edits and for single-character tokenization.
private def compareTokens (a b : Array Token) : Edits := Id.run do
  let len := min a.size b.size
  let mut stop := 0
  let mut start := 0
  let mut shared := 0
  for k in [:len] do
    if a[k]!.value != b[k]!.value then break
    shared := shared + a[k]!.weight
    start := start + 1
  for k in [:len-start] do
    let x := a[a.size-1-k]!
    if x.value != b[b.size-1-k]!.value then break
    shared := shared + x.weight
    stop := stop + 1
  let mid := alignMiddle (a.extract start (a.size-stop)) (b.extract start (b.size-stop))
  let pad := fun bits => List.replicate start false ++ bits ++ List.replicate stop false
  return ⟨pad mid.left, pad mid.right, mid.changed, mid.shared + shared⟩

-- Expand token flags to one bit per source Char. Whitespace between
-- changed tokens belongs to their emphasized span, unlike indentation
-- or trailing whitespace that did not change.
private def edited (line : Line) (bits : List Bool) : Edited := Id.run do
  if !bits.contains true then return ⟨line.raw, []⟩
  let mut acc := []
  let mut prev := false
  let mut blanks := 0
  for t in line.ts, bit in bits do
    if !bit && t.weight == 0 then
      blanks := blanks + t.len
    else
      acc := List.replicate blanks (prev && bit) ++ acc
      blanks := 0
      acc := List.replicate t.len bit ++ acc
      prev := bit
  return ⟨line.raw, (List.replicate blanks false ++ acc).reverse⟩

-- Compare rational distances by cross multiplication, including the
-- endpoints 0 and 1, without rounding a decimal threshold.
private abbrev Limit := Nat × Nat

private def limit (s : String) (fallback : Limit) : Limit :=
  let s := trim s
  if s.startsWith "-" then (0, 1) else
  match s.splitOn "." with
  | [n] => ((n.toNat?).map (fun x => (x, 1))).getD fallback
  | [a,b] => (((a ++ b).toNat?).map (fun n => (n, 10^b.length))).getD fallback
  | _ => fallback

private def accepts (bound : Limit) (e : Edits) : Bool :=
  e.changed * bound.2 <= (e.changed + 2 * e.shared) * bound.1

private def plain (s : String) : Option Edited := some ⟨s, []⟩

-- Pair a minus line with the first sufficiently close plus line.
-- A failed search consumes nothing: later minus lines can still match
-- the head of the plus queue. Explicit empty lines are never gaps.
def align (c : Cfg) (minus plus : List String) : List Row := Id.run do
  if minus.isEmpty then return plus.map fun s => (none, plain s)
  if plus.isEmpty then return minus.map fun s => (plain s, none)
  let pat := compilePattern (c.get "word-diff-regex" "\\w+")
  let bound := limit (c.get "max-line-distance") (3,5)
  let naive := limit (c.get "max-line-distance-for-naively-paired-lines") (0,1)
  let sameSize := minus.length == plus.length
  let mut pending := plus.map (tokenize pat)
  let mut used := 0
  let mut rows : Array Row := #[]
  for s in minus, i in [:minus.length] do
    let a := tokenize pat s
    let mut skip := 0
    let mut matched := false
    for b in pending do
      let e := compareTokens a.ts b.ts
      if accepts bound e || (sameSize && i == used + skip && accepts naive e) then
        for p in pending.take skip do
          rows := rows.push (none, plain p.raw)
        rows := rows.push (some (edited a e.left), some (edited b e.right))
        pending := pending.drop (skip+1)
        used := used + skip+1
        matched := true
        break
      skip := skip + 1
    if !matched then rows := rows.push (plain s, none)
  for p in pending do
    rows := rows.push (none, plain p.raw)
  return rows.toList

end Delta.Edits
