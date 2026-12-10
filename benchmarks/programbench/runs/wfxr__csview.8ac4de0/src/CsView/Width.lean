import CsView.UnicodeData
namespace CsView.Width

open CsView.UnicodeData

private def between (n lo hi : Nat) := lo <= n && n <= hi
private def regional (n : Nat) := between n 0x1f1e6 0x1f1ff
private def modifier (n : Nat) := between n 0x1f3fb 0x1f3ff
private def keyBase (n : Nat) := between n 48 57 || n == 35 || n == 42

private def lam (n : Nat) :=
  n == 0x644 || between n 0x6b5 0x6b8 || n == 0x76a || n == 0x8a6 || n == 0x8c7

private def alef (n : Nat) :=
  n == 0x622 || n == 0x623 || n == 0x625 || n == 0x627 ||
  between n 0x671 0x673 || n == 0x675 || between n 0x870 0x882

private def subjoined (n : Nat) :=
  between n 0x1780 0x17b3 &&
  [0x1780,0x1781,0x1782,0x1784,0x1785,0x1786,0x1787,0x1789,0x178a,
   0x178b,0x178c,0x178e,0x178f,0x1790,0x1791,0x1792,0x1793,0x1795,
   0x1796,0x1797,0x1798,0x179b,0x179c,0x179d,0x17a0,0x17a2,0x17a7,
   0x17ab,0x17ac,0x17af].contains n

private def tifinagh (n : Nat) := between n 0x2d31 0x2d65 || n == 0x2d6f

private structure Measure where
  cells : Nat := 0
  prev : Nat := 0
  prev₂ : Nat := 0
  prev₃ : Nat := 0
  em : Bool := false
  joined : Bool := false
  pendingLam : Bool := false

private def put (wide : Bool) (s : Measure) (cp w : Nat) (em : Bool) : Measure := Id.run do
  let mut add := w
  let mut base := s.cells
  if em && s.joined then add := 0
  else if cp == 10 && s.prev == 13 then add := 0
  else if s.pendingLam && alef cp then add := 0
  else if s.prev == 0x17d2 && subjoined cp then add := 0
  else if cp == 0x5dc && s.prev == 0x200d && s.prev₂ == 0x5d0 then add := 0
  else if (s.prev == 0x200d || s.prev == 0x2d7f) && tifinagh cp && tifinagh s.prev₂ then
    add := 0
    if s.prev == 0x2d7f then base := base - 1
  else if between s.prev 0xa4f8 0xa4fb && between cp 0xa4fc 0xa4fd then add := 0
  else if cp == 0x1a10 && s.prev == 0x200d && s.prev₂ == 0x1a17 && s.prev₃ == 0x1a15 then add := 0
  else if wide && cp == 0x338 && between s.prev 60 62 then add := 1
  let keycap := cp == 0x20e3 && s.prev == 0x110000
  return ⟨base + add, cp, s.prev, s.prev₂, em || keycap, cp == 0x200d && s.em,
    lam cp || (s.pendingLam && w == 0 && cp != 0x200c && cp != 0x200d)⟩

private def bit (v mask : Nat) := (v &&& mask) != 0

-- Fold the scalar sequence, contracting emoji presentation, modifiers,
-- pairs of regional indicators, and eligible links on either side of ZWJ.
private def pairStep (wide : Bool) (s : Measure) (c : Char) (next : Option Char) : Measure × Bool :=
  let n := c.toNat
  let w := scalarWidth wide n
  let f := emoji n
  match next with
  | none => (put wide s n w (bit f 1), false)
  | some d =>
    let m := d.toNat
    if m == 0xfe0e && f != 0 then
      let v := if bit f (if wide then 16 else 8) then 1 else w
      let ss := put wide s m v (bit f 1 && v == 2)
      ({ ss with em := false }, true)
    else if m == 0xfe0f && f != 0 then
      let v := if bit f 32 then 2 else w
      let code := if keyBase n then 0x110000 else m
      let ss := put wide s code v (bit f 2 || (bit f 1 && v == 2))
      ({ ss with em := bit f 2 }, true)
    else if (modifier m && bit f 4) || (regional n && regional m) then
      (put wide s m 2 true, true)
    else (put wide s n w (bit f 1), false)

private def measureLoop (wide : Bool) : List Char → Measure → Bool → Nat
  | [], s, _ => s.cells
  | c :: cs, s, skip =>
    if skip then measureLoop wide cs s false
    else
      let (ss, paired) := pairStep wide s c cs.head?
      measureLoop wide cs ss paired

private def measure (wide : Bool) (cs : List Char) (s : Measure) : Nat :=
  measureLoop wide cs s false

private def simple (s : String) := s.utf8ByteSize == s.length && !(s.contains '\r')

-- Column sampling uses CJK widths over the entire field, not over its bytes.
def width (s : String) : Nat :=
  if simple s then s.utf8ByteSize else measure true s.toList {}

private structure BoundaryState where
  last : Nat := 15
  riOdd : Bool := false
  pictTail : Bool := false
  pictJoin : Bool := false
  conjunct : Nat := 0

private def breaks (s : BoundaryState) (cl inc : Nat) (pict : Bool) : Bool :=
  if s.last == 15 then true
  else if s.last == 1 && cl == 2 then false
  else if between s.last 1 3 || between cl 1 3 then true
  else if s.last == 9 && (cl == 9 || cl == 10 || cl == 12 || cl == 13) then false
  else if (s.last == 10 || s.last == 12) && (cl == 10 || cl == 11) then false
  else if (s.last == 11 || s.last == 13) && cl == 11 then false
  else if cl == 4 || cl == 5 || cl == 6 || s.last == 7 then false
  else if s.conjunct == 2 && inc == 1 then false
  else if s.pictJoin && pict then false
  else !(cl == 8 && s.riOdd)

private def nextBoundary (s : BoundaryState) (n : Nat) : Bool × BoundaryState :=
  let props := grapheme n
  let cls := props &&& 15
  let cl := if cls == 12 && (n-0xac00)%28 != 0 then 13 else cls
  let tag := (props / 16) % 4
  let inc := if tag == 1 || tag == 2 then
    if between n 0x900 0x9ff || between n 0xa80 0xb7f ||
        between n 0xc00 0xc7f || between n 0xd00 0xd7f then tag else 0
    else tag
  let pict := bit props 64
  let br := breaks s cl inc pict
  (br, ⟨cl, cl == 8 && !s.riOdd, pict || (cl == 4 && s.pictTail),
    cl == 5 && s.pictTail,
    if inc == 1 then 1 else if inc == 2 && s.conjunct > 0 then 2
    else if inc == 3 then s.conjunct else 0⟩)

private def clusters (s : String) : List (List Char) := Id.run do
  let mut bs : BoundaryState := {}
  let mut curr : List Char := []
  let mut done_ : List (List Char) := []
  for c in s.toList do
    let (br, next) := nextBoundary bs c.toNat
    if br && !curr.isEmpty then
      done_ := curr.reverse :: done_
      curr := []
    curr := c :: curr
    bs := next
  if !curr.isEmpty then done_ := curr.reverse :: done_
  return done_.reverse

-- Cell placement and clipping count the narrow width of each complete
-- extended grapheme. They never cut through a UTF-8 codepoint or cluster.
def textWidth (s : String) : Nat :=
  if simple s then s.utf8ByteSize
  else (clusters s).foldl (fun w g => w + measure false g {}) 0

private def takeCells : List (List Char) → Nat → List Char → List Char
  | [], _, acc => acc.reverse
  | g :: gs, room, acc =>
    let w := measure false g {}
    if w > room then acc.reverse
    else takeCells gs (room - w) (g.reverseAux acc)

def truncate (s : String) (target : Nat) : String :=
  if simple s then
    if s.utf8ByteSize <= target then s else (s.take target).toString
  else String.ofList (takeCells (clusters s) target [])

end CsView.Width
