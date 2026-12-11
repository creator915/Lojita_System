import LojitaCtx.Posix.Types
namespace Rhit.RegexCore

/- A set of positions contains offsets *between* characters, including EOF. -/
inductive Expr where
  | eps
  | atom (accept : Char → Bool)
  | boundary (accept : Option Char → Option Char → Bool)
  | cat (left right : Expr)
  | alt (left right : Expr)
  | repeat (body : Expr) (least : Nat) (most : Option Nat)

private def positions (a : Array Char) (f : Nat → Bool) : Array Bool := Id.run do
  let mut out : Array Bool := Array.emptyWithCapacity (a.size + 1)
  for i in [0:a.size+1] do
    out := out.push (f i)
  return out

private def join (a b : Array Bool) : Array Bool :=
  a.mapIdx fun i v => v || b[i]?.getD false

private def iterate (f : Array Bool → Array Bool) : Nat → Array Bool → Array Bool
  | 0, p => p
  | n+1, p =>
    let q := f p
    if q == p then q else iterate f n q

/- For a run of matching characters ending at i, ask whether the permitted
   window of start positions intersects the incoming set. This covers *, +,
   ?, and counted repetitions of a character predicate in a single pass. -/
private def runAtom (s : Array Char) (p : Array Bool) (ok : Char → Bool)
    (least : Nat) (most : Option Nat) : Array Bool := Id.run do
  let mut afterBreak := 0
  let mut newest := 0   -- encoded as start+1; zero means no candidate
  let mut out : Array Bool := Array.emptyWithCapacity (s.size + 1)
  for i in [0:s.size+1] do
    if i > 0 && !ok (s[i-1]?.getD '\x00') then
      afterBreak := i
    if i ≥ least && (p[i-least]?.getD false) then
      newest := i - least + 1
    let first := max afterBreak (most.elim 0 (fun m => i - m))
    out := out.push (newest > first)
  return out

private def run (s : Array Char) : Expr → Array Bool → Array Bool
  | .eps, p => p
  | .atom ok, p => positions s fun i =>
      i > 0 && p[i-1]?.getD false && ok (s[i-1]?.getD '\x00')
  | .boundary ok, p => positions s fun i =>
      p[i]?.getD false && ok (if i == 0 then none else s[i-1]?) s[i]?
  | .cat a b, p => run s b (run s a p)
  | .alt a b, p => join (run s a p) (run s b p)
  | .repeat (.atom ok) lo hi, p => runAtom s p ok lo hi
  | .repeat a lo hi, p =>
    let step := run s a
    -- Positions never go backwards. Beyond length+1 steps a path must
    -- have a self edge; its exact length can then be padded arbitrarily.
    let bound := s.size + 1
    let exact := iterate step (min lo bound) p
    let extra := hi.elim bound (fun n => min (n-lo) bound)
    iterate (fun q => join q (step q)) extra exact

def accepts (e : Expr) (s : String) : Bool :=
  let chars := s.toList.toArray
  (run chars e (Array.replicate (chars.size + 1) true)).contains true

structure Flags where
  foldCase : Bool := false
  multi : Bool := false
  dotAll : Bool := false
  extended : Bool := false
  unicode : Bool := true
  crlf : Bool := false
  deriving Inhabited

def inRange (n lo hi : Nat) : Bool := n ≥ lo && n ≤ hi

private def asciiSpace (c : Char) : Bool :=
  c == ' ' || inRange c.toNat 9 13

def space (unicode : Bool) (c : Char) : Bool :=
  asciiSpace c || (unicode &&
    ([0x85,0xa0,0x1680,0x2028,0x2029,0x202f,0x205f,0x3000].contains c.toNat ||
    inRange c.toNat 0x2000 0x200a))

private def digitStarts : List Nat :=
  [0x660,0x6f0,0x7c0,0x966,0x9e6,0xa66,0xae6,0xb66,0xbe6,0xc66,0xce6,0xd66,
   0xde6,0xe50,0xed0,0xf20,0x1040,0x1090,0x17e0,0x1810,0x1946,0x19d0,0x1a80,
   0x1a90,0x1b50,0x1bb0,0x1c40,0x1c50,0xa620,0xa8d0,0xa900,0xa9d0,0xa9f0,
   0xaa50,0xabf0,0xff10,0x104a0,0x11066,0x110f0,0x11136,0x111d0,0x112f0,
   0x11450,0x114d0,0x11650,0x116c0,0x11730,0x118e0,0x11950,0x11c50,0x11d50,
   0x11da0,0x16a60,0x16ac0,0x16b50,0x1e140,0x1e2f0,0x1e950,0x1fbf0]

def digit (unicode : Bool) (c : Char) : Bool :=
  c.isDigit || (unicode && c.toNat > 127 &&
    (inRange c.toNat 0x1d7ce 0x1d7ff || digitStarts.any fun n => inRange c.toNat n (n+9)))

def letter (unicode : Bool) (c : Char) : Bool :=
  c.isAlpha || (unicode && c.toNat > 127 &&
    ([(0xc0,0xd6),(0xd8,0xf6),(0xf8,0x2af),(0x370,0x377),(0x391,0x3a1),
      (0x3a3,0x3f5),(0x400,0x52f),(0x531,0x556),(0x561,0x587),(0x5d0,0x5ea),
      (0x620,0x64a),(0x66e,0x6d3),(0x904,0x939),(0xe01,0xe2e),
      (0x3041,0x3096),(0x30a1,0x30fa),(0x3400,0x4dbf),(0x4e00,0x9fff),
      (0xac00,0xd7a3),(0xff21,0xff3a),(0xff41,0xff5a),(0x20000,0x2a6df)] :
      List (Nat × Nat)).any fun (lo, hi) => inRange c.toNat lo hi)

def word (unicode : Bool) (c : Char) : Bool :=
  c == '_' || letter unicode c || digit unicode c ||
  (unicode && (inRange c.toNat 0x300 0x36f || c.toNat == 0x200c || c.toNat == 0x200d))

private def lower (c : Char) : Char :=
  let n := c.toNat
  if [(0xc0,0xd6),(0xd8,0xde),(0x391,0x3a1),(0x3a3,0x3ab),(0x410,0x42f)].any
      (fun (lo, hi) => inRange n lo hi) then Char.ofNat (n+32)
  else if n == 0x212a then 'k'
  else if n == 0x17f then 's'
  else if n == 0x3c2 then Char.ofNat 0x3c3
  else c.toLower

private def upper (c : Char) : Char :=
  let n := c.toNat
  if [(0xe0,0xf6),(0xf8,0xfe),(0x3b1,0x3c1),(0x3c3,0x3cb),(0x430,0x44f)].any
      (fun (lo, hi) => inRange n lo hi) then Char.ofNat (n-32)
  else if n == 0x3c2 then Char.ofNat 0x3a3
  else c.toUpper

structure Symbol where
  accept : Char → Bool
  point : Option Char := none

def foldPred (f : Flags) (p : Char → Bool) : Char → Bool :=
  if !f.foldCase then p else if f.unicode then
    fun c => p c || p (lower c) || p (upper c)
  else fun c => p c || p c.toLower || p c.toUpper

def literal (f : Flags) (c : Char) : Symbol :=
  let p := if f.foldCase then
    let fold := if f.unicode then lower else Char.toLower
    fun x => fold x == fold c
  else (· == c)
  ⟨p, some c⟩

def lineStart (f : Flags) (prev next : Option Char) : Bool :=
  prev.isNone || (f.multi && (prev == some '\n' || (f.crlf && prev == some '\r' && next != some '\n')))

def lineEnd (f : Flags) (prev next : Option Char) : Bool :=
  next.isNone || (f.multi && ((next == some '\n' && (!f.crlf || prev != some '\r')) ||
    (f.crlf && next == some '\r')))

def wordEdge (f : Flags) (prev next : Option Char) : Bool :=
  (prev.any (word f.unicode)) != (next.any (word f.unicode))

end Rhit.RegexCore
