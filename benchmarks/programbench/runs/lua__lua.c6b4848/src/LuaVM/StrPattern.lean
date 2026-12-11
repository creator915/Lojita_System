import LuaVM.Types
import LuaVM.StrBase
namespace LuaVM.StrPattern
open LuaVM.Types LuaVM.StrBase

def charClass (k c : Char) : Bool := Id.run do
  let digit := asciiDigit c
  let small := 'a' ≤ c && c ≤ 'z'
  let big := 'A' ≤ c && c ≤ 'Z'
  let alpha := small || big
  let graph := '!' ≤ c && c ≤ '~'
  let result := match lower k with
    | 'a' => alpha
    | 'c' => c.toNat < 32 || c.toNat == 127
    | 'd' => digit
    | 'g' => graph
    | 'l' => small
    | 'p' => graph && !(alpha || digit)
    | 's' => c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13)
    | 'u' => big
    | 'w' => alpha || digit
    | 'x' => digit || ('a' ≤ lower c && lower c ≤ 'f')
    | 'z' => c.toNat == 0
    | _ => false
  if !("acdglpsuwxz".toList.contains (lower k)) then return c == k
  return if k == lower k then result else !result

-- Extract an entire set before testing membership, so an escaped ']' cannot
-- close the set. A ']' in the very first member position is a literal.
def setBody : List Char → List Char → Bool → Except String (List Char × List Char)
  | [], _, _ => .error "malformed pattern (missing ']')"
  | '%' :: c :: cs, acc, _ => setBody cs (c :: '%' :: acc) false
  | c :: cs, acc, first =>
    if c == ']' && !first then .ok (acc.reverse, cs)
    else setBody cs (c :: acc) false

def setMem (c : Char) : List Char → Bool
  | [] => false
  | '%' :: k :: rest => charClass k c || setMem c rest
  | l :: '-' :: r :: rest => (l ≤ c && c ≤ r) || setMem c rest
  | l :: rest => l == c || setMem c rest

def readSet (cs : List Char) : Except String ((Char → Bool) × List Char) := do
  let (neg, cs) := match cs with | '^' :: rest => (true, rest) | rest => (false, rest)
  let (members, rest) ← setBody cs [] true
  return (fun c => setMem c members != neg, rest)

inductive Quant where | once | opt | many | some | few

inductive Op where
  | piece (accept : Char → Bool) (q : Quant)
  | beginCap | endCap | posCap | endText
  | refCap (n : Nat)
  | balanced (left right : Char)
  | frontier (member : Char → Bool)
  | invalid (message : String)

def piece (p : Char → Bool) : List Char → Op × List Char
  | '?' :: rest => (.piece p .opt, rest)
  | '*' :: rest => (.piece p .many, rest)
  | '+' :: rest => (.piece p .some, rest)
  | '-' :: rest => (.piece p .few, rest)
  | rest => (.piece p .once, rest)

def readOp : List Char → Op × List Char
  | '(' :: ')' :: rest => (.posCap, rest)
  | '(' :: rest => (.beginCap, rest)
  | ')' :: rest => (.endCap, rest)
  | ['$'] => (.endText, [])
  | '%' :: 'b' :: l :: r :: rest => (.balanced l r, rest)
  | '%' :: 'b' :: _ => (.invalid "malformed pattern (missing arguments to '%b')", [])
  | '%' :: 'f' :: '[' :: cs =>
    match readSet cs with
    | .error e => (.invalid e, [])
    | .ok (m, rest) => (.frontier m, rest)
  | '%' :: 'f' :: _ => (.invalid "missing '[' after '%f' in pattern", [])
  | '%' :: k :: rest =>
    if asciiDigit k then (.refCap (k.toNat - 48), rest)
    else piece (charClass k) rest
  | ['%'] => (.invalid "malformed pattern (ends with '%')", [])
  | '[' :: cs =>
    match readSet cs with
    | .error e => (.invalid e, [])
    | .ok (m, rest) => piece m rest
  | '.' :: cs => piece (fun _ => true) cs
  | k :: cs => piece (· == k) cs
  | [] => (.endText, [])

structure Pat where
  anchored : Bool
  ops : List Op

def compile (pattern : String) (anchors := true) : Pat := Id.run do
  let all := pattern.toList
  let (anchored, chars) := match all with
    | '^' :: cs => if anchors then (true, cs) else (false, all)
    | _ => (false, all)
  let rec go : Nat → List Char → List Op → List Op
    | 0, _, acc | _, [], acc => acc.reverse
    | fuel+1, cs, acc => let (op, rest) := readOp cs; go fuel rest (op :: acc)
  return ⟨anchored, go chars.length chars []⟩

inductive Capture where
  | unfinished (pos : Nat)
  | index (pos : Nat)
  | span (lo hi : Nat)
  deriving Inhabited

structure Hit where
  stop : Nat
  caps : Array Capture

abbrev Result := Except String (Option Hit)

def errorRef (n : Nat) := "invalid capture index %" ++ toString n

def sameBytes (s t : Buf) (a b len : Nat) : Bool :=
  let rec loop : Nat → Nat → Nat → Bool
    | 0, _, _ => true
    | k+1, i, j => ch s i == ch t j && loop k (i+1) (j+1)
  a+len ≤ s.size && b+len ≤ t.size && loop len a b

def balance (s : Buf) (i : Nat) (l r : Char) : Option Nat :=
  let rec go : Nat → Nat → Nat → Option Nat
    | 0, _, _ => none
    | fuel+1, j, depth =>
      if ch s j == r then
        if depth == 1 then some (j+1) else go fuel (j+1) (depth-1)
      else go fuel (j+1) (if ch s j == l then depth+1 else depth)
  if i < s.size && ch s i == l then go (s.size-(i+1)) (i+1) 1 else none

def spanEnd (s : Buf) (p : Char → Bool) (i : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, j => j
    | k+1, j => if p (ch s j) then go k (j+1) else j
  go (s.size-i) i

def descend (test : Nat → Result) : Nat → Nat → Result
  | 0, _ => .ok none
  | k+1, i => do
    if let some h ← test i then return some h
    descend test k (i-1)

def ascend (s : Buf) (p : Char → Bool) (test : Nat → Result) : Nat → Nat → Result
  | 0, _ => .ok none
  | k+1, j => do
    if let some h ← test j then return some h
    if j < s.size && p (ch s j) then ascend s p test k (j+1) else return none

-- A failing continuation sees no changes to its caller's captures. The
-- instruction tail decreases on every continuation; repeats try only finite
-- ranges within the subject.
def runOps (s : Buf) : List Op → Nat → Array Capture → List Nat → Nat → Result
  | [], i, caps, _, _ => .ok (some ⟨i, caps⟩)
  | op :: ops, i, caps, opened, depth => do
    if depth > 200 then throw "pattern too complex"
    match op with
    | .invalid msg => throw msg
    | .beginCap =>
      if caps.size ≥ 32 then throw "too many captures"
      runOps s ops i (caps.push (.unfinished i)) (caps.size :: opened) (depth+1)
    | .posCap =>
      if caps.size ≥ 32 then throw "too many captures"
      runOps s ops i (caps.push (.index i)) opened (depth+1)
    | .endCap =>
      let k :: ks := opened | throw "invalid pattern capture"
      let some (.unfinished lo) := caps[k]? | throw "invalid pattern capture"
      runOps s ops i (caps.setIfInBounds k (.span lo i)) ks (depth+1)
    | .endText => if i == s.size then runOps s ops i caps opened depth else return none
    | .frontier mem =>
      let before := if i == 0 then Char.ofNat 0 else ch s (i-1)
      if !mem before && mem (ch s i) then runOps s ops i caps opened depth else return none
    | .balanced l r =>
      let some j := balance s i l r | return none
      runOps s ops j caps opened depth
    | .refCap n =>
      if n == 0 then throw (errorRef n)
      match caps[n-1]? with
      | some (.span a b) =>
        if sameBytes s s a i (b-a) then runOps s ops (i+(b-a)) caps opened depth else return none
      | some (.index _) => return none
      | _ => throw (errorRef n)
    | .piece p q =>
      let accepts := i < s.size && p (ch s i)
      match q with
      | .once => if accepts then runOps s ops (i+1) caps opened depth else return none
      | .opt =>
        if accepts then
          if let some h ← runOps s ops (i+1) caps opened (depth+1) then return some h
        runOps s ops i caps opened depth
      | .few =>
        ascend s p (fun j => runOps s ops j caps opened (depth+1)) (s.size+1-i) i
      | .many | .some =>
        let lo := match q with | .some => i+1 | _ => i
        let hi := spanEnd s p i
        descend (fun j => runOps s ops j caps opened (depth+1)) (hi+1-lo) hi

def search (p : Pat) (s : Buf) (init : Nat) (lastEnd : Option Nat := none) :
    Except String (Option (Nat × Hit)) :=
  let rec loop : Nat → Nat → Except String (Option (Nat × Hit))
    | 0, _ => pure none
    | k+1, i => do
      if let some h ← runOps s p.ops i #[] [] 0 then
        if some h.stop != lastEnd then return some (i,h)
      if p.anchored then return none
      loop k (i+1)
  loop (s.size+1-init) init

def captureVal (s : Buf) : Capture → Except String Val
  | .index i => .ok (intV (i+1))
  | .span i j => .ok (.str (slice s i j))
  | .unfinished _ => .error "unfinished capture"

def captures (s : Buf) (i : Nat) (h : Hit) (wholeIfNone : Bool) : Except String (List Val) :=
  if wholeIfNone && h.caps.isEmpty then .ok [.str (slice s i h.stop)]
  else h.caps.toList.mapM (captureVal s)

def plainSearch (s needle : Buf) (init : Nat) : Option Nat :=
  let rec loop : Nat → Nat → Option Nat
    | 0, _ => none
    | k+1, i => if sameBytes s needle i 0 needle.size then some i else loop k (i+1)
  loop (s.size+1-(init+needle.size)) init

end LuaVM.StrPattern
