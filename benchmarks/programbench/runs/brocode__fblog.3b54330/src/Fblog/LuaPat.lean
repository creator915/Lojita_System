import Std.Data.TreeMap.Basic
namespace Fblog.LuaPat

abbrev Bytes := Array UInt8
def bytes (s : String) : Bytes := s.toUTF8.data
def asString (bs : Bytes) : String :=
  (String.fromUTF8? ⟨bs⟩).getD (String.ofList (bs.toList.map (fun b => Char.ofNat b.toNat)))
def atByte (s : Bytes) (i : Nat) : Nat := (s[i]?.getD 0).toNat
def atChar (s : Bytes) (i : Nat) : Char := Char.ofNat (atByte s i)
def alpha (b : Nat) := (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122)
def digit (b : Nat) := 48 ≤ b && b ≤ 57
def space (b : Nat) := b == 32 || (9 ≤ b && b ≤ 13)
def xdigit (b : Nat) := digit b || (65 ≤ b && b ≤ 70) || (97 ≤ b && b ≤ 102)

def matchClass (b : Nat) (c : Char) : Bool := Id.run do
  let yes := match c.toLower with
    | 'a' => alpha b
    | 'c' => b < 32 || b == 127
    | 'd' => digit b
    | 'g' => 33 ≤ b && b ≤ 126
    | 'l' => 97 ≤ b && b ≤ 122
    | 'p' => 33 ≤ b && b ≤ 126 && !(alpha b || digit b)
    | 's' => space b
    | 'u' => 65 ≤ b && b ≤ 90
    | 'w' => alpha b || digit b
    | 'x' => xdigit b
    | 'z' => b == 0
    | _ => b == c.toNat
  if "acdg lpsuwxz".toList.contains c.toLower && c.isUpper then return !yes
  return yes

abbrev R := Except String
def setEnd (p : Bytes) (i : Nat) : R Nat := Id.run do
  let first := if atChar p (i+1) == '^' then i+2 else i+1
  let rec scan : Nat → Nat → R Nat
    | 0, _ => .error "malformed pattern (missing ']')"
    | k+1, j =>
      if j ≥ p.size then .error "malformed pattern (missing ']')"
      else if j != first && atChar p j == ']' then .ok (j+1)
      else scan k (if atChar p j == '%' then j+2 else j+1)
  return scan (p.size-i+1) first

def inSet (p : Bytes) (i stop b : Nat) : Bool := Id.run do
  let neg := atChar p (i+1) == '^'
  let rec scan : Nat → Nat → Bool
    | 0, _ => false
    | k+1, j =>
      if j+1 ≥ stop then false
      else if atChar p j == '%' then matchClass b (atChar p (j+1)) || scan k (j+2)
      else if j+3 < stop && atChar p (j+1) == '-' then
        (atByte p j ≤ b && b ≤ atByte p (j+2)) || scan k (j+3)
      else atByte p j == b || scan k (j+1)
  return (scan (stop-i) (if neg then i+2 else i+1)) != neg

inductive Cap where
  | opened (start : Nat)
  | span (start stop : Nat)
  | pos (index : Nat)
  deriving Inhabited, Repr

structure Hit where
  start : Nat
  stop : Nat
  caps : List Cap
  deriving Inhabited, Repr

def closeLast : List Cap → Nat → Option (List Cap)
  | [], _ => none
  | c :: cs, stop =>
    match closeLast cs stop with
    | some rest => some (c :: rest)
    | none => match c with
              | .opened start => some (.span start stop :: cs)
              | _ => none

def sameAt (s p : Bytes) (si pi len : Nat) : Bool :=
  si + len ≤ s.size && pi + len ≤ p.size && s.extract si (si+len) == p.extract pi (pi+len)

def balancedEnd (s : Bytes) (i a b : Nat) : Option Nat :=
  let rec scan : Nat → Nat → Nat → Option Nat
    | 0, _, _ => none
    | k+1, j, d =>
      let c := atByte s j
      if c == b then (if d == 1 then some (j+1) else scan k (j+1) (d-1))
      else scan k (j+1) (if c == a then d+1 else d)
  if i < s.size && atByte s i == a then scan (s.size-i-1) (i+1) 1 else none

def runLength (s : Bytes) (i : Nat) (accept : Nat → Bool) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, n => n
    | k+1, j, n => if accept (atByte s j) then go k (j+1) (n+1) else n
  go (s.size-i) i 0

def firstHit {α : Type} (f : Nat → R (Option α)) (tries : Nat) (i : Nat) : R (Option α) :=
  match tries with
  | 0 => .ok none
  | n+1 => do
    match ← f i with
    | none => firstHit f n (i+1)
    | some h => return some h

def matchHere (s p : Bytes) (start : Nat) : Nat → Nat → Nat → List Cap → R (Option Hit)
  | 0, _, _, _ => .error "pattern too complex"
  | k+1, i, j, caps => do
    if j ≥ p.size then
      if caps.any (fun | .opened _ => true | _ => false) then throw "unfinished capture"
      return some ⟨start, i, caps⟩
    let next := matchHere s p start k
    let c := atChar p j
    if c == '$' && j+1 == p.size then
      if i == s.size then return ← next i (j+1) caps else return none
    if c == '(' then
      if caps.length ≥ 32 then throw "too many captures"
      if atChar p (j+1) == ')' then return ← next i (j+2) (caps ++ [.pos (i+1)])
      return ← next i (j+1) (caps ++ [.opened i])
    if c == ')' then
      match closeLast caps i with
      | some cs => return ← next i (j+1) cs
      | none => throw "invalid pattern capture"
    if c == '%' then
      if j+1 ≥ p.size then throw "malformed pattern (ends with '%')"
      let e := atChar p (j+1)
      if e == 'b' then
        if j+3 ≥ p.size then throw "malformed pattern (missing arguments to '%b')"
        match balancedEnd s i (atByte p (j+2)) (atByte p (j+3)) with
        | some stop => return ← next stop (j+4) caps
        | none => return none
      if e == 'f' then
        if atChar p (j+2) != '[' then throw "missing '[' after '%f' in pattern"
        let stop ← setEnd p (j+2)
        if inSet p (j+2) stop (if i == 0 then 0 else atByte s (i-1)) ||
           !(inSet p (j+2) stop (atByte s i)) then return none
        return ← next i stop caps
      if e.isDigit then
        let n := e.toNat - 48
        match caps[n-1]? with
        | some (.span a b) =>
          if n == 0 then throw "invalid capture index %0"
          if sameAt s s i a (b-a) then return ← next (i+(b-a)) (j+2) caps
          return none
        | some (.pos _) => if n == 0 then throw "invalid capture index %0" else return none
        | _ => throw ("invalid capture index %" ++ String.singleton e)
    let stop ← if c == '[' then setEnd p j else pure (if c == '%' then j+2 else j+1)
    let accepts := fun b =>
      if c == '.' then true else if c == '[' then inSet p j stop b
      else if c == '%' then matchClass b (atChar p (j+1)) else atByte p j == b
    let once := i < s.size && accepts (atByte s i)
    match atChar p stop with
    | '?' =>
      if once then
        if let some h ← next (i+1) (stop+1) caps then return some h
      next i (stop+1) caps
    | '*' | '+' | '-' =>
      let mx := runLength s i accepts
      let need := if atChar p stop == '+' then 1 else 0
      if mx < need then return none
      let asc := atChar p stop == '-'
      firstHit (fun t => next (i + (if asc then need+t else mx-t)) (stop+1) caps) (mx-need+1) 0
    | _ => if once then next (i+1) stop caps else return none

def find (s p : Bytes) (init : Nat := 0) (plain : Bool := false)
    (autoPlain : Bool := true) : R (Option Hit) := do
  if init > s.size then return none
  let literal := plain || (autoPlain && !p.any (fun b => "^$*+?.([%-".toList.contains (Char.ofNat b.toNat)))
  if literal then
    return ← firstHit (fun i => pure (if sameAt s p i 0 p.size then some ⟨i, i+p.size, []⟩ else none))
      (s.size-init+1) init
  let anchor := atChar p 0 == '^'
  firstHit (fun i => matchHere s p i (p.size+3) i (if anchor then 1 else 0) [])
    (if anchor then 1 else s.size-init+1) init

end Fblog.LuaPat
