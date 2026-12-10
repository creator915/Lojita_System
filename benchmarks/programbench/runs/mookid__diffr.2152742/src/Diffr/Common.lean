import Std.Data.Iterators
namespace Diffr.Common

-- A box of the edit graph, with indices relative to the two input arrays.
private structure Box where
  x : Nat
  y : Nat
  n : Nat
  m : Nat

private structure Snake where
  x : Nat
  y : Nat
  len : Nat

private def scan (a b : Array Nat) (box : Box) (back : Bool) (x y : Nat) : Nat :=
  go (min (box.n - x) (box.m - y)) 0
where
  go : Nat → Nat → Nat
    | 0, count => count
    | t+1, count =>
      let i := if back then box.n-1-(x+count) else x+count
      let j := if back then box.m-1-(y+count) else y+count
      if a[box.x+i]! == b[box.y+j]! then go t (count+1) else count

-- Advance a frontier one edit, then consume consecutive equal tokens.
-- On path t the diagonal number is 2*t-d. Forward and reverse frontiers
-- visit diagonals in opposite order, with opposite biases on predecessor ties.
private def wave (a b : Array Nat) (box : Box) (base d : Nat) (back : Bool)
    (cur other : Array Nat) : Array Nat × Option Snake := Id.run do
  let mut v := cur
  let odd := box.n % 2 != box.m % 2
  let canMeet := if back then !odd else odd && d > 0
  let bound := if back then d else d-1
  for j in [:d+1] do
    let t := if back then d-j else j
    let p := base+2*t-d
    let fromLeft := v[p-1]!
    let fromRight := v[p+1]!
    let x := if t == 0 || (t != d && (if back then fromLeft ≤ fromRight else fromLeft < fromRight))
             then fromRight else fromLeft + 1
    let y := x+d-2*t
    let len := scan a b box back x y
    let last := x+len
    v := v.set! p last
    let hi := box.n + d
    let lo := box.m + 2*t
    if canMeet && hi ≤ lo+bound && lo ≤ hi+bound then
      if last + other[base+hi-lo]! ≥ box.n then
        let sn := if back then Snake.mk (box.n-last) (box.m-(y+len)) len else ⟨x,y,len⟩
        return (v, some sn)
  return (v, none)

private def middle (a b : Array Nat) (box : Box) (threshold : Nat) : Option Snake := Id.run do
  let full := (box.n + box.m + 1)/2
  let limit := if threshold == 0 then full else min full (threshold-1)
  if max box.n box.m - min box.n box.m > 2*limit then return none
  let base := limit+1
  let mut forward := Array.replicate (2*limit+3) 0
  let mut reverse := Array.replicate (2*limit+3) 0
  for d in [:limit+1] do
    let (f, s) := wave a b box base d false forward reverse
    if s.isSome then return s
    forward := f
    let (r, s) := wave a b box base d true reverse forward
    if s.isSome then return s
    reverse := r
  return none

private def pushSpan (out a : Array Nat) (start size : Nat) : Array Nat := Id.run do
  let mut acc := out
  for i in [start:start+size] do
    acc := acc.push a[i]!
  return acc

private def singleton (k : Nat) (vs : Array Nat) (start size th : Nat) (out : Array Nat) : Array Nat := Id.run do
  if th > 0 && size-1 > 2*(th-1) then return out
  for i in [start:start+size] do
    if vs[i]! == k then return out.push k
  return out

private def build (a b : Array Nat) (threshold : Nat) : Nat → Box → Array Nat → Array Nat
  | 0, _, out => out
  | k+1, r, out =>
    if r.n == 0 || r.m == 0 then out
    else if r.n == 1 then singleton a[r.x]! b r.y r.m threshold out
    else if r.m == 1 then singleton b[r.y]! a r.x r.n threshold out
    else match middle a b r threshold with
      | none => out
      | some snake =>
        let xe := snake.x+snake.len
        let ye := snake.y+snake.len
        if (snake.x == r.n && snake.y == r.m) || (xe == 0 && ye == 0) then
          if r.n ≤ r.m then pushSpan out a r.x r.n else pushSpan out b r.y r.m
        else
          let left := build a b threshold k ⟨r.x, r.y, snake.x, snake.y⟩ out
          let mid := pushSpan left a (r.x+snake.x) snake.len
          build a b threshold k ⟨r.x+xe, r.y+ye, r.n-xe, r.m-ye⟩ mid

def sequence (old new : Array Nat) (threshold : Nat) : Array Nat :=
  build old new threshold (old.size + new.size + 1) ⟨0, 0, old.size, new.size⟩ #[]

end Diffr.Common
