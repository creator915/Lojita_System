import Std.Data.Iterators
namespace Diffr.Projection

private def spanMask (n start len : Nat) : Array Bool := Id.run do
  let mut out := Array.replicate n false
  for i in [start:start + len] do
    out := out.set! i true
  return out

-- Extend a matched prefix, using the longest proper prefix/suffix on a miss.
-- Each retry strictly decreases k; each successful call increases it by at most one.
private def extendPrefix (pat border : Array Nat) (matched x : Nat) : Nat := Id.run do
  let mut k := matched
  for _ in [:matched + 1] do
    if pat[k]! == x then return k + 1
    if k == 0 then return 0
    k := border[k - 1]!
  return 0

-- Earliest one-block solution whose start is in the inclusive interval.
private def contiguous? (xs pat : Array Nat) (low high : Nat) : Option Nat := Id.run do
  if low > high then return none
  let m := pat.size
  let mut equal := true
  for j in [:m] do
    if xs[low + j]! != pat[j]! then
      equal := false
      break
  if equal then return some low
  if low == high then return none
  let mut border : Array Nat := (Array.emptyWithCapacity m).push 0
  for j in [1:m] do
    let k := extendPrefix pat border border[j - 1]! pat[j]!
    border := border.push k
  let mut k := 0
  for i in [low + 1:high + m] do
    k := extendPrefix pat border k xs[i]!
    if k == m then return some (i + 1 - m)
  return none

-- Row j only needs positions i in [left[j], rightRev[m-1-j]]. Use h=i-j
-- as column: matching i and then i+1 stays in the SAME column. Both band
-- endpoints in these coordinates are nondecreasing as j increases.
private def bandMask (xs pat left rightRev : Array Nat) (cells : Nat) : Array Bool := Id.run do
  let m := pat.size
  let mut adj := Array.replicate (xs.size - m + 1) 0
  let mut nextLo := 0
  let mut nextFresh := 0
  let mut trace := ByteArray.emptyWithCapacity cells
  for row in [:m] do
    let j := m - 1 - row
    let lo := left[j]!
    let hi := rightRev[row]!
    let x := pat[j]!
    -- Skipping i loses adjacency. fresh is the minimum number of further
    -- blocks if the first match for j must be STRICTLY to the right of i.
    let mut fresh := 2*m + 2
    for d in [:hi - lo + 1] do
      let i := hi - d
      let h := i - j
      let mut adjacent := fresh
      let mut tag : UInt8 := 0
      if xs[i]! == x then
        -- After taking i, the next row can continue at i+1 for free,
        -- unless i+1 is left of its band (forcing a new block).
        let tail := if row == 0 then (if i+1 == xs.size then 0 else 1)
                    else if h < nextLo then nextFresh else adj[h]!
        if tail + 2 ≤ fresh then
          -- A block costs two transitions; ending on a match saves one.
          tag := 2
          adjacent := tail
          fresh := tail + 2
        else if tail ≤ fresh then
          -- Take here only if it continues the preceding block.
          tag := 1
          adjacent := tail
      adj := adj.set! h adjacent
      trace := trace.push tag
    nextLo := lo - j
    nextFresh := fresh

  -- Take rather than skip on equal cost: this fixes the earliest possible
  -- next index, and the same rule then applies to the rest of the embedding.
  let mut out := Array.replicate xs.size false
  let mut pos := 0
  let mut base := trace.size
  for j in [:m] do
    let lo := left[j]!
    let hi := rightRev[m - 1 - j]!
    base := base - (hi - lo + 1)
    for i in [max lo pos:hi + 1] do
      let tag := trace[base + (hi - i)]!
      if tag == 2 || (tag == 1 && j != 0 && i == pos) then
        out := out.set! i true
        pos := i + 1
        break
  return out

/-- Mark a minimum-block embedding of `common`, preferring lexicographically
earlier indices after minimizing the trailing gap. If it isn't a subsequence, return a mask of all false.
For n input and m common tokens, time is O(n + W), where W is the sum of
the greedy band widths (at most m*(n-m+1) for a subsequence). Only the
trace uses W bytes; costs and other arrays occupy O(n) space. -/
def mask (tokens common : Array Nat) : Array Bool := Id.run do
  let n := tokens.size
  let m := common.size
  if m == 0 || m > n then return Array.replicate n false
  if m == n then return Array.replicate n (tokens == common)
  -- Among equally few matched runs prefer one ending at end-of-input.
  let mut suffix := true
  for j in [:m] do
    if tokens[n-m+j]! != common[j]! then
      suffix := false
      break
  if suffix then return spanMask n (n-m) m

  let mut left : Array Nat := Array.emptyWithCapacity m
  for i in [:n] do
    if tokens[i]! == common[left.size]! then
      left := left.push i
      if left.size == m then break
  if left.size != m then return Array.replicate n false
  -- No contiguous solution can end before this greedy last index.
  let firstStart := left[m - 1]! + 1 - m
  if firstStart == left[0]! then return spanMask n firstStart m

  let mut rightRev : Array Nat := Array.emptyWithCapacity m
  let mut cells := 0
  for d in [:n] do
    let i := n - 1 - d
    let j := m - 1 - rightRev.size
    if tokens[i]! == common[j]! then
      rightRev := rightRev.push i
      cells := cells + (i - left[j]! + 1)
      if rightRev.size == m then break
  if cells == m then
    return left.foldl (fun out i => out.set! i true) (Array.replicate n false)
  if let some start := contiguous? tokens common firstStart rightRev[m - 1]! then
    return spanMask n start m
  return bandMask tokens common left rightRev cells

end Diffr.Projection
