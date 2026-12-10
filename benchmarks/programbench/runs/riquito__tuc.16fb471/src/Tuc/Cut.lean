import Tuc.Types
import Tuc.Split
namespace Tuc.Cut
open Tuc.Types Tuc.Split

def term (c : Config) : UInt8 := if c.zero then 0 else 10

private def err (msg : String) (out : B := []) : Result :=
  { code := 1, err := "Error: " ++ msg ++ "\n", out }

def panicAt (loc msg : String) : Result :=
  { code := 134, err := "\nthread 'main' (PID) panicked at " ++ loc ++ ":\n" ++ msg ++
    "\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n" }

private def noCount (loc : String) : Result :=
  panicAt ("/workspace/src/cut_str.rs:" ++ loc) "We didn't use an extract function that counted the number of fields"

def noBounds : Result :=
  panicAt "src/bounds/userboundslist.rs:50:14" "UserBoundsList must contain at least one UserBounds"

private def isFast (c : Config) : Bool :=
  c.mode == .fields && c.delim.length == 1 && c.regex.isNone && c.replaceDelim.isNone &&
  !c.greedy && !c.compress && !c.complement && !c.json

private def pos (n : Nat) (i : Int) : Int := if i < 0 then (n : Int) + i + 1 else i

private def oob (i : Int) := "Out of bounds: " ++ toString i

-- Resolve the left endpoint strictly; the literal-byte cutter saturates the right endpoint.
def resolve (fast : Bool) (n : Nat) (b : Bound) : Except String Span := do
  let a := b.lo.getD 1
  let z := b.hi.getD (n : Int)
  let lo := pos n a
  let hi := pos n z
  if lo < 1 || lo > (n : Int) then throw (oob a)
  if !fast && (hi < 1 || hi > (n : Int)) then
    throw (oob z)
  let h := max 1 (min n hi.toNat)
  if lo.toNat > h then throw "Field left value cannot be greater than right value"
  return (lo.toNat - 1,h - 1)

private def inBounds (n : Nat) (b : Bound) : Bool :=
  b.lo.all (fun i => i.natAbs ≤ n) && b.hi.all (fun i => i.natAbs ≤ n)

private def singleton (b : Bound) : Bool :=
  b.hi == some (b.lo.getD 1)

inductive Item where
  | span (a b : Nat)
  | slice (start stop : Nat)
  | fallback (v : B)
  | lit (v : B)
  | bad (why : String)
  deriving Inhabited

private def emitSpan (flat : Bool) (a z : Nat) (acc : Array Item) : Array Item := Id.run do
  if !flat then return acc.push (.span a z)
  let mut xs := acc
  for i in [a:z+1] do xs := xs.push (.span i i)
  return xs

private def items (c : Config) (n : Nat) (flat fast : Bool) : Array Item := Id.run do
  let mut xs := #[]
  for p in c.pieces do
    match p with
    | .lit v => xs := xs.push (.lit v)
    | .field b =>
      match resolve fast n b with
      | .ok (a,z) =>
        if c.complement then
          if a != 0 then xs := emitSpan flat 0 (a-1) xs
          if z+1 < n then xs := emitSpan flat (z+1) (n-1) xs
        else xs := emitSpan flat a z xs
      | .error e =>
        if !c.complement && (!flat || singleton b) then
          match b.fallback <|> c.fallback with
          | some v => xs := xs.push (.fallback v)
          | none => xs := xs.push (.bad e)
  return xs

private def nibble (n : Nat) : UInt8 := (if n < 10 then n+48 else n+87).toUInt8

private def escape (x : UInt8) : B :=
  match x.toNat with
  | 34 | 92 => [92,x]
  | 8 => [92,98]
  | 9 => [92,116]
  | 10 => [92,110]
  | 12 => [92,102]
  | 13 => [92,114]
  | n => if n < 32 then [92,117,48,48,nibble (n/16),nibble (n%16)] else [x]

private def quote (v : B) : B := 34 :: (v.flatMap escape ++ [34])

private def printItems (c : Config) (t : Table) (items : Array Item) : Result := Id.run do
  let mut count := items.foldl (fun n it => match it with | .lit _ => n | _ => n+1) 0
  let joiner := if c.json then [44] else if c.join then c.replaceDelim.getD (if c.mode == .chars then [] else c.delim) else []
  let mut rev : List B := if c.json then [[91]] else []
  for it in items do
    match it with
    | .lit v => rev := v::rev
    | .bad why => return err why rev.reverse.flatten
    | _ =>
      if let .slice l r := it then
        let why := if l > t.data.size then "range start index " ++ toString l
                   else "range end index " ++ toString r
        if l > t.data.size || r > t.data.size then
          return panicAt "/workspace/src/cut_str.rs:241:18"
            (why ++ " out of range for slice of length " ++ toString t.data.size)
      let v := match it with
        | .span a b => t.range a b
        | .slice l r => t.slice l r
        | .fallback f => f
        | _ => []
      let v := if c.mode == .chars then v else
        match c.replaceDelim with
        | some rep => Tuc.Split.replace c v rep
        | none => if c.json then Tuc.Split.replace c v [44] else v
      rev := (if c.json then quote v else v)::rev
      count := count - 1
      if count != 0 then rev := joiner :: rev
  let tail := if c.json then [93,term c] else [term c]
  return {out := (tail::rev).reverse.flatten}

-- A counted traversal is used for JSON, regular expressions and complements.
private def countedRecord (c : Config) (t : Table) : Result := Id.run do
  if t.data.isEmpty then return { out := if c.onlyDelim then [] else [term c] }
  let n := t.cells.size
  let fast := isFast c
  let invalid := c.pieces.any fun | .field b => !(inBounds n b) | _ => false
  if c.onlyDelim then
    if !fast && invalid then return noCount "179:14"
    if n < 2 then return {}
  if c.complement && invalid then return noCount "197:46"
  let flat := c.mode == .chars || c.json
  if flat && invalid && c.pieces.any (fun | .field b => !(singleton b) | _ => false) then
    return noCount "224:22"
  let xs := items c n flat fast
  if xs.isEmpty && c.complement then return err "the complement is empty" (if c.json then [91] else [])
  if !xs.any (fun | .lit _ => false | _ => true) then return noBounds
  return printItems c t xs

-- The literal cutter walks positive endpoints from the left and negative
-- endpoints from the right. These walks can disagree on overlapping
-- multi-byte delimiters; an incomplete forward walk does not start a
-- reverse walk. Only endpoint offsets (never previous record bytes) persist.
abbrev Endpoints := Array Span

private def extremes (c : Config) : Nat × Nat :=
  c.pieces.foldl (fun acc p => match p with
    | .lit _ => acc
    | .field b =>
      ([b.lo.getD 1, b.hi.getD 0] : List Int).foldl (fun (l,r) (i : Int) =>
        if i < 0 then (l,max r i.natAbs) else (max l i.toNat,r)) acc) (0,0)

private def reverseEnds (c : Config) (t : Table) (limit : Nat) : Endpoints := Id.run do
  if limit == 0 then return #[]
  if c.delim.length ≤ 1 then return (t.cells.extract (t.cells.size-limit) t.cells.size).reverse
  let a := t.data.data.toList.reverse
  let m := literals c.delim.reverse a
  let rev := fromMatches a.toByteArray (if c.greedy then merged m else m)
  return (rev.cells.extract 0 limit).map fun (l,r) => (t.data.size-r,t.data.size-l)

private def locate (f r : Endpoints) (i : Int) : Except String Span :=
  match (if i < 0 then r else f)[i.natAbs-1]? with
  | none => .error (oob i)
  | some p => .ok p

private def byteInterval (t : Table) (neg : Endpoints) (b : Bound) : Except String Item := do
  let l := (← locate t.cells neg (b.lo.getD 1)).1
  let r ← match b.hi with
    | none => pure t.data.size
    | some i => Prod.snd <$> locate t.cells neg i
  if l > r then throw "Field left value cannot be greater than right value"
  return .slice l r

def stepRecord (c : Config) (prev : Endpoints) (bs : B) : Endpoints × Result := Id.run do
  let t := table c bs
  if t.data.isEmpty || isFast c || c.mode == .chars || c.json || c.complement || c.onlyDelim || c.regex.isSome then
    return (prev, countedRecord c t)
  let (posCount,negCount) := extremes c
  let neg := if posCount > t.cells.size then prev else reverseEnds c t negCount
  let xs := c.pieces.toArray.map fun
    | .lit v => Item.lit v
    | .field b =>
      match byteInterval t neg b with
      | .ok it => it
      | .error why => match b.fallback <|> c.fallback with
        | some v => .fallback v
        | none => .bad why
  return (neg, printItems c t xs)

end Tuc.Cut
