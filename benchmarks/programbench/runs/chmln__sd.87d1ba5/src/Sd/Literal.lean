import Sd.Types
namespace Sd.Literal
open Sd.Types

structure Needle where
  data : ByteArray
  fail : Array Nat

-- Follow the prefix links; each move strictly shortens the prefix.
private def feed (p : ByteArray) (fail : Array Nat) (b : UInt8) : Nat → Nat → Nat
  | 0, _ => 0
  | f+1, q =>
    if p[q]? == some b then q+1
    else if q == 0 then 0 else feed p fail b f (fail[q-1]?.getD 0)

def prepare (bs : ByteArray) : Needle := Id.run do
  let mut tbl := #[0]
  let mut q := 0
  for i in [1:bs.size] do
    q := feed bs tbl bs[i]! (q+1) q
    tbl := tbl.push q
  return ⟨bs,tbl⟩

-- Recognize concatenations of exact atoms; the general VM handles the rest.
private def collect : Rx → ByteArray → Option ByteArray
  | .epsilon, acc => some acc
  | .lit c f, acc => if f.insensitive then none else some (acc ++ (String.singleton c).toUTF8)
  | .cls (.single c) f, acc => if f.insensitive then none else
      if f.unicode then some (acc ++ (String.singleton c).toUTF8)
      else some (acc.push (UInt8.ofNat c.toNat))
  | .cat a b, acc => (collect a acc).bind (collect b)
  | _, _ => none

def ofExpr? (r : Rx) : Option Needle := (collect r ByteArray.empty).map prepare

private def splice (buf : ByteArray) (src : ByteArray) (lo hi : Nat) : ByteArray :=
  if hi <= lo then buf else src.copySlice lo buf buf.size (hi-lo) false

def replace (n : Needle) (repl input : ByteArray) (limit : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut last := 0
  let mut count := 0
  if n.data.isEmpty then
    for i in [:(input.size+1)] do
      out := splice out input last i ++ repl
      last := i
      count := count+1
      if count == limit then break
  else
    let mut q := 0
    for i in [:input.size] do
      q := feed n.data n.fail input[i]! (q+1) q
      if q == n.data.size then
        let e := i+1
        out := splice out input last (e-q) ++ repl
        last := e
        q := 0
        count := count+1
        if count == limit then break
  if count == 0 then return input
  return splice out input last input.size

end Sd.Literal
