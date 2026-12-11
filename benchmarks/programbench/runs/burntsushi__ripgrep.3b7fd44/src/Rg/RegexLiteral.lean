import Rg.RegexAst
import Rg.Types
import LojitaCtx.Posix.Types
namespace Rg.RegexLiteral
open Rg.RegexAst Rg.Types LojitaCtx.Posix

private def collect : Rx → Array UInt8 → Option (Array UInt8)
  | .empty, acc => some acc
  | .cat l r, acc => (collect l acc).bind (collect r)
  | .lit u false n, acc =>
    if u && n ≥ 128 then
      some ((String.utf8EncodeChar (Char.ofNat n)).foldl Array.push acc)
    else some (acc.push (UInt8.ofNat n))
  | _, _ => none

-- Prefix fallback is strictly decreasing. Across a scan it executes at most
-- as many backwards steps as the number of earlier successful extensions.
private def step (pat : Array UInt8) (fallback : Array Nat) (b : UInt8) :
    Nat → Nat → Nat
  | 0, _ => 0
  | k+1, j =>
    if pat[j]? == some b then j+1
    else if j == 0 then 0
    else step pat fallback b k (fallback[j-1]?.getD 0)

private def table (p : Array UInt8) : Array Nat := Id.run do
  let mut t := #[0]
  let mut j := 0
  for i in [1:p.size] do
    j := step p t (p[i]?.getD 0) (j+1) j
    t := t.push j
  return t

private def scan (pat : Array UInt8) (t : Array Nat) :
    Bytes → Nat → Nat → List Hit → List Hit
  | [], _, _, rev => rev.reverse
  | b :: bs, i, j, rev =>
    let h := step pat t b (j+1) j
    let z := i+1
    if h == pat.size then
      let l := z-pat.size
      scan pat t bs z 0 (⟨l,z,[("0",l,z)]⟩ :: rev)
    else scan pat t bs z h rev

def specialize (r : Rx) : Option Finder := do
  let p ← collect r #[]
  if p.isEmpty then none
  else
    let t := table p
    return fun data => scan p t data 0 0 []

end Rg.RegexLiteral
