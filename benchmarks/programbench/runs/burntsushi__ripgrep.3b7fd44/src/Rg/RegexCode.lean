import Rg.RegexAst
import Rg.RegexChar
namespace Rg.RegexCode
open Rg.RegexAst Rg.RegexChar

inductive Inst where
  | accept
  | eat (unicode : Bool) (test : Nat → Bool) (next : Nat)
  | span (unicode : Bool) (test : Nat → Bool) (lo : Nat) (hi : Option Nat) (greedy : Bool) (next : Nat)
  | guard (test : Guard) (next : Nat)
  | save (slot next : Nat)
  | split (preferred fallback : Nat)
  deriving Inhabited

structure Program where
  ins : Array Inst
  entry : Nat

private abbrev M := StateM (Array Inst)
private def emit (i : Inst) : M Nat := do
  let k := (← get).size
  modify (·.push i)
  return k

private def choice (g : Bool) (a b : Nat) : Inst := if g then .split a b else .split b a

private def nullable : Rx → Bool
  | .empty | .anchor _ => true
  | .lit .. | .cls .. => false
  | .cat a b => nullable a && nullable b
  | .alt a b => nullable a || nullable b
  | .rep r lo _ _ => lo == 0 || nullable r
  | .cap _ r => nullable r

-- Bound expansion work as well as instruction count, even for counted empty bodies.
private def cost (lim : Nat) : Rx → Nat
  | .cat a b | .alt a b => min lim (cost lim a + cost lim b + 1)
  | .cap _ r => min lim (2 + cost lim r)
  | .rep r lo hi _ => min lim ((1 + cost lim r) * (hi.getD (max lo 1)) + 2)
  | _ => 1

private def unconditional (a : Array Inst) : Nat → Nat → Bool
  | 0, _ => false
  | k+1, j => match a[j]? with
    | some .accept => true
    | some (.save _ s) => unconditional a k s
    | _ => false

private def endSpan (r : Rx) (lo : Nat) (hi : Option Nat) (g : Bool) (next : Nat) : M (Option Nat) := do
  let a ← get
  if !unconditional a (a.size+1) next then return none
  match r with
  | .cls uc p => return some (← emit (.span uc p lo hi g next))
  | .lit uc ci n =>
    let key := foldN uc n
    let p := if ci then fun v => foldN uc v == key else (· == n)
    return some (← emit (.span uc p lo hi g next))
  | _ => return none

private def build : Rx → Nat → M Nat
  | .empty, next => pure next
  | .lit uc ci n, next =>
    if ci then
      let key := foldN uc n
      emit (.eat uc (fun v => foldN uc v == key) next)
    else emit (.eat uc (· == n) next)
  | .cls uc p, next => emit (.eat uc p next)
  | .anchor p, next => emit (.guard p next)
  | .cat a b, next => do let j ← build b next; build a j
  | .alt a b, next => do let l ← build a next; let r ← build b next; emit (.split l r)
  | .cap k r, next => do
    let z ← emit (.save (2*k+1) next)
    let h ← build r z
    emit (.save (2*k) h)
  | .rep r lo (some hi) greedy, next => do
    if let some j ← endSpan r lo (some hi) greedy next then return j
    let mut j := next
    for _ in [:(hi-lo)] do
      let a ← build r j
      j ← emit (choice greedy a next)
    for _ in [:lo] do
      j ← build r j
    return j
  | .rep r lo none greedy, next => do
    if let some j ← endSpan r lo none greedy next then return j
    let s ← emit (.split next next)
    let a ← build r s
    modify (·.setIfInBounds s (choice greedy a next))
    if lo == 0 then
      if nullable r then
        -- (e+)? gives a nullable body a first, capture-producing empty iteration.
        return ← emit (choice greedy a next)
      return s
    let mut j := a
    for _ in [:(lo-1)] do
      j ← build r j
    return j

def assemble (r : Rx) (byteLimit : Nat) : Except String Program := do
  let lim := min 2000000 (byteLimit / 24)
  if cost (lim+1) r > lim then
    throw ("rg: compiled regex exceeds size limit of " ++ toString byteLimit ++ "\n")
  let (entry, ins) := (build r 0).run #[.accept]
  return ⟨ins,entry⟩

end Rg.RegexCode
