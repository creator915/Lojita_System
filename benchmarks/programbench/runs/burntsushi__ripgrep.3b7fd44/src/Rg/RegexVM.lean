import Rg.RegexAst
import Rg.RegexCode
import Rg.RegexInput
import Rg.Types
import LojitaCtx.Posix.Types
import Std.Data.HashMap.Basic
namespace Rg.RegexVM
open Rg.RegexAst Rg.RegexCode Rg.RegexInput Rg.Types LojitaCtx.Posix

private abbrev Slots := Array (Option Nat)
private structure Thread where
  pc : Nat
  pos : Nat
  slots : Slots

-- Captures affect the output, never the future control flow. At a fixed
-- (split, byte offset) only the first priority-ordered thread needs to run.
private structure Seen where
  tab : Std.HashMap Nat Nat := {}
  furthest : Nat := 0

private def extendRun (a : Tape) (uc : Bool) (p : Nat → Bool) :
    Nat → Nat → Nat → Nat × Nat
  | 0, i, count => (i,count)
  | k+1, i, count =>
    let (v,w) := fetch a i uc
    if v != invalid && p v then extendRun a uc p k (i+w) (count+1) else (i,count)

private def walk (pg : Program) (a : Tape) (start : Nat) :
    Nat → List Thread → Seen → Option Thread × Seen
  | 0, _, m => (none,m)
  | _+1, [], m => (none,m)
  | fuel+1, t :: more, m =>
    match pg.ins[t.pc]? with
    | none => walk pg a start fuel more m
    | some .accept => (some t,m)
    | some (.eat uc p j) =>
      let (v,w) := fetch a t.pos uc
      if v != invalid && p v then
        walk pg a start fuel (⟨j,t.pos+w,t.slots⟩ :: more) m
      else walk pg a start fuel more m
    | some (.span uc p lo hi g j) =>
      let avail := a.size-t.pos
      if avail < lo then walk pg a start fuel more m
      else
        let lim := if g then min avail (hi.getD avail) else lo
        let (pos,n) := extendRun a uc p lim t.pos 0
        if n ≥ lo then walk pg a start fuel (⟨j,pos,t.slots⟩ :: more) m
        else walk pg a start fuel more m
    | some (.guard p j) =>
      if allows a t.pos p then walk pg a start fuel (⟨j,t.pos,t.slots⟩ :: more) m
      else walk pg a start fuel more m
    | some (.save slot j) =>
      let ns := t.slots.setIfInBounds slot (some t.pos)
      walk pg a start fuel (⟨j,t.pos,ns⟩ :: more) m
    | some (.split x y) =>
      let key := t.pos * pg.ins.size + t.pc
      if m.tab[key]?.any (fun epoch => epoch == start || t.pos != start) then
        walk pg a start fuel more m
      else
        let m' : Seen := ⟨m.tab.insert key start, max m.furthest t.pos⟩
        walk pg a start fuel (⟨x,t.pos,t.slots⟩ :: ⟨y,t.pos,t.slots⟩ :: more) m'

private def makeHit (start : Nat) (t : Thread) (names : List (Nat × String)) : Hit :=
  let caps := names.foldl (init := []) fun xs (k,name) =>
    match t.slots[2*k]?.join, t.slots[2*k+1]?.join with
    | some l, some r =>
      let ys := (toString k,l,r) :: xs
      if name.isEmpty then ys else (name,l,r) :: ys
    | _, _ => xs
  ⟨start,t.pos, ("0",start,t.pos) :: caps.reverse⟩

private def releaseBefore (m : Seen) (i : Nat) : Seen :=
  if m.furthest ≤ i then {} else m

private def search (pg : Program) (a : Tape) (raw : Bool) (names : List (Nat × String))
    (emptySlots : Slots) (budget : Nat) :
    Nat → Nat → Option Nat → List Hit → Seen → List Hit
  | 0, _, _, hits, _ => hits.reverse
  | k+1, i, prevEnd, hits, m =>
    if i > a.size then hits.reverse
    else
      let (found,m') := walk pg a i budget [⟨pg.entry,i,emptySlots⟩] m
      match found with
      | none =>
        let j := i + (if raw then 1 else (scalar a i).2)
        search pg a raw names emptySlots budget k j prevEnd hits (releaseBefore m' i)
      | some t =>
        let z := t.pos
        let hits' := if z == i && prevEnd == some i then hits else makeHit i t names :: hits
        let j := if z != i then z else i + 1
        -- Any probed position strictly beyond z belongs to an already exhausted branch.
        -- At z itself the next search gets a fresh epoch (including for nullable loops).
        search pg a raw names emptySlots budget k j (some z) hits' (releaseBefore m' z)

def finder (pg : Program) (raw : Bool) (groups : List (Nat × String)) : Finder :=
  let slots : Slots := Array.replicate (if groups.isEmpty then 0 else 2*(groups.length+1)) none
  fun bs =>
    let a := bs.toArray
    -- Between two splits the control graph is acyclic. Each first visit to a
    -- split schedules at most two such paths; each duplicate takes one pop.
    let n := pg.ins.size+1
    let budget := (2*n*(a.size+1)+3)*(n+1)
    search pg a raw groups slots budget (a.size+2) 0 none [] {}

end Rg.RegexVM
