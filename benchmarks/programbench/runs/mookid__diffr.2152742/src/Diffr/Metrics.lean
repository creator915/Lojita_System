import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import Diffr.Types
import Diffr.Refine
import Diffr.Filter
namespace Diffr.Metrics
open LojitaCtx.Posix Diffr.Types

private def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))

def now : FreeSys CoreCaps Nat := do
  match ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock with
  | .ok ns => return ns
  | _ => return 0

structure Times where
  hunk : Nat := 0
  search : Nat := 0
  project : Nat := 0

private abbrev Metered := StateT Times (FreeSys CoreCaps)

private def timedFlush (choose : Refine.Sequence) (project : Refine.Project)
    (cfg : Filter.Config) (s : Filter.Chunk) : Metered Filter.Chunk := fun t => do
  match s.block with
  | none => return (s, t)
  | some block =>
    let h ← now
    let ls := block.revLines.reverse
    let (old, new) := Filter.sides ls
    let p := Refine.prepare old new
    let a ← now
    let seq := choose p.xs p.ys cfg.threshold
    let b ← now
    let oldMask := project p.xs seq
    let newMask := project p.ys seq
    let c ← now
    let (oldOut, newOut) := Refine.draw cfg.colors p oldMask newMask
    let next := Filter.combine cfg.colors block.numbers ls oldOut newOut s.revOut
    let e ← now
    return (next, ⟨t.hunk + (e-h), t.search + (b-a), t.project + (c-b)⟩)

def process (choose : Refine.Sequence) (project : Refine.Project)
    (cfg : Filter.Config) (s : Filter.Chunk) (lines : List Bytes) (eof : Bool) : Metered Filter.Chunk := do
  let finishBlock := timedFlush choose project cfg
  let result ← lines.foldlM (Filter.feedM cfg finishBlock) s
  if eof then finishBlock result else pure result

private def pad (c : Char) (len : Nat) (s : String) : String :=
  String.ofList (List.replicate (len - s.length) c) ++ s

private def pct (ms total : Nat) : String :=
  if total == 0 then "(NaN%)"
  else
    let n := (ms*100000 + total/2)/total
    "(" ++ toString (n/1000) ++ "." ++ pad '0' 3 (toString (n%1000)) ++ "%)"

def report (t : Times) (duration : Nat) : Bytes :=
  let total := duration / 1000000
  let line := fun title ms => pad ' ' 35 title ++ pad ' ' 16 (toString ms)
  let part := fun title n =>
    let ms := n / 1000000
    line title ms ++ pad ' ' 16 (pct ms total) ++ "\n"
  b (part "hunk processing time (ms)" t.hunk ++
     part "-- compute lcs (ms)" t.search ++
     part "-- optimize lcs (ms)" t.project ++
     line "total processing time (ms)" total ++ "\n")

end Diffr.Metrics
