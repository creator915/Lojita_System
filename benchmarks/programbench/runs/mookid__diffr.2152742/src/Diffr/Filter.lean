import LojitaCtx.Posix.Types
import Diffr.Types
import Diffr.Numbers
import Diffr.Refine
namespace Diffr.Filter
open LojitaCtx.Posix Diffr.Types

structure Config where
  colors : Colors
  style : Option NumStyle
  threshold : Nat
  debug : Bool

structure Block where
  numbers : Option Numbers.Counter
  revLines : List Bytes := []

structure Chunk where
  block : Option Block := none
  revOut : List Bytes := []
  failed : Bool := false

-- SGR is ignored when reading the patch's grammar. Outside the hunk the
-- original byte stream, not this parsing view, is written back.
private def stripLoop : Bytes → Bytes → Option Bytes → Bytes
  | [], rev, none => rev.reverse
  | [], rev, some esc => rev.reverse ++ esc.reverse
  | x :: tl, rev, some esc =>
    if x == 109 then stripLoop tl rev none else stripLoop tl rev (some (x :: esc))
  | 27 :: 91 :: tl, rev, none => stripLoop tl rev (some [91,27])
  | x :: tl, rev, none => stripLoop tl (x :: rev) none

def strip (bs : Bytes) : Bytes :=
  if bs.contains 27 then stripLoop bs [] none else bs

def sides (ls : List Bytes) : List Bytes × List Bytes := Id.run do
  let mut old := []
  let mut added := []
  for l in ls do
    match l with
    | 45 :: bs => old := bs :: old
    | 43 :: bs => added := bs :: added
    | _ => pure ()
  return (old.reverse, added.reverse)

private def numbered (c : Option Numbers.Counter) (tag : UInt8) (colors : Colors) :
    Option (Bytes × Option Numbers.Counter) :=
  if tag == 92 then some ([], c)
  else match c with
    | none => some ([], none)
    | some n => (Numbers.step n tag colors).map fun (s, n') => (s, some n')

def combine (colors : Colors) (cnt : Option Numbers.Counter)
    (lines old new : List Bytes) (acc : List Bytes) : Chunk :=
  match lines with
  | [] => {revOut := acc}
  | l :: ls =>
    let k := l.headD 0
    match numbered cnt k colors with
    | none => {revOut := acc, failed := true}
    | some (margin, next) =>
      if k == 45 then combine colors next ls (old.drop 1) new ((margin ++ old.headD []) :: acc)
      else if k == 43 then combine colors next ls old (new.drop 1) ((margin ++ new.headD []) :: acc)
      else combine colors next ls old new ((margin ++ Refine.paintEnd [] l) :: acc)

def flush (choose : Refine.Sequence) (project : Refine.Project) (cfg : Config) (s : Chunk) : Chunk :=
  match s.block with
  | none => s
  | some blk =>
    let ls := blk.revLines.reverse
    let (old, new) := sides ls
    let (left, right) := Refine.render choose project cfg.colors cfg.threshold old new
    combine cfg.colors blk.numbers ls left right s.revOut

def feedM {M : Type → Type} [Monad M] (cfg : Config) (finishBlock : Chunk → M Chunk)
    (s : Chunk) (line : Bytes) : M Chunk := do
  if s.failed then return s
  let clean := strip line
  let k := clean.headD 0
  if let some blk := s.block then
    if k == 45 || k == 43 || k == 32 || k == 92 then
      return {s with block := some {blk with revLines := clean :: blk.revLines}}
  let s ← if s.block.isSome then finishBlock s else pure s
  if s.failed then return s
  let blk := if k == 64 then some {numbers := cfg.style.map fun style => Numbers.init style clean} else none
  return {block := blk, revOut := (Refine.paintEnd [] line) :: s.revOut}

def feedLine (choose : Refine.Sequence) (project : Refine.Project) (cfg : Config) (s : Chunk) (line : Bytes) : Chunk :=
  Id.run (feedM cfg (fun st => pure (flush choose project cfg st)) s line)

end Diffr.Filter
