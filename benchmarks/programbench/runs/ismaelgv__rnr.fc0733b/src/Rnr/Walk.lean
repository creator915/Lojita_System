import Rnr.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.FsLib
import Std.Data.HashSet.Basic
namespace Rnr.Walk

open Rnr.Types LojitaCtx.Posix LojitaCtx.Io

abbrev Result := Except String (List String)

structure Pending where
  path : String
  depth : Nat

structure Collected where
  seen : Std.HashSet String := {}
  revPaths : List String := []

-- Path equality for duplicate elimination is lexical (not realpath).
-- Keep the original spelling for syscalls and results. In particular, ./a
-- differs from a, noninitial dots are ignored, and .. is *not* resolved.
private def sourceKey? (path : String) : Option String := do
  let raw := path.splitOn "/"
  let parts := raw.filter fun s => !s.isEmpty && s != "."
  let last ← parts.getLast?
  if last == ".." then none else
    let lead := if path.startsWith "/" then "/" else if raw.head? == some "." then "./" else ""
    some (lead ++ String.intercalate "/" parts)

private def collect (acc : Collected) (path : String) : Collected :=
  match sourceKey? path with
  | none => acc  -- no file name (e.g. . or ..): can walk it but not rename it
  | some key =>
    if acc.seen.contains key then acc
    else { seen := acc.seen.insert key, revPaths := path :: acc.revPaths }

private def statAt (path : String) (follow : Bool) : FreeSys CoreCaps (Ret StatObs) :=
  FreeSys.call (PolyOp.getAttr (.stat (.atPath none (b path) follow))).toSys hFs

-- Directory eligibility and directory descent are distinct: a link to a
-- directory needs -D to be renamed, even when not following it for walking.
private structure EntryInfo where
  dir : Bool
  descend : Bool

private def entryInfo (cfg : Config) (p : Pending) : FreeSys CoreCaps (Option EntryInfo) := do
  let followRoot := cfg.recursive && p.depth == 0
  let .ok st ← statAt p.path followRoot | return none
  match st.kind with
  | .directory => return some ⟨true, true⟩
  | .symlink =>
    -- An interior (or explicit nonrecursive) dangling link is still an entry.
    match ← statAt p.path true with
    | .ok target => return some ⟨decide (target.kind = .directory), false⟩
    | _ => return some ⟨false, false⟩
  | _ => return some ⟨false, false⟩

private def canDescend (cfg : Config) (depth : Nat) : Bool :=
  cfg.recursive && (cfg.maxDepth.all fun n => depth < n)

private def children (cfg : Config) (dir : Pending) (es : List DirEntry) : List Pending :=
  let base := if dir.path.endsWith "/" then dir.path else dir.path ++ "/"
  es.filterMap fun e => do
    if !cfg.hidden && e.name.head? == some 46 then none else
      let name ← String.fromUTF8? e.name.toByteArray
      some ⟨base ++ name, dir.depth + 1⟩

abbrev DirState := Option (Fd × List DirEntry)

inductive State where
  | visit (todo : List Pending) (acc : Collected)
  | scan (dir : Pending) (todo : List Pending) (acc : Collected) (reading : DirState)

private def advance (cfg : Config) : State → FreeSys CoreCaps (Sum State Result)
  | .visit [] acc => pure (.inr (.ok acc.revPaths.reverse))
  | .visit (p :: rest) acc => do
    let some info ← entryInfo cfg p | return .inl (.visit rest acc)
    let acc' := if info.dir && !cfg.includeDirs then acc else collect acc p.path
    if info.descend && canDescend cfg p.depth then
      return .inl (.scan p rest acc' none)
    else
      return .inl (.visit rest acc')
  | .scan dir rest acc reading => do
    match ← (FsLib.readDir hIo hFs (b dir.path)).step reading with
    | .inl s => return .inl (.scan dir rest acc s)
    | .inr (.ok es) => return .inl (.visit (children cfg dir es ++ rest) acc)
    | .inr _ => return .inl (.visit rest acc)

-- Roots are literal paths, not patterns; leading dots filter descendants
-- only. Unavailable paths and unreadable subtrees are silently skipped.
def gather (cfg : Config) : PosixMachine CoreCaps State Result :=
  ⟨.visit (cfg.paths.map fun path => ⟨path, 0⟩) {}, advance cfg⟩

end Rnr.Walk
