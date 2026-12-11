import FdFind.Types
import FdFind.Flow
import FdFind.Runtime
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.FsLib
namespace FdFind.Walk
open FdFind.Types FdFind.Flow FdFind.Runtime LojitaCtx.Posix LojitaCtx.Io

structure Policy (C S T : Type) where
  start : String → M S (C × String)
  enter : C → String → M T C
  skip : C → String → String → Bool → Bool

structure Query where
  cfg : Config
  nameTest : String → Bool
  metaTest : Entry → Bool → Bool

structure Parent (C : Type) where
  raw : String
  abs : String
  depth : Nat
  ctx : C
  rootDevice : Nat
  chain : List (Nat × Nat × String)

inductive Pending (C : Type) where
  | root (r : Root)
  | child (dir : Parent C) (de : DirEntry)

structure Found where
  rev : List Entry := []
  count : Nat := 0
  warnings : String := ""
  deriving Inhabited

structure State (C : Type) where
  todo : List (Pending C)
  found : Found := {}

def Found.warn (f : Found) (w : String) : Found :=
  { f with warnings := f.warnings ++ w }

def markers (dir : String) : List String → FreeSys CoreCaps Bool
  | [] => pure false
  | s :: ss => do
    let p := if s.startsWith "/" then s else joinPath dir s
    match ← stat p true with
    | .ok _ => return true
    | _ => markers dir ss

def deeper (cfg : Config) (d : Nat) : Bool := (cfg.maxDepth.map (fun n => decide (d < n))).getD true

def rootLabel (p : String) (implicitRoot : Bool) : String :=
  if p == "." && implicitRoot then "./" else p

def displayPath (cfg : Config) (raw : String) : String :=
  if cfg.roots.isEmpty && raw.startsWith "./" &&
    (cfg.strip == "always" || (cfg.strip == "auto" && !cfg.print0 && !cfg.listDetails && cfg.cmd.isEmpty))
  then (raw.drop 2).toString else raw

def readFolder (path : String) :=
  FsLib.readDir hIo hFs (bytes path)

-- Directory entries arrive in readdir order; the serial search worker
-- consumes them as a LIFO frontier. Sorting for ordinary printing is separate.
def enqueue (fr : Parent C) (es : List DirEntry) (s : State C) : State C :=
  { s with todo := es.foldl (fun stack e => .child fr e :: stack) s.todo }

def enterFolder (pol : Policy C S T) (fr : Parent C) (es : List DirEntry) (s : State C) :=
  (pol.enter fr.ctx fr.abs).map fun localRules => enqueue { fr with ctx := localRules } es s

def dirError (cfg : Config) (s : State C) (raw : String) (e : Errno) : State C :=
  if cfg.showErrors then
    {s with found := s.found.warn ("[fd error]: " ++ raw ++ ": " ++ errorText e ++ "\n") }
  else s

def visitRoot (q : Query) (pol : Policy C S T) (root : Root) (s : State C) :=
  thenM (pol.start root.abs) fun (ctx, warning) =>
    let s := if warning.isEmpty || s.found.warnings.contains warning then s
             else { s with found := s.found.warn warning }
    let raw := rootLabel root.raw q.cfg.roots.isEmpty
    let fr : Parent C := {raw, abs := root.abs, depth := 0, rootDevice := root.st.dev,
                          ctx, chain := [(root.st.dev, root.st.ino, raw)]}
    thenM (liftF (markers fr.abs q.cfg.ignoreContain)) fun marked =>
      doneOr <| if marked || !deeper q.cfg 0 then .inl s else .inr <|
        thenM (readFolder fr.abs) fun
        | .err e => doneOr (.inl (dirError q.cfg s raw e))
        | .wouldBlock _ => doneOr (.inl s)
        | .ok es => doneOr (.inr (enterFolder pol fr es s))

def entryInfo (cfg : Config) (raw abs name : String) : FreeSys CoreCaps (Ret Entry) := do
  let r ← stat abs false
  match r with
  | .ok st =>
    let t ← if st.kind == .symlink then stat abs true else pure (.ok st)
    let target := match t with | .ok s => some s | _ => none
    let st := if cfg.follow then target.getD st else st
    return .ok {path := displayPath cfg raw, absPath := abs, name, stat := st, target}
  | .err e => return .err e
  | .wouldBlock w => return .wouldBlock w

def record (q : Query) (e : Entry) (d : Nat) (empty : Bool) (s : State C) : Bool × State C :=
  let subject := if q.cfg.fullPath then e.absPath else e.name
  if d >= q.cfg.minDepth && q.nameTest subject && q.metaTest e empty then
    (true, {s with found := {s.found with rev := e :: s.found.rev, count := s.found.count + 1}})
  else (false, s)

def foundLimit (cfg : Config) (f : Found) : Bool :=
  (cfg.quiet && f.count > 0) || ((cfg.maxResults.map (fun n => n > 0 && n <= f.count)).getD false)

def descendAfter (q : Query) (pol : Policy C S T) (fr : Parent C) (e : Entry)
    (readResult : Ret (List DirEntry)) (s : State C) :=
  let isEmpty := match readResult with | .ok [] => true | _ => false
  let (matched, s') := record q e fr.depth isEmpty s
  doneOr <| if !deeper q.cfg fr.depth || (q.cfg.prune && matched) ||
      foundLimit q.cfg s'.found || (q.cfg.oneFileSystem && e.stat.dev != fr.rootDevice)
    then .inl s'
    else match readResult with
      | .ok es => .inr (enterFolder pol fr es s')
      | .err why => .inl (dirError q.cfg s' fr.raw why)
      | .wouldBlock _ => .inl s'

def visitChild (q : Query) (pol : Policy C S T) (dir : Parent C) (de : DirEntry) (s : State C) :=
  let name := str de.name
  let abs := joinPath dir.abs name
  let raw := joinPath dir.raw name
  let dep := dir.depth + 1
  let observeEntry : FreeSys CoreCaps (Ret (Option Entry)) := do
    let r ← entryInfo q.cfg raw abs name
    if let .ok e := r then
      if e.stat.kind == .symlink && e.target.any (fun t => t.kind == .directory) && (← markers abs q.cfg.ignoreContain) then
        return .ok none
    return r.map some
  thenM (liftF observeEntry) fun info =>
    doneOr <| match info with
      | .err why => .inl (dirError q.cfg s raw why)
      | .wouldBlock _ => .inl s
      | .ok none => .inl s
      | .ok (some e) =>
        let isDir := e.stat.kind == .directory
        if pol.skip dir.ctx abs name isDir then .inl s
        else if !isDir then .inl (record q e dep false s).2
        else
          let cycleFound := q.cfg.follow && de.kind == .symlink
          match if cycleFound then dir.chain.find? (fun k => k.1 == e.stat.dev && k.2.1 == e.stat.ino) else none with
          | some (_,_,anc) =>
            if !q.cfg.showErrors then .inl s else
              .inl {s with found := s.found.warn ("[fd error]: File system loop found: " ++ raw ++ " points to an ancestor " ++ anc ++ "\n")}
          | none => .inr <| thenM (liftF (markers abs q.cfg.ignoreContain)) fun marked =>
            let fr : Parent C := {dir with raw, abs, depth := dep, chain := (e.stat.dev, e.stat.ino, raw) :: dir.chain}
            doneOr <| if marked then .inl s
              else if !deeper q.cfg dep && !(q.cfg.types.contains "e") then .inl (record q e dep false s).2
              else .inr <| thenM (readFolder abs) fun result => descendAfter q pol fr e result s

def next (q : Query) (pol : Policy C S T) (s : State C) :=
    doneOr <| if foundLimit q.cfg s.found then .inl (.inr s.found) else
      match s.todo with
      | [] => .inl (.inr s.found)
      | .root r :: tail => .inr <| (choice (.inl (visitRoot q pol r {s with todo := tail}))).map Sum.inl
      | .child dir e :: tail => .inr <| (choice (.inr (visitChild q pol dir e {s with todo := tail}))).map Sum.inl

def collect (q : Query) (pol : Policy C S T) (roots : List Root) :=
  iterate ({todo := roots.map Pending.root} : State C) (next q pol)

def key (p : String) : Nat × List String :=
  let group := if p.startsWith "/" then 0 else if p.startsWith "./" then 1 else 2
  (group, (p.splitOn "/").filter fun x => !x.isEmpty && x != ".")

def leNames : List String → List String → Bool
  | [], _ => true
  | _, [] => false
  | a :: as, b :: bs => if a == b then leNames as bs else a < b

def results (cfg : Config) (f : Found) : List Entry :=
  if cfg.cmd.isEmpty && !cfg.listDetails && cfg.bufferTime != some 0 then
    let pairs := f.rev.reverse.map (fun e => (key e.path, e))
    (pairs.mergeSort (fun a b => a.1.1 < b.1.1 || (a.1.1 == b.1.1 && leNames a.1.2 b.1.2))).map Prod.snd
  else f.rev.reverse

end FdFind.Walk
