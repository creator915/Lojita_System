import Dutree.Types
import Dutree.Host
import Dutree.Color
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Dutree.Walk
open LojitaCtx.Posix Dutree.Types Dutree.Host Dutree.Color

private def basename (s : String) : String :=
  ((s.splitOn "/").filter (fun p => !p.isEmpty)).getLast?.getD "/"

private def resolvedName (cwd arg : String) : String :=
  let parts := ((if arg.startsWith "/" then arg else cwd ++ "/" ++ arg).splitOn "/")
  let stack := parts.foldl (fun acc p =>
    if p == "." || p.isEmpty then acc
    else if p == ".." then acc.drop 1 else p :: acc) []
  stack.head?.getD "/"

inductive Job where
  | visit (path : Bytes) (name : String) (root : Bool)
  | leave

structure DirAcc where
  info : Info
  rev : List Tree := []

inductive Phase where
  | next
  | reading (fd : Fd) (path : Bytes) (info : Info) (namesRev : List Bytes)

structure State where
  work : List Job
  phase : Phase := .next
  dirs : List DirAcc := []
  rootsRev : List Tree := []
  diagRev : List String := []

structure Forest where
  roots : List Tree
  diagnostics : String

private def addTree (s : State) (tree : Tree) : State :=
  match s.dirs with
  | [] => {s with rootsRev := tree :: s.rootsRev}
  | a :: ds =>
    let i := {a.info with size := a.info.size + tree.info.size}
    {s with dirs := ⟨i, tree :: a.rev⟩ :: ds}

private def leaf (s : State) (i : Info) := addTree s (.node i [])

private def errText (e : Errno) : String :=
  let msg := match e with
    | .EACCES => "Permission denied"
    | .ENOENT => "No such file or directory"
    | .ENOTDIR => "Not a directory"
    | .ELOOP => "Too many levels of symbolic links"
    | .ENAMETOOLONG => "File name too long"
    | _ => "Input/output error"
  msg ++ " (os error " ++ toString e.code ++ ")"

private def warn (s : State) (p : Bytes) (e : Errno) : State :=
  {s with diagRev := (decode p ++ ": " ++ errText e ++ "\n") :: s.diagRev}

private def openDir (p : Bytes) : FreeSys CoreCaps (Ret Fd) :=
  FreeSys.call (PolyOp.acquire (.openFile none p {directory := true, cloexec := true} 0)).toSys fs

private def visit (o : Options) (rs : Rules) (s : State)
    (p : Bytes) (name : String) (root : Bool) : FreeSys CoreCaps State := do
  match ← stat p false with
  | .err e => return warn s p e
  | .wouldBlock _ => return s
  | .ok st =>
    if !root && o.filesOnly && st.kind == .directory then return s
    let size := if o.usage then 512 * st.blocks else st.size
    let mut kind := some st.kind
    let mut valid := false
    if st.kind == .symlink then
      if o.filesOnly || !rs.isEmpty then
        let dest ← stat p true
        kind := match dest with | .ok t => some t.kind | _ => none
        if o.filesOnly && !root && kind == some .directory then return s
      if hasKey rs "ln" then
        if let .ok target ← readLink p then
          valid ← existsPath target
    let i : Info := {name, size, style := colorKey rs name st kind valid}
    if st.kind != .directory then return leaf s i
    match ← openDir p with
    | .err e => return leaf (warn s p e) i
    | .wouldBlock _ => return leaf s i
    | .ok fd =>
      let label ← if root then do
        match ← readLink (bytes ("/proc/self/fd/" ++ toString fd)) with
        | .ok path => pure (basename (decode path))
        | _ => pure name
      else pure name
      return {s with phase := .reading fd p {i with name := label} []}

private def ignored (o : Options) (nm : Bytes) : Bool :=
  nm == [46] || nm == [46,46] || (o.noHidden && nm.head? == some 46) ||
    o.excludes.contains (decode nm)

private def nextKids (s : State) (path : Bytes) (i : Info) (rev : List Bytes) : State :=
  let base := if path.getLast? == some 47 then path else path ++ [47]
  let work := rev.foldl (fun todo nm => Job.visit (base ++ nm) (decode nm) false :: todo)
    (.leave :: s.work)
  {s with work, phase := .next, dirs := ⟨i, []⟩ :: s.dirs}

private def step (o : Options) (rs : Rules) (s : State) : FreeSys CoreCaps (Sum State Forest) := do
  match s.phase with
  | .next =>
    match s.work with
    | [] => return .inr ⟨s.rootsRev.reverse, String.join s.diagRev.reverse⟩
    | job :: rest =>
      let s := {s with work := rest}
      match job with
      | .visit p name root => return .inl (← visit o rs s p name root)
      | .leave =>
        match s.dirs with
        | [] => return .inl s
        | d :: ds => return .inl (addTree {s with dirs := ds} (.node d.info d.rev.reverse))
  | .reading fd path i rev =>
    match ← FreeSys.call (PolyOp.observe (.dirEntries fd 256)).toSys fs with
    | .ok [] =>
      let _ ← closeFd fd
      return .inl (nextKids s path i rev)
    | .ok es =>
      let rev' := es.foldl (fun acc e => if ignored o e.name then acc else e.name :: acc) rev
      return .inl {s with phase := .reading fd path i rev'}
    | .err .EINTR => return .inl s
    | .err e =>
      let _ ← closeFd fd
      return .inl (nextKids (warn s path e) path i rev)
    | .wouldBlock _ =>
      let _ ← closeFd fd
      return .inl (nextKids s path i rev)

def scan (o : Options) (lsColors cwd : String) (paths : List String) :
    PosixMachine CoreCaps State Forest :=
  let ps := if paths.isEmpty then ["."] else paths
  let jobs := ps.map (fun p => Job.visit (bytes p) (resolvedName cwd p) true)
  ⟨{work := jobs}, step o (if o.ascii then [] else rules lsColors)⟩

end Dutree.Walk
