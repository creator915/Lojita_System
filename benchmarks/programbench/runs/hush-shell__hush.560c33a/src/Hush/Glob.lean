import Hush.Raw
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.FsLib
namespace Hush.Glob

open LojitaCtx.Posix

private abbrev G := ExceptT String (FreeSys CoreCaps)

private def b := Hush.Raw.encode
private def unb := Hush.Raw.decode
private def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hIo : .fdIoCap ∈ CoreCaps := .head _

private def syscall {k : OpClass} (op : PolyOp k) (h : op.cap ∈ CoreCaps) :
    FreeSys CoreCaps (Ret op.Result) := FreeSys.call op.toSys h

-- Only retry operations that did not acquire a result. In particular never retry close.
private def retryIntr {α : Type} (action : FreeSys CoreCaps (Ret α)) :
    Nat → FreeSys CoreCaps (Ret α)
  | 0 => action
  | n+1 => do
    match ← action with
    | .err .EINTR => retryIntr action n
    | r => return r

private def osMessage (e : Errno) : String :=
  let msg := match e with
    | .EACCES => "Permission denied"
    | .EINTR => "Interrupted system call"
    | .EAGAIN => "Resource temporarily unavailable"
    | .ENAMETOOLONG => "File name too long"
    | .ERANGE => "Numerical result out of range"
    | .EIO => "Input/output error"
    | .EMFILE => "Too many open files"
    | _ => "Filesystem error"
  msg ++ " (os error " ++ toString e.code ++ ")"

private inductive Atom where
  | lit (c : Char)
  | any
  | star
  | cls (neg : Bool) (spans : List (Char × Char))
  deriving Inhabited

private def ranges : List Char → List (Char × Char)
  | a :: '-' :: b :: rest => (a,b) :: ranges rest
  | a :: rest => (a,a) :: ranges rest
  | [] => []

private def atoms : Nat → List Char → List Atom → Except String (List Atom)
  | _, [], acc => return acc.reverse
  | 0, _, _ => .error "invalid glob pattern"
  | _+1, '*'::'*'::'*'::_, _ => .error "wildcards are either regular `*` or recursive `**`"
  | _+1, '*'::'*'::_, _ => .error "recursive wildcards must form a single path component"
  | n+1, '*'::xs, acc => atoms n xs (.star::acc)
  | n+1, '?'::xs, acc => atoms n xs (.any::acc)
  | n+1, '\\'::x::xs, acc => atoms n xs (.lit x::acc)
  | n+1, '['::xs, acc => do
    let neg := xs.head? == some '!'
    let ys := if neg then xs.drop 1 else xs
    let first := ys.head? == some ']'
    let ys := if first then ys.drop 1 else ys
    let spec := (if first then [']'] else []) ++ ys.takeWhile (· != ']')
    let ']' :: tail := ys.dropWhile (· != ']') | throw "invalid range pattern"
    if spec.isEmpty then throw "invalid range pattern"
    atoms n tail (.cls neg (ranges spec)::acc)
  | n+1, x::xs, acc => atoms n xs (.lit x::acc)

private def accepts (x : Char) : Atom → Bool
  | .lit c => x == c
  | .any | .star => true
  | .cls neg spans => (spans.any fun (a,b) => a ≤ x && x ≤ b) != neg

-- A row records the reachable prefix lengths of the name. A star closes
-- the row to the right; other atoms advance it by exactly one character.
private def starRow : Bool → List Bool → List Bool
  | _, [] => []
  | seen, x::xs => (seen || x) :: starRow (seen || x) xs

private def nameMatch (pat : List Atom) (s : String) : Bool := Id.run do
  let cs := s.toList
  let mut row := true :: List.replicate cs.length false
  for a in pat do
    match a with
    | .star => row := starRow false row
    | _ => row := false :: List.zipWith (fun v c => v && accepts c a) row cs
  return row.getLast?.getD false

def matchComponent (pattern name : String) : Except String Bool := do
  if pattern == "**" then return true
  return nameMatch (← atoms pattern.length pattern.toList []) name

private inductive Part where
  | literal (s : String)
  | magic (xs : List Atom)
  | recursive

private def part (s : String) : Except String Part := do
  if s == "**" then return .recursive
  let xs ← atoms s.length s.toList []
  let lits := xs.filterMap fun | .lit c => some c | _ => none
  if lits.length == xs.length then return .literal (String.ofList lits) else return .magic xs

private def readBatches (fd : Fd) : Nat → List DirEntry → FreeSys CoreCaps (Ret (List DirEntry))
  | 0, _ => pure (.err .ERANGE)
  | n+1, rev => do
    match ← retryIntr (syscall (.observe (.dirEntries fd 256)) hFs) 128 with
    | .ok [] => return .ok rev.reverse
    | .ok es =>
      let rev := es.foldl (init := rev) fun acc e =>
        if e.name == [46] || e.name == [46,46] then acc else e::acc
      readBatches fd n rev
    | .err e => return .err e
    | .wouldBlock w => return .wouldBlock w

private def diskPath (base : String) := if base.isEmpty then "." else base

private def entries (base : String) (withDots : Bool) : G (List (String × FileKind)) := do
  let openDir := syscall (.acquire (.openFile none (b (diskPath base))
    {directory := true, cloexec := true} 0)) hFs
  match ← liftM (retryIntr openDir 128) with
  | .ok fd =>
    let r ← liftM (readBatches fd 1048576 [])
    let closed ← liftM (syscall (.release (.fd fd)) hIo)
    match LojitaCtx.Io.FsLib.afterClose r closed with
    | .ok es =>
      let names := es.filterMap fun e =>
        let s := unb e.name
        if s.isEmpty then none else some (s, e.kind)
      -- Dotfiles are ordinary entries. Only a literal dot prefix admits
      -- the two navigation entries; not all getdents models supply them.
      if withDots then return ("..", .directory) :: (".", .directory) :: names
      return names
    | .err e => throw (osMessage e)
    | .wouldBlock _ => throw (osMessage .EAGAIN)
  | .err .ENOENT | .err .ENOTDIR => return []
  | .err e => throw (osMessage e)
  | .wouldBlock _ => throw (osMessage .EAGAIN)

private def joinPath (base leaf : String) :=
  if base.isEmpty || base.endsWith "/" then base ++ leaf else base ++ "/" ++ leaf

private def statPath (path : String) (follow : Bool) : G (Option StatObs) := do
  let op := syscall (.getAttr (.stat (.atPath none (b (diskPath path)) follow))) hFs
  match ← liftM (retryIntr op 128) with
  | .ok st => return some st
  | .err .ENOENT | .err .ENOTDIR | .err .ELOOP => return none
  | .err e => throw (osMessage e)
  | .wouldBlock _ => throw (osMessage .EAGAIN)

private def existsPath (path : String) (dirOnly : Bool) : G Bool := do
  let some st ← statPath path dirOnly | return false
  return !dirOnly || st.kind == .directory

private abbrev DirKey := Nat × InodeId

private def dirKey (path : String) : G (Option DirKey) := do
  let some st ← statPath path true | return none
  return if st.kind == .directory then some (st.dev, st.ino) else none

-- Follow directory symlinks under **, but never re-enter an ancestor.
-- Visited identities are local to a branch: two spellings of one subtree
-- are both results. The depth bound also covers a changing directory graph.
private def below : Nat → String → List DirKey → List String → G (List String)
  | 0, _, _, _ => throw (osMessage .ENAMETOOLONG)
  | n+1, base, ancestors, acc => do
    let mut out := acc
    for (leaf, k) in (← entries base false) do
      if k == .directory || k == .symlink then
        let p := joinPath base leaf
        if let some key ← dirKey p then
          out := p :: out
          if !ancestors.contains key then
            out ← below n p (key :: ancestors) out
    return out

-- Sort by components with the two explicit-dot navigation matches first
-- (.. before .), then by ordinary name. Remove only identical spellings.
private def nameRank (s : String) : Nat := if s == ".." then 0 else if s == "." then 1 else 2

private def pathLE : List String → List String → Bool
  | [], _ => true
  | _::_, [] => false
  | x::xs, y::ys =>
    if x == y then pathLE xs ys
    else if nameRank x == nameRank y then x < y else nameRank x < nameRank y

private def unique (ls : List String) : List String :=
  let keyed := ls.map fun p => (p.splitOn "/", p)
  let sorted := keyed.mergeSort (fun x y => pathLE x.1 y.1)
  sorted.foldr (fun x ys => if ys.head? == some x.2 then ys else x.2 :: ys) []

private def expand (dirOnly : Bool) : List Part → List String → G (List String)
  | [], names => return names
  | spec :: tail, bases => do
    let mut out := []
    let needDir := dirOnly || !tail.isEmpty
    for base in bases do
      match spec with
      | .literal s =>
        let p := joinPath base s
        if ← existsPath p needDir then
          out := (if dirOnly && tail.isEmpty then joinPath p "" else p) :: out
      | .magic pat =>
        let dots := match pat.head? with | some (.lit '.') => true | _ => false
        for (name, k) in (← entries base dots) do
          if nameMatch pat name then
            let base' := if base.isEmpty && (name == "." || name == "..") then "." else base
            let p := joinPath base' name
            if !needDir || k == .directory then out := p :: out
            else if k == .symlink then
              if ← existsPath p true then out := p :: out
      | .recursive =>
        if let some key ← dirKey base then
          out ← below 4096 base [key] out
          if !tail.isEmpty then out := base :: out
    expand dirOnly tail (unique out)

def paths (pattern : String) : ExceptT String (FreeSys CoreCaps) (List String) := do
  if pattern.isEmpty then return []
  if pattern.contains '\x00' then return []
  let absolute := pattern.startsWith "/"
  let segments := (pattern.splitOn "/").filter (!·.isEmpty)
  -- A leading ./ selects the starting directory but adds no output prefix.
  let rest := segments.dropWhile (· == ".")
  let segments := if !absolute && !rest.isEmpty then rest else segments
  let parts ← match segments.mapM part with
    | .ok v => pure v
    | .error msg => throw msg
  let out ← expand (pattern.endsWith "/") parts [if absolute then "/" else ""]
  return out.map fun path => if path != "/" && path.endsWith "/" && !pattern.endsWith "//" then (path.dropEnd 1).toString else path

end Hush.Glob
