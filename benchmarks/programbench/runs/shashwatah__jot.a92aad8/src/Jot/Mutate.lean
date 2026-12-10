import Jot.Types
import Jot.Fs
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Jot.Mutate
open Jot.Types Jot.Fs LojitaCtx.Posix

private abbrev Sys := FreeSys CoreCaps
private abbrev Checked := ExceptT Errno Sys
private abbrev Work := ExceptT Reply Act

-- Entries obtained from getdents are arbitrary bytes, not necessarily UTF-8.
private def component (b : Bytes) : Bool :=
  !b.isEmpty && b != [46] && b != [46, 46] && !b.contains 47 && !b.contains 0

private def validName (n : String) : Bool :=
  component (bytes n) && !n.toList.any (fun c => "\\:%*?\"<>|".toList.contains c)

private def checked {k : OpClass} (op : PolyOp k) (cap : op.cap ∈ CoreCaps) :
    Checked op.Result := ExceptT.mk do
  match ← FreeSys.call op.toSys cap with
  | .ok a => return .ok a
  | .err e => return .error e
  | .wouldBlock _ => return .error .EAGAIN

private def closeFd (fd : Fd) : Sys Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return ()

private def dirFlags : OpenFlags := {directory := true, nofollow := true, cloexec := true}

private def openChild (parent : Fd) (n : Bytes) : Checked Fd := do
  unless component n do throw .EINVAL
  checked (.acquire (.openFile (some parent) n dirFlags 0)) hFs

-- Consume the input directory descriptor. Only the final descriptor remains open.
private def descend (fd : Fd) : List String → Checked Fd
  | [] => pure fd
  | n :: rest => do
    let child ← ExceptT.mk do
      let r ← (openChild fd (bytes n)).run
      closeFd fd
      return r
    descend child rest

private def openDir (parts : List String) : Checked Fd := do
  let root ← checked (.acquire (.openFile none [47] dirFlags 0)) hFs
  descend root parts

private def lstatAt (fd : Fd) (n : Bytes) : Checked StatObs := do
  unless component n do throw .EINVAL
  checked (.getAttr (.stat (.atPath (some fd) n false))) hFs

private def unlinkAt (fd : Fd) (n : Bytes) (directory : Bool) : Checked Unit := do
  unless component n do throw .EINVAL
  checked (.mutate (.graph (.unlink (some fd) n directory))) hFs

private def renameAt (src : Fd) (a : Bytes) (dst : Fd) (b : Bytes) : Checked Unit := do
  unless component a && component b do throw .EINVAL
  checked (.mutate (.graph (.rename (some src) a (some dst) b true false))) hFs

private def sameNode (a b : StatObs) : Bool :=
  a.dev == b.dev && a.ino == b.ino && a.kind == b.kind

private inductive Scan where
  | reading (acc : List Bytes)
  | visiting (todo : List Bytes)

private structure Frame where
  parent : Fd
  name : Bytes
  fd : Fd
  st : StatObs
  scan : Scan := .reading []

private def newFrame (parent : Fd) (name : Bytes) (st : StatObs) (parentDev : Nat)
    (ancestors : List Frame) : Checked Frame := do
  unless st.kind == .directory do throw .ENOTDIR
  if st.dev != parentDev then throw .EXDEV
  if ancestors.any (fun f => sameNode f.st st) then throw .ELOOP
  let fd ← openChild parent name
  ExceptT.mk do
    match ← (checked (.getAttr (.stat (.fd fd))) hIo).run with
    | .ok actual =>
      if sameNode st actual then
        return .ok {parent, name, fd, st}
      closeFd fd
      return .error .EIO
    | .error e =>
      closeFd fd
      return .error e

-- Snapshot the entry names before deleting in this directory. A single step
-- consumes at most one dirent batch or deals with one name, not a whole tree.
private def advance (f : Frame) (parents : List Frame) : Checked (List Frame) := do
  match f.scan with
  | .reading acc =>
    let es ← checked (.observe (.dirEntries f.fd 128)) hFs
    if es.isEmpty then
      return {f with scan := .visiting acc} :: parents
    let names := es.foldl (init := acc) fun ns e =>
      if e.name == [46] || e.name == [46, 46] then ns else e.name :: ns
    return {f with scan := .reading names} :: parents
  | .visiting (name :: names) =>
    let stack := {f with scan := .visiting names} :: parents
    let st ← lstatAt f.fd name
    if st.dev != f.st.dev then throw .EXDEV
    if st.kind == .directory then
      let child ← newFrame f.fd name st f.st.dev stack
      return child :: stack
    -- This includes dangling links and links to directories. Never open them.
    unlinkAt f.fd name false
    return stack
  | .visiting [] =>
    let now ← lstatAt f.parent f.name
    unless sameNode f.st now do throw .EIO
    unlinkAt f.parent f.name true
    let _ ← liftM (closeFd f.fd)
    return parents

private def closeStack : List Frame → Sys Unit
  | [] => pure ()
  | f :: parents => do closeFd f.fd; closeStack parents

private def removeMachine (top : Frame) :
    PosixMachine CoreCaps (List Frame) (Except Errno Unit) :=
  ⟨[top], fun
    | [] => pure (.inr (.ok ()))
    | f :: parents => do
      match ← (advance f parents).run with
      | .ok stack => return .inl stack
      | .error e =>
        closeStack (f :: parents)
        return .inr (.error e)⟩

private inductive Kind where
  | vault | folder | note
  deriving BEq

private def kindOf : String → Except Reply Kind
  | "vl" | "vault" => .ok .vault
  | "fd" | "folder" => .ok .folder
  | "nt" | "note" => .ok .note
  | _ => .error (failure "invalid item type")

private def Kind.word : Kind → String
  | .vault => "vault"
  | .folder => "folder"
  | .note => "note"

private inductive Change where
  | remove
  | rename (name : String)
  | move (dir : String)
  | vmove (vault : String)

private def argsOf (s : JState) (c : Cmd) : Except Reply (Kind × String × Change) := do
  match c.name, c.args with
  | "remove", [t, x] | "rm", [t, x] => return (← kindOf t, x, .remove)
  | "rename", [t, x, y] | "rn", [t, x, y] => return (← kindOf t, x, .rename y)
  | "move", [t, x, y] | "mv", [t, x, y] => return (← kindOf t, x, .move y)
  | "vmove", [t, x, v] | "vm", [t, x, v] =>
    -- Prefer the documented final vault operand. Also resolve the vault-first
    -- spelling when only the first operand identifies a registered vault.
    if (root? s v).isSome then return (← kindOf t, x, .vmove v)
    return (← kindOf t, v, .vmove x)
  | _, _ => throw (failure "invalid arguments")

private def missing (k : Kind) (x : String) := failure (k.word ++ " " ++ x ++ " doesn't exist")
private def occupied (k : Kind) (x : String) :=
  failure ("a " ++ k.word ++ " named " ++ x ++ " already exists in this location")
private def badPath := failure "couldn't find the path specified"
private def badName := failure "invalid name"

-- Split a host path before ever passing it to openat. Do not silently erase
-- '..' from stored roots: a preceding symlink could change its meaning.
private def parts? (absolute : Bool) (path : String) : Option (List String) :=
  let ds := (path.splitOn "/").filter (fun p => !p.isEmpty && p != ".")
  if path.startsWith "/" == absolute && ds.all (fun p => component (bytes p)) then
    some ds
  else none

private def vaultPath (s : JState) (name : String) : Except Reply (List String) := do
  let some p := root? s name | throw (missing .vault name)
  let some ds := parts? true p | throw badPath
  unless validName name && ds.getLast? == some name do throw badPath
  return ds

private def contextDirs (s : JState) : Except Reply (List String × List String) := do
  if s.current.isEmpty || (root? s s.current).isNone then throw outside
  let ds ← vaultPath s s.current
  let some rel := parts? false s.rel | throw badPath
  return (ds, rel)

private structure Spot where
  dirs : List String
  name : String

private def Spot.leaf (p : Spot) (k : Kind) : String :=
  if k == .note then noteFileName p.name else p.name

private def Spot.full (p : Spot) (k : Kind) : List String := p.dirs ++ [p.leaf k]

private structure Plan where
  kind : Kind
  src : Spot
  dst : Option Spot
  change : Change

-- Protect independently registered vaults during recursive removal. Relocating
-- a containing directory is fine: successful renames rebase nested roots.
private def checkRegistry (s : JState) (p : Plan) : Except Reply Unit := do
  let oldParts := p.src.full p.kind
  let dst := p.dst.map (fun d => d.full p.kind)
  for (name, root) in s.vaults do
    if let some ds := parts? true root then
      unless name == p.src.name && p.kind == .vault do
        if ds == oldParts || (p.dst.isNone && oldParts.isPrefixOf ds) then
          throw (failure ("location belongs to vault " ++ name))
        if let some toDir := dst then
          if toDir.isPrefixOf ds && !oldParts.isPrefixOf ds then
            throw (failure ("location belongs to vault " ++ name))

private def prepare (s : JState) (c : Cmd) : Except Reply Plan := do
  let (k, name, change) ← argsOf s c
  if let .move dir := change then
    if k == .vault && !dir.startsWith "/" then throw (failure "specified path isn't absolute")
  -- The first operand of vmove is the destination vault, even outside a vault.
  let other ← match change with
    | .vmove v => vaultPath s v
    | _ => pure []
  let (root, relParts) ← match k with
    | .vault => do
      let ds ← vaultPath s name
      pure ([], ds.dropLast)
    | _ => contextDirs s
  let srcDirs := root ++ relParts
  unless validName name do throw badName
  let src := Spot.mk srcDirs name
  let dst ← match change with
    | .remove => pure none
    | .rename n => do
      unless validName n do throw badName
      if k == .vault && n != name && (root? s n).isSome then
        throw (failure ("vault " ++ n ++ " already exists"))
      pure (some (Spot.mk srcDirs n))
    | .move path => do
      if path.isEmpty || (bytes path).contains 0 then throw badPath
      let ds? := if k == .vault then parts? true path
        else (parts? false (normalRel (String.intercalate "/" relParts) path)).map (root ++ ·)
      let some ds := ds? | throw badPath
      pure (some (Spot.mk ds name))
    | .vmove _ => pure (some (Spot.mk other name))
  if let some d := dst then
    if k != .note && (src.full k).isPrefixOf d.dirs then
      throw (failure "cannot move a directory into itself")
  let p := Plan.mk k src dst change
  checkRegistry s p
  return p

private def absolutePath (parts : List String) : String := "/" ++ String.intercalate "/" parts

-- Called only after the FS operation succeeds. Preserve relative working
-- directories that move with their vault and reset locations that disappeared.
private def stateAfter (s : JState) (p : Plan) : JState := Id.run do
  if p.kind == .note then return s
  let oldParts := p.src.full p.kind
  let vaults := s.vaults.filterMap fun v =>
    match parts? true v.2 with
    | some ds =>
      if !oldParts.isPrefixOf ds then some v else
        p.dst.map fun d =>
          let name := if p.kind == .vault && v.1 == p.src.name then d.name else v.1
          (name, absolutePath (d.full p.kind ++ ds.drop oldParts.length))
    | none => some v
  let current := if p.kind == .vault && s.current == p.src.name then
      (p.dst.map Spot.name).getD ""
    else s.current
  let next := {s with current, vaults}
  if current.isEmpty then return {next with rel := ""}
  let some oldRoot := (root? s s.current).bind (parts? true) | return next
  let some rel := parts? false s.rel | return next
  let here := oldRoot ++ rel
  unless oldParts.isPrefixOf here do return next
  let some d := p.dst | return {next with rel := ""}
  let some nextRoot := (root? next current).bind (parts? true) | return {next with rel := ""}
  let moved := d.full p.kind ++ here.drop oldParts.length
  let relative := if nextRoot.isPrefixOf moved then String.intercalate "/" (moved.drop nextRoot.length) else ""
  return {next with rel := relative}

private def successReply (p : Plan) : Reply :=
  let item := p.kind.word ++ " " ++ blue p.src.name
  match p.change with
  | .remove => msg ("removed " ++ item)
  | .rename n => msg ("renamed " ++ item ++ " to " ++ blue n)
  | .move path => msg ("moved " ++ item ++ " to " ++ blue path)
  | .vmove v => msg ("moved " ++ item ++ " to vault " ++ blue v)

private def sysFailure (e : Errno) : Reply :=
  if e == .ENOENT then badPath else
    let desc := match e with
      | .EACCES | .EPERM => "Permission denied"
      | .ENOTDIR => "Not a directory"
      | .EISDIR => "Is a directory"
      | .EROFS => "Read-only file system"
      | .ENOTEMPTY => "Directory not empty"
      | .ENAMETOOLONG => "File name too long"
      | .EXDEV => "Invalid cross-device link"
      | .ELOOP => "Too many levels of symbolic links"
      | .EINVAL => "Invalid argument"
      | .EMFILE => "Too many open files"
      | .EIO => "Input/output error"
      | _ => reprStr e
    failure ("undefined error: " ++ desc ++ " (os error " ++ toString e.code ++ ")")

private def needAction {α : Type} (a : Act (Except Errno α))
    (onErr : Errno → Reply := sysFailure) : Work α := letI := actMonad; ExceptT.mk do
  match ← a with
  | .ok x => return .ok x
  | .error e => return .error (onErr e)

private def need {α : Type} (a : Checked α) (onErr : Errno → Reply := sysFailure) : Work α :=
  needAction (finite a.run) onErr

private def withDirectory {α : Type} (dirs : List String) (use : Fd → Work α) : Work α :=
  letI := actMonad; do
  let fd ← need (openDir dirs)
  ExceptT.mk do
    let res ← (use fd).run
    let _ ← finite (closeFd fd)
    return res

private def sourceInfo (p : Plan) (fd : Fd) : Work StatObs := letI := actMonad; do
  let absent := missing p.kind p.src.name
  let st ← need (lstatAt fd (bytes (p.src.leaf p.kind))) fun e =>
    if e == .ENOENT then absent else sysFailure e
  -- A symlink may be removed or renamed as a leaf, not used as a vault.
  let kindOK : Bool := match p.kind with
    | .note => st.kind == .regular || st.kind == .symlink
    | .folder => st.kind == .directory || st.kind == .symlink
    | .vault => st.kind == .directory
  unless kindOK do throw absent
  return st

private def removeEntry (fd : Fd) (name : Bytes) (st : StatObs) : Work Unit :=
  letI := actMonad; do
  if st.kind != .directory then
    need (unlinkAt fd name false)
  else
    let parent ← need (checked (.getAttr (.stat (.fd fd))) hIo)
    let f ← need (newFrame fd name st parent.dev [])
    needAction (machine (removeMachine f))

-- With conflict checking enabled, also reserve the displayed item name across
-- notes and folders. This is in addition to the unconditional no-replace flag.
private def checkOtherKind (s : JState) (k : Kind) (d : Spot) (fd : Fd) : Work Unit :=
  letI := actMonad; do
  unless s.conflict && k != .vault do return ()
  let (other, expected) := if k == .note then (Kind.folder, FileKind.directory)
    else (Kind.note, FileKind.regular)
  let otherName := if k == .note then noteDisplay (noteFileName d.name) else d.leaf other
  match ← liftM (finite (lstatAt fd (bytes otherName)).run) with
  | .ok st => if st.kind == expected || st.kind == .symlink then throw (occupied other d.name)
  | .error .ENOENT | .error .ENAMETOOLONG => return ()
  | .error e => throw (sysFailure e)

private def transfer (s : JState) (p : Plan) (d : Spot) (srcFd dstFd : Fd) (st : StatObs) :
    Work Unit := letI := actMonad; do
  let a := bytes (p.src.leaf p.kind)
  let b := bytes (d.leaf p.kind)
  if srcFd == dstFd && a == b then return ()
  checkOtherKind s p.kind d dstFd
  unless sameNode st (← need (lstatAt srcFd a)) do throw (sysFailure .EIO)
  need (renameAt srcFd a dstFd b) fun e =>
    if e == .EEXIST || e == .ENOTEMPTY then
      occupied (if p.kind == .vault then .folder else p.kind) d.name
    else sysFailure e

private def execute (s : JState) (p : Plan) : Work Unit := letI := actMonad; do
  withDirectory p.src.dirs fun srcFd => do
    let st ← sourceInfo p srcFd
    match p.dst with
    | none => removeEntry srcFd (bytes (p.src.leaf p.kind)) st
    | some d =>
      if p.src.dirs == d.dirs then transfer s p d srcFd srcFd st
      else withDirectory d.dirs fun dstFd => transfer s p d srcFd dstFd st

def run (s : JState) (c : Cmd) : Act (JState × Reply) := letI := actMonad; do
  let plan ← match c.name, c.args with
    | "move", [t, name, location] =>
      if (t == "vault" || t == "vl") && location.startsWith "/" && (root? s name).isSome then do
        let dest ← resolvedDir location
        pure <| (prepare s {c with args := [t, name, dest]}).map (fun p => {p with change := .move location})
      else pure (prepare s c)
    | _, _ => pure (prepare s c)
  match plan with
  | .error e => return (s, e)
  | .ok p =>
    match ← (execute s p).run with
    | .error e => return (s, e)
    | .ok () => return (stateAfter s p, successReply p)

end Jot.Mutate
