import Dutree.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
import LojitaCtx.Io.FsLib
import Std.Data.HashSet.Basic
namespace Dutree.Scan

open Dutree.Types LojitaCtx.Posix LojitaCtx.Io

private def joinPath (parent name : String) : String :=
  if parent.isEmpty || parent.endsWith "/" then parent ++ name else parent ++ "/" ++ name

private def childBytes (parent name : Bytes) : Bytes :=
  if parent.getLast? == some 47 then parent ++ name else parent ++ 47 :: name

private def label (bs : Bytes) : String :=
  (String.fromUTF8? bs.toByteArray).getD "[invalid name]"

structure Target where
  raw : Bytes
  path : String
  name : String
  arg : Option String := none

private def pathParts (p : Bytes) : List Bytes := (p.splitOn 47).filter (!·.isEmpty)

private def absolutePath (rev : List Bytes) : Bytes := 47 :: List.intercalate [47] rev.reverse

-- The ordinary last name of a root is opaque (it may be a symlink).
-- For a trailing slash, dot or dot-dot the *whole* operand is directory
-- syntax. Resolve its components in order: link/.. need not be lexical "..".
structure RootCursor where
  dirsRev : List Bytes
  todo : List Bytes
  leaf : Option Bytes
  -- Suspended suffixes during link expansion; only *active* links are cycles.
  expansions : List (Bytes × List Bytes) := []

private def startCursor (cwd arg : String) : RootCursor :=
  let parts := pathParts (b arg)
  let dirsRev := if arg.startsWith "/" then [] else (pathParts (b cwd)).reverse
  match parts.reverse with
  | last :: earlier =>
    if !arg.endsWith "/" && last != [46] && last != [46, 46] then
      { dirsRev, todo := earlier.reverse, leaf := some last }
    else { dirsRev, todo := parts, leaf := none }
  | [] => { dirsRev, todo := [], leaf := none }

private def rootTarget (arg : String) (c : RootCursor) : Target :=
  let rev := match c.leaf with | some name => name :: c.dirsRev | none => c.dirsRev
  let raw := absolutePath rev
  { raw, path := "/" ++ String.intercalate "/" (rev.reverse.map label),
    name := rev.head?.map label |>.getD "/", arg := some arg }

private def ownSize (opts : Options) (st : StatObs) : Nat :=
  if opts.usage then st.blocks * 512 else st.size

private def failure (path : String) (_why : Errno) : Scanned :=
  { messages := { err := "path " ++ path ++ " doesn't exist\n", code := 1 } }

private def errorName : Errno → String
  | .EACCES | .EPERM => "PermissionDenied"
  | .ENOENT => "NotFound"
  | .ENOTDIR => "NotADirectory"
  | .ENAMETOOLONG => "InvalidFilename"
  | .ELOOP => "FilesystemLoop"
  | .EAGAIN => "WouldBlock"
  | _ => "Uncategorized"

-- Reverse accumulation is linear across getdents batches. Reverse exactly
-- once at EOF; the renderer can then break size ties by discovery order.
private def readNames (fd : Fd) : PosixMachine CoreCaps (List DirEntry) (Ret (List DirEntry)) :=
  ⟨[], fun acc => do
    match ← FreeSys.call (PolyOp.observe (.dirEntries fd 256)).toSys hFs with
    | .ok [] => return .inr (.ok acc.reverse)
    | .ok es =>
      return .inl (es.foldl (fun xs e =>
        if e.name == [46] || e.name == [46, 46] then xs else e :: xs) acc)
    | .err .EINTR => return .inl acc
    | .err e => return .inr (.err e)
    | .wouldBlock w => return .inr (.wouldBlock w)⟩

abbrev DirState := Option (Fd × List DirEntry)

private def listDir (raw : Bytes) : PosixMachine CoreCaps DirState (Ret (List DirEntry)) :=
  FsLib.withFd hIo
    (FreeSys.call (PolyOp.acquire (.openFile none raw
      { directory := true, nofollow := true, cloexec := true } 0)).toSys hFs)
    readNames

abbrev FileKey := Nat × Nat

-- A frame's entry.size includes its own lstat size and every attached child.
structure Frame where
  raw : Bytes
  entry : Entry
  key : FileKey
  todo : List DirEntry
  collect : Bool
  revChildren : List Tree := []

structure Walk where
  todoRoots : List String
  revRoots : List Tree := []
  stack : List Frame := []
  warnings : List String := []

private def attach (w : Walk) (tree : Tree) : Walk :=
  match w.stack with
  | [] => { w with revRoots := tree :: w.revRoots }
  | d :: ds =>
    let entry := { d.entry with size := d.entry.size + tree.info.size }
    let revChildren := if d.collect then tree :: d.revChildren else []
    { w with stack := { d with entry, revChildren } :: ds }

inductive S where
  | next (w : Walk)
  | validate (w : Walk) (arg : String)
  | resolve (w : Walk) (arg : String) (cursor : RootCursor)
  | inspect (w : Walk) (t : Target)
  | link (w : Walk) (t : Target) (own : StatObs)
  | listing (w : Walk) (t : Target) (entry : Entry) (key : FileKey) (reader : DirState)

private def nextTarget (opts : Options) (exclude : Std.HashSet String) (w : Walk) : Sum S Scanned :=
  match w.stack with
  | [] =>
    match w.todoRoots with
    | [] => .inr { roots := w.revRoots.reverse, messages := { err := String.join w.warnings.reverse } }
    | arg :: args =>
      .inl (.validate { w with todoRoots := args } arg)
  | d :: ds =>
    match d.todo with
    | [] => .inl (.next (attach { w with stack := ds } (.node d.entry d.revChildren.reverse)))
    | child :: rest =>
      let w' := { w with stack := { d with todo := rest } :: ds }
      let name := label child.name
      if (opts.noHidden && name.startsWith ".") || exclude.contains name then
        .inl (.next w')
      else
        let t := { raw := childBytes d.raw child.name, path := joinPath d.entry.path name, name : Target }
        .inl (.inspect w' t)

-- Charge every directory entry separately, including hard-linked names.
-- A link contributes its lstat size but tests as a directory for -f when
-- its referent is a directory.
private def visit (opts : Options) (w : Walk) (t : Target) (own shown : StatObs) (linkTargetExists : Option Bool := none) : S :=
  if opts.filesOnly && t.arg.isNone && shown.kind == .directory then .next w
  else
    let key := (own.dev, own.ino)
    let entry : Entry := {
      name := t.name, path := t.path, size := ownSize opts own, kind := shown.kind, mode := own.mode, linkTargetExists }
    if own.kind == .directory then
      if w.stack.any (fun f => f.key == key) then .next w
      else .listing w t entry key none
    else .next (attach w (.node entry []))

private def statAt (p : Bytes) (follow : Bool) : FreeSys CoreCaps (Ret StatObs) :=
  FreeSys.call (PolyOp.getAttr (.stat (.atPath none p follow))).toSys hFs

private def resolveRound (w : Walk) (arg : String) (c : RootCursor) :
    FreeSys CoreCaps (Sum S Scanned) := do
  let resume := fun (c' : RootCursor) => Sum.inl (β := Scanned) (S.resolve w arg c')
  match c.todo with
  | [] =>
    match c.expansions with
    | [] => return .inl (.inspect w (rootTarget arg c))
    | (_, suffix) :: older => return resume { c with todo := suffix, expansions := older }
  | name :: more =>
    if name == [46] then return resume { c with todo := more }
    if name == [46, 46] then return resume { c with dirsRev := c.dirsRev.drop 1, todo := more }
    let rev := name :: c.dirsRev
    let path := absolutePath rev
    match ← FreeSys.call (PolyOp.getAttr (.readlink none path)).toSys hFs with
    | .err .EINVAL => return resume { c with dirsRev := rev, todo := more }
    | .ok dest =>
      if c.expansions.any (fun it => it.1 == path) then return .inr (failure arg .ELOOP)
      return resume { c with
        dirsRev := if dest.head? == some 47 then [] else c.dirsRev
        todo := pathParts dest
        expansions := (path, more) :: c.expansions }
    | .err .EINTR => return resume c
    | .err e => return .inr (failure arg e)
    | .wouldBlock _ => return .inr (failure arg .EAGAIN)

private def round (opts : Options) (exclude : Std.HashSet String) (cwd : String) :
    S → FreeSys CoreCaps (Sum S Scanned)
  | .next w => pure (nextTarget opts exclude w)
  | .validate w arg => do
    if arg.isEmpty then return .inr (failure arg .ENOENT)
    let path := if arg.startsWith "/" then arg else joinPath cwd arg
    -- Validate the unmodified spelling with stat, before any normalization.
    -- Thus a dangling explicit root or a non-directory before "/.." is invalid.
    match ← statAt (b path) true with
    | .ok _ => return .inl (.resolve w arg (startCursor cwd arg))
    | .err .EINTR => return .inl (.validate w arg)
    | .err e => return .inr (failure arg e)
    | .wouldBlock _ => return .inr (failure arg .EAGAIN)
  | .resolve w arg c => resolveRound w arg c
  | .inspect w t => do
    match ← statAt t.raw false with
    | .ok own =>
      if own.kind == .symlink then return .inl (.link w t own)
      else return .inl (visit opts w t own own)
    | .err .EINTR => return .inl (.inspect w t)
    | .err e =>
      if let some arg := t.arg then return .inr (failure arg e)
      let msg := "Couldn't read " ++ t.name ++ " (" ++ errorName e ++ ")\n"
      let entry : Entry := { name := t.name, path := t.path, size := 0, kind := .fifo }
      return .inl (.next (attach {w with warnings := msg :: w.warnings} (.node entry [])))
    | .wouldBlock _ => return .inr (failure (t.arg.getD t.path) .EAGAIN)
  | .link w t own => do
    let dest ← statAt t.raw true
    let link ← FreeSys.call (PolyOp.getAttr (.readlink none t.raw)).toSys hFs
    let targetExists ← match link with
      | .ok target => do
        let r ← statAt target true
        pure (match r with | .ok _ => true | _ => false)
      | _ => pure false
    match dest with
    | .ok real => return .inl (visit opts w t own real (some targetExists))
    | .err .EINTR => return .inl (.link w t own)
    | _ => return .inl (visit opts w t own own (some targetExists))
  | .listing w t entry key reader => do
    match ← (listDir t.raw).step reader with
    | .inl r => return .inl (.listing w t entry key r)
    | .inr (.ok es) =>
      let frame : Frame := { raw := t.raw, entry, key, todo := es,
                             collect := opts.depth.all fun d => w.stack.length < d }
      return .inl (.next { w with stack := frame :: w.stack })
    | .inr (.err .EINTR) => return .inl (.listing w t entry key none)
    | .inr (.err e) =>
      let msg := "Couldn't read " ++ t.name ++ " (" ++ errorName e ++ ")\n"
      let displayChildren := opts.depth.all fun d => w.stack.length < d
      let warnings := if displayChildren then msg :: msg :: w.warnings else msg :: w.warnings
      return .inl (.next (attach { w with warnings } (.node entry [])))
    | .inr (.wouldBlock _) => return .inr (failure (t.arg.getD t.path) .EAGAIN)

/-- Scan complete trees, without sorting, aggregation or display-depth limits.
    `cwd` is the supplied canonical absolute working directory. Directories
    are read to EOF and closed before processing their children. -/
def scan (opts : Options) (cwd : String) : PosixMachine CoreCaps S Scanned :=
  let exclude : Std.HashSet String := opts.exclude.foldl (fun acc p => acc.insert p) {}
  ⟨.next { todoRoots := if opts.paths.isEmpty then ["."] else opts.paths }, round opts exclude cwd⟩

end Dutree.Scan
