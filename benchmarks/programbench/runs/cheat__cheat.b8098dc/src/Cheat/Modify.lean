import Cheat.Types
import Cheat.ModifyProc
import Cheat.ModifyGit
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace Cheat.Modify
open Cheat.Types LojitaCtx.Posix LojitaCtx.Io

private def selected (cfg : Config) (o : Opts) : List PathSpec :=
  cfg.paths.filter fun p => o.path.isEmpty || p.name == o.path

private def findSheet (paths : List PathSpec) (sheets : List Sheet) (title tag : String) :
    Option PathSpec := Id.run do
  let wanted := if tag.isEmpty then [] else (tag.splitOn ",").map trimGoSpace
  for p in paths.reverse do
    if sheets.any (fun s => s.origin.name == p.name && s.title == title &&
        wanted.all (fun t => s.tags.contains t || p.tags.contains t)) then return some p
  return none

private structure Name where
  dirs : List String
  leaf : String

-- Sheet lookup uses the title verbatim. Construct an actual filesystem name
-- separately, from safe relative components only; never trust Sheet.file as
-- an independent source of write authority.
private def name? (title : String) : Option Name := do
  let pieces := title.splitOn "/"
  if title.startsWith "/" || title.startsWith "~" || title.contains ".." || title.toList.any (fun c => c.toNat == 0) ||
    pieces.any (fun s => s == ".git" || s == ".ssh" || s == ".gnupg") then none
  else
    let leaf :: parents := (pieces.filter (fun s => s != "" && s != ".")).reverse | none
    some ⟨parents.reverse, leaf⟩

private def parentPath (root : String) (n : Name) := n.dirs.foldl joinPath (cleanPath root)
private def filePath (root : String) (n : Name) := cleanPath (joinPath (parentPath root n) n.leaf)

private def openDir (d : DirFd) (name : String) : Act (Ret Fd) :=
  FreeSys.call (PolyOp.acquire (.openFile d (bytes name) {
    directory := true, nofollow := true, cloexec := true
  } 0)).toSys hFs

private def openSub (fd : Fd) (name : String) (create : Bool) : Act (Ret Fd) := do
  let d := some fd
  match ← openDir d name with
  | .err .ENOENT =>
    if !create then return .err .ENOENT
    match ← FreeSys.call (PolyOp.mutate (.graph (.mkdir d (bytes name) 0o755))).toSys hFs with
    | .ok _ | .err .EEXIST => openDir d name
    | .err e => return .err e
    | .wouldBlock w => return .wouldBlock w
  | r => return r

-- Takes ownership of the current directory fd. Only the final parent fd is
-- handed back. mkdir, descend, inspect, open, and unlink are all relative to
-- the directory just acquired, without following symlinks in a sheet title.
private def descend (create : Bool) (fd : Fd) (baseDir : String) :
    List String → Act (Except (String × Errno) Fd)
  | [] => pure (.ok fd)
  | seg :: rest => do
    let path := cleanPath (joinPath baseDir seg)
    let next ← openSub fd seg create
    Cheat.ModifyProc.close fd
    match next with
    | .ok child => descend create child path rest
    | .err e => return .error (path, e)
    | .wouldBlock _ => return .error (path, .EIO)

private def atParent (root : String) (n : Name) (create : Bool)
    (onErr : String → Errno → Reply) (use : Fd → Act Reply) : Act Reply := do
  let path := cleanPath root
  let r ← openDir none path
  match r with
  | .err e => return onErr path e
  | .wouldBlock _ => return onErr path .EIO
  | .ok rootFd =>
    match ← descend create rootFd path n.dirs with
    | .error (whereAt, e) => return onErr whereAt e
    | .ok parent =>
      let result ← use parent
      Cheat.ModifyProc.close parent
      return result

private def kindCheck (st : StatObs) (forWrite : Bool) : Ret Unit :=
  if st.kind == .regular then
    if forWrite && st.nlink > 1 then .err .EACCES else .ok ()
  else if st.kind == .directory then .err .EISDIR
  else if st.kind == .symlink then .err .ELOOP
  else .err .EACCES

private def inspect (fd : Fd) (leaf : String) (forWrite missingOK : Bool) : Act (Ret Unit) := do
  match ← FreeSys.call (PolyOp.getAttr (.stat (.atPath (some fd) (bytes leaf) false))).toSys hFs with
  | .err .ENOENT => return if missingOK then .ok () else .err .ENOENT
  | .err e => return .err e
  | .wouldBlock w => return .wouldBlock w
  | .ok st => return kindCheck st forWrite

private def withSheetFd {α : Type} (parent : Fd) (leaf : String) (writing : Bool)
    (use : Fd → Act (Ret α)) : Act (Ret α) := do
  FsLib.andThen (inspect parent leaf writing writing) fun _ => do
    let flags : OpenFlags := {
      access := if writing then .writeOnly else .readOnly
      create := writing, nofollow := true, cloexec := true, nonblock := true
    }
    FsLib.andThen (FreeSys.call (PolyOp.acquire (.openFile (some parent) (bytes leaf) flags 0o666)).toSys hFs) fun fd => do
      let r ← FsLib.andThen (FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys hIo) fun st =>
        FsLib.andThen (pure (kindCheck st writing)) fun _ => use fd
      let closed ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
      return FsLib.afterClose r closed

private def readOriginal (parent : Fd) (leaf : String) :=
  withSheetFd parent leaf false fun fd => runRet ((readAll hIo {fd}).map Prod.fst)

private def storeOriginal (parent : Fd) (leaf : String) (raw : Bytes) :=
  withSheetFd parent leaf true fun fd =>
    FsLib.andThen (FreeSys.call (PolyOp.setAttr (.truncate fd 0)).toSys hFs) fun _ =>
      runRet ((writeAll hIo {fd, remaining := raw}).map Prod.fst)

private def errnoOf {α : Type} : Ret α → Errno
  | .err e => e
  | _ => .EIO

private def remove (paths : List PathSpec) (sheets : List Sheet) (o : Opts) : Act Reply := do
  let some p := findSheet paths sheets o.rm o.tag
    | return failMsg ("No cheatsheet found for '" ++ o.rm ++ "'.") 2
  if p.readonly then return failMsg ("cheatsheet '" ++ o.rm ++ "' is read-only.")
  let some n := name? o.rm | return failMsg "invalid cheatsheet name"
  let file := filePath p.path n
  let fail := fun e => failMsg ("failed to delete sheet: " ++ o.rm ++ ", remove " ++ file ++ ": " ++ errText e)
  atParent p.path n false (fun _ => fail) fun parent => do
    let r ← FsLib.andThen (inspect parent n.leaf false false) fun _ =>
      FreeSys.call (PolyOp.mutate (.graph (.unlink (some parent) (bytes n.leaf) false))).toSys hFs
    match r with
    | .ok _ => return {}
    | _ => return fail (errnoOf r)

private def edit (env : Env) (cfg : Config) (paths : List PathSpec) (sheets : List Sheet)
    (o : Opts) : Act Reply := do
  let some fallback := paths.reverse.find? (!·.readonly)
    | return failMsg "failed to get writeable path: no writeable cheatpaths found"
  let original := findSheet paths sheets o.edit o.tag
  let dest := match original with | some p => if p.readonly then fallback else p | none => fallback
  let copyFrom := original.filter (·.readonly)
  let some n := name? o.edit | return failMsg "failed to edit cheatsheet: invalid cheatsheet name"
  let file := filePath dest.path n
  let parentName := cleanPath (parentPath dest.path n)
  let copyPrefix := if copyFrom.isSome then "failed to copy cheatsheet: " else ""
  let dirErr := fun path e => failMsg (copyPrefix ++ "failed to create directory: " ++
    parentName ++ ", mkdir " ++ path ++ ": " ++ errText e)
  atParent dest.path n true dirErr fun parent => do
    let launch : Act Reply := do
      let checked ← inspect parent n.leaf true true
      match checked with
      | .ok _ => Cheat.ModifyProc.launchEditor env cfg file
      | _ => return failMsg ("failed to edit cheatsheet: open " ++ file ++ ": " ++ errText (errnoOf checked))
    let some src := copyFrom | launch
    let srcFile := filePath src.path n
    let srcErr := fun e => failMsg ("failed to copy cheatsheet: failed to open infile: " ++
      srcFile ++ ", open " ++ srcFile ++ ": " ++ errText e)
    atParent src.path n false (fun _ => srcErr) fun srcParent => do
      let raw ← readOriginal srcParent n.leaf
      let .ok data := raw | return srcErr (errnoOf raw)
      let wrote ← storeOriginal parent n.leaf data
      let .ok () := wrote | return failMsg ("failed to copy cheatsheet: failed to create outfile: " ++
        file ++ ", open " ++ file ++ ": " ++ errText (errnoOf wrote))
      launch

def run (env : Env) (cfg : Config) (o : Opts) (sheets : List Sheet) : Act Reply := do
  let paths := selected cfg o
  if !o.path.isEmpty && paths.isEmpty then
    return failMsg ("invalid option --path: cheatpath does not exist: " ++ o.path)
  if !o.edit.isEmpty then edit env cfg paths sheets o
  else if o.update then Cheat.ModifyGit.update paths
  else if !o.rm.isEmpty then remove paths sheets o
  else return {}

end Cheat.Modify
