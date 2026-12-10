import Jot.Types
import Jot.Fs
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.FsLib
namespace Jot.Items
open Jot.Types Jot.Fs LojitaCtx.Posix

private inductive Kind where
  | note | folder
  deriving BEq

private def Kind.word : Kind → String
  | .note => "note"
  | .folder => "folder"

-- A single filesystem component, not a path or a POSIX navigation token.
private def leafName (n : String) : Bool :=
  !n.isEmpty && n != "." && n != ".." && !n.contains '/' && !n.contains '\x00'

private def validName (n : String) : Bool :=
  leafName n && !(n.toList.any fun c => "\\:%*?\"<>|".contains c)

private inductive Job where
  | create (kind : Kind) (file : String)
  | listItems (filter : Option Kind)
  | edit (file : String)
  | explore
  | changeDir
  deriving BEq

-- The plan separates the normalized vault-relative *directory* to visit
-- from the single leaf (if any) on which the command operates.
private def plan (current : String) (c : Cmd) : Except String (String × Job) :=
  let here := normalRel "" current
  let make (kind : Kind) (n : String) : Except String (String × Job) :=
    if validName n then
      .ok (here, .create kind (if kind == .note then noteFileName n else n))
    else .error "invalid name"
  match c.name, c.args with
  | "note", [n] => make .note n
  | "folder", [n] => make .folder n
  | "list", [] => .ok (here, .listItems none)
  | "list", ["nt"] | "list", ["note"] => .ok (here, .listItems (some .note))
  | "list", ["fd"] | "list", ["folder"] => .ok (here, .listItems (some .folder))
  | "list", [_] => .error "invalid item type"
  | "open", [path] =>
    let n := (path.splitOn "/").getLast?.getD ""
    if leafName n && !path.contains '\x00' then
      .ok (normalRel here (parentPath path), .edit (noteFileName n))
    else .error "invalid note name"
  | "opdir", [] => .ok (here, .explore)
  | "chdir", [path] =>
    if path.isEmpty || path.contains '\x00' then .error "invalid folder path"
    else .ok (normalRel here path, .changeDir)
  | _, _ => .error "invalid arguments"

private def listing (filter : Option Kind) (es : List (String × FileKind)) : Reply :=
  let sorted := es.mergeSort (fun a b => decide (a.1 ≤ b.1))
  let lines := sorted.filterMap fun (name, kind) =>
    match kind with
    | .directory => if filter != some .note then some (blue name ++ "/") else none
    | .regular =>
      if filter != some .folder && name.endsWith ".md" then some (blue (noteDisplay name))
      else none
    | _ => none
  if lines.isEmpty then {} else msg (String.intercalate "\n" lines)

-- Normalize separators in a *registered* root, not in a user-supplied
-- item path. Prefix relative roots with "." so launch arguments cannot
-- be mistaken for options. Keep ".." in the registered path itself.
private def rootSpelling (r : String) : String :=
  let p := String.intercalate "/" ((r.splitOn "/").filter (fun x => !x.isEmpty && x != "."))
  if r.startsWith "/" then "/" ++ p else joinPath "." p

private def openDirAt (dir : Option Fd) (path : String) : Act (Ret Fd) :=
  call (.acquire (.openFile dir (bytes path)
    {directory := true, nofollow := true, cloexec := true} 0)) hFs

private def closeFd (fd : Fd) : Act (Ret Unit) := call (.release (.fd fd)) hIo

private def statAt (dir : Fd) (leaf : String) : Act (Ret StatObs) :=
  call (.getAttr (.stat (.atPath (some dir) (bytes leaf) false))) hFs

-- Take ownership of the directory fd. Descend one component per openat
-- without following symlinks; on every branch the last fd is closed.
private def withDir {α : Type} (missing : α) (use : Fd → Act α) (fd : Fd) : List String → Act α
  | [] => letI := actMonad; do
    let result ← use fd
    let _ ← closeFd fd
    return result
  | d :: ds => letI := actMonad; do
    if !leafName d then
      let _ ← closeFd fd
      return missing
    let child ← openDirAt (some fd) d
    let _ ← closeFd fd
    match child with
    | .ok next => withDir missing use next ds
    | _ => return missing

-- Exclusive creation never truncates an old note or follows a dangling link.
private def newNoteAt (dir : Fd) (name : String) : Act (Ret Unit) := letI := actMonad; do
  let flags : OpenFlags := {access := .writeOnly, create := true, excl := true,
                            nofollow := true, cloexec := true}
  match ← call (.acquire (.openFile (some dir) (bytes name) flags 0o666)) hFs with
  | .ok fd => closeFd fd
  | .err e => return .err e
  | .wouldBlock w => return .wouldBlock w

private def createAt (dir : Fd) (checkConflict : Bool) (kind : Kind) (file : String) :
    Act Reply := letI := actMonad; do
  let label := if kind == .note then noteDisplay file else file
  if checkConflict then
    let (other, otherKind) : String × FileKind := match kind with
      | .note => (label, .directory)
      | .folder => (noteFileName label, .regular)
    match ← statAt dir other with
    | .ok st =>
      if st.kind == otherKind then
        return failure ("a " ++ (if kind == .note then "folder" else "note") ++ " named " ++ label ++ " already exists in this location")
    | .err .ENOENT | .err .ENAMETOOLONG => pure ()
    | _ => return failure "could not check item name"
  let result ← match kind with
    | .note => newNoteAt dir file
    | .folder => call (.mutate (.graph (.mkdir (some dir) (bytes file) 0o777))) hFs
  match result with
  | .ok () => return msg (kind.word ++ " " ++ blue label ++ " created")
  | .err .EEXIST => return failure ("a " ++ kind.word ++ " named " ++ label ++ " already exists in this location")
  | _ => return failure ("could not create " ++ kind.word)

private def listAt (dir : Fd) (filter : Option Kind) : Act Reply := letI := actMonad; do
  let .ok es ← machine (LojitaCtx.Io.FsLib.readDirFd hFs dir)
    | return failure "could not list directory"
  let names := es.filterMap fun e =>
    (String.fromUTF8? e.name.toByteArray).map fun n => (n, e.kind)
  return listing filter names

private def launchEditor (editor path : String) : Act Bool := letI := actMonad; do
  if editor.isEmpty || editor.contains '\x00' then return false
  if editor.contains '/' then
    let some st ← info? editor | return false
    if st.kind != .regular then return false
    if !ok (← call (.getAttr (.access none (bytes editor) 1 false)) hFs) then return false
  launch editor [path]

private def execute (s : JState) (root rel : String) (dir : Fd) (job : Job) :
    Act (JState × Reply) := letI := actMonad; do
  match job with
  | .create kind file => return (s, ← createAt dir s.conflict kind file)
  | .listItems filter => return (s, ← listAt dir filter)
  | .changeDir =>
    return ({s with rel}, msg ("changed directory to " ++ blue ("/" ++ rel)))
  | .edit file =>
    let .ok st ← statAt dir file | return (s, failure ("note " ++ noteDisplay file ++ " doesn't exist"))
    if st.kind != .regular then return (s, failure ("note " ++ noteDisplay file ++ " doesn't exist"))
    if !(← launchEditor s.editor (joinPath (joinPath root rel) file)) then
      return (s, failure "editor not found")
    return (s, {})
  | .explore =>
    if !(← launch "xdg-open" [joinPath root rel]) then
      return (s, failure "file explorer not found")
    return (s, {})

def run (s : JState) (c : Cmd) : Act (JState × Reply) := letI := actMonad; do
  if s.current.isEmpty then return (s, outside)
  let some registered := root? s s.current | return (s, outside)
  if registered.isEmpty || registered.contains '\x00' then return (s, outside)
  let root := rootSpelling registered
  let .ok fd ← openDirAt none root | return (s, outside)
  match plan s.rel c with
  | .error reason =>
    let _ ← closeFd fd
    return (s, failure reason)
  | .ok (rel, job) =>
    let parts := (rel.splitOn "/").filter (· != "")
    withDir (s, failure "couldn't find the path specified") (fun d => execute s root rel d job) fd parts

-- Absence of a selection takes precedence over *all* argument handling.
-- These results are already final at zero rounds (no host effects).
theorem noSelection (s : JState) (c : Cmd) (h : s.current.isEmpty = true) :
    (run s c).run.observe 0 = .done (s, outside) := by
  unfold run
  rw [h]
  rfl

theorem unregistered (s : JState) (c : Cmd) (h : root? s s.current = none) :
    (run s c).run.observe 0 = .done (s, outside) := by
  unfold run
  rw [h]
  cases s.current.isEmpty <;> rfl

-- Closed checks: planning never uses the process cwd for a '/' path; the
-- visible names round-trip to their markdown filenames, even for dotfiles.
def policyChecks : Bool :=
  let es : List (String × FileKind) :=
    [("z", .directory), ("a.md", .regular), ("trash.txt", .regular), ("link.md", .symlink)]
  let makePlan (n : String) (args : List String) :=
    (plan "a/b" {name := n, args}).toOption
  validName "分 類.1" && !(validName "a/b") && !(validName "..") &&
    !(validName "bad\\name") && !(validName "\x00") &&
    ["abc.md", ".md", "旅行.md", "todo.md.md", "...md"].all (fun f => noteFileName (noteDisplay f) == f) &&
    makePlan "open" ["/p/q.md"] == some ("p", .edit "q.md") &&
    makePlan "open" ["../q"] == some ("a", .edit "q.md") &&
    makePlan "chdir" ["../../../z"] == some ("z", .changeDir) &&
    makePlan "note" ["one.md"] == some ("a/b", .create .note "one.md") &&
    makePlan "folder" ["../escape"] == none &&
    makePlan "list" ["nt"] == makePlan "list" ["note"] &&
    makePlan "list" ["fd"] == makePlan "list" ["folder"] &&
    (listing none es).out == (msg (blue "a" ++ "\n" ++ blue "z" ++ "/")).out &&
    (listing (some .folder) es).out == (msg (blue "z" ++ "/")).out &&
    (listing (some .note) es).out == (msg (blue "a")).out &&
    (listing none []).out.isEmpty

end Jot.Items
