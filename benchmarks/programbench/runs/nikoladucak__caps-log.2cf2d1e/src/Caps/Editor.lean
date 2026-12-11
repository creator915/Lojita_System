import Caps.Types
import Caps.Runtime
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.FsLib
namespace Caps.Editor
open Caps.Types Caps.Runtime LojitaCtx.Posix LojitaCtx.Io

-- Tokenize the configured editor, not the journal path. Quotes group arguments;
-- there are deliberately no expansions, redirections, pipelines or globbing.
private def wordsAux (quote : Option Char) (started : Bool) (word : List Char)
    (acc : List String) : List Char → Option (List String)
  | [] =>
    if quote.isSome then none
    else some ((if started then String.ofList word.reverse :: acc else acc).reverse)
  | c :: cs =>
    if c == '\\' && quote != some '\'' then
      match cs with
      | [] => none
      | d :: ds =>
        let lit := if quote == some '"' && !(d == '"' || d == '\\' || d == '$' || d.toNat == 96)
                   then d :: c :: word else d :: word
        wordsAux quote true lit acc ds
    else if let some q := quote then
      if c == q then wordsAux none true word acc cs
      else wordsAux quote true (c :: word) acc cs
    else if c == '\'' || c == '"' then wordsAux (some c) true word acc cs
    else if c.isWhitespace then
      wordsAux none false [] (if started then String.ofList word.reverse :: acc else acc) cs
    else wordsAux none true (c :: word) acc cs

private def executable (name : String) : List String → Errno → M (Except Errno String)
  | [], e => pure (.error e)
  | dir :: dirs, e => do
    let p := joinPath dir name
    match ← stat p with
    | .ok st =>
      if st.kind == .regular then
        match ← call (.getAttr (.access none (bs p) 1 true)) hFs with
        | .ok () => return .ok p
        | _ => pure ()
      executable name dirs .EACCES
    | .err .EACCES => executable name dirs .EACCES
    | _ => executable name dirs e

private def editorErr (cmd msg : String) :=
  printTo 2 ("sh: 1: " ++ cmd ++ ": " ++ msg ++ "\n")

private def reap (fd : Fd) : Nat → M (Ret (Option ChildReap))
  | 0 => pure (.err .EINTR)
  | n+1 => do
    match ← call (.observe (.childReap fd false)) hProc with
    | .err .EINTR | .ok none => reap fd n
    | r => return r

private def invoke (o : Options) (editor path : String) : M Unit := do
  let some ws := wordsAux none false [] [] editor.toList
    | printTo 2 "sh: 1: Syntax error: Unterminated quoted string\n"
  let cmd :: args := ws
    | editorErr path "Permission denied" -- never attempt to execute journal contents
  if cmd.isEmpty then return ← editorErr cmd "not found"
  let dirs := if cmd.contains '/' then [""] else
    ((lookup o.env "PATH").getD "/usr/local/bin:/usr/bin:/bin").splitOn ":"
  match ← executable cmd dirs .ENOENT with
  | .error e => editorErr cmd (if e == .ENOENT then "not found" else errnoText e)
  | .ok p =>
    let spec : SpawnSpec := {
      program := bs p
      argv := (cmd :: args ++ [path]).map bs
      fdMap := [(0, 0), (1, 1), (2, 2)]
      newProcessGroup := false }
    match ← call (.acquire (.spawnChild spec)) hProc with
    | .ok fd =>
      let r ← reap fd 64
      let _ ← call (.release (.fd fd)) hIo
      match r with
      | .ok _ => pure () -- the exit code does not cancel saving or pruning
      | _ => let _ ← unwrapFs "cannot wait for editor" p r
             pure ()
    | .err e => editorErr cmd (if e == .ENOENT then "not found" else errnoText e)
    | .wouldBlock _ => editorErr cmd "Resource temporarily unavailable"

-- For log deletion the empty-file test is on the raw bytes. Only the comparison
-- to the generated header strips surrounding space, tab and LF (not CR).
private def discardLog (header data : Bytes) : Bool :=
  let space := fun (c : UInt8) => c == 32 || c == 9 || c == 10
  !header.isEmpty && (data.isEmpty || (data.dropWhile space).reverse.dropWhile space == header.reverse)

private def loadOptional (path : String) : M (Option Bytes) := do
  match ← perform (.load path) with
  | .err .ENOENT => return none
  | r => return some (← unwrapFs "cannot read" path r)

-- Never truncate an existing file in order to seed a new entry or stage a temp.
private def writeNew (path : String) (mode : FileMode) (contents : Unit → Bytes) : M Bool := do
  let flags : OpenFlags := {access := .writeOnly, create := true, excl := true, nofollow := true, cloexec := true}
  match ← call (.acquire (.openFile none (bs path) flags mode)) hFs with
  | .err .EEXIST => return false
  | r =>
    let fd ← unwrapFs "cannot create file" path r
    let w ← perform (.emit fd (contents ()))
    let c ← call (.release (.fd fd)) hIo
    try
      unwrapFs "cannot write" path w
      unwrapFs "cannot close" path c
    catch msg =>
      removePath path
      throw msg
    return true

private def editPlain (o : Options) (editor path : String) (header : Bytes) : M Unit := do
  if !header.isEmpty then
    let _ ← writeNew path 0o666 (fun _ => header)
  invoke o editor path
  if !header.isEmpty then
    if let some data ← loadOptional path then
      if discardLog header data then removePath path

private structure Temp where
  saved : String
  edit : String
  slot : Option String

-- A flat, exclusive 0600 file for existing data. For an initially absent pad,
-- an editor must see ENOENT, not a pre-touched empty file. In shared temp dirs
-- give it an absent leaf inside a private 0700 directory, never an unreserved
-- writable name in /tmp. The encrypted result still goes to the flat temp name.
private def allocate (root : String) (shared : Bool) (data : Option Bytes) : Nat → M Temp
  | 0 => throw ("filesystem error: cannot create temporary file: File exists [" ++ root ++ "]")
  | n+1 => do
    let random ← unwrapFs "cannot obtain temporary name" root
      (← call (.observe (.entropy 8)) hClock)
    let v := random.data.foldl (fun v b => v * 256 + b.toNat) (0 : Nat)
    let base := "caps-log-edit-" ++ toString (100000 + v % 900000)
    let name := base ++ ".md"
    let path := joinPath root name
    if !(← writeNew path 0o600 (fun _ => data.getD [])) then
      allocate root shared data n
    else if data.isSome then return ⟨path, path, none⟩
    else if !shared then
      removePath path
      return ⟨path, path, none⟩
    else
      let dir := joinPath root ("." ++ base)
      match ← call (.mutate (.graph (.mkdir none (bs dir) 0o700))) hFs with
      | .ok () => return ⟨path, joinPath dir name, some dir⟩
      | .err .EEXIST =>
        removePath path
        allocate root shared data n
      | r =>
        removePath path
        let _ ← unwrapFs "cannot create temporary directory" dir r
        throw "cannot create temporary directory"

private def withCleanup (action : M α) (cleanup : M Unit) : M α := do
  let a ← try action catch msg => do
    cleanup
    throw msg
  cleanup
  return a

private def readChunks (fd : Fd) (path : String) : Nat → Nat → List Bytes → M Bytes
  | 0, _, _ => throw ("filesystem error: cannot read: Interrupted system call [" ++ path ++ "]")
  | fuel+1, remaining, acc => do
    if remaining == 0 then return acc.reverse.flatten
    match ← call (.observe (.stream fd (min remaining 65536) none)) hIo with
    | .err .EINTR => readChunks fd path fuel remaining acc
    | r =>
      let b ← unwrapFs "cannot read" path r
      if b.size == 0 then return acc.reverse.flatten
      readChunks fd path fuel (remaining - b.size) (b.data.toList :: acc)

-- The editor may remove the file, truncate it, or replace its inode by rename.
-- Open the resulting regular file afresh without following a swapped symlink.
private def readEdited (p : String) : M Bytes := do
  let flags : OpenFlags := {nofollow := true, nonblock := true, cloexec := true}
  match ← call (.acquire (.openFile none (bs p) flags 0)) hFs with
  | .err .ENOENT => return []
  | r =>
    let fd ← unwrapFs "cannot open" p r
    withCleanup (do
      let st ← unwrapFs "cannot stat" p (← call (.getAttr (.stat (.fd fd))) hIo)
      if st.kind != .regular then throw ("Not a regular file: " ++ p)
      readChunks fd p (st.size + 64) st.size []) (do
      let _ ← call (.release (.fd fd)) hIo)

private def unlinkQuiet (p : String) (dir := false) : M Unit := do
  let _ ← call (.mutate (.graph (.unlink none (bs p) dir))) hFs

private def stageDirectory (o : Options) : M (String × Bool) := do
  let root := ((["TMPDIR", "TMP", "TEMP", "TEMPDIR"] : List String).findSome?
    (fun k => lookup o.env k)).getD "/tmp"
  let st ← unwrapFs "temp_directory_path" root (← stat root)
  if st.kind != .directory then throw ("filesystem error: temp_directory_path: Not a directory [" ++ root ++ "]")
  return (root, st.mode &&& 0o022 != 0)

private def editEncrypted (o : Options) (editor path : String) (header : Bytes)
    (enc dec : Bytes → Bytes) : M Unit := do
  if !header.isEmpty then
    let _ ← writeNew path 0o666 (fun _ => enc header)
  let initial := (← loadOptional path).map dec
  let (dir, shared) ← stageDirectory o
  let t ← allocate dir shared initial 32
  let after ← withCleanup (do
    invoke o editor t.edit
    readEdited t.edit) (do
    -- Unlink plaintext even when a read/launch fails.
    unlinkQuiet t.edit
    if let some slot := t.slot then unlinkQuiet slot true)
  let ciphertext := enc after
  -- The reference retains the (re-encrypted) temp, never the plaintext.
  if t.slot.isSome then removePath t.saved
  if !(← writeNew t.saved 0o600 (fun _ => ciphertext)) then
    throw ("filesystem error: cannot create temporary file: File exists [" ++ t.saved ++ "]")
  if discardLog header after then removePath path
  else unwrapFs "cannot write" path (← perform (.save path ciphertext))

/-- Synchronous editor round trip; terminal suspension/resumption and index
    refresh belong to the caller. An empty header denotes a scratchpad. -/
def openFile (o : Options) (path header : String) (enc dec : Bytes → Bytes) : M Unit := do
  let some editor := lookup o.env "EDITOR" | return ()
  if path.isEmpty || path.toList.contains (Char.ofNat 0) then throw ("Invalid file path: " ++ path)
  let (dir, _) := FsLib.parentAndName (bs path)
  makePath (str dir)
  if o.password.isEmpty then editPlain o editor path (bs header)
  else editEncrypted o editor path (bs header) enc dec

end Caps.Editor
