import Caps.Types
import Caps.Runtime
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.PolyOp
namespace Caps.Store
open Caps.Types Caps.Runtime LojitaCtx.Posix

def yearDir (s : String) : Bool :=
  match s.toList with
  | 'y' :: digits => digits.length == 4 && digits.all Char.isDigit
  | _ => false

def markerPath (o : Options) := joinPath o.dir ".cle"
def padsPath (o : Options) := joinPath o.dir "scratchpads"
def yearPath (o : Options) (year : Nat) := joinPath o.dir ("y" ++ toString year)

def statusKind (path : String) : M (Option FileKind) := do
  match ← stat path with
  | .ok st => return some st.kind
  | .err .ENOENT | .err .ENOTDIR => return none
  | r =>
    let s ← unwrapFs "status" path r
    return some s.kind

def kindOf (par : String) (d : DirEntry) : M (Option FileKind) :=
  if d.kind == .symlink then statusKind (joinPath par (str d.name)) else pure (some d.kind)

def collect (o : Options) (matchesName : String → Bool) : M (List String) := do
  let dirs ← listPath o.dir
  let mut paths := []
  for d in dirs do
    let dirName := str d.name
    let pad := dirName == "scratchpads"
    if (pad || yearDir dirName) && (← kindOf o.dir d) == some .directory then
      let base := joinPath o.dir dirName
      let entries ← listPath base
      for e in entries do
        let name := str e.name
        let applies := if pad then name.endsWith ".md" && name != ".md" else matchesName name
        if applies && (← kindOf base e) == some .regular then
          paths := (joinPath base name) :: paths
  return paths.reverse

def transform (path : String) (codec : Bytes → Bytes) : M Bool := do
  let .ok data ← perform (.load path) | return false
  let .ok () ← perform (.save path (codec data)) | return false
  return true

def applyCrypto (o : Options) (matchesName : String → Bool) (codec : Bytes → Bytes)
    (marker : Bytes) : M Unit := do
  if o.password.isEmpty then
    throw ("Password must be provided when " ++ (if o.encrypt then "encrypting" else "decrypting") ++ " logs!")
  output "Applying crypto...\n"
  let path := markerPath o
  let marked ← statusKind path
  if marked.isSome == o.encrypt then throw "Already applied"
  let files ← collect o matchesName
  let mut failed := 0
  for file in files do
    if !(← transform file codec) then failed := failed + 1
  if failed > 0 then
    throw ("Error(s) occurred during file processing:" ++ String.join (List.replicate failed "\n - std::exception"))
  if o.encrypt then
    let .ok () ← perform (.save path marker) | throw "Failed writing encryption marker file"
  else
    let sr ← call (.getAttr (.stat (.atPath none (bs path) false))) hFs
    removePath path (match sr with | .ok st => st.kind == .directory | _ => false)

def prepareHome (o : Options) : M Bool := do
  makePath o.dir
  return (← statusKind (markerPath o)).isSome

def checkPassword (o : Options) (valid : Bytes → Bool) : M Unit := do
  let .ok b ← perform (.load (markerPath o)) | throw "Invalid password provided!"
  unless valid b do throw "Invalid password provided!"

def ensurePads (o : Options) : M Unit := do
  if !(← existsPath (padsPath o)) then makePath (padsPath o)

structure Pad where
  name : String
  body : String
  modified : Nat

def readPadInfo (o : Options) (decode : Bytes → Bytes) : M (List Pad) := do
  let base := padsPath o
  let .ok ds ← perform (.listDir base) | return []
  let mut pads := []
  for f in ds do
    let name := str f.name
    let path := joinPath base name
    let st ← stat path
    if let .ok info := st then
      if info.kind == .regular then
        let r ← perform (.load path)
        let body := match r with | .ok data => str (decode data) | _ => ""
        pads := ({name, body, modified := info.mtimeNs} : Pad) :: pads
  return pads.reverse.mergeSort (fun a b => a.modified ≥ b.modified)

def readEntries (o : Options) (year : Nat) (dates : List Date) (formatName : Date → String)
    (decode : Bytes → Bytes) : M (List Entry) := do
  let base := yearPath o year
  let .ok ds ← perform (.listDir base) | return []
  let names := ds.map (fun f => str f.name)
  let mut entries := []
  for d in dates do
    let name := formatName d
    if names.contains name || name.contains '/' then
      let path := joinPath base name
      let r ← perform (.load path)
      match r with
      | .ok data => entries := ⟨d, path, str (decode data)⟩ :: entries
      | .err .EISDIR => entries := ⟨d, path, ""⟩ :: entries
      | _ => pure ()
  return entries.reverse

end Caps.Store
