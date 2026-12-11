import LojitaCtx.Posix.Types
import LojitaCtx.Posix.PolyOp
import Ztool.Types
import Ztool.Fs
import Ztool.Display
namespace Ztool.Files
open LojitaCtx.Posix Ztool.Types Ztool.Fs Ztool.Display

def warn (o : Options) (threshold : Int) (msg : String) : Job Unit :=
  if o.verbosity >= threshold then put 2 msg else .ret ()

def filelist (path : String) : Job (Option (List String)) := letI := jobMonad; do
  let .ok data ← readFile path | return none
  if data.isEmpty then return none
  let rows := data.toList.splitOn 10
  let rows := if data.back? == some 10 then rows.dropLast else rows
  return some (rows.map fun row => string (row.takeWhile (· != 0)))

def walk (o : Options) (path : String) (ancestors : List (Nat × Nat)) (nested : Bool) : Nat → Job (List String)
  | 0 => .ret []
  | rem+1 => letI := jobMonad; do
    if path == "-" then return [path]
    if !o.force then
      if let .ok st ← stat path false then
        if st.kind == .symlink then
          if nested then
            let _ ← warn o 2 ("Warning : " ++ path ++ " is a symbolic link, ignoring\n")
          else
            let _ ← warn o 2 ("Warning : " ++ path ++ " is a symbolic link, ignoring \n")
          return []
    if !o.recursive then return [path]
    let .ok st ← stat path | return [path]
    if st.kind != .directory then return [path]
    if ancestors.contains (st.dev, st.ino) then return []
    let .ok entries ← readDir path | return []
    let mut names := #[]
    for e in entries do
      let more ← walk o (path ++ "/" ++ string e.name) ((st.dev,st.ino)::ancestors) true rem
      names := names ++ more.toArray
    return names.toList

def expand (o : Options) : Job (Except UInt32 (List String)) := letI := jobMonad; do
  let mut names := o.files
  for l in o.filelists do
    let some rows ← filelist l | do
      warn o 1 ("zstd: error reading " ++ l ++ " \n")
      return .error 1
    names := names ++ rows
  if names.isEmpty then return .ok []
  let mut acc := #[]
  for f in names do
    let more ← walk o f [] false 4096
    acc := acc ++ more.toArray
  if acc.isEmpty then
    if o.recursive then
      let mut hasDir := false
      for f in names do
        if let .ok st ← stat f o.force then
          if st.kind == .directory then hasDir := true
      if hasDir then
        warn o 1 "please provide correct input file(s) or non-empty directories -- ignored \n"
        return .error 0
    return .error 1
  return .ok acc.toList

def mirrors (o : Options) (dest : String) : Job Unit := letI := jobMonad; do
  let mut path := if dest.startsWith "/" then "/" else ""
  for part in (dest.splitOn "/").dropLast do
    if part != "" then
      path := path ++ part
      let mr ← mkDir path
      if let .err e := mr then
        if e != .EEXIST then warn o 1 ("zstd: failed to create DIR " ++ path ++ ": " ++ strerror e ++ "\n")
      path := path ++ "/"

def askYes : Job Bool := letI := jobMonad; do
  let .ok (ba : ByteArray) ← call (.observe (.stream 0 1 none)) ioCap | return false
  let y := ba[0]?.getD 0
  if y != 10 && ba.size > 0 then
    for _ in [:4096] do
      let .ok (b : ByteArray) ← call (.observe (.stream 0 1 none)) ioCap | break
      if b.size == 0 || b[0]?.getD 0 == 10 then break
  return y == 121 || y == 89

def concatOK (o : Options) (files : List String) (dest : String) : Job Bool := letI := jobMonad; do
  if o.verbosity >= 2 then
    put 2 ("zstd: WARNING: all input files will be processed and concatenated into a single output file: " ++ dest ++ " \nThe concatenated output CANNOT regenerate original file names nor directory structure. \n")
    if o.remove then put 2 "Since it's a destructive operation, input files will not be removed. \n"
  if o.force then return true
  if o.verbosity < 2 then
    warn o 1 "Concatenating multiple processed inputs into a single output loses file metadata. \nAborting. \n"
    return false
  if files.contains "-" then
    put 2 "stdin is an input - not proceeding.\n"
    return false
  put 2 "Proceed? (y/n): "
  if ← askYes then return true
  put 2 "Aborting... \n"
  return false

def prepareOutput (o : Options) (dest : String) (input : Option StatObs) (usingStdin : Bool) : Job Bool := letI := jobMonad; do
  if dest == "-" || o.mode == "test" || dest == "/dev/null" then return true
  if o.mirror && o.output.isNone then mirrors o dest
  if let .ok st ← stat dest then
    if let some i := input then
      if st.dev == i.dev && st.ino == i.ino then
        warn o 1 "zstd: Refusing to open an output file which will overwrite the input file \n"
        return false
    if st.kind == .regular then
      if !o.force then
        if o.verbosity < 2 then
          warn o 1 ("zstd: " ++ dest ++ " already exists; not overwritten  \n")
          return false
        if usingStdin then
          put 2 ("zstd: " ++ dest ++ " already exists; stdin is an input - not proceeding.\n")
          return false
        put 2 ("zstd: " ++ dest ++ " already exists; overwrite (y/n) ? ")
        if !(← askYes) then
          put 2 "Not overwritten  \n \n"
          return false
      let _ ← removeFile dest
  return true

def dictionary (o : Options) : Job (Except UInt32 Data) := letI := jobMonad; do
  let some path := o.dict | return .ok #[]
  let st ← stat path
  let .ok x := st | do
    warn o 1 ("zstd: error 31 : Stat failed on dictionary file " ++ path ++ ": " ++ reason st ++ " \n")
    return .error 31
  if x.kind != .regular then
    warn o 1 ("zstd: error 32 : Dictionary " ++ path ++ " must be a regular file. \n")
    return .error 32
  let .ok data ← readFile path | do
    warn o 1 ("zstd: error 31 : Error reading dictionary file " ++ path ++ " \n")
    return .error 31
  return .ok data

def listingInputs (names : List String) : Job (List (String × Except String Data)) := letI := jobMonad; do
  let mut items := #[]
  for f in names do
    if f == "-" then items := items.push (f,.ok #[])
    else
      let r ← stat f
      if let .ok st := r then
        if st.kind == .regular then
          let b ← readFile f
          match b with
          | .ok bs => items := items.push (f,.ok bs)
          | other => items := items.push (f,.error (reason other))
        else items := items.push (f,.error "directory")
      else items := items.push (f,.error (reason r))
  return items.toList

end Ztool.Files
