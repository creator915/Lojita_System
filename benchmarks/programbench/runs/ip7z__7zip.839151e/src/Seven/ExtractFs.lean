import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
import LojitaCtx.Io.Buf
import Seven.Types
import Seven.Fs
import Seven.Match
import Seven.Cli
namespace Seven.ExtractFs
open LojitaCtx.Posix LojitaCtx.Io Seven.Types Seven.Match Seven.Cli Seven.Fs

def padNum (w n : Nat) := String.ofList (List.replicate (w-(toString n).length) '0') ++ toString n
def dateStr (ns : Nat) := Id.run do
  let sec := ns / 1000000000
  let z := sec/86400+719468
  let era := z/146097
  let doy0 := z % 146097
  let yoe := (doy0 - doy0/1460 + doy0/36524 - doy0/146096)/365
  let doy := doy0 - (365*yoe + yoe/4 - yoe/100)
  let mp := (5*doy+2)/153
  let d := doy - (153*mp+2)/5 + 1
  let m := if mp<10 then mp+3 else mp-9
  let y := yoe + era*400 + (if m ≤ 2 then 1 else 0)
  return padNum 4 y ++ "-" ++ padNum 2 m ++ "-" ++ padNum 2 d ++ " " ++ padNum 2 (sec/3600%24) ++ ":" ++ padNum 2 (sec/60%60) ++ ":" ++ padNum 2 (sec%60)

/-- All archive-selected path components are opened relative to a live parent directory.
    Do not follow archive or pre-existing symlinks on the way to an output file. -/
def openComponents (create : Bool) (fd : Fd) : List String → M (Option Fd)
  | [] => pure (some fd)
  | c::cs => do
    if create then
      let _ ← FreeSys.call (PolyOp.mutate (.graph (.mkdir (some fd) (b c) 0o755))).toSys hFs
    let r ← FreeSys.call (PolyOp.acquire (.openFile (some fd) (b c) {directory:=true,nofollow:=true,cloexec:=true} 0)).toSys hFs
    close fd
    match r with
    | .ok next => openComponents create next cs
    | _ => pure none

def openDir (path : String) (create := true) : M (Option Fd) := do
  let start := if path.startsWith "/" then "/" else "."
  let .ok fd ← FreeSys.call (PolyOp.acquire (.openFile none (b start) {directory:=true,cloexec:=true} 0)).toSys hFs | return none
  openComponents create fd (components path)

def nextName (p : String) (i : Nat) := Id.run do
  let f := fileName p
  let parts := f.splitOn "."
  let stem := if parts.length == 1 || (parts.length == 2 && parts.head! == "") then f else String.intercalate "." parts.dropLast
  let tail := (f.drop stem.length).toString
  return joinPath (parent p) (stem ++ "_" ++ toString i ++ tail)
def unusedName (p : String) (i budget : Nat) : M (Option String) := do
  match budget with
  | 0 => return none
  | n+1 =>
    let pn := nextName p i
    if (← stat pn false).isNone then return some pn
    unusedName p (i+1) n

def writeEntryAt (dir : Fd) (last : String) (e : Entry) (overwrite : Bool) : M Bool := do
  if last == "." || last == ".." || last.contains '/' || last.isEmpty then return false
  if e.props.lookup "Anti" == some "+" then
    if !overwrite then return true
    let r ← FreeSys.call (PolyOp.mutate (.graph (.unlink (some dir) (b last) e.isDir))).toSys hFs
    return match r with | .ok () => true | _ => false
  if e.isDir then
    let .ok _ ← FreeSys.call (PolyOp.mutate (.graph (.mkdir (some dir) (b last) 0o755))).toSys hFs | do
      let .ok st ← FreeSys.call (PolyOp.getAttr (.stat (.atPath (some dir) (b last) false))).toSys hFs | return false
      return st.kind == .directory
    return true
  if overwrite then
    let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink (some dir) (b last) false))).toSys hFs
  let path := (e.props.lookup "Symbolic Link").getD ""
  if e.mode / 4096 == 10 || !path.isEmpty then
    let target := if path.isEmpty then str e.data else path
    if target.startsWith "/" || target == "" || (components target).contains ".." || target.contains (Char.ofNat 0) then return false
    let r ← FreeSys.call (PolyOp.mutate (.graph (.symlink (b target) (some dir) (b last)))).toSys hFs
    match r with
    | .ok () => return true
    | _ => return false
  let fl : OpenFlags := {access:=.writeOnly,create:=true,excl:=true,nofollow:=true,cloexec:=true}
  let .ok fd ← FreeSys.call (PolyOp.acquire (.openFile (some dir) (b last) fl 0o600)).toSys hFs | return false
  let ok ← output fd e.data
  let mode := if e.mode == 0 then 0o644 else e.mode%512
  let _ ← FreeSys.call (PolyOp.setAttr (.chmod (.fd fd) mode)).toSys hFs
  if e.mtimeNs > 0 then
    let _ ← FreeSys.call (PolyOp.setAttr (.utimes (some fd) none .omit (.ns e.mtimeNs) false)).toSys hFs
  close fd
  return ok

def promptText (e : Entry) (p : String) (s : StatObs) := "\nWould you like to replace the existing file:\n  Path:     " ++ p ++ "\n  Size:     " ++ humanSize s.size ++ "\n  Modified: " ++ dateStr s.mtimeNs ++ "\nwith the file from archive:\n  Path:     " ++ e.name ++ "\n  Size:     " ++ humanSize e.size ++ "\n" ++ (if e.mtimeNs > 0 then "  Modified: " ++ dateStr e.mtimeNs ++ "\n" else "") ++ "? (Y)es / (N)o / (A)lways / (S)kip all / A(u)to rename all / (Q)uit? "

structure Res where
  doneEntries : List Entry := []
  errors : List String := []
  stopped : Bool := false
  deriving Inhabited

structure RefFile where
  path : String
  dev : Nat
  ino : Nat
def linkExtracted (ref : RefFile) (dst : Fd) (dest : String) (overwrite : Bool) : M Bool := do
  let some d ← openDir (parent ref.path) false | return false
  let old := b (fileName ref.path)
  let newName := b dest
  let r ← FreeSys.call (PolyOp.getAttr (.stat (.atPath (some d) old false))).toSys hFs
  let .ok st := r | close d; return false
  if st.kind != .regular || st.ino != ref.ino || st.dev != ref.dev then close d; return false
  if overwrite then
    let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink (some dst) newName false))).toSys hFs
  let res ← FreeSys.call (PolyOp.mutate (.graph (.hardlink (some d) old (some dst) newName false))).toSys hFs
  close d
  let .ok () := res | return false
  if let .ok now ← FreeSys.call (PolyOp.getAttr (.stat (.atPath (some dst) newName false))).toSys hFs then
    if now.kind == .regular && now.ino == ref.ino && now.dev == ref.dev then return true
  return false

def restoreDir (ref : RefFile) (e : Entry) : M Unit := do
  let some fd ← openDir ref.path false | return ()
  let r : Ret StatObs ← FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys hIo
  if let .ok st := r then
    if st.ino == ref.ino && st.dev == ref.dev then
      if e.mode != 0 then
        let mode : Nat := e.mode % 512
        let _ ← FreeSys.call (PolyOp.setAttr (.chmod (.fd fd) mode)).toSys hFs
      if e.mtimeNs != 0 then
        let _ ← FreeSys.call (PolyOp.setAttr (.utimes (some fd) none .omit (.ns e.mtimeNs) false)).toSys hFs
  close fd

def extract (es : List Entry) (o : Options) : M Res := do
  let mut r : Res := {}
  let mut mode := (o.val? "-ao").getD (if o.has "-y" then "a" else "")
  let base := ((o.val? "-o").getD ".").replace "*" (String.intercalate "." (fileName o.arc |>.splitOn ".").dropLast)
  let base := if o.cmd=="x" && o.has "-spe" && base != "." && !(fileName base).isEmpty && !es.isEmpty && es.all (fun e => (components e.name).head? == some (fileName base) && (e.isDir || (components e.name).length>1)) then parent (normalize base) else base
  let mut dests : List (String × RefFile) := []
  let mut touched : List (RefFile × Entry) := []
  for e in es do
    if !e.error.isEmpty then
      r := {r with errors:=r.errors ++ ["ERROR: " ++ e.error ++ " : " ++ e.name ++ "\n"]}
      continue
    if o.has "-so" then
      if !e.isDir && !(← output 1 e.data) then
        r := {r with errors:=r.errors ++ ["ERROR: Write error : " ++ e.name ++ "\n"]}
        continue
      r := {r with doneEntries:=e::r.doneEntries}
      continue
    let anti := e.props.lookup "Anti" == some "+"
    if anti && (e.name.startsWith "/" || (components (e.name.replace "\\" "/")).contains ".." || e.name.contains (Char.ofNat 0)) then
      r := {r with errors:=r.errors ++ ["ERROR: Invalid anti-item path : " ++ e.name ++ "\n"]}
      continue
    let parts := safeParts e.name
    if parts.isEmpty then continue
    if o.cmd == "e" && e.isDir then
      r := {r with doneEntries:=e::r.doneEntries}
      continue
    let name := if o.cmd == "e" then parts.getLast! else String.intercalate "/" parts
    let mut dest := joinPath base name
    let mut writeMode := mode
    let mut wasThere := false
    if let some st ← stat dest false then
      wasThere := true
      if !e.isDir || anti then
        if mode == "" then
          let label := if base == "." then "./" ++ name else dest
          printTo (defaultFd o) (promptText e label st)
          let ans := (← getline).getD "q"
          printTo (defaultFd o) "\n"
          match ans.toLower with
          | "a" => mode := "a"; writeMode := "a"
          | "y" => writeMode := "a"
          | "n" => writeMode := "s"
          | "s" => mode := "s"; writeMode := "s"
          | "u" => mode := "u"; writeMode := "u"
          | _ => return {r with stopped:=true,doneEntries:=r.doneEntries.reverse}
        if writeMode == "s" then continue
        if writeMode == "u" || writeMode == "t" then
          let some p ← unusedName dest 1 (2^24) | continue
          if writeMode == "u" then dest := p
          else
            -- Both names stay under the same pinned directory.
            let some fd ← openDir (parent dest) | continue
            let rr ← FreeSys.call (PolyOp.mutate (.graph (.rename (some fd) (b (fileName dest)) (some fd) (b (fileName p)) true false))).toSys hFs
            close fd
            match rr with | .ok () => pure () | _ => continue
          wasThere := false
    if anti && !wasThere then
      r := {r with doneEntries:=e::r.doneEntries}
      continue
    let some dir ← openDir (parent dest) | do
      r := {r with errors:=r.errors ++ ["ERROR: Cannot create output directory : " ++ parent dest ++ "\n"]}
      continue
    let target := (e.props.lookup "Hard Link").getD ""
    let mut ok := false
    if target == "" then ok ← writeEntryAt dir (fileName dest) e wasThere else
      if let some ref := dests.lookup (normalize target) then
        ok ← linkExtracted ref dir (fileName dest) wasThere
      else if let some src := es.find? (fun x => normalize x.name == normalize target && x.error.isEmpty && !x.isDir && (x.props.lookup "Hard Link").getD "" == "" && (x.props.lookup "Symbolic Link").getD "" == "" && x.mode/4096 != 10) then
        ok ← writeEntryAt dir (fileName dest) {e with data:=src.data} wasThere
    if ok && !anti then
      if let .ok info ← FreeSys.call (PolyOp.getAttr (.stat (.atPath (some dir) (b (fileName dest)) false))).toSys hFs then
        let ref := (⟨dest,info.dev,info.ino⟩ : RefFile)
        if info.kind == .regular then dests := (normalize e.name,ref)::dests
        if info.kind == .directory && e.isDir then touched := (ref,e)::touched
    close dir
    if ok then
      if target.isEmpty then r := {r with doneEntries:=e::r.doneEntries}
    else if !target.isEmpty then
      let cwd ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
      let root := if base.startsWith "/" then base else normalize (joinPath (match cwd with | .ok bs => str bs | _ => ".") base)
      r := {r with errors:=r.errors ++ ["ERROR: Cannot create hard link : " ++ errnoText 2 ++ " : " ++ (if base=="." then "./" ++ name else dest) ++ " : " ++ joinPath root target ++ "\n"]}
    else r := {r with errors:=r.errors ++ ["ERROR: Cannot open output file : " ++ dest ++ "\n"]}
  for (ref,e) in touched do
    restoreDir ref e
  return {r with doneEntries:=r.doneEntries.reverse}

end Seven.ExtractFs
