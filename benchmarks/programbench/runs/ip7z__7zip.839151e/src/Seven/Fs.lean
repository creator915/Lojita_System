import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Seven.Types
import Seven.Match
import Seven.ZipTime
namespace Seven.Fs
open LojitaCtx.Posix LojitaCtx.Io Seven.Types Seven.Match

abbrev M := FreeSys CoreCaps
def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))

def args : M (List String) := do
  match ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv with
  | .ok xs => return xs.map str
  | _ => return []

def stat (path : String) (follow := true) : M (Option StatObs) := do
  match ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (b path) follow))).toSys hFs with
  | .ok v => pure (some v)
  | _ => pure none

def close (fd : Fd) : M Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return ()

def clock : M Nat := do
  match ← FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock with
  | .ok n => return n
  | _ => return 0

def runBound {α S : Type} (p : PosixMachine CoreCaps S α) (fail : α) (n : Nat) (s : S) : M α := do
  match n with
  | 0 => pure fail
  | k+1 => match ← p.step s with
    | .inl t => runBound p fail k t
    | .inr v => pure v

def execute {α S : Type} (p : PosixMachine CoreCaps S (Ret α)) : M (Ret α) :=
  runBound p (.err .EIO) (2^48) p.init

def file (p : String) := execute (FsLib.readFileAll hIo hFs (b p))
def fileKeepTime (p : String) : M (Ret Bytes) := do
  let .ok fd ← FreeSys.call (PolyOp.acquire (.openFile none (b p) {access:=.readOnly,cloexec:=true} 0)).toSys hFs | return .err .EACCES
  let st : Ret StatObs ← FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys hIo
  let r ← execute ((readAll hIo {fd}).map Prod.fst)
  if let .ok obs := st then
    let _ ← FreeSys.call (PolyOp.setAttr (.utimes (some fd) none (.ns obs.atimeNs) .omit false)).toSys hFs
  close fd
  return r

def directory (p : String) := execute (FsLib.readDir hIo hFs (b p))
def stdin : M Bytes := do
  let p := (readAll hIo {fd := 0}).map Prod.fst
  match ← execute p with
  | .ok xs => return xs
  | _ => return []
def getline : M (Option String) := do
  let p := (readLine hIo {fd := 0,chunkSize := 1}).map Prod.fst
  match ← execute p with
  | .ok (some xs) => return some (str ((xs.reverse.dropWhile (fun x => x == 10 || x == 13)).reverse))
  | _ => return none
def output (fd : Nat) (bs : Bytes) : M Bool := do
  if fd == 0 || bs.isEmpty then return true
  let p := (writeAll hIo {fd,remaining := bs}).map Prod.fst
  match ← execute p with
  | .ok () => return true
  | _ => return false

def printTo (fd : Nat) (s : String) : M Unit := do let _ ← output fd (b s); return ()
def remove (p : String) (dir := false) : M Unit := do
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none (b p) dir))).toSys hFs
  return ()
def rename (old dest : String) : M Bool := do
  match ← FreeSys.call (PolyOp.mutate (.graph (.rename none (b old) none (b dest) true false))).toSys hFs with
  | .ok () => return true
  | _ => return false

def mkdirP (p : String) : M Bool := do
  if p == "" then return true
  match ← execute (FsLib.mkdirP hFs (b p)) with
  | .ok () => return true
  | _ => return false

def save (p : String) (data : Bytes) : M Bool := do
  if !(← mkdirP (parent p)) then return false
  match ← execute (FsLib.writeFileAtomic hIo hFs (b p) data) with
  | .ok () => return true
  | _ => return false

def touch (p : String) (ns : Nat) : M Unit := do
  let _ ← FreeSys.call (PolyOp.setAttr (.utimes none (some (b p)) .omit (.ns ns) false)).toSys hFs
  return ()

def errnoText (n : Nat) := "errno=" ++ toString n ++ " : " ++ (match n with
  | 2 => "No such file or directory"
  | 13 => "Permission denied"
  | 1 => "Operation not permitted"
  | 20 => "Not a directory"
  | 21 => "Is a directory"
  | 17 => "File exists"
  | 22 => "Invalid argument"
  | _ => "Input/output error")

structure Scan where
  es : List Entry := []
  warn : List (String × Nat) := []
  deriving Inhabited

def diskName (o : Options) (root path : String) :=
  let base := parent root
  let name := if base.isEmpty then path else (path.drop (base.length + 1)).toString
  if o.has "-spf" then path
  else if o.has "-spf2" then String.intercalate "/" (components path)
  else if path.startsWith "/" || (components path).contains ".." then name
  else normalize path

def scanIssue (path : String) (n : Nat) : M (String × Nat) := do
  if path.startsWith "/" || path.startsWith "./" || path.startsWith ".." || !(n == 20 || n == 2) then return (path,n)
  let mut p := ""
  for c in (components path).dropLast do
    p := joinPath p c
    match ← stat p with
    | some st => if st.kind != .directory then return (p,22)
    | none => return (p,2)
  return (path,n)

def walk (o : Options) (root path : String) (rules : List Rule) (rootAll : Bool) (visited : List Nat)
    (acc : Scan) : Nat → M Scan
  | 0 => pure acc
  | n+1 => do
    let path := if path == "" then "." else path
    let keepLink := o.has "-snl"
    let rst ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (b path) (!keepLink)))).toSys hFs
    let .ok st := rst | do
      let issue ← scanIssue path (match rst with | .err e => e.code | _ => 5)
      return {acc with warn := issue::acc.warn}
    if (blocked o).any (fun r => accepts r o path) then return acc
    let isDir := st.kind == .directory
    if isDir && visited.contains st.ino then return acc
    let mut acc := acc
    if (rootAll || rules.any (fun rule => accepts rule o path)) && path != "." && !((components path).isEmpty) then
      let name := diskName o root path
      let mut bs := []
      if !isDir then
        if st.kind == .symlink && keepLink then
          let .ok t ← FreeSys.call (PolyOp.getAttr (.readlink none (b path))).toSys hFs | return acc
          bs := t
        else if st.kind == .regular then
          let r ← if o.has "-ssp" then fileKeepTime path else file path
          let .ok buf := r | return {acc with warn := (path, match r with | .err e => e.code | _ => 5)::acc.warn}
          bs := buf
        else return acc
      let mode := (st.mode % 4096) + (if isDir then 0o040000 else if st.kind == .symlink then 0o120000 else 0o100000)
      let stamp := fun ns => Seven.ZipTime.render (Seven.ZipTime.fromUnix ns)
      let timeProps := (if ["-mtc","-mtc=on","-mtc=1"].any o.has then [("Created",stamp st.ctimeNs)] else []) ++ (if ["-mta","-mta=on","-mta=1"].any o.has then [("Accessed",stamp st.atimeNs)] else [])
      acc := {acc with es := {name, data:=bs, size:=bs.length, isDir, mtimeNs := st.mtimeNs, mode, props := timeProps ++ [("Disk Path",path),("_dev",toString st.dev),("_ino",toString st.ino),("_nlink",toString st.nlink),("User ID",toString st.uid),("Group ID",toString st.gid)]} :: acc.es}
    if isDir then
      let .ok ents ← directory path | return acc
      for e in ents do
        let p := joinPath path (str e.name)
        if p.length < 4096 then acc ← walk o root p rules rootAll (st.ino::visited) acc n
    return acc

def dynamicRule (r : Rule) := r.recurse || (r.wild && wildcard r.pat)
def ruleBase (r : Rule) :=
  let ps := components r.pat
  let base := if dynamicRule r then (ps.takeWhile (!wildcard ·)).take (ps.length-1) else ps
  (if r.pat.startsWith "/" then "/" else "") ++ String.intercalate "/" base

def covers (p s : String) := s == p || (if p == "" then !s.startsWith "/" else s.startsWith (p ++ "/"))

def scan (o : Options) : M Scan := do
  let wanted := wanted o
  let rules := if wanted.isEmpty then [mkRule o "*"] else wanted
  let ordered := rules.mergeSort (fun a b => (components a.pat).length ≤ (components b.pat).length)
  let parents := ((ordered.filter dynamicRule).map ruleBase).eraseDups
  let outer := parents.filter (fun p => !(parents.any fun q => q != p && covers q p))
  let mut acc : Scan := {}
  let mut seen : List String := []
  for r in ordered do
    let path := ruleBase r
    if let some groupBase := outer.find? (fun p => covers p path) then
      if seen.contains groupBase then continue
      seen := groupBase::seen
      let group := ordered.filter (fun x => covers groupBase (ruleBase x))
      let root := if groupBase == "" then "." else groupBase
      acc ← walk o (joinPath root "*") root group false [] acc 4096
    else
      let root := if path == "" then "." else path
      acc ← walk o root root [r] true [] acc 4096
  return {es := acc.es.reverse, warn := acc.warn.reverse}

def decodeList (buf : Bytes) (charset : String) : List String := Id.run do
  let s := if buf.take 2 == [255,254] || buf.take 2 == [254,255] || charset.startsWith "utf-16" then Id.run do
    let arr := buf.toArray
    let off := if buf.take 2 == [255,254] || buf.take 2 == [254,255] then 2 else 0
    let isLE := buf.take 2 == [255,254] || (buf.take 2 != [254,255] && charset != "utf-16be")
    return String.ofList ((List.range ((arr.size-off)/2)).map fun j =>
      let i := off+j*2
      Char.ofNat (if isLE then getLE arr i 2 else arr[i]!.toNat*256 + arr[i+1]!.toNat))
    else str (if buf.take 3 == [239,187,191] then buf.drop 3 else buf)
  return ((s.replace "\r" "\n").splitOn "\n").map (fun line =>
    let x := line.trimAscii.toString
    if x.startsWith "\"" && x.endsWith "\"" then ((x.drop 1).dropEnd 1).toString else x) |>.filter (!·.isEmpty)

def loadList (o : Options) (path : String) : M (Except String (List String)) := do
  match ← file path with
  | .ok buf => return .ok (decodeList buf ((o.val? "-scs").getD "").toLower)
  | r => return .error ("The file operation error for listfile\n" ++ errnoText (match r with | .err e => e.code | _ => 5) ++ "\n" ++ path)
def expand (o : Options) : M (Except String Options) := do
  let mut names := []
  for s in o.names do
    if s.startsWith "@" then
      match ← loadList o (s.drop 1).toString with
      | .error msg => return .error msg
      | .ok xs => names := names ++ xs
    else names := names ++ [if s.startsWith (String.singleton (Char.ofNat 1)) then (s.drop 1).toString else s]
  let mut switches := []
  for sw in o.switches do
    if ["-i","-x","-ai","-ax"].any (fun k => sw.toLower.startsWith k) && sw.contains "@" && !(sw.contains "!") then
      let w := sw.splitOn "@"
      match ← loadList o (String.intercalate "@" w.tail!) with
      | .error msg => return .error msg
      | .ok xs => switches := switches ++ xs.map (fun x => w.head! ++ "!" ++ x)
    else switches := switches ++ [sw]
  return .ok {o with names,switches}

def entropy (n : Nat) : M (Except String Bytes) := do
  let mut out := #[]
  for _ in [:n+1] do
    if out.size >= n then return .ok out.toList
    let .ok bs ← FreeSys.call (PolyOp.observe (.entropy (min 256 (n-out.size)))).toSys hClock | return .error "Entropy unavailable"
    if bs.isEmpty then return .error "Entropy unavailable"
    out := out ++ bs.data
  return .error "Entropy unavailable"

def warningText (s : Scan) := String.join (s.warn.map fun (p,n) => "\nWARNING: " ++ errnoText n ++ "\n" ++ p ++ "\n\n")
def summary (s : Scan) := if s.warn.isEmpty then "Everything is Ok\n" else
  "\nScan WARNINGS for files and folders:\n\n" ++ String.join (s.warn.map fun (p,n) => p ++ " : " ++ errnoText n ++ "\n") ++
    "----------------\nScan WARNINGS: " ++ toString s.warn.length ++ "\n"

end Seven.Fs
