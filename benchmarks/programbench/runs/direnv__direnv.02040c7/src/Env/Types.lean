import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Errno
namespace Env.Types
open LojitaCtx.Posix

abbrev Vars := List (String × String)
abbrev Changes := List (String × Option String)
abbrev Sys := FreeSys CoreCaps

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hNet : .netCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

def b (s : String) : Bytes := s.toUTF8.data.toList
def str (bs : Bytes) : String := (String.fromUTF8? bs.toByteArray).getD ""
def lookup (e : Vars) (k : String) : Option String := (e.find? (·.1 == k)).map Prod.snd
def getv (e : Vars) (k : String) (d := "") : String := (lookup e k).getD d
def unset (e : Vars) (k : String) : Vars := e.filter (·.1 != k)
def put (e : Vars) (k v : String) : Vars := (k,v) :: unset e k
def setVars (e : Vars) (ch : Changes) : Vars :=
  ch.foldl (fun a (k, v) => match v with
    | some x => put a k x
    | none => unset a k) e
def changes (vs : Vars) : Changes := vs.map fun (k,v) => (k, some v)
def shells := ["bash","fish","gzenv","json","murex","vim","systemd","elvish","gha","tcsh","zsh","pwsh"]
def shellName (s : String) : String :=
  let base := ((s.splitOn "/").filter (· != "")).getLast?.getD ""
  let sh := (base.dropPrefix "-").toString
  if shells.contains sh then sh else s
def badShell (sh : String) : String := "unknown target shell '" ++ sh ++ "'"
def split1 (s sep : String) : String × String :=
  let a := s.splitOn sep
  (a.headD "", String.intercalate sep (a.drop 1))
def hex (n : Nat) : Char := Char.ofNat (if n < 10 then 48 + n else 87 + n)
def hexByte (n : Nat) : String := String.ofList [hex (n / 16 % 16), hex (n % 16)]

def quote (s : String) : String :=
  (s.toList.foldl (fun a c =>
    match c with
    | '"' => a ++ "\\\""
    | '\\' => a ++ "\\\\"
    | '\n' => a ++ "\\n"
    | '\t' => a ++ "\\t"
    | '\r' => a ++ "\\r"
    | _ =>
      if c.toNat == 8 then a ++ "\\b"
      else if c.toNat == 12 then a ++ "\\f"
      else if c.toNat < 32 || "&<>".contains c then a ++ "\\u00" ++ hexByte c.toNat
      else if c.toNat == 8232 then a ++ "\\u2028"
      else if c.toNat == 8233 then a ++ "\\u2029"
      else a.push c) "\"").push '"'

def json (vs : Changes) (pretty := false) : String :=
  let ps := (vs.mergeSort (fun x y => decide (x.1 ≤ y.1))).map fun (k,v) =>
    quote k ++ (if pretty then ": " else ":") ++ ((v.map quote).getD "null")
  if pretty && !ps.isEmpty then "{\n  " ++ String.intercalate ",\n  " ps ++ "\n}"
  else "{" ++ String.intercalate "," ps ++ "}"

def absPath (cwd path : String) : String :=
  let s := if path.startsWith "/" then path else cwd ++ "/" ++ path
  let parts := (s.splitOn "/").foldl (fun a x =>
    if x == "" || x == "." then a else if x == ".." then a.drop 1 else x :: a) []
  "/" ++ String.intercalate "/" parts.reverse
def parent (p : String) := absPath p ".."
def shorten (home path : String) : String :=
  if path == home then "~"
  else if home != "" && path.startsWith (home ++ "/") then "~" ++ (path.drop home.length).toString
  else path

def stat (path : String) (follow := true) : Sys (Ret StatObs) :=
  FreeSys.call (PolyOp.getAttr (.stat (.atPath none (b path) follow))).toSys hFs
def existsPath (path : String) : Sys Bool := do
  let .ok _ ← stat path | return false
  return true
def isDir (path : String) : Sys Bool := do
  let .ok st ← stat path | return false
  return decide (st.kind = .directory)
def close (fd : Fd) : Sys Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return ()
def errMsg : Errno → String
  | .ENOENT => "no such file or directory"
  | .EISDIR => "is a directory"
  | .ENOTDIR => "not a directory"
  | .EACCES => "permission denied"
  | .EPERM => "operation not permitted"
  | .EEXIST => "file exists"
  | .EROFS => "read-only file system"
  | .ELOOP => "too many levels of symbolic links"
  | .ECONNREFUSED => "connection refused"
  | .ENAMETOOLONG => "file name too long"
  | _ => "invalid argument"

def readFd (fd : Fd) (limit := 1024) : Sys (Except String ByteArray) := do
  let mut buf := ByteArray.empty
  for _ in [:limit] do
    match ← FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys hIo with
    | .ok a =>
      if a.size == 0 then return .ok buf
      buf := ByteArray.append buf a
    | .err .EINTR => continue
    | .err e => return .error (errMsg e)
    | _ => return .error "would block"
  return .error "file too large"

def readBytes (path : String) : Sys (Except String ByteArray) := do
  match ← FreeSys.call (PolyOp.acquire (.openFile none (b path) {cloexec := true} 0)).toSys hFs with
  | .ok fd =>
    let a ← readFd fd
    close fd
    return a.mapError fun e => "read " ++ path ++ ": " ++ e
  | .err e => return .error ("open " ++ path ++ ": " ++ errMsg e)
  | _ => return .error "would block"

def readText (path : String) : Sys (Except String String) := do
  return (← readBytes path).map (fun x => (String.fromUTF8? x).getD "")

def listDir (path : String) : Sys (Except String (List String)) := do
  match ← FreeSys.call (PolyOp.acquire (.openFile none (b path) {directory := true, cloexec := true} 0)).toSys hFs with
  | .ok fd =>
    let mut names := []
    for _ in [:1024] do
      let .ok es ← FreeSys.call (PolyOp.observe (.dirEntries fd 256)).toSys hFs | break
      if es.isEmpty then break
      let entries : List DirEntry := es
      for e in entries do
        let n := str e.name
        if n != "." && n != ".." then names := n :: names
    close fd
    return .ok (names.mergeSort)
  | .err e => return .error ("open " ++ path ++ ": " ++ errMsg e)
  | _ => return .error "would block"

end Env.Types
