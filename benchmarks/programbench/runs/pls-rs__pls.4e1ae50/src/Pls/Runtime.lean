import Pls.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Tty
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
namespace Pls.Runtime
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle Pls.Types

structure Console where
  args : List String
  color : Bool
  width : Nat
  helpWidth : Nat
  helpColor : Bool
  errColor : Bool
  tzShift : Int
  home : String
  cwd : String
  plsConfig : Option String
  pid : Nat
  deriving Inhabited

def zoneOffset (tz : String) : Int := Id.run do
  let chars := if tz.startsWith ":" then (tz.drop 1).toString.toList else tz.toList
  let abbr := chars.takeWhile Char.isAlpha
  let tail := if chars.head? == some '<' then ((chars.dropWhile (· != '>')).drop 1)
              else if abbr.length >= 3 then chars.drop abbr.length else []
  let neg := tail.head? == some '-'
  let digits := if neg || tail.head? == some '+' then tail.drop 1 else tail
  let parts := (String.ofList (digits.takeWhile fun c => c.isDigit || c == ':')).splitOn ":"
  let h := min 24 ((parts[0]?.getD "").toNat?.getD 0)
  let m := min 59 ((parts[1]?.getD "").toNat?.getD 0)
  let s := min 59 ((parts[2]?.getD "").toNat?.getD 0)
  let dt : Int := Int.ofNat (h*3600 + m*60 + s)
  return if neg then dt else -dt

def startup : FreeSys CoreCaps Console := do
  let sys ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv
  let pid := match sys with | .ok info => info.pid | _ => 1
  let wd ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
  let cwd := match wd with | .ok path => str path | _ => "."
  let a ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let it ← FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys hTty
  let et ← FreeSys.call (PolyOp.getAttr (.isatty 2)).toSys hTty
  let ws ← FreeSys.call (PolyOp.getAttr (.ttyWinsize 1)).toSys hTty
  let vars := match env with | .ok vs => vs | _ => []
  let get := fun (key : String) => (vars.lookup (bytes key)).map str
  let tty := match it with | .ok b => b | _ => false
  let force := (get "CLICOLOR_FORCE").any (· != "0")
  let color := force || (tty && (get "NO_COLOR").isNone && get "CLICOLOR" != some "0")
  let width := match ws with | .ok w => w.cols | _ => 0
  let clapColor (isTty : Bool) :=
    !(get "NO_COLOR").any (!·.isEmpty) &&
      ((get "CLICOLOR_FORCE").any (fun s => !s.isEmpty && s != "0") ||
        (isTty && get "CLICOLOR" != some "0" && get "TERM" != some "dumb"))
  let errTty := match et with | .ok b => b | _ => false
  let columns := (get "COLUMNS").bind String.toNat?
  let helpWidth := if tty && width != 0 then width else (columns.filter (· ≤ 65535)).getD 100
  return ⟨match a with | .ok xs => xs.map str | _ => [], color, width, helpWidth, clapColor tty, clapColor errTty,
    zoneOffset ((get "TZ").getD ""), (get "HOME").getD "/root", cwd, get "PLS_CONFIG", pid⟩

def emit (fd : Fd) (s : String) :=
  (writeAll hIo {fd, remaining := bytes s}).map (fun _ => ())

def emitOutput (r : Output) :=
  (emit 1 r.out).andThen ((emit 2 r.err).map fun _ => r.code)

def sgr (on : Bool) (code s : String) : String :=
  if on then "\x1b[" ++ code ++ "m" ++ s ++ "\x1b[0m" else s

def reason (e : Errno) : String :=
  let why := match e with
    | .ENOENT => "No such file or directory"
    | .ENOTDIR => "Not a directory"
    | .EACCES => "Permission denied"
    | .EPERM => "Operation not permitted"
    | .ELOOP => "Too many levels of symbolic links"
    | .ENAMETOOLONG => "File name too long"
    | .EISDIR => "Is a directory"
    | .EINTR => "Interrupted system call"
    | .EMFILE => "Too many open files"
    | .EINVAL => "Invalid argument"
    | .EIO => "Input/output error"
    | _ => "Unknown error"
  why ++ " (os error " ++ toString e.code ++ ")"

abbrev AccountMap := List (Nat × String)
structure Accounts where
  users : AccountMap := []
  groups : AccountMap := []
  deriving Inhabited

def parseAccounts (bs : Ret Bytes) : AccountMap :=
  match bs with
  | .ok data =>
    ((str data).splitOn "\n").filterMap fun line => do
      let vs := line.splitOn ":"
      let id ← (← vs[2]?).toNat?
      return (id, ← vs[0]?)
  | _ => []

def accounts :=
  (FsLib.readFileAll hIo hFs (bytes "/etc/passwd")).bind fun ps =>
    (FsLib.readFileAll hIo hFs (bytes "/etc/group")).map fun gs =>
      Accounts.mk (parseAccounts ps) (parseAccounts gs)

def joinPath (base name : String) : String :=
  if name.startsWith "/" || base.isEmpty then name
  else if base.endsWith "/" then base ++ name
  else base ++ "/" ++ name

def parentPath (path : String) : String :=
  let segs := path.splitOn "/"
  if segs.length ≤ 1 then "" else String.intercalate "/" segs.dropLast ++ "/"

def stat (path : String) (follow : Bool) : FreeSys CoreCaps (Ret StatObs) :=
  FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes path) follow))).toSys hFs

def readlink (path : String) : FreeSys CoreCaps (Ret Bytes) :=
  FreeSys.call (PolyOp.getAttr (.readlink none (bytes path))).toSys hFs

-- The kernel already resolved the entire chain successfully. Repeat readlink on
-- the (at most 40, on Linux) individual hops to preserve their displayed spelling.
def moreTargets (path : String) : Nat → FreeSys CoreCaps (List String)
  | 0 => pure []
  | n+1 => do
    match ← readlink path with
    | .ok bs =>
      let target := str bs
      return target :: (← moreTargets (joinPath (parentPath path) target) n)
    | _ => return []

def makeNode (db : Accounts) (path name : String) : FreeSys CoreCaps (Except Errno Node) := do
  match ← stat path false with
  | .err e => return .error e
  | .wouldBlock _ => return .error .EAGAIN
  | .ok st =>
    let node : Node := {
      path, name, st
      user := (db.users.lookup st.uid).getD (toString st.uid)
      group := (db.groups.lookup st.gid).getD (toString st.gid)
      btimeNs := st.ctimeNs }
    if st.kind != .symlink then return .ok node
    match ← readlink path with
    | .ok bs =>
      let target := str bs
      match ← stat path true with
      | .ok dst =>
        let hops ← moreTargets (joinPath (parentPath path) target) 40
        return .ok {node with target := some target, targetStat := some dst, linkHops := hops}
      | .err e => return .ok {node with
          target := some target
          linkLoop := e == .ELOOP
          linkError := if e == .ENOENT || e == .ELOOP then none else some (reason e)}
      | _ => return .ok {node with target := some target}
    | _ => return .ok node

def gatherChildren (db : Accounts) (parent : String) :=
  (FsLib.readDir hIo hFs (bytes parent)).bind fun res => PosixMachine.ofFree (A := Except Errno (List Node)) do
    match res with
    | .err e => return .error e
    | .wouldBlock _ => return .error .EAGAIN
    | .ok es =>
      let rev ← es.foldlM (fun (acc : List Node) e => do
        let name := str e.name
        match ← makeNode db (joinPath parent name) name with
        | .ok n => return n :: acc
        | .error _ => return acc) []
      return .ok rev.reverse

def diag (color : Bool) (e : Errno) := sgr color "1;31" "error:" ++ " " ++ reason e ++ "\n"

end Pls.Runtime
