import Std
import Ag.Types
import Ag.Glob
import Ag.Lang
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace Ag.Files

open Ag.Types LojitaCtx.Posix LojitaCtx.Io

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def bytes (s : String) : Bytes := s.toUTF8.data.toList
def decode (b : Bytes) : String := (String.fromUTF8? b.toByteArray).getD ""

def errText (e : Errno) : String :=
  let msg := match e with
    | .ENOENT => "No such file or directory"
    | .ENOTDIR => "Not a directory"
    | .EACCES => "Permission denied"
    | .EISDIR => "Is a directory"
    | .ELOOP => "Too many levels of symbolic links"
    | .EEXIST => "File exists"
    | .EPERM => "Operation not permitted"
    | .EROFS => "Read-only file system"
    | _ => "Input/output error"
  msg ++ " (os error " ++ toString e.code ++ ")"

structure Start where
  args : List String := []
  cwd : String := "."
  tty : Bool := false
  cols : Nat := 80
  env : List (String × String) := []

def startup : FreeSys CoreCaps Start := do
  let argv ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let cwd ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
  let tty ← FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys hTty
  let env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let isTty := match tty with | .ok v => v | _ => false
  return {
    args := match argv with | .ok bs => bs.map decode | _ => [],
    cwd := match cwd with | .ok b => decode b | _ => ".",
    tty := isTty,
    env := match env with | .ok es => es.map (fun (k,v) => (decode k,decode v)) | _ => [] }

abbrev ReadState := Option (Fd × ReadProgress)
abbrev ListState := Option (Fd × List DirEntry)

structure Loc where
  path : String
  ancestors : List ((Nat × Nat) × String) := []
  quiet : Bool := false

structure Listing where
  auxDocs : List Doc := []
  inGit : Bool := false
  docs : List Doc := []
  dirs : List String := []
  errors : List (String × String) := []
  deriving Inhabited

inductive WalkOp where
  | next
  | listing (loc : Loc) (subanc : List ((Nat × Nat) × String)) (s : ListState)
  | reading (p : String) (s : ReadState)

structure Walking where
  todo : List Loc
  got : Listing := {}
  op : WalkOp := .next

def childName (d n : String) : String := if d == "." then "./" ++ n else Ag.Glob.join d n

def walkRound (hidden follow : Bool) (s : Walking) : FreeSys CoreCaps (Sum Walking Listing) := do
  match s.op with
  | .next =>
    match s.todo with
    | [] => return .inr {docs := s.got.docs.reverse, dirs := s.got.dirs.reverse, errors := s.got.errors.reverse}
    | loc::rest =>
      let path := loc.path
      let nb := {s with todo := rest}
      let stat ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes path) (follow || loc.ancestors.isEmpty)))).toSys hFs
      let norm := Ag.Glob.normalize path
      match stat with
      | .err e =>
        if loc.quiet then return .inl nb
        else return .inl {nb with got.errors := (path,errText e)::s.got.errors}
      | .ok st =>
        match st.kind with
        | .directory =>
          let id := (st.dev,st.ino)
          if let some a := loc.ancestors.find? (fun a => a.1 == id) then
            return .inl {nb with got.errors := ("", "File system loop found: " ++ path ++ " points to an ancestor " ++ a.2)::s.got.errors}
          let subanc := (id,path) :: loc.ancestors
          if !loc.ancestors.isEmpty && Ag.Lang.baseName norm == ".git" then
            return .inl {nb with got.dirs := norm::s.got.dirs, todo := ⟨childName path "info/exclude",subanc,true⟩ :: rest}
          if !hidden && !loc.ancestors.isEmpty && (Ag.Lang.baseName norm).startsWith "." then return .inl nb
          return .inl {nb with got.dirs := norm::s.got.dirs, op := .listing loc subanc none}
        | .regular =>
          return .inl {nb with op := .reading path none}
        | _ => return .inl nb
      | _ => return .inl nb
  | .reading p state =>
    let round ← (FsLib.readFileAll hIo hFs (bytes p)).step state
    match round with
    | .inl more => return .inl {s with op := .reading p more}
    | .inr res =>
      let doc : Doc := {path := Ag.Glob.normalize p, src := match res with | .ok b => decode b | _ => "", lang := Ag.Lang.infer p}
      return .inl {s with got.docs := doc::s.got.docs, op := .next}
  | .listing loc subanc state =>
    let round ← (FsLib.readDir hIo hFs (bytes loc.path)).step state
    match round with
    | .inl more => return .inl {s with op := .listing loc subanc more}
    | .inr (.ok entries) =>
      let children := entries.reverse.map fun e => (⟨childName loc.path (decode e.name),subanc,false⟩ : Loc)
      return .inl {s with todo := children ++ s.todo, op := .next}
    | .inr (.err e) => return .inl {s with op := .next, got.errors := (loc.path,errText e)::s.got.errors}
    | _ => return .inl {s with op := .next}

def walk (paths : List String) (hidden follow : Bool) : PosixMachine CoreCaps Walking Listing :=
  ⟨{todo := paths.map (fun p => {path := p})}, walkRound hidden follow⟩

def walkErrors (l : Listing) : String :=
  String.join (l.errors.map fun (p,e) => "ERROR: " ++ (if p.isEmpty then "" else p ++ ": ") ++ e ++ "\n")

structure Config where
  path : String := ""
  yaml : String := ""
  issue : Option String := none
  deriving Inhabited, Repr

private def parents (p : String) : List String :=
  let comps := (p.splitOn "/").filter (!·.isEmpty)
  ((comps.foldl (fun (st : String × List String) n =>
    let next := Ag.Glob.join st.1 n
    (next,next::st.2)) ("/",["/"])).2)


inductive ParentScan where
  | next (todo : List String) (acc : Listing)
  | read (path : String) (todo : List String) (acc : Listing) (s : ReadState)

-- Parent ignore files influence a traversal rooted at a subdirectory, but
-- are not themselves file candidates and do not count toward scan statistics.
def addParentIgnores (cwd : String) (paths : List String) (l : Listing) (skip : Bool) :
    PosixMachine CoreCaps ParentScan Listing :=
  let dirs := if skip then [] else
    ((paths.filter (fun p => Ag.Glob.absolute cwd p != cwd)).flatMap (fun p => parents (Ag.Glob.dir (Ag.Glob.absolute cwd p)))).eraseDups
  let candidates := dirs.flatMap (fun d => [".git", ".git/info/exclude", ".gitignore", ".ignore"].map (Ag.Glob.join d))
  ⟨.next candidates l, fun st => do
    match st with
    | .next [] acc => return .inr acc
    | .next (p::ps) acc =>
      match ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes p) true))).toSys hFs with
      | .ok t =>
        if Ag.Lang.baseName p == ".git" then return .inl (.next ps {acc with inGit := true})
        else if t.kind == .regular then return .inl (.read p ps acc none)
        else return .inl (.next ps acc)
      | _ => return .inl (.next ps acc)
    | .read p ps acc state =>
      match ← (FsLib.readFileAll hIo hFs (bytes p)).step state with
      | .inl s => return .inl (.read p ps acc s)
      | .inr (.ok b) => return .inl (.next ps {acc with auxDocs := {path := p,src := decode b} :: acc.auxDocs})
      | .inr _ => return .inl (.next ps acc)⟩

private def discover : List String → FreeSys CoreCaps String
  | [] => return ""
  | p::ps => do
    match ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes p) true))).toSys hFs with
    | .ok _ => return p
    | _ => discover ps

def configPath (cwd : String) (o : Opts) : FreeSys CoreCaps String := do
  if let some p := o.get? "config" then return p
  return ← discover ((parents cwd).flatMap (fun d => ["sgconfig.yml", "sgconfig.yaml"].map (Ag.Glob.join d)))

def loadConfig (cwd : String) (o : Opts) :=
  (PosixMachine.ofFree (configPath cwd o)).bind fun p =>
    let reader := FsLib.readFileAll hIo hFs (bytes p)
    let st : PosixMachine CoreCaps ReadState Config :=
      if p.isEmpty then ⟨none,fun _ => return .inr {}⟩
      else reader.map fun r => match r with
        | .ok bs => {path := p, yaml := decode bs, issue := if (String.fromUTF8? bs.toByteArray).isSome then none else some "stream did not contain valid UTF-8"}
        | .err e => {path := p, issue := some (errText e)}
        | _ => {path := p, issue := some "Resource temporarily unavailable"}
    st

def readStdin (need : Bool) : PosixMachine CoreCaps ReadProgress (Option String) :=
  let rd := readAll hIo {fd := 0}
  if !need then ⟨rd.init,fun _ => return .inr (some "")⟩ else
    rd.map (fun (r,_) => match r with | .ok bs => String.fromUTF8? bs.toByteArray | _ => none)

inductive DeliverState where
  | mkdirs (todo : List String)
  | files (todo : List (String × String)) (s : Option (Fd × WriteProgress))
  | stdout (s : WriteProgress)
  | stderr (s : WriteProgress)
  | fault (s : WriteProgress)

def send (fd : Nat) (msg : String) := writeAll hIo {fd := fd, remaining := bytes msg}

def deliver (r : Reply) : PosixMachine CoreCaps DeliverState UInt32 :=
  ⟨.mkdirs r.dirs,fun st => do
    match st with
    | .mkdirs [] => return .inl (.files r.writes none)
    | .mkdirs (p::ps) =>
      let _ ← (FsLib.mkdirP hFs (bytes p)).step ()
      return .inl (.mkdirs ps)
    | .files [] _ => return .inl (.stdout ((send 1 r.out).init))
    | .files ((p,data)::ps) ws =>
      match ← (FsLib.writeFileTrunc hIo hFs (bytes p) (bytes data)).step ws with
      | .inl next => return .inl (.files ((p,data)::ps) next)
      | .inr (.ok ()) => return .inl (.files ps none)
      | .inr (.err e) => return .inl (.fault (send 2 ("Error: " ++ p ++ ": " ++ errText e ++ "\n")).init)
      | _ => return .inr 1
    | .stdout ws =>
      match ← (send 1 r.out).step ws with
      | .inl next => return .inl (.stdout next)
      | _ => return .inl (.stderr ((send 2 r.err).init))
    | .stderr ws =>
      match ← (send 2 r.err).step ws with
      | .inl next => return .inl (.stderr next)
      | _ => return .inr r.code
    | .fault ws =>
      match ← (send 2 "").step ws with
      | .inl next => return .inl (.fault next)
      | _ => return .inr 1⟩

end Ag.Files
