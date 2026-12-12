import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Got.Types
namespace Got.Files
open LojitaCtx.Posix LojitaCtx.Io Got.Types

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def bytes (s : String) : Bytes := s.toUTF8.data.toList
def string (b : Bytes) : String := (String.fromUTF8? b.toByteArray).getD ""
def errmsg : Errno → String
  | .ENOENT => "no such file or directory"
  | .EACCES | .EPERM => "permission denied"
  | .ENOTDIR => "not a directory"
  | .EISDIR => "is a directory"
  | .EROFS => "read-only file system"
  | .ELOOP => "too many levels of symbolic links"
  | .ENAMETOOLONG => "file name too long"
  | _ => "input/output error"

structure Invocation where
  cwd : String
  args : List String
  env : List (String × String)

def invocation : FreeSys CoreCaps Invocation := do
  let a ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let e ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let d ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
  let args := match a with | .ok xs => xs.map string | _ => []
  let env := match e with | .ok xs => xs.map (fun p => (string p.1, string p.2)) | _ => []
  let cwd := match d with | .ok x => string x | _ => "."
  return {args,env,cwd}

abbrev M := PosixMachine CoreCaps


-- Keep a suspended machine rather than rerunning the pure generator at each I/O step.
def next {S T A B : Type} (m : M S A) (f : A → M T B) : M (S ⊕ M T B) B :=
  ⟨.inl m.init, fun
   | .inl s => do
     match ← m.step s with
     | .inl s' => return .inl (.inl s')
     | .inr a => return .inl (.inr (f a))
   | .inr n => do
     match ← n.step n.init with
     | .inl t' => return .inl (.inr {n with init := t'})
     | .inr b => return .inr b⟩

def doneOr {S A : Type} (v : A ⊕ M S A) : M (A ⊕ S) A :=
  match v with
  | .inl a => ⟨.inl a, fun _ => pure (.inr a)⟩
  | .inr m => ⟨.inr m.init, fun
    | .inl a => pure (.inr a)
    | .inr s => do
      match ← m.step s with
      | .inl s' => return .inl (.inr s')
      | .inr a => return .inr a⟩

def gather {S A B : Type} (xs : List A) (f : A → M S B) :
    M (List A × List B × Option (M S B)) (List B) :=
  ⟨(xs,[],none), fun
    | ([],acc,none) => pure (.inr acc.reverse)
    | (x::rest,acc,none) => let m := f x; pure (.inl (rest,acc,some m))
    | (rest,acc,some m) => do
      match ← m.step m.init with
      | .inl s' => return .inl (rest,acc,some {m with init := s'})
      | .inr y => return .inl (rest,y::acc,none)⟩

def readText (path : String) :=
  (FsLib.readFileAll hIo hFs (bytes path)).map fun r => r.map string

def writeText (path data : String) :=
  FsLib.writeFileTrunc hIo hFs (bytes path) (bytes data) 0o644

def emit (r : Result) :=
  (writeAll hIo {fd := 2, remaining := bytes r.err}).andThen <|
  (writeAll hIo {fd := 1, remaining := bytes r.out}).map (fun _ => r.code)

def join (path name : String) := path ++ (if path.endsWith "/" then "" else "/") ++ name
def dirOf (path : String) :=
  let dir := String.intercalate "/" (path.splitOn "/").dropLast
  if dir.isEmpty then "/" else dir
def fileName (path : String) := (path.splitOn "/").getLast?.getD ""
def absolute (cwd path : String) :=
  let s := if path.startsWith "/" then path else join cwd path
  let parts := (s.splitOn "/").foldl (fun ps seg =>
    if seg == "." || seg == "" then ps else if seg == ".." then ps.drop 1 else seg::ps) []
  "/" ++ String.intercalate "/" parts.reverse

def isGo (s : String) := s.endsWith ".go" && !(fileName s).startsWith "."
def isSrc (s : String) := isGo s && !s.endsWith "_test.go"
def testPath (s : String) := if s.endsWith "_test.go" then s else (s.dropEnd 3).toString ++ "_test.go"

structure Selection where
  files : List String := []
  targets : List String := []
  error : String := ""
  deriving Inhabited

structure Search where
  dirs : List String
  acc : List String := []
  reading : Option (Option (Fd × List DirEntry)) := none

def scan (root : String) (recursive : Bool) (target : Option String) :
    M Search Selection :=
  ⟨{dirs := [root]}, fun st => do
    match st.dirs with
    | [] =>
      let files := st.acc.mergeSort
      return .inr {files,targets := target.map (fun t => [t]) |>.getD files.reverse}
    | d::tail =>
      let m := FsLib.readDir hIo hFs (bytes d)
      match ← m.step (st.reading.getD m.init) with
      | .inl s => return .inl {st with reading := some s}
      | .inr (.ok entries) =>
        let showEntry := fun (e : DirEntry) => !(string e.name).startsWith "."
        let dirs := if !recursive then [] else (entries.filter fun e =>
          decide (e.kind = .directory) && showEntry e).map fun e => join d (string e.name)
        let files := (entries.filter fun e =>
          (decide (e.kind = .regular) || decide (e.kind = .symlink)) &&
          isSrc (string e.name)).map fun e => join d (string e.name)
        return .inl {dirs := dirs ++ tail,acc := files ++ st.acc}
      | .inr _ => return .inl {dirs := tail,acc := st.acc}⟩

def selectFiles (cwd arg : String) :=
  let recurs := arg == "..." || arg.endsWith "/..."
  let path := absolute cwd (if recurs then (arg.dropEnd 3).toString else arg)
  let op := (PolyOp.getAttr (.stat (.atPath none (bytes path) true))).toSys
  next (PosixMachine.ofFree (FreeSys.call op hFs)) fun r => doneOr <|
    match r with
    | .ok stat =>
      if stat.kind = .directory then .inr (scan path recurs none)
      else if isGo path then .inr (scan (dirOf path) false (some path))
      else .inl {error := "input.Files: no Go source files found at " ++ path ++ "\n"}
    | .err e =>
      let msg := if recurs then "filepath.Walk: lstat " else "os.Stat: stat "
      .inl {error := "input.Files: " ++ msg ++ path ++ ": " ++ errmsg e ++ "\n\n"}
    | _ => .inl {}

abbrev Texts := List (String × String)

def loadSources (sel : Selection) :=
  let paths := (sel.files ++ sel.targets ++ sel.targets.map testPath).eraseDups
  (gather paths fun path => (readText path).map fun r =>
    match r with
    | .ok s => some (path,s)
    | _ => none).map (fun xs => xs.filterMap id)

end Got.Files
