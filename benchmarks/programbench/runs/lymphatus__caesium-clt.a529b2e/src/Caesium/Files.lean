import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Caesium.Types
namespace Caesium.Files
open Caesium.Types LojitaCtx.Posix LojitaCtx.Io

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

abbrev Sys := FreeSys CoreCaps

def b (s : String) : Bytes := s.toUTF8.data.toList
def str (s : Bytes) := (String.fromUTF8? s.toByteArray).getD ""
def join (a c : String) : String :=
  if a.isEmpty || a.endsWith "/" || c.isEmpty then a ++ c else a ++ "/" ++ c

def parent (s : String) : String :=
  let dir := (s.splitOn "/").dropLast
  let p := String.intercalate "/" (dir.reverse.dropWhile fun x => x.isEmpty || x == ".").reverse
  if p.isEmpty && s.startsWith "/" then "/" else if p.isEmpty && !dir.isEmpty then "." else p

def absolute (cwd path : String) : List String :=
  let s := if path.startsWith "/" then path else join cwd path
  ((s.splitOn "/").foldl (fun (acc : List String) x =>
      if x.isEmpty || x == "." then acc else if x == ".." then acc.drop 1 else x :: acc) []).reverse

def common : List String → List String → List String
  | x :: xs, y :: ys => if x == y then x :: common xs ys else []
  | _, _ => []

def stat (path : String) : Sys (Option StatObs) := do
  match ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (b path) true))).toSys hFs with
  | .ok st => return some st
  | _ => return none

def closeFd (fd : Fd) : Sys Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo

def openInput (path : String) : Sys (Ret Fd) :=
  FreeSys.call (PolyOp.acquire (.openFile none (b path) {nonblock := true} 0)).toSys hFs

def readPart (fd n : Nat) : Sys (Ret ByteArray) :=
  FreeSys.call (PolyOp.observe (.stream fd n none)).toSys hIo

def imageKind (bs : ByteArray) : String :=
  if bs.size < 16 then ""
  else if u32be bs 0 == 0x89504e47 then "png"
  else if u16be bs 0 == 0xffd8 && read8 bs 2 == 255 then "jpeg"
  else if u16be bs 0 == 0x4749 && read8 bs 2 == 70 then "gif"
  else if u32be bs 8 == 0x57454250 then "webp"
  else ""

def inspect (name : String) : Sys String := do
  let .ok fd ← openInput name | return ""
  let raw ← readPart fd 16
  closeFd fd
  match raw with
  | .ok bs => return imageKind bs
  | _ => return ""

structure Input where
  path : String
  kind : String
  info : StatObs
  dirs : List String
  deriving Inhabited

structure TaskPath where
  path : String
  descend : Bool
  ancestors : List (Nat × Nat) := []

structure Search where
  todo : List TaskPath
  found : List Input := []
  base : Option (List String) := none
  reading : Option (Fd × List DirEntry) := none

def scanStep (cwd : String) (recursive : Bool) (s : Search) :
    Sys (Search ⊕ (List Input × List String)) := do
  let job :: todo := s.todo | return .inr (s.found.reverse, s.base.getD [])
  let next := {s with todo, reading := none}
  let some st ← stat job.path | return .inl next
  if st.kind == .directory && job.descend && !job.ancestors.contains (st.dev,st.ino) then
    if !job.ancestors.isEmpty && s.reading.isNone then
      let .ok link ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (b job.path) false))).toSys hFs
        | return .inl next
      if link.kind == .symlink then return .inl next
    match ← (FsLib.readDir hIo hFs (b job.path)).step s.reading with
    | .inl sr => return .inl {s with reading := sr}
    | .inr (.ok es) =>
      let parents := (st.dev,st.ino) :: job.ancestors
      let children := es.map fun e => TaskPath.mk (join job.path (str e.name)) recursive parents
      return .inl {next with todo := children ++ todo}
    | _ => return .inl next
  if st.kind != .regular || st.size < 16 then return .inl next
  let kind ← inspect job.path
  if kind.isEmpty then return .inl next
  let dirs := absolute cwd (parent job.path)
  let base := match s.base with | none => dirs | some old => common old dirs
  return .inl {next with found := ⟨job.path, kind, st, dirs⟩ :: s.found, base := some base}

def collect (cwd : String) (o : Options) : PosixMachine CoreCaps Search (List Input × List String) :=
  ⟨{todo := o.files.map fun f => {path := f, descend := true}}, scanStep cwd o.recursive⟩

def renamed (o : Options) (path : String) : String :=
  let name := (path.splitOn "/").getLast?.getD path
  let parts := name.splitOn "."
  let stem0 := String.intercalate "." parts.dropLast
  let (stem,ext) := if stem0.isEmpty then (name, "") else (stem0, parts.getLast?.getD "")
  let ext := match o.format with
    | "jpeg" => "jpg"
    | "original" => ext
    | v => v
  stem ++ o.suffix ++ (if ext.isEmpty then "" else "." ++ ext)

def destination (o : Options) (base : List String) (i : Input) : Option (String × String) :=
  let dir := parent i.path
  if o.keepStructure && dir.isEmpty then none else
  let out :=
    if !o.keepStructure then o.output.getD dir
    else match o.output with
    | none => "/" ++ String.intercalate "/" i.dirs
    | some root => join root (String.intercalate "/" (i.dirs.drop base.length))
  some (out, join out (renamed o i.path))

end Caesium.Files
