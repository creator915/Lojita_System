import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
import Ag.Types
import Ag.Options
namespace Ag.System
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle Ag.Types Ag.Options

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def bytes (s : String) : Bytes := s.toUTF8.data.toList

def lossy (bs : Bytes) : String := Id.run do
  if let some s := String.fromUTF8? bs.toByteArray then return s
  let (out,acc,left) := bs.foldl (fun (out,acc,left) b =>
    let n := b.toNat
    if n ≥ 128 && n < 192 && left > 0 then
      let badSecond := match acc with
        | [lead] => (lead == 224 && n < 160) || (lead == 237 && n ≥ 160) ||
              (lead == 240 && n < 144) || (lead == 244 && n ≥ 144)
        | _ => false
      let a := b::acc
      if badSecond then ("�" :: "�" :: out,[],0)
      else if left == 1 then ((String.fromUTF8? a.reverse.toByteArray).getD "�" :: out,[],0)
      else (out,a,left-1)
    else
      let out' := if acc.isEmpty then out else "�"::out
      if n < 128 then (String.singleton (Char.ofNat n)::out',[],0)
      else if n ≥ 194 && n < 224 then (out',[b],1)
      else if n ≥ 224 && n < 240 then (out',[b],2)
      else if n ≥ 240 && n < 245 then (out',[b],3)
      else ("�"::out',[],0)) (([] : List String), ([] : Bytes), (0 : Nat))
  let endOut := if left == 0 && acc.isEmpty then out else "�" :: out
  return String.join endOut.reverse

def osMsg : Errno → String
  | .ENOENT => "No such file or directory"
  | .EACCES => "Permission denied"
  | .EISDIR => "Is a directory"
  | .ENOTDIR => "Not a directory"
  | .ENAMETOOLONG => "File name too long"
  | .ELOOP => "Too many levels of symbolic links"
  | .EINTR => "Interrupted system call"
  | .EIO => "Input/output error"
  | _ => "Invalid argument"

def osKind : Errno → String
  | .ENOENT => "NotFound"
  | .EACCES => "PermissionDenied"
  | .ENOTDIR => "NotADirectory"
  | .EISDIR => "IsADirectory"
  | _ => "Uncategorized"

def osErr (e : Errno) := osMsg e ++ " (os error " ++ toString e.code ++ ")"
def fileErr (e : Errno) := "Os { code: " ++ toString e.code ++ ", kind: " ++ osKind e ++
  ", message: \"" ++ osMsg e ++ "\" }"
def joinPath (dir name : String) := dir ++ (if dir.endsWith "/" then "" else "/") ++ name

def paths (cwd : String) (o : Opt) : List String :=
  if o.noAlias then []
  else if let some d := o.aliasDir then [d]
  else let dirs := (cwd.splitOn "/").filter (!·.isEmpty)
       let (_,xs) := dirs.foldl (fun (base,rev) d =>
         let next := joinPath base d
         (next, joinPath next ".agrind-aliases" :: rev)) ("/",["/.agrind-aliases"])
       xs.reverse

structure AliasFiles where
  contents : List (String × String) := []
  warnings : String := ""
  deriving Inhabited

inductive LoadState where
  | next (dirs files : List String) (acc : AliasFiles)
  | dir (dir : String) (more : List String) (acc : AliasFiles) (st : Option (Fd × List DirEntry))
  | file (file : String) (dirs files : List String) (acc : AliasFiles) (st : Option (Fd × ReadProgress))

def aliasWarning (path err : String) := "warning: invalid alias: " ++ err ++ "\n--> " ++ path ++ "\n |\n |\n"

def loadStep (custom : Bool) : LoadState → FreeSys CoreCaps (LoadState ⊕ Except String AliasFiles)
  | .next dirs (f::fs) acc => return .inl (.file f dirs fs acc none)
  | .next (d::ds) [] acc => return .inl (.dir d ds acc none)
  | .next [] [] acc => return .inr (.ok acc)
  | .dir d ds acc st => do
    match ← (FsLib.readDir hIo hFs (bytes d)).step st with
    | .inl st' => return .inl (.dir d ds acc st')
    | .inr (.ok es) => return .inl (.next ds (es.map (fun entry => joinPath d (lossy entry.name))) acc)
    | .inr (.err e) =>
      if !custom && e == .ENOENT then return .inl (.next ds [] acc)
      return .inr (.error (osErr e))
    | _ => return .inr (.error (osErr .EIO))
  | .file f ds fs acc st => do
    match ← (FsLib.readFileAll hIo hFs (bytes f)).step st with
    | .inl st' => return .inl (.file f ds fs acc st')
    | .inr (.ok bs) =>
      match String.fromUTF8? bs.toByteArray with
      | some txt => return .inl (.next ds fs {acc with contents := (f,txt) :: acc.contents})
      | none => return .inl (.next ds fs {acc with warnings := acc.warnings ++ aliasWarning f "stream did not contain valid UTF-8"})
    | .inr (.err e) => return .inl (.next ds fs {acc with warnings := acc.warnings ++ aliasWarning f (osErr e)})
    | _ => return .inl (.next ds fs acc)

end Ag.System
