import Ty.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Errno
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace Ty.Runtime
open Ty.Types

open LojitaCtx.Posix LojitaCtx.Io

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def b (s : String) : Bytes := s.toUTF8.data.toList
def decode (x : Bytes) := (String.fromUTF8? x.toByteArray).getD (String.ofList (x.map fun c => Char.ofNat c.toNat))

def argsEnv : FreeSys CoreCaps (List String × Pairs) := do
  let .ok argv ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv | return ([],[])
  let .ok env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv | return (argv.map decode,[])
  return (argv.map decode, env.map fun (k,v) => (decode k,decode v))

def loopM {S T A : Type} (init : S) (body : S → PosixMachine CoreCaps T (S ⊕ A)) :
    PosixMachine CoreCaps (S × T) A :=
  ⟨(init,(body init).init), fun (s,t) => do
    match ← (body s).step t with
    | .inl t' => return .inl (s,t')
    | .inr (.inl s') => return .inl (s',(body s').init)
    | .inr (.inr x) => return .inr x⟩

def selectM {S T A : Type} (a : Bool) (p : PosixMachine CoreCaps S A)
    (q : PosixMachine CoreCaps T A) : PosixMachine CoreCaps (S ⊕ T) A :=
  ⟨if a then .inl p.init else .inr q.init, fun
    | .inl s => Functor.map (Sum.map Sum.inl id) (p.step s)
    | .inr t => Functor.map (Sum.map Sum.inr id) (q.step t)⟩

def pureM {A : Type} (a : A) := PosixMachine.ofFree (Δ := CoreCaps) (FreeSys.pure a)

def statFile (path : String) : FreeSys CoreCaps Bool := do
  let .ok st ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (b path) true))).toSys hFs
    | return false
  return st.kind == .regular && st.size < 33554432

def readPath (path : String) :=
  selectM (path == "-") ((readAll hIo { fd := 0 }).map Prod.fst)
    ((PosixMachine.ofFree (statFile path)).bind fun ok =>
      selectM ok (FsLib.readFileAll hIo hFs (b path)) (pureM (.err .ENOENT)))

def loadFiles (initial : List String) (more : String → String → List String) :=
  loopM (initial, ([] : List String), ([] : Pairs)) fun (paths,seen,files) =>
    match paths with
    | [] => selectM true (pureM (.inr files))
        ((readPath "").map fun _ => .inr files)
    | path :: rest =>
      let skip := seen.contains path || seen.length >= 256 || path.isEmpty
      selectM skip (pureM (.inl (rest,seen,files))) ((readPath path).map fun
        | .ok data =>
          let s := (String.fromUTF8? data.toByteArray).getD "\x00InvalidUtf8\x00"
          .inl (rest ++ more path s, path :: seen, (path,s) :: files)
        | _ => .inl (rest,path :: seen,files))

def dataBytes (s : String) : Bytes :=
  if s.startsWith "\x00BIN\x00" then (s.drop 5).toString.toList.map (fun c => c.toNat.toUInt8) else b s

def writeFiles (files : Pairs) :=
  loopM files fun files =>
    let (path,s) := files.headD ("","")
    selectM files.isEmpty (pureM (.inr ("":String)))
      ((FsLib.writeFileTrunc hIo hFs (b path) (dataBytes s)).map fun
        | .ok _ => .inl files.tail
        | _ => let ext := ((path.splitOn ".").getLast?.getD "").toUpper
          .inr ("error: failed to write " ++ ext ++ " file (No such file or directory (os error 2))\n\n"))

def emit (o : Output) :=
  (writeFiles o.files).bind fun problem =>
    (writeAll hIo {fd := 1, remaining := dataBytes o.out}).andThen
      ((writeAll hIo {fd := 2, remaining := b (problem ++ o.err)}).map fun _ =>
        if problem.isEmpty then o.code else (1 : UInt32))

end Ty.Runtime
