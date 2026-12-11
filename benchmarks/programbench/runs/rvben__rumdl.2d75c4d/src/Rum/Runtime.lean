import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
import Rum.Types
namespace Rum.Runtime
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle Rum.Types

def cycleM {X S A : Type} (x : X) (f : X → PosixMachine CoreCaps S (X ⊕ A)) :
    PosixMachine CoreCaps (X × S) A :=
  ⟨(x, (f x).init), fun (u,s) => ((f u).step s).bind fun
    | .inl t => .pure (.inl (u,t))
    | .inr (.inl v) => .pure (.inl (v,(f v).init))
    | .inr (.inr a) => .pure (.inr a)⟩

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def b (s : String) : Bytes := s.toUTF8.data.toList
def decode (bs : Bytes) := (String.fromUTF8? bs.toByteArray).getD ""
def start := PosixMachine.ofFree (Δ := CoreCaps) do
  let a ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let e ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let c ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
  let args := match a with | .ok xs => xs.map decode | _ => []
  let env := match e with | .ok xs => xs.map (fun (k,v) => (decode k, decode v)) | _ => []
  let cwd := match c with | .ok x => decode x | _ => "."
  return (args,env,cwd)

structure Tree where
  files : List String := []
  dirs : List String := ["."]
  links : List String := []
  deriving Inhabited

def childPath (dir x : String) := if dir == "." then x else dir ++ "/" ++ x

def scan (root : String) :=
  cycleM (([root], {dirs := [root]}) : List String × Tree) fun (todo, t) =>
    PosixMachine.doneOr <| match todo with
    | [] => .inl (.inr t)
    | d :: ds => .inr <|
      (FsLib.readDir hIo hFs (b d)).map fun r =>
        let es := match r with | .ok xs => xs | _ => []
        Sum.inl <| es.foldl (fun (rest,tr) e =>
          let name := decode e.name
          let path := childPath d name
          if name.isEmpty then (rest,tr) else
          match e.kind with
          | .directory =>
            (if name == ".git" then rest else path :: rest, {tr with dirs := path :: tr.dirs})
          | .regular => (rest,{tr with files := path :: tr.files})
          | .symlink => (rest,{tr with links := path :: tr.links})
          | _ => (rest,tr)) (ds,t)

def readChecked (paths : List String) :=
  cycleM ((paths, []) : List String × List (String × Option String)) fun (ps,acc) =>
    PosixMachine.doneOr <| match ps with
    | [] => .inl (.inr acc.reverse)
    | p :: rest => .inr <|
      (FsLib.readFileAll hIo hFs (b p)).map fun
        | .ok data => Sum.inl (rest,(p,String.fromUTF8? data.toByteArray) :: acc)
        | _ => Sum.inl (rest,acc)

def readMany (paths : List String) :=
  (readChecked paths).map fun pairs => pairs.filterMap fun (k,v) => v.map (fun s => (k,s))

def input (needed : Bool) :=
  PosixMachine.doneOr <| if !needed then .inl (some "") else
    .inr <| (readAll hIo {fd := 0}).map fun (r,_) =>
      match r with | .ok data => String.fromUTF8? data.toByteArray | _ => none

def mkdir (paths : List String) : FreeSys CoreCaps Unit := do
  for p in paths do
    let _ ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none (b p) 0o755))).toSys hFs
    pure ()

def removeCache (t : Tree) (dir : String) : FreeSys CoreCaps Unit := do
  for p in t.files ++ t.links do
    if p.startsWith (dir ++ "/") then
      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none (b p) false))).toSys hFs
      pure ()
  for p in t.dirs do
    if p.startsWith (dir ++ "/") || p == dir then
      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none (b p) true))).toSys hFs
      pure ()

def emit (res : Result) :=
  (cycleM res.writes fun ws =>
    PosixMachine.doneOr <| match ws with
    | [] => .inl (.inr ())
    | (path,data)::rest => .inr <|
      (FsLib.writeFileTrunc hIo hFs (b path) (b data)).map fun _ => Sum.inl rest).bind fun _ =>
  (writeAll hIo {fd := 1, remaining := b res.out}).bind fun _ =>
  (writeAll hIo {fd := 2, remaining := b res.err}).map fun _ => res.code

end Rum.Runtime
