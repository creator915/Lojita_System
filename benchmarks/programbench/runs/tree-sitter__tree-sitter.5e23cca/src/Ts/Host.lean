import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
import Ownership.PosixFunctor
import Ts.Types
namespace Ts.Host
open Ts.Types LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle Ownership.PosixFunctor

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def bytes (s : String) : Bytes := s.toUTF8.data.toList
def str (bs : Bytes) := (String.fromUTF8? bs.toByteArray).getD ""

def initial : FreeSys CoreCaps (Ctx × List String) := do
  let argv ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let cwd ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
  let tty ← FreeSys.call (PolyOp.getAttr (.ttyAttr 0)).toSys hTty
  let ctx : Ctx := {
    cwd := match cwd with | .ok v => str v | _ => "."
    tty := match tty with | .ok _ => true | _ => false
    env := match env with | .ok es => es.map fun (k,v) => (str k, str v) | _ => []
  }
  return (ctx, match argv with | .ok args => args.map str | _ => [])

structure Walk where
  queue : List String := [""]
  files : List String := []
  dirs : List String := [""]

def visit (st : Walk) (d : String) (es : List DirEntry) : Walk := Id.run do
  let mut next := {st with queue := st.queue.drop 1}
  for e in es do
    let name := str e.name
    let p := join d name
    if name.isEmpty then continue
    match e.kind with
    | .directory =>
      if name != ".git" && name != "node_modules" then
        next := {next with dirs := p::next.dirs, queue := p::next.queue}
    | .regular => next := {next with files := p::next.files}
    | _ => continue
  return next

def walk :=
  PosixMachine.loop ({} : Walk) fun st =>
    PosixMachine.doneOr (A := Walk ⊕ Walk) <| match st.queue with
    | [] => .inl (.inr st)
    | d :: _ => .inr <|
      (FsLib.readDir hIo hFs (bytes (if d.isEmpty then "." else d))).map fun r =>
        .inl (visit st d (match r with | .ok es => es | _ => []))

def loadFiles (files : List String) :=
  PosixMachine.loop (files, ([] : Assoc)) fun (ps,acc) =>
    PosixMachine.doneOr (A := (List String × Assoc) ⊕ Assoc) <| match ps with
    | [] => .inl (.inr acc)
    | p::tail => .inr <|
      (FsLib.readFileAll hIo hFs (bytes p)).map fun r =>
        .inl (tail, (p,match r with | .ok data => str data | _ => "")::acc)

def context (c : Ctx) :=
  walk.bind fun st =>
    (loadFiles st.files).map fun fs => {c with files := fs, dirs := st.dirs.reverse}

def makeDirs (dirs : List String) :=
  PosixMachine.loop dirs fun ds =>
    PosixMachine.doneOr (A := List String ⊕ Unit) <| match ds with
    | [] => .inl (.inr ())
    | d::rest => .inr <| (FsLib.mkdirP hFs (bytes d)).map fun _ => .inl rest

def save (files : Assoc) :=
  PosixMachine.loop files fun fs =>
    PosixMachine.doneOr (A := Assoc ⊕ Unit) <| match fs with
    | [] => .inl (.inr ())
    | (p,s)::rest =>
      let b := bytes p
      .inr <| (FsLib.mkdirP hFs (FsLib.parentAndName b).1).andThen <|
        (FsLib.writeFileTrunc hIo hFs b (bytes s)).map fun _ => .inl rest

def emit (o : Out) :=
  (makeDirs o.dirs).andThen <| (save o.writes).andThen <|
  (writeAll hIo {fd := 1, remaining := bytes o.stdout}).andThen <|
  (writeAll hIo {fd := 2, remaining := bytes o.stderr}).map fun _ => o.code

end Ts.Host
