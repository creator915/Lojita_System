import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import Pastel.Core
namespace Pastel.PickTool
open LojitaCtx.Posix LojitaCtx.Io

private def hIo : .fdIoCap ∈ CoreCaps := .head _
private def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hNet : .netCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
private def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
private def bs (s : String) := s.toUTF8.data.toList

structure Candidate where
  path : String
  args : List String
  name : String

def flags (name : String) : List String :=
  match name with
  | "gpick" => ["--pick","--single","--output"]
  | "zenity" => ["--color-selection"]
  | "yad" => ["--color"]
  | "kcolorchooser" => ["--print"]
  | "colorpicker" => ["--short","--one-shot"]
  | "chameleon" => ["--pick"]
  | "hyprpicker" => ["--format=hex"]
  | "gdbus" => ["call","--session","--dest","org.gnome.Shell.Screenshot",
    "--object-path","/org/gnome/Shell/Screenshot","--method","org.gnome.Shell.Screenshot.PickColor"]
  | _ => []

def candidates (env : List (String × String)) (pref : String) : List Candidate :=
  let paths := (((env.lookup "PATH").getD "/usr/bin:/bin").splitOn ":").eraseDups
  let names := ["gpick","xcolor","wcolor","grabc","colorpicker","chameleon","kcolorchooser","zenity","yad","hyprpicker","gdbus"]
  let allowed := if pref.isEmpty then names else names.filter (· == pref)
  let display := (env.lookup "DISPLAY").isSome || (env.lookup "WAYLAND_DISPLAY").isSome
  (allowed.filter (fun n => n != "gdbus" || display)).flatMap fun n =>
    paths.map fun d => ⟨(if d.isEmpty then "." else d) ++ "/" ++ n, n :: flags n, n⟩

def closeFd (fd : Fd) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  pure ()

def launch (spec : Candidate) : FreeSys CoreCaps (Option (Fd × Fd)) := do
  let .ok _ ← FreeSys.call (PolyOp.getAttr (.access none (bs spec.path) 1 true)).toSys hFs | return none
  let .ok (p,c) ← FreeSys.call (PolyOp.acquire (.socketPair false false true)).toSys hNet | return none
  let .ok nullFd ← FreeSys.call (PolyOp.acquire (.openFile none (bs "/dev/null") {access := .readWrite, cloexec := true} 0)).toSys hFs
    | closeFd p; closeFd c; return none
  let r ← FreeSys.call (PolyOp.acquire (.spawnChild {
    program := bs spec.path, argv := spec.args.map bs,
    fdMap := [(nullFd,0),(c,1),(nullFd,2)], newProcessGroup := false })).toSys hProc
  closeFd nullFd
  closeFd c
  match r with
  | .ok child => return some (child,p)
  | _ => closeFd p; return none

inductive Stage where
  | search (options : List Candidate)
  | capture (options : List Candidate) (name : String) (child fd : Fd) (rd : ReadProgress)

def decodeResult (name s : String) : String :=
  let v := s.trimAscii.toString
  if name == "gdbus" then
    match (v.splitOn "<(")[1]? with
    | none => v
    | some post =>
      let values := ((post.splitOn ")").headD "").splitOn ","
      match values.mapM (fun x => Pastel.Core.number x.trimAscii.toString) with
      | some [r,g,b] => "rgb(" ++ String.intercalate "," ([r,g,b].map (fun x => toString (Pastel.Core.byte x))) ++ ")"
      | _ => v
  else
    let line := (v.splitOn "\n").headD v
    if line.startsWith "#" && line.length == 13 then
      "#" ++ ((line.drop 1).take 2).toString ++ ((line.drop 5).take 2).toString ++ ((line.drop 9).take 2).toString
    else line

def advance : Stage → FreeSys CoreCaps (Stage ⊕ Option String)
  | .search [] => pure (.inr none)
  | .search (s :: ss) => do
    let pair ← launch s
    match pair with
    | none => return .inl (.search ss)
    | some (child,fd) => return .inl (.capture ss s.name child fd (.ready {fd := fd}))
  | .capture ss name child fd rd => match readStep hIo .all rd with
    | .ask op h next => .step op h (fun x => pure (.inl (.capture ss name child fd (next x))))
    | .done (got,_) => do
      closeFd fd
      let rc ← FreeSys.call (PolyOp.observe (.childReap child false)).toSys hProc
      closeFd child
      match got, rc with
      | .ok (some data), .ok (some {status := .exited 0, ..}) =>
        let out := decodeResult name ((String.fromUTF8? data.toByteArray).getD "")
        if !out.isEmpty then return .inr (some out) else return .inl (.search ss)
      | _,_ => return .inl (.search ss)

end Pastel.PickTool
