import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
import Tiny.Types
namespace Tiny.Runtime
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle Tiny.Types

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def startup : FreeSys CoreCaps (List String × Nat × List (String × String)) := do
  let .ok argv ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv | return ([],0,[])
  let .ok ns ← FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock | return (argv.map str,0,[])
  let .ok vars ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv | return (argv.map str, Nat.div ns 1000000000,[])
  let paths := (show List (Bytes × Bytes) from vars).filterMap fun (key,v) =>
    let k := str key
    if ["C_INCLUDE_PATH","CPATH","LIBRARY_PATH"].contains k then some (k,str v) else none
  return (argv.map str, Nat.div ns 1000000000,paths)

inductive RequestIO (J : Type) where
  | more (job : J)
  | load (name : String) (resume : Option Bytes → J)
  | finish (result : Result)

abbrev Machine (S A : Type) := PosixMachine CoreCaps S A

inductive Stage (J : Type) where
  | work (job : J)
  | reading (name : String) (resume : Option Bytes → J) (progress : Option (Fd × ReadProgress))
  | stdin (resume : Option Bytes → J) (progress : ReadProgress)

def nextInput {J : Type} (resume : Option Bytes → J) (r : Ret Bytes) : Stage J :=
  .work (resume (match r with | .ok bs => some bs | _ => none))

def drive {J : Type} (start : J) (tick : J → RequestIO J) : Machine (Stage J) Result :=
  ⟨.work start, fun
    | .work j => .pure <| match tick j with
      | .more k => .inl (.work k)
      | .finish r => .inr r
      | .load "-" f => .inl (.stdin f (readAll hIo { fd := 0 }).init)
      | .load path f => .inl (.reading path f none)
    | .reading name f p => ((FsLib.readFileAll hIo hFs (bytes name)).step p).bind fun
      | .inl p' => .pure (.inl (.reading name f p'))
      | .inr r => .pure (.inl (nextInput f r))
    | .stdin f p => ((readAll hIo {fd := 0}).step p).bind fun
      | .inl p' => .pure (.inl (.stdin f p'))
      | .inr (r,_) => .pure (.inl (nextInput f r))⟩

def flushFile (f : ProductFile) := FsLib.writeFileTrunc hIo hFs (bytes f.name) f.data f.mode

def flush (r : Result) :=
  let m : Machine (Result × Option (Fd × WriteProgress)) Result := ⟨(r,none), fun (res, p) =>
    match res.files with
    | [] => .pure (.inr res)
    | f :: fs => ((flushFile f).step p).bind fun
      | .inl p' => .pure (.inl (res,p'))
      | .inr ans =>
        let next := { res with files := fs }
        match ans with
        | .ok _ => .pure (.inl (next,none))
        | _ =>
          let error := if f.name.endsWith ".d" then
              { fail ("could not open '" ++ f.name ++ "'") with rc := 0 }
            else if f.name.endsWith ".i" then
              { fail ("could not write '" ++ f.name ++ "'") with out := "\n" }
            else fail ("could not write '" ++ f.name ++ ": No such file or directory'")
          .pure (.inl (next.join error,none))⟩
  m.bind fun res =>
    (writeAll hIo {fd := 1, remaining := bytes res.out}).andThen
    ((writeAll hIo {fd := 2, remaining := bytes res.err}).map fun _ => UInt32.ofNat res.rc)
end Tiny.Runtime
