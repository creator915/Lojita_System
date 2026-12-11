import Pls.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.PosixFunctor
namespace Pls.Birth
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle Pls.Types

-- StatObs carries the three POSIX timestamps, but not the filesystem birth time.
-- Ask stat(1) for that one field, in a single batch of argument-vector entries.
private def close (fd : Fd) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return ()

def spawnStat (paths : List String) : FreeSys CoreCaps (Option (Fd × Fd)) := do
  let .ok (rfd, wfd) ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo | return none
  let .ok nullfd ← FreeSys.call (PolyOp.acquire
      (.openFile none (bytes "/dev/null") {access := .writeOnly, cloexec := true} 0)).toSys hFs
    | close rfd; close wfd; return none
  let argv := ["stat", "--printf=%n\\0%.9W\\0", "--"] ++ paths
  let sp : SpawnSpec := {
    program := bytes "/usr/bin/stat"
    argv := argv.map bytes
    fdMap := [(wfd, 1), (nullfd, 2)]}
  let res ← FreeSys.call (PolyOp.acquire (.spawnChild sp)).toSys hProc
  close wfd; close nullfd
  match res with
  | .ok child => return some (rfd, child)
  | _ => close rfd; return none

def capture (paths : List String) :=
  (PosixMachine.ofFree (spawnStat paths)).bind fun
    | none => PosixMachine.doneOr (.inl ([] : Bytes))
    | some (rfd, child) => PosixMachine.doneOr <| .inr <|
      (readAll hIo {fd := rfd}).bind fun (bs,_) =>
        PosixMachine.ofFree (A := Bytes) do
          close rfd
          let _ ← FreeSys.call (PolyOp.observe (.childReap child false)).toSys hProc
          close child
          return match bs with | .ok data => data | _ => []

def decodeTime (s : String) : Option Nat := do
  let parts := s.splitOn "."
  let seconds ← (← parts.head?).toNat?
  let subsec := (parts[1]?.getD "").toList ++ List.replicate 9 '0'
  return seconds * 1000000000 + ((String.ofList <| subsec.take 9).toNat?.getD 0)

def times : List Bytes → List (String × Nat)
  | p :: v :: rest => ((decodeTime (str v)).map (fun n => (str p, n))).toList ++ times rest
  | _ => []

def applyTimes (ns : List Node) (raw : Bytes) : List Node :=
  let ts := times (raw.splitOn 0)
  ns.map fun n => {n with btimeNs := (ts.lookup n.path).getD n.btimeNs}

def needs (o : Opts) : Bool :=
  o.det.contains "all" || o.det.contains "btime" || o.sort.contains "btime" || o.sort.contains "btime_"

def annotate (o : Opts) (ns : List Node) :=
  PosixMachine.doneOr <| if ns.isEmpty || !needs o then .inl ns else
    .inr <| (capture (ns.map Node.path)).map (applyTimes ns)

end Pls.Birth
