import Rnr.Types
import Rnr.Util
import Rnr.Plan
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
namespace Rnr.Ops

open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle Rnr.Types Rnr.Util

def getTime : FreeSys CoreCaps (String × String) := do
  match ← FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock with
  | .ok ns => return stamps (Nat.div ns 1000000000)
  | _ => return stamps 0

def savePlan (encode : String → List Op → String) (cfg : Config) (color : Bool) (ops : List Op) :=
  PosixMachine.doneOr <|
    if cfg.noDump || !(cfg.dump || cfg.force) then .inl (none : Option String) else
    .inr <| thenM (PosixMachine.ofFree getTime) fun (dt, ds) =>
      let path := cfg.dumpPrefix ++ ds ++ ".json"
      let create := FreeSys.call (PolyOp.acquire (.openFile none (b path)
        {access := .writeOnly, create := true, trunc := true, cloexec := true} 0o666)).toSys hFs
      let writer := FsLib.withFd hIo create fun fd =>
        (writeAll hIo {fd, remaining := b (encode dt ops)}).map fun
          | (.ok _, _) => Ret.ok true
          | _ => .ok false
      writer.map fun
        | .ok true => none
        | .ok false => some (errorText color "Cannot parse JSON file " path)
        | _ => some (errorText color "Cannot create file " path)

def loadPlan (decode : String → Option (List Op)) (cfg : Config) (color : Bool) :=
  let path := cfg.paths.headD ""
  let openRead := FreeSys.call (PolyOp.acquire (.openFile none (b path) {cloexec := true} 0)).toSys hFs
  let reader := FsLib.withFd hIo openRead fun fd =>
    (readAll hIo {fd}).map fun (contents, _) =>
      Ret.ok <| match contents with
      | .ok bytes => (String.fromUTF8? bytes.toByteArray).bind decode
      | _ => none
  reader.map fun
    | .ok (some ops) => Except.ok (if cfg.undo then Rnr.Plan.undo ops else ops)
    | .ok none => .error (errorText color "Cannot parse JSON file " path)
    | _ => .error (errorText color "Cannot open/read file " path)

def copyData (src dst : Fd) :=
  loopM () fun () =>
    thenM (PosixMachine.ofFree (FreeSys.call (PolyOp.observe (.stream src 65536 none)).toSys hIo)) fun read =>
      eitherM <| match read with
        | .ok data =>
          if data.isEmpty then
            .inl <| PosixMachine.ofFree (pure (Sum.inr (.ok ()) : Unit ⊕ Ret Unit))
          else
            .inr <| (writeAll hIo {fd := dst, remaining := data.data.toList}).map fun
              | (.ok _, _) => .inl ()
              | (r, _) => .inr r
        | .err .EINTR => .inl (PosixMachine.ofFree (pure (.inl ())))
        | .err e => .inl (PosixMachine.ofFree (pure (.inr (.err e))))
        | .wouldBlock w => .inl (PosixMachine.ofFree (pure (.inr (.wouldBlock w))))

def copyFile (src dst : String) (mode : FileMode) :=
  FsLib.withFd hIo (FreeSys.call
      (PolyOp.acquire (.openFile none (b src) {cloexec := true} 0)).toSys hFs) fun rfd =>
    FsLib.withFd hIo (FreeSys.call
        (PolyOp.acquire (.openFile none (b dst) {access := .writeOnly, create := true, excl := true, cloexec := true} (mode % 512))).toSys hFs)
      fun wfd =>
        -- Set the permissions before writing: the OS may clear privilege bits
        -- on a non-empty write, without changing permissions for an empty copy.
        thenM (PosixMachine.ofFree (FreeSys.call (.fchmod wfd (mode % 4096)) hFs)) fun changed =>
          PosixMachine.doneOr <| match changed with
            | .ok _ => .inr (copyData rfd wfd)
            | .err e => .inl (.err e)
            | .wouldBlock w => .inl (.wouldBlock w)

def makeBackup (src : String) (mode : FileMode) :=
  let (parent, name) := (Rnr.Plan.splitName src).getD ("", src)
  let base := Rnr.Plan.joined parent (name ++ ".bk")
  loopM 0 fun i =>
    let path := if i == 0 then base else base ++ "." ++ toString i
    (copyFile src path mode).map fun
      | .ok _ => .inr (some path)
      | .err .EEXIST => .inl (i + 1)
      | _ => .inr none

def backupFor (cfg : Config) (color : Bool) (src : String) :=
  let fail := Except.error (ε := String) (α := Option String) (errorText color "Cannot create a backup of " src)
  PosixMachine.doneOr <| if !cfg.force || !cfg.backup then .inl (.ok none)
    else if src.contains (Char.ofNat 0) then .inl fail
    else .inr <| thenM (PosixMachine.ofFree (pathStat src true)) fun st =>
      PosixMachine.doneOr <| match st with
        | .ok s => match s.kind with
          | .directory => .inl (.ok none)
          | .regular => .inr <| (makeBackup src s.mode).map fun
            | none => fail
            | some p => .ok (some p)
          | _ => .inl fail
        | _ => .inl fail

def rename (color : Bool) (op : Op) : FreeSys CoreCaps (Option String) := do
  let err := fun s => some (errorText color "Cannot rename " (op.source ++ " -> " ++ op.target ++ "\n" ++ s))
  if op.source.contains (Char.ofNat 0) || op.target.contains (Char.ofNat 0) then
    return err "file name contained an unexpected NUL byte"
  match ← FreeSys.call (PolyOp.mutate (.graph (.rename none (b op.source) none (b op.target) false false))).toSys hFs with
  | .ok () => return none
  | .err e => return err (errDesc e)
  | .wouldBlock _ => return err (errDesc .EAGAIN)

abbrev Failure := UInt32 × String
abbrev Line := Bool → Op → Except String String
abbrev BackupLine := Bool → String → String → String

def describe (line : Line) (silent color : Bool) (op : Op) : String × Option Failure :=
  if silent then ("", none) else
    match line color op with
    | .ok s => (s, none)
    | .error e => ("", some (101, e))

def moveAndShow (line : Line) (cfg : Config) (color : Bool) (op : Op) : FreeSys CoreCaps (String × Option Failure) := do
  if cfg.force then
    if let some e ← rename color op then return ("", some (1, e))
  return describe line cfg.silent color op

-- The operation and backup phases have no filesystem effects without --force.
-- A requested dry-run dump is a separate, explicit phase.
theorem dry_move_is_pure (line : Line) (cfg : Config) (color : Bool) (op : Op) :
    moveAndShow line {cfg with force := false} color op = .pure (describe line cfg.silent color op) := rfl

theorem dry_backup_is_pure (cfg : Config) (color : Bool) (src : String) :
    let m := backupFor {cfg with force := false} color src
    m.step m.init = .pure (.inr (.ok none)) := rfl

theorem no_dump_is_pure (enc : String → List Op → String) (cfg : Config) (color : Bool) (ops : List Op) :
    let m := savePlan enc {cfg with noDump := true} color ops
    m.step m.init = .pure (.inr none) := rfl

def perform (line : Line) (backupLine : BackupLine) (cfg : Config) (color : Bool) (op : Op) :=
  thenM (backupFor cfg color op.source) fun bk => PosixMachine.doneOr <| match bk with
    | .error e => .inl ("", some ((1 : UInt32), e))
    | .ok path =>
      let msg := if cfg.silent then "" else (path.map (backupLine color op.source)).getD ""
      .inr <| thenM (say 1 msg) fun _ => PosixMachine.ofFree (moveAndShow line cfg color op)

def runList (line : Line) (backupLine : BackupLine) (cfg : Config) (color : Bool) (ops : List Op) :=
  loopM ops fun pending => PosixMachine.doneOr <|
    match pending with
    | [] => .inl (Sum.inr (none : Option Failure))
    | o :: os =>
      .inr <| thenM (perform line backupLine cfg color o) fun (s, failed) =>
        (say 1 s).map fun _ => if failed.isSome then .inr failed else .inl os

end Rnr.Ops
