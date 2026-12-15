import LojitaCtx.ColoredPolycategory
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.Coalg
import LojitaCtx.Oracle.Spec
import LojitaCtx.Oracle.WireFunctor
import LojitaCtx.Oracle.PosixFunctor
import Ownership.Base
import Ownership.Spec
import Ownership.Prog
import Ownership.ModelFunctor
import Ownership.PosixLaws
import Ownership.PosixFunctor
import LojitaSys.Closure.Sha256
import LojitaSys.Closure.Spec
import LojitaSys.Closure.CodecImpl
import LojitaSys.Component.Spec
import LojitaSys.Chassis.JsonRpc
import LojitaSys.Chassis.LedgerSpec
import LojitaSys.Chassis.LedgerProofs
import LojitaSys.Chassis.ProtocolSpec
import LojitaSys.Chassis.BoundedIo
import LojitaSys.Chassis.CheckpointServer
import LojitaSys.Chassis.McpLoop

namespace LojitaSys.Chassis.OrchEngine
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Ownership.Spec Ownership.PosixFunctor
open LojitaSys.Closure.Spec LojitaSys.Closure.CodecImpl
open LojitaSys.Component.Spec LojitaSys.Chassis.JsonRpc
open LojitaSys.Chassis.LedgerSpec LojitaSys.Chassis.LedgerProofs
open LojitaSys.Chassis.ProtocolSpec LojitaSys.Chassis.BoundedIo
open LojitaSys.Chassis.CheckpointServer LojitaSys.Chassis.McpLoop

/- ## 1. Capabilities, Byte/Path Utilities, and Frozen-IO Filesystem Primitives -/

def hIo    : .fdIoCap   ∈ CoreCaps := .head _
def hFs    : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hNet   : .netCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
def hClock : .clockCap  ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv   : .envCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hProc  : .procCap   ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

def joinPath (dir name : Bytes) : Bytes :=
  if dir.isEmpty then name
  else if name.head? == some 47 then name
  else if dir.getLast? == some 47 then dir ++ name
  else dir ++ [47] ++ name

def resolveAbs (cwd p : Bytes) : Bytes :=
  if p.isEmpty then cwd
  else if p.head? == some 47 then p
  else joinPath cwd p

def splitByte (sep : UInt8) (bs : Bytes) : List Bytes :=
  let rec go (rem cur : Bytes) (acc : List Bytes) : List Bytes :=
    match rem with
    | [] => (cur.reverse :: acc).reverse
    | b :: rest =>
      if b == sep then
        go rest [] (cur.reverse :: acc)
      else
        go rest (b :: cur) acc
  go bs [] []

def joinLines (xs : List Bytes) : Bytes :=
  xs.foldl (fun acc x => if acc.isEmpty then x else acc ++ [10] ++ x) []

def joinComma (xs : List Bytes) : Bytes :=
  xs.foldl (fun acc x => if acc.isEmpty then x else acc ++ [44] ++ x) []

def endsWithBytes (suf xs : Bytes) : Bool :=
  hasPrefixBytes suf.reverse xs.reverse

def containsSubstr (needle : Bytes) : Bytes → Bool
  | [] => needle.isEmpty
  | xs@(_ :: tl) => if hasPrefixBytes needle xs then true else containsSubstr needle tl

def upperAsciiBytes (bs : Bytes) : Bytes :=
  bs.map fun b => if b >= 97 && b <= 122 then b - 32 else b

def envGet (env : List (Bytes × Bytes)) (k : String) : Bytes :=
  let kb := utf8Bytes k
  match env.find? (fun p => p.1 == kb) with
  | some (_, v) => v
  | none        => []

def upsertEnv (env : List (Bytes × Bytes)) (k v : Bytes) : List (Bytes × Bytes) :=
  (k, v) :: env.filter (fun p => p.1 != k)

def mergeEnv (base overrides : List (Bytes × Bytes)) : List (Bytes × Bytes) :=
  overrides.foldl (fun acc (k, v) => upsertEnv acc k v) base

private def dedupBytesAux (seen : List Bytes) : List Bytes → List Bytes
  | []      => []
  | x :: xs => if seen.contains x then dedupBytesAux seen xs else x :: dedupBytesAux (x :: seen) xs

def dedupBytes (xs : List Bytes) : List Bytes :=
  dedupBytesAux [] xs

def parseKvLines (raw : Bytes) : List (Bytes × Bytes) :=
  (splitByte 10 raw).filterMap fun line =>
    let t := trimBytes line
    match t with
    | [] => none
    | 35 :: _ => none
    | _ =>
      match splitFirstByte 61 t with
      | none => none
      | some (k, v) =>
        let kt := trimBytes k
        if kt.isEmpty then none else some (kt, trimBytes v)

def lookupKv (k : String) (kvs : List (Bytes × Bytes)) : Option Bytes :=
  let kb := utf8Bytes k
  (kvs.find? (fun p => p.1 == kb)).map Prod.snd

def lookupAllKv (k : String) (kvs : List (Bytes × Bytes)) : List Bytes :=
  let kb := utf8Bytes k
  kvs.filterMap fun p => if p.1 == kb && !p.2.isEmpty then some p.2 else none

def parentDir (p : Bytes) : Bytes :=
  let segs := splitByte 47 p
  match segs.reverse with
  | [] => []
  | _ :: [] => []
  | _ :: revParent =>
    let joined := revParent.reverse.foldl (fun acc s => if acc.isEmpty then s else acc ++ [47] ++ s) []
    if p.head? == some 47 && joined.head? != some 47 then [47] ++ joined else joined

private def baToBytesOrch (ba : ByteArray) : Bytes :=
  let rec go : Nat → Bytes → Bytes
    | 0, acc => acc
    | k + 1, acc =>
      if h : k < ba.size then go k (ba[k] :: acc)
      else go k acc
  go ba.size []

def writeFdMachineBA (fd : Fd) (ba : ByteArray) :=
  (writeByteArrayMachine hIo fd ba).map fun _ => ()

def writeFdMachine (fd : Fd) (bs : Bytes) :=
  writeFdMachineBA fd bs.toByteArray

def writeStdoutMachine (bs : Bytes) := writeFdMachine 1 bs
def writeStderrMachine (bs : Bytes) := writeFdMachine 2 bs

def readFileBytesMachineBA (path : Bytes) :=
  let flags : OpenFlags := { access := .readOnly, cloexec := true }
  let openAct : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none path flags 0)).toSys hFs
  (PosixMachine.ofFree openAct).bind fun oRes =>
    PosixMachine.doneOr (A := Except Errno ByteArray) <|
      match oRes with
      | .err e        => .inl (.error e)
      | .wouldBlock _ => .inl (.error .EAGAIN)
      | .ok fd        =>
        .inr <|
          (readAllFdMachineBA hIo fd).bind fun ba? =>
            PosixMachine.ofFree (A := Except Errno ByteArray) do
              let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
              match ba? with
              | some ba => return .ok ba
              | none    => return .error .EIO

def readFileBytesMachine (path : Bytes) :=
  (readFileBytesMachineBA path).map fun r => r.map baToBytesOrch

def writeFileBytesMachineBA (path : Bytes) (content : ByteArray) (mode : FileMode := 0o644) :=
  let flags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
  let openAct : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none path flags mode)).toSys hFs
  (PosixMachine.ofFree openAct).bind fun oRes =>
    PosixMachine.doneOr (A := Except Errno Unit) <|
      match oRes with
      | .err e        => .inl (.error e)
      | .wouldBlock _ => .inl (.error .EAGAIN)
      | .ok fd        =>
        .inr <|
          (writeByteArrayMachine hIo fd content).bind fun okW =>
            PosixMachine.ofFree (A := Except Errno Unit) do
              let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
              if okW then return .ok () else return .error .EIO

def writeFileBytesMachine (path content : Bytes) (mode : FileMode := 0o644) :=
  writeFileBytesMachineBA path content.toByteArray mode

def writeFileAtomicMachineBA (path : Bytes) (content : ByteArray) :=
  let tmpPath := path ++ utf8Bytes ".tmp"
  (writeFileBytesMachineBA tmpPath content 0o644).bind fun wRes =>
    PosixMachine.ofFree (A := Except Errno Unit) do
      match wRes with
      | .error e => return .error e
      | .ok () =>
        let rRes ← FreeSys.call
          (PolyOp.mutate (.graph (.rename none tmpPath none path false false))).toSys hFs
        match rRes with
        | .ok ()        => return .ok ()
        | .err e        => return .error e
        | .wouldBlock _ => return .error .EAGAIN

def writeFileAtomicMachine (path content : Bytes) :=
  writeFileAtomicMachineBA path content.toByteArray

def mkdirIfMissingFree (path : Bytes) : FreeSys CoreCaps (Except Errno Unit) := do
  match ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none path 0o755))).toSys hFs with
  | .ok ()        => return .ok ()
  | .err .EEXIST  => return .ok ()
  | .err e        => return .error e
  | .wouldBlock _ => return .error .EAGAIN

private def pathPrefixes (p : Bytes) : List Bytes :=
  let isAbs := p.head? == some 47
  let segs := (splitByte 47 p).filter (fun s => !s.isEmpty)
  let rec go (rem : List Bytes) (cur : Bytes) (acc : List Bytes) : List Bytes :=
    match rem with
    | [] => acc.reverse
    | s :: ss =>
      let next := if cur.isEmpty then (if isAbs then [47] ++ s else s) else cur ++ [47] ++ s
      go ss next (next :: acc)
  go segs [] []

def mkdirParentsFree (p : Bytes) : FreeSys CoreCaps (Except Bytes Unit) := do
  let rec go : List Bytes → FreeSys CoreCaps (Except Bytes Unit)
    | [] => return .ok ()
    | d :: ds => do
      match ← mkdirIfMissingFree d with
      | .ok () => go ds
      | .error _ => return .error (utf8Bytes "MKDIR_FAILED: " ++ d)
  go (pathPrefixes p)

/-- Ensure standard §8.1 persistent node directory tree (`spec`, `src`, `nodes`, `.node/{scratch,profiles,tmp}`). -/
def ensureNodeDirsFree (nodeDir : Bytes) : FreeSys CoreCaps (Except Errno Unit) := do
  match ← mkdirParentsFree nodeDir with
  | .error _ => return .error .EIO
  | .ok () =>
    let subdirs : List Bytes := [
      joinPath nodeDir (utf8Bytes "spec"),
      joinPath nodeDir (utf8Bytes "src"),
      joinPath nodeDir (utf8Bytes "nodes"),
      joinPath nodeDir (utf8Bytes ".node"),
      joinPath nodeDir (utf8Bytes ".node/scratch"),
      joinPath nodeDir (utf8Bytes ".node/profiles"),
      joinPath nodeDir (utf8Bytes ".node/tmp")
    ]
    let rec go : List Bytes → FreeSys CoreCaps (Except Errno Unit)
      | [] => return .ok ()
      | d :: ds => do
        match ← mkdirIfMissingFree d with
        | .ok () => go ds
        | .error e => return .error e
    go subdirs

private def writeChunkAllMachine (fd : Fd) (chunk : ByteArray) :=
  PosixMachine.loop (0 : Nat) fun off =>
    PosixMachine.doneOr (A := Nat ⊕ Except Errno Unit) <|
      if off >= chunk.size then .inl (.inr (.ok ()))
      else
        let slice := if off == 0 then chunk else chunk.extract off chunk.size
        let act : FreeSys CoreCaps (Ret Nat) :=
          FreeSys.call (PolyOp.mutate (.stream fd slice none)).toSys hIo
        .inr <|
          (PosixMachine.ofFree act).map fun r =>
            match r with
            | .ok n =>
              if n == 0 then .inr (.error .EIO)
              else .inl (off + n)
            | .err .EINTR => .inl off
            | .err e      => .inr (.error e)
            | .wouldBlock _ => .inr (.error .EAGAIN)

def copyFileStreamMachine (srcPath dstPath : Bytes) (mode : FileMode := 0o755) :=
  let rFlags : OpenFlags := { access := .readOnly, cloexec := true }
  let wFlags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
  let openSrc : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none srcPath rFlags 0)).toSys hFs
  let openDst : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none dstPath wFlags mode)).toSys hFs
  (PosixMachine.ofFree openSrc).bind fun sRes =>
    PosixMachine.doneOr (A := Except Errno Unit) <|
      match sRes with
      | .err e        => .inl (.error e)
      | .wouldBlock _ => .inl (.error .EAGAIN)
      | .ok sfd       =>
        .inr <|
          (PosixMachine.ofFree openDst).bind fun dRes =>
            eitherMachine <|
              match dRes with
              | .err e =>
                .inl <| PosixMachine.ofFree (A := Except Errno Unit) do
                  let _ ← FreeSys.call (PolyOp.release (.fd sfd)).toSys hIo
                  return .error e
              | .wouldBlock _ =>
                .inl <| PosixMachine.ofFree (A := Except Errno Unit) do
                  let _ ← FreeSys.call (PolyOp.release (.fd sfd)).toSys hIo
                  return .error .EAGAIN
              | .ok dfd =>
                .inr <|
                  (PosixMachine.loop () fun () =>
                    let readAct : FreeSys CoreCaps (Ret ByteArray) :=
                      FreeSys.call (PolyOp.observe (.stream sfd 65536 none)).toSys hIo
                    (PosixMachine.ofFree readAct).bind fun rRes =>
                      PosixMachine.doneOr (A := Unit ⊕ Except Errno Unit) <|
                        match rRes with
                        | .err .EINTR   => .inl (.inl ())
                        | .err e        => .inl (.inr (.error e))
                        | .wouldBlock _ => .inl (.inr (.error .EAGAIN))
                        | .ok chunk     =>
                          if chunk.size == 0 then .inl (.inr (.ok ()))
                          else
                            .inr <|
                              (writeChunkAllMachine dfd chunk).map fun wRes =>
                                match wRes with
                                | .ok ()   => .inl ()
                                | .error e => .inr (.error e)
                  ).bind fun copyRes =>
                    PosixMachine.ofFree (A := Except Errno Unit) do
                      let _ ← FreeSys.call (PolyOp.release (.fd sfd)).toSys hIo
                      let _ ← FreeSys.call (PolyOp.release (.fd dfd)).toSys hIo
                      return copyRes

private def isDotOrDotDot (name : Bytes) : Bool :=
  name == [46] || name == [46, 46]

private def containsParentEscape (p : Bytes) : Bool :=
  (splitByte 47 p).any (fun seg => seg == [46, 46])

private def isSafeTempTarget (path : Bytes) : Bool :=
  !path.isEmpty && path != [47] && path != [46] && !containsParentEscape path

private def unlinkOrPushEntries (dirPath : Bytes) :
    List DirEntry → List Bytes → FreeSys CoreCaps (List Bytes)
  | [], subDirs => return subDirs
  | ent :: rest, subDirs => do
    if isDotOrDotDot ent.name then
      unlinkOrPushEntries dirPath rest subDirs
    else
      let child := joinPath dirPath ent.name
      if ent.kind == .directory then
        unlinkOrPushEntries dirPath rest (child :: subDirs)
      else
        let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none child false))).toSys hFs
        unlinkOrPushEntries dirPath rest subDirs

private def drainDirEntriesMachine (dirPath : Bytes) (dirFd : Fd) :=
  PosixMachine.loop ([] : List Bytes) fun subDirs =>
    PosixMachine.ofFree (A := List Bytes ⊕ List Bytes) do
      let dRes : Ret (List DirEntry) ←
        FreeSys.call (PolyOp.observe (.dirEntries dirFd 128)).toSys hFs
      match dRes with
      | .ok [] => return .inr subDirs
      | .ok entries =>
        let nextSub ← unlinkOrPushEntries dirPath entries subDirs
        return .inl nextSub
      | _ => return .inr subDirs

/-- Zero-`fuel` safe recursive directory cleanup (`O_NOFOLLOW` open, refuses `/`, `.`, `..`). -/
def rmTreeMachine (rootPath : Bytes) :=
  let StepOut := List (Bytes × Bool) ⊕ Unit
  PosixMachine.doneOr (A := Unit) <|
    if !isSafeTempTarget rootPath then
      .inl ()
    else
      .inr <|
        PosixMachine.loop ([(rootPath, false)] : List (Bytes × Bool)) fun stack =>
          PosixMachine.doneOr (A := StepOut) <|
            match stack with
            | [] => .inl (.inr ())
            | (cur, true) :: rest =>
              .inr <|
                eitherMachine <|
                  .inl <|
                    PosixMachine.ofFree (A := StepOut) do
                      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none cur true))).toSys hFs
                      return .inl rest
            | (cur, false) :: rest =>
              .inr <|
                eitherMachine <|
                  .inr <|
                    let dFlags : OpenFlags :=
                      { access := .readOnly, directory := true, nofollow := true, cloexec := true }
                    let openDirAct : FreeSys CoreCaps (Ret Fd) :=
                      FreeSys.call (PolyOp.acquire (.openFile none cur dFlags 0)).toSys hFs
                    (PosixMachine.ofFree openDirAct).bind fun oRes =>
                      eitherMachine <|
                        match oRes with
                        | .ok dfd =>
                          .inl <|
                            (drainDirEntriesMachine cur dfd).bind fun subDirs =>
                              PosixMachine.ofFree (A := StepOut) do
                                let _ ← FreeSys.call (PolyOp.release (.fd dfd)).toSys hIo
                                let pushed := subDirs.map (fun d => (d, false))
                                return .inl (pushed ++ (cur, true) :: rest)
                        | _ =>
                          .inr <|
                            PosixMachine.ofFree (A := StepOut) do
                              let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none cur false))).toSys hFs
                              return .inl rest

/- ## 2. Resident `lojita-kerneld` Client & Closure/Role Manifest Loaders -/

def loadModRefMachine (path : Bytes) :=
  PosixMachine.doneOr (A := Except Bytes ModRef) <|
    if hasPrefixBytes (utf8Bytes "cas:") path then
      .inl (.ok (.casBlob (path.drop 4)))
    else
      .inr <|
        (readFileBytesMachine path).map fun
          | .ok bs   => .ok (.inline bs)
          | .error _ => .error (utf8Bytes "READ_FILE_FAILED: " ++ path)

def loadModRefsMachine (paths : List Bytes) :=
  let StepOut := (List Bytes × List ModRef) ⊕ Except Bytes (List ModRef)
  PosixMachine.loop (paths, ([] : List ModRef)) fun (rem, acc) =>
    PosixMachine.doneOr (A := StepOut) <|
      match rem with
      | [] => .inl (.inr (.ok acc.reverse))
      | p :: ps =>
        .inr <|
          (loadModRefMachine p).map fun (r : Except Bytes ModRef) =>
            match r with
            | .ok m    => (Sum.inl (ps, m :: acc) : StepOut)
            | .error e => (Sum.inr (.error e) : StepOut)

abbrev OracleRunState (k : KernelRetKind) : Type :=
  Unit ⊕ UnixOracleConn ×
    (Except Bytes (KernelReply k) ⊕ IpcCallState k ⊕ (UnixOracleConn × KernelReply k) × Unit)

def oracleCheckMod (sockPath : Bytes) (deps : List ModRef) (mod : ModRef) :
    PosixMachine CoreCaps (OracleRunState .modSeal) (Except Bytes ModSeal) :=
  (runOverUnixOracle hIo hNet sockPath (.checkModule deps mod)).map fun r =>
    match r with
    | .ok (.ok mSeal) => Except.ok mSeal
    | .ok (.error e)  => Except.error e
    | .error e        => Except.error e

def oracleBuildExe (sockPath : Bytes) (mods : List ModRef) (entry : Bytes) :
    PosixMachine CoreCaps (OracleRunState .exeSeal) (Except Bytes ExeSeal) :=
  (runOverUnixOracle hIo hNet sockPath (.buildExe mods entry)).map fun r =>
    match r with
    | .ok (.ok eSeal) => Except.ok eSeal
    | .ok (.error e)  => Except.error e
    | .error e        => Except.error e

def oracleVerifyExe (sockPath : Bytes) (eSeal : ExeSeal) :
    PosixMachine CoreCaps (OracleRunState .sealValid) (Except Bytes Bool) :=
  (runOverUnixOracle hIo hNet sockPath (.verifyExeSeal eSeal)).map fun r =>
    match r with
    | .ok (.ok b)    => Except.ok b
    | .ok (.error e) => Except.error e
    | .error e       => Except.error e

def oracleEvalFast (sockPath : Bytes) (deps : List ModRef) (mod : ModRef) (declName : Bytes) :
    PosixMachine CoreCaps (OracleRunState .fastEval) (Except Bytes FastEvalResult) :=
  (runOverUnixOracle hIo hNet sockPath (.evalFast deps mod declName)).map fun r =>
    match r with
    | .ok (.ok fe)   => Except.ok fe
    | .ok (.error e) => Except.error e
    | .error e       => Except.error e

def verifyModuleMachine (sockPath : Bytes) (depPaths : List Bytes) (mainPath : Bytes) :=
  (loadModRefsMachine depPaths).bind fun depsRes =>
    PosixMachine.doneOr (A := Except Bytes ModSeal) <|
      match depsRes with
      | .error e => .inl (.error e)
      | .ok deps =>
        .inr <|
          (loadModRefMachine mainPath).bind fun mainRes =>
            PosixMachine.doneOr <|
              match mainRes with
              | .error e => .inl (.error e)
              | .ok mod => .inr (oracleCheckMod sockPath deps mod)

def evalFastMachine (sockPath : Bytes) (depPaths : List Bytes) (mainPath declName : Bytes) :=
  (loadModRefsMachine depPaths).bind fun depsRes =>
    PosixMachine.doneOr (A := Except Bytes FastEvalResult) <|
      match depsRes with
      | .error e => .inl (.error e)
      | .ok deps =>
        .inr <|
          (loadModRefMachine mainPath).bind fun mainRes =>
            PosixMachine.doneOr <|
              match mainRes with
              | .error e => .inl (.error e)
              | .ok mod => .inr (oracleEvalFast sockPath deps mod declName)

def verifySealMachine (sockPath binBlob entry : Bytes) :=
  oracleVerifyExe sockPath { binBlobHash := binBlob, entry := entry }

def buildExeAndSealMachine (sockPath casDir : Bytes) (depPaths : List Bytes)
    (mainPath entry outBin : Bytes) :=
  (loadModRefsMachine (depPaths ++ [mainPath])).bind fun modsRes =>
    PosixMachine.doneOr (A := Except Bytes ExeSeal) <|
      match modsRes with
      | .error e => .inl (.error e)
      | .ok mods =>
        .inr <|
          (oracleBuildExe sockPath mods entry).bind fun bRes =>
            PosixMachine.doneOr <|
              match bRes with
              | .error e  => .inl (.error e)
              | .ok eSeal =>
                .inr <|
                  (oracleVerifyExe sockPath eSeal).bind fun vRes =>
                    PosixMachine.doneOr <|
                      match vRes with
                      | .ok true =>
                        if outBin.isEmpty then .inl (.ok eSeal)
                        else
                          let blobPath := joinPath (joinPath casDir (utf8Bytes "blob")) eSeal.binBlobHash
                          .inr <|
                            (copyFileStreamMachine blobPath outBin 0o755).bind fun cRes =>
                              PosixMachine.ofFree (A := Except Bytes ExeSeal) do
                                match cRes with
                                | .error _ => return .error (utf8Bytes "CAS_BLOB_COPY_FAILED")
                                | .ok () =>
                                  let _ ← FreeSys.call
                                    (PolyOp.setAttr (.chmod (.atPath none outBin) 0o755)).toSys hFs
                                  return .ok eSeal
                      | _ => .inl (.error (utf8Bytes "EXE_SEAL_VERIFY_FAILED"))

def buildExeAtomicMachine (sockPath casDir : Bytes) (depPaths : List Bytes)
    (mainPath entry outBin : Bytes) :=
  (PosixMachine.ofFree (A := Bytes) do
    let r : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock
    match r with | .ok n => return natToBytes n | _ => return utf8Bytes "0"
  ).bind fun stamp =>
    let tmpBin := outBin ++ utf8Bytes ".tmp." ++ stamp
    (buildExeAndSealMachine sockPath casDir depPaths mainPath entry tmpBin).bind fun r =>
      PosixMachine.ofFree (A := Except Bytes ExeSeal) do
        match r with
        | .error e =>
          let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none tmpBin false))).toSys hFs
          return .error e
        | .ok es =>
          let rnRes ← FreeSys.call
            (PolyOp.mutate (.graph (.rename none tmpBin none outBin false false))).toSys hFs
          match rnRes with
          | .ok () => return .ok es
          | _ =>
            let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none tmpBin false))).toSys hFs
            return .error (utf8Bytes "ATOMIC_RENAME_FAILED: " ++ outBin)

def activeClosureDir (workspace closureHash : Bytes) : Bytes :=
  joinPath (joinPath workspace (utf8Bytes ".lojita/active-closures")) closureHash

def parseExeSealBytes (raw : Bytes) : Option ExeSeal :=
  match decodeExeSeal raw with
  | some es =>
    if !es.binBlobHash.isEmpty && !es.entry.isEmpty then some es else none
  | none =>
    let kvs := parseKvLines raw
    let bh := (lookupKv "binBlobHash" kvs).getD ((lookupKv "bin_blob" kvs).getD [])
    let en := (lookupKv "entry" kvs).getD []
    if !bh.isEmpty && !en.isEmpty then some { binBlobHash := bh, entry := en }
    else none

def formatExeSealKv (es : ExeSeal) : Bytes :=
  utf8Bytes "binBlobHash=" ++ es.binBlobHash ++ [10] ++
  utf8Bytes "entry=" ++ es.entry ++ [10]

def loadClosureManifestMachine (closureDir : Bytes) :=
  let p := joinPath closureDir (utf8Bytes "closure.manifest")
  (readFileBytesMachine p).map fun r =>
    match r with
    | .error _ => Except.error (utf8Bytes "READ_CLOSURE_MANIFEST_FAILED: " ++ p)
    | .ok raw =>
      match decodeClosureManifest raw with
      | some cm => Except.ok cm
      | none    => Except.error (utf8Bytes "DECODE_CLOSURE_MANIFEST_FAILED: " ++ p)

def loadRoleManifestMachine (closureDir roleId : Bytes) :=
  let p := joinPath (joinPath (joinPath closureDir (utf8Bytes "roles")) roleId)
    (utf8Bytes "role.manifest")
  (readFileBytesMachine p).map fun r =>
    match r with
    | .error _ => Except.error (utf8Bytes "READ_ROLE_MANIFEST_FAILED: " ++ p)
    | .ok raw =>
      match decodeRoleManifest raw with
      | some rm => Except.ok rm
      | none    => Except.error (utf8Bytes "DECODE_ROLE_MANIFEST_FAILED: " ++ p)

/-- Verify a closure binary against its `.seal` file via `lojita-kerneld verifyExeSeal`,
    with §7.4 TreeCAS daemon-restart resilience (`READY` marker + `.lojita/cas/blob/<binBlobHash>`). -/
def verifyClosureBinarySealMachine (kernelSock casDir closureDir binPath sealPath : Bytes) :=
  (readFileBytesMachine sealPath).bind fun sRes =>
    PosixMachine.doneOr (A := Except Bytes ExeSeal) <|
      match sRes with
      | .error _ => .inl (.error (utf8Bytes "MISSING_SEAL_FILE: " ++ sealPath))
      | .ok raw =>
        match parseExeSealBytes raw with
        | none => .inl (.error (utf8Bytes "MALFORMED_SEAL_FILE: " ++ sealPath))
        | some es =>
          .inr <|
            (oracleVerifyExe kernelSock es).bind fun vRes =>
              PosixMachine.ofFree (A := Except Bytes ExeSeal) do
                let binAcc : Ret Unit ←
                  FreeSys.call (PolyOp.getAttr (.access none binPath 1 false)).toSys hFs
                match binAcc with
                | .ok () =>
                  match vRes with
                  | .ok true => return .ok es
                  | _ =>
                    -- §7.4 daemon-restart resilience: confirm CAS blob + closure READY marker
                    let blobPath := joinPath (joinPath casDir (utf8Bytes "blob")) es.binBlobHash
                    let readyPath := joinPath closureDir (utf8Bytes "READY")
                    let bAcc : Ret Unit ←
                      FreeSys.call (PolyOp.getAttr (.access none blobPath 4 false)).toSys hFs
                    let rAcc : Ret Unit ←
                      FreeSys.call (PolyOp.getAttr (.access none readyPath 4 false)).toSys hFs
                    match bAcc, rAcc with
                    | .ok (), .ok () => return .ok es
                    | _, _ => return .error (utf8Bytes "CLOSURE_BINARY_SEAL_UNVERIFIED: " ++ binPath)
                | _ => return .error (utf8Bytes "CLOSURE_BINARY_NOT_EXECUTABLE: " ++ binPath)

/- ## 3. Automatic Local/Workspace `import` Dependency Discovery & Typed `MathSystem` Gate -/

private def isIdentByteOrch (b : UInt8) : Bool :=
  (b >= 48 && b <= 57) || (b >= 65 && b <= 90) || (b >= 97 && b <= 122) ||
  b == 95 || b == 46 || b == 39

private def stripBlockCommentOrch (depth : Nat) : Bytes → Nat × Bytes
  | [] => (depth, [])
  | 47 :: 45 :: rest => stripBlockCommentOrch (depth + 1) rest
  | 45 :: 47 :: rest =>
    if depth > 0 then stripBlockCommentOrch (depth - 1) rest
    else (0, 45 :: 47 :: rest)
  | b :: rest =>
    if depth > 0 then stripBlockCommentOrch depth rest
    else (0, b :: rest)

private def parseImportLineOrch (line : Bytes) : Option Bytes :=
  let t0 := trimBytes line
  let t1 :=
    if hasPrefixBytes (utf8Bytes "public ") t0 then trimBytes (t0.drop 7)
    else if hasPrefixBytes (utf8Bytes "private ") t0 then trimBytes (t0.drop 8)
    else t0
  let t2 := if hasPrefixBytes (utf8Bytes "meta ") t1 then trimBytes (t1.drop 5) else t1
  if hasPrefixBytes (utf8Bytes "import ") t2 then
    let r0 := trimBytes (t2.drop 7)
    let r1 := if hasPrefixBytes (utf8Bytes "all ") r0 then trimBytes (r0.drop 4) else r0
    let tok := r1.takeWhile isIdentByteOrch
    if tok.isEmpty then none else some tok
  else none

def parseLeadingImportsOrch (src : Bytes) : List Bytes :=
  let rec go (depth : Nat) (lines : List Bytes) (acc : List Bytes) : List Bytes :=
    match lines with
    | [] => acc.reverse
    | l :: ls =>
      let (d', rem) := stripBlockCommentOrch depth l
      if d' > 0 then go d' ls acc
      else
        let t := trimBytes rem
        if t.isEmpty || hasPrefixBytes (utf8Bytes "--") t ||
           t == utf8Bytes "module" || t == utf8Bytes "prelude" then
          go 0 ls acc
        else
          match parseImportLineOrch t with
          | some m =>
            if acc.contains m then go 0 ls acc else go 0 ls (m :: acc)
          | none => acc.reverse
  go 0 (splitByte 10 src) []

def isAmbientImportRoot (modName : Bytes) : Bool :=
  let root := modName.takeWhile (fun b => b != 46)
  root == utf8Bytes "LojitaCtx" || root == utf8Bytes "Init" || root == utf8Bytes "Std" ||
  root == utf8Bytes "Batteries" || root == utf8Bytes "Mathlib" || root == utf8Bytes "Lean" ||
  root == utf8Bytes "Lake" || root == utf8Bytes "Aesop" || root == utf8Bytes "Qq" ||
  root == utf8Bytes "Plausible" || root == utf8Bytes "ProofWidgets" ||
  root == utf8Bytes "ImportGraph" || root == utf8Bytes "Cli"

private def modNameToRelLeanOrch (modName : Bytes) : Bytes :=
  modName.map (fun b => if b == 46 then 47 else b) ++ utf8Bytes ".lean"

private def resolveModPathFreeOrch (nodeDir workspace modName : Bytes) : FreeSys CoreCaps (Option Bytes) := do
  let rel := modNameToRelLeanOrch modName
  if !nodeDir.isEmpty then
    let candSrc := joinPath (joinPath nodeDir (utf8Bytes "src")) rel
    match ← FreeSys.call (PolyOp.getAttr (.access none candSrc 4 false)).toSys hFs with
    | .ok () => return some candSrc
    | _ =>
      let candSpec := joinPath (joinPath nodeDir (utf8Bytes "spec")) rel
      match ← FreeSys.call (PolyOp.getAttr (.access none candSpec 4 false)).toSys hFs with
      | .ok () => return some candSpec
      | _ =>
        let candNode := joinPath nodeDir rel
        match ← FreeSys.call (PolyOp.getAttr (.access none candNode 4 false)).toSys hFs with
        | .ok () => return some candNode
        | _ =>
          let candWs := joinPath workspace rel
          match ← FreeSys.call (PolyOp.getAttr (.access none candWs 4 false)).toSys hFs with
          | .ok () => return some candWs
          | _      => return none
  else
    let candWs := joinPath workspace rel
    match ← FreeSys.call (PolyOp.getAttr (.access none candWs 4 false)).toSys hFs with
    | .ok () => return some candWs
    | _      => return none

private def resolveModPathListFreeOrch (nodeDir workspace : Bytes) : List Bytes → FreeSys CoreCaps (List Bytes)
  | [] => return []
  | m :: ms => do
    let head? ← resolveModPathFreeOrch nodeDir workspace m
    let tail ← resolveModPathListFreeOrch nodeDir workspace ms
    return match head? with | some p => p :: tail | none => tail

def resolveAutoDepsFromImportsMachine (nodeDir workspace : Bytes) (rootImports : List Bytes) :=
  let nonAmb := rootImports.filter (fun m => !isAmbientImportRoot m)
  (PosixMachine.ofFree (resolveModPathListFreeOrch nodeDir workspace nonAmb)).bind fun initPaths =>
    let initStack : List (Bytes × Bool) := initPaths.map (fun p => (p, false))
    let State := List (Bytes × Bool) × List Bytes × List Bytes × List Bytes
    PosixMachine.loop (initStack, ([] : List Bytes), ([] : List Bytes), ([] : List Bytes)) fun
        (stack, inProg, visited, acc) =>
      PosixMachine.doneOr (A := State ⊕ List Bytes) <|
        match stack with
        | [] => .inl (.inr acc.reverse)
        | (path, true) :: rest =>
          let nextAcc := if acc.contains path then acc else path :: acc
          let nextVis := if visited.contains path then visited else path :: visited
          let nextInP := inProg.filter (fun p => p != path)
          .inl (.inl (rest, nextInP, nextVis, nextAcc))
        | (path, false) :: rest =>
          if visited.contains path || inProg.contains path then
            .inl (.inl (rest, inProg, visited, acc))
          else
            .inr <|
              (readFileBytesMachine path).bind fun rRes =>
                PosixMachine.doneOr (A := State ⊕ List Bytes) <|
                  match rRes with
                  | .error _ =>
                    .inl (.inl (rest, inProg, path :: visited, acc))
                  | .ok raw =>
                    let imps := (parseLeadingImportsOrch raw).filter (fun m => !isAmbientImportRoot m)
                    .inr <|
                      (PosixMachine.ofFree (resolveModPathListFreeOrch nodeDir workspace imps)).map fun childPaths =>
                        let childTasks := childPaths.map (fun cp => (cp, false))
                        .inl (childTasks ++ (path, true) :: rest, path :: inProg, visited, acc)

/-- Recursively discover local `src/`/`spec/` and workspace `.lean` dependencies in topological order,
    merging `prefixDeps` (e.g. world preludes) + auto-discovered imports + `extraDeps` without duplicates. -/
def resolveAutoDepsForFileMachine (nodeDir workspace mainPath : Bytes)
    (extraDeps : List Bytes) (autoDeps : Bool := true) (prefixDeps : List Bytes := []) :=
  PosixMachine.doneOr (A := List Bytes) <|
    if !autoDeps then
      .inl ((dedupBytes (prefixDeps ++ extraDeps)).filter (fun p => p != mainPath))
    else
      .inr <|
        (readFileBytesMachine mainPath).bind fun rRes =>
          PosixMachine.doneOr (A := List Bytes) <|
            match rRes with
            | .error _ => .inl ((dedupBytes (prefixDeps ++ extraDeps)).filter (fun p => p != mainPath))
            | .ok raw =>
              let rootImps := parseLeadingImportsOrch raw
              .inr <|
                (resolveAutoDepsFromImportsMachine nodeDir workspace rootImps).map fun autoList =>
                  (dedupBytes (prefixDeps ++ autoList ++ extraDeps)).filter (fun p => p != mainPath)

private def inferNodeDirFromCand (candAbs : Bytes) : Bytes :=
  let segs := splitByte 47 candAbs
  let rec takeBeforeSrc (acc : List Bytes) : List Bytes → Option (List Bytes)
    | [] => none
    | s :: rest =>
      if s == utf8Bytes "src" || s == utf8Bytes "spec" then some acc.reverse
      else takeBeforeSrc (s :: acc) rest
  match takeBeforeSrc [] segs with
  | some pre =>
    let joined := pre.foldl (fun a s => if a.isEmpty then s else a ++ [47] ++ s) []
    if candAbs.head? == some 47 && joined.head? != some 47 then [47] ++ joined else joined
  | none => parentDir candAbs

inductive GateMode where
  | prove
  | refute
  deriving Repr, DecidableEq, Inhabited

/-- Structured host-side verification specification driven directly by `role.manifest`. -/
structure TypedWorldGateSpec where
  mathSysMod        : Bytes
  mathSysDecl       : Bytes
  worldPreludeFiles : List Bytes := []
  specFile          : Bytes := []
  specGoalConst     : Bytes := []
  candFile          : Bytes
  candWitnessConst  : Bytes := []
  extraDepFiles     : List Bytes := []
  nodeDir           : Bytes := []
  autoDeps          : Bool  := true
  mode              : GateMode := .prove
  deriving Repr, DecidableEq, Inhabited

/-- Construct a taboo-safe closed-world Lean 4 check module verifying either
    `(<mathSysDecl>).Prove (<specGoalConst>) := <candWitnessConst>` or `.Refute`. -/
def mkTypedWorldGateSrc (mathSysMod mathSysDecl specModName specGoalConst
    candModName candWitnessConst : Bytes) (mode : GateMode) : Bytes :=
  let rawImports : List Bytes := [mathSysMod, specModName, candModName].filter (fun m => !m.isEmpty)
  let imports := dedupBytes rawImports
  let hdr := imports.foldl (fun acc m => acc ++ utf8Bytes "import " ++ m ++ [10]) []
  let body :=
    if !specGoalConst.isEmpty && !mathSysDecl.isEmpty then
      let proj := match mode with
        | .prove  => utf8Bytes ").Prove ("
        | .refute => utf8Bytes ").Refute ("
      utf8Bytes "def _gate_check : (" ++ mathSysDecl ++ proj ++ specGoalConst ++
      utf8Bytes ") := " ++ candWitnessConst ++ [10]
    else
      match mode with
      | .prove =>
        utf8Bytes "def _gate_check := " ++ candWitnessConst ++ [10]
      | .refute =>
        utf8Bytes "def _expect_refute {α : Sort _} (_ : α → False) : Unit := ()\n" ++
        utf8Bytes "def _gate_check : Unit := _expect_refute " ++ candWitnessConst ++ [10]
  hdr ++ utf8Bytes "namespace LojitaSysGateCheck\n" ++ body ++ utf8Bytes "end LojitaSysGateCheck\n"

/-- Host-side independent `lojita-kerneld` verification using typed `MathSystem.Prove` / `.Refute`
    modules constructed from `role.manifest` and parent's immutable `specFile`, with automatic
    topological local `src/`/`spec/` and workspace `import` resolution. -/
def verifyTypedWorldGate (kernelSock workspace : Bytes) (gate : TypedWorldGateSpec) :=
  let candAbs := resolveAbs workspace gate.candFile
  let specAbs := if gate.specFile.isEmpty then [] else resolveAbs workspace gate.specFile
  let effNodeDir :=
    if !gate.nodeDir.isEmpty then resolveAbs workspace gate.nodeDir
    else inferNodeDirFromCand candAbs
  let preludeAbs := gate.worldPreludeFiles.map (resolveAbs workspace)
  let explicitAbs := gate.extraDepFiles.map (resolveAbs workspace)
  -- Step 1: Independently verify immutable `specFile` (if present) with auto-resolved imports.
  (PosixMachine.doneOr (A := Except Bytes (Option (List Bytes × ModRef × Bytes))) <|
    if specAbs.isEmpty then .inl (.ok none)
    else
      .inr <|
        (resolveAutoDepsForFileMachine effNodeDir workspace specAbs explicitAbs gate.autoDeps preludeAbs).bind fun specDepPaths0 =>
          let specDepPaths := specDepPaths0.filter (fun p => p != specAbs && p != candAbs)
          (loadModRefsMachine specDepPaths).bind fun sdRes =>
            PosixMachine.doneOr <|
              match sdRes with
              | .error e => .inl (.error e)
              | .ok specDepMods =>
                .inr <|
                  (loadModRefMachine specAbs).bind fun sr =>
                    PosixMachine.doneOr <|
                      match sr with
                      | .error e => .inl (.error e)
                      | .ok sMod =>
                        .inr <|
                          (oracleCheckMod kernelSock specDepMods sMod).map fun ck =>
                            match ck with
                            | .error e  => .error (utf8Bytes "SPEC_VERIFY_FAILED: " ++ e)
                            | .ok sSeal => .ok (some (specDepPaths ++ [specAbs], sMod, sSeal.modName))
  ).bind fun specCheckRes =>
    PosixMachine.doneOr (A := Except Bytes ModSeal) <|
      match specCheckRes with
      | .error e => .inl (.error e)
      | .ok specInfo? =>
        let prefixForCand : List Bytes :=
          match specInfo? with
          | none => preludeAbs
          | some (spPaths, _, _) => dedupBytes (preludeAbs ++ spPaths)
        let specModName : Bytes :=
          match specInfo? with
          | none => []
          | some (_, _, sName) => sName
        .inr <|
          -- Step 2: Auto-resolve candidate imports in topological order and verify via `checkModule`.
          (resolveAutoDepsForFileMachine effNodeDir workspace candAbs explicitAbs gate.autoDeps prefixForCand).bind fun candDepPaths =>
            (loadModRefsMachine candDepPaths).bind fun cdRes =>
              PosixMachine.doneOr <|
                match cdRes with
                | .error e => .inl (.error e)
                | .ok depsForCand =>
                  .inr <|
                    (loadModRefMachine candAbs).bind fun cr =>
                      PosixMachine.doneOr <|
                        match cr with
                        | .error e => .inl (.error e)
                        | .ok cMod =>
                          .inr <|
                            (oracleCheckMod kernelSock depsForCand cMod).bind fun ckCand =>
                              PosixMachine.doneOr <|
                                match ckCand with
                                | .error e => .inl (.error e)
                                | .ok cSeal =>
                                  if gate.mode == .prove && gate.specGoalConst.isEmpty && gate.candWitnessConst.isEmpty then
                                    .inl (.ok cSeal)
                                  else if gate.candWitnessConst.isEmpty then
                                    .inl (.error (utf8Bytes "WORLD_GATE_MISSING_WITNESS_DECL"))
                                  else
                                    -- Step 3: Kernel-check typed `(<MathSys>).Prove/Refute (<Goal>) := <Witness>`.
                                    let gateSrc := mkTypedWorldGateSrc
                                      gate.mathSysMod gate.mathSysDecl specModName gate.specGoalConst
                                      cSeal.modName gate.candWitnessConst gate.mode
                                    .inr <|
                                      (oracleCheckMod kernelSock (depsForCand ++ [cMod]) (.inline gateSrc)).map fun ckGate =>
                                        match ckGate with
                                        | .ok _    => Except.ok cSeal
                                        | .error e => Except.error (utf8Bytes "WORLD_GATE_REJECTED: " ++ e)

/- ## 4. Confused-Deputy Enforcement & Closure-Aware Branch/Receipt Types -/

/-- Enforce parent role's static `allowedChildRoles` policy (§8.2). -/
def checkRoleDelegation (parentManifest : RoleManifest) (childRole : Bytes) : Except Bytes Unit :=
  if parentManifest.allowsChildRole childRole then
    .ok ()
  else
    .error (utf8Bytes "ROLE_DELEGATION_DENIED: role '" ++ parentManifest.roleId ++
            utf8Bytes "' cannot delegate to childRole '" ++ childRole ++ utf8Bytes "'")

/-- Closure-aware delegation gate supporting dynamically assembled child closures (`C_child ≠ C_parent`)
    and generation-time child role configs (`allowedChildRoles = []`) under strict scope non-escalation
    (`childManifest.allowedScopeKinds ⊆ parentManifest.allowedScopeKinds` + parent `.metaOrch`). -/
def checkClosureRoleDelegation (parentClosure : Bytes) (parentManifest : RoleManifest)
    (targetClosure : Bytes) (childRole : Bytes) (childManifest : RoleManifest) : Except Bytes Unit :=
  if parentManifest.allowsChildRole childRole then
    .ok ()
  else if parentManifest.allowsScopeTag (utf8Bytes "metaOrch") &&
          childManifest.allowedScopeKinds.all (fun sk => parentManifest.allowsScopeTag sk) &&
          (targetClosure != parentClosure || parentManifest.allowedChildRoles.isEmpty) then
    .ok ()
  else
    .error (utf8Bytes "ROLE_DELEGATION_DENIED: role '" ++ parentManifest.roleId ++
            utf8Bytes "' cannot delegate to childRole '" ++ childRole ++ utf8Bytes "'")

/-- Closure-aware branch specification for `wake` and concurrent `race`. -/
structure SysBranchSpec where
  name          : Bytes      := utf8Bytes "branch"
  role          : Bytes      := utf8Bytes "solve"   -- "solve" | "refute"
  childRole     : Bytes      := []                  -- closure roleId (default: defaultLeafRole)
  closureHash   : Bytes      := []                  -- override closure hash (default: parent/cfg closure)
  kind          : Bytes      := utf8Bytes "empty"   -- "empty" | "persist"
  dir           : Bytes      := []                  -- persistent child dir (when kind=persist)
  mode          : Bytes      := utf8Bytes "fresh"   -- "fresh" | "resume"
  backend       : Bytes      := []                  -- "codex" | "mock"
  model         : Bytes      := []
  promptFile    : Bytes      := []
  specFile      : Bytes      := []                  -- parent-owned immutable spec/Goal.lean
  specGoalConst : Bytes      := []                  -- typed MathSystem.Stmt constant
  witness       : Bytes      := []                  -- default witness constant
  deps          : List Bytes := []
  scenarioFile  : Bytes      := []                  -- declarative mock scenario file (for adapter-mock)
  deriving Repr, DecidableEq, Inhabited

def parseSysBranchSpec (raw : Bytes) : SysBranchSpec :=
  let kvs := parseKvLines raw
  { name          := (lookupKv "name" kvs).getD (utf8Bytes "branch")
    role          := (lookupKv "role" kvs).getD (utf8Bytes "solve")
    childRole     := (lookupKv "child_role" kvs).getD []
    closureHash   := (lookupKv "closure_hash" kvs).getD []
    kind          := (lookupKv "kind" kvs).getD (utf8Bytes "empty")
    dir           := (lookupKv "dir" kvs).getD []
    mode          := (lookupKv "mode" kvs).getD (utf8Bytes "fresh")
    backend       := (lookupKv "backend" kvs).getD []
    model         := (lookupKv "model" kvs).getD []
    promptFile    := (lookupKv "prompt" kvs).getD []
    specFile      := (lookupKv "spec_file" kvs).getD []
    specGoalConst := (lookupKv "spec_goal" kvs).getD []
    witness       := (lookupKv "witness" kvs).getD []
    deps          := lookupAllKv "dep" kvs
    scenarioFile  := (lookupKv "scenario" kvs).getD [] }

/-- Structured receipt written by adapters on `fd = 3` (never trusted without host re-verification). -/
structure SysAdapterReceipt where
  ok         : Bool       := false
  role       : Bytes      := []
  sessionRef : Bytes      := []
  file       : Bytes      := []
  witness    : Bytes      := []
  deps       : List Bytes := []
  message    : Bytes      := []
  deriving Repr, DecidableEq, Inhabited

def parseSysAdapterReceipt (raw : Bytes) : SysAdapterReceipt :=
  let kvs := parseKvLines raw
  let st := (lookupKv "STATUS" kvs).getD []
  { ok         := st == utf8Bytes "OK"
    role       := (lookupKv "ROLE" kvs).getD []
    sessionRef := (lookupKv "SESSION" kvs).getD []
    file       := (lookupKv "FILE" kvs).getD []
    witness    := (lookupKv "WITNESS" kvs).getD []
    deps       := lookupAllKv "DEP" kvs
    message    := (lookupKv "MSG" kvs).getD [] }

def formatSysAdapterReceipt (r : SysAdapterReceipt) : Bytes :=
  let status := if r.ok then utf8Bytes "OK" else utf8Bytes "ERR"
  let base :=
    utf8Bytes "STATUS=" ++ status ++ [10] ++
    (if r.role.isEmpty then [] else utf8Bytes "ROLE=" ++ r.role ++ [10]) ++
    (if r.sessionRef.isEmpty then [] else utf8Bytes "SESSION=" ++ r.sessionRef ++ [10]) ++
    (if r.file.isEmpty then [] else utf8Bytes "FILE=" ++ r.file ++ [10]) ++
    (if r.witness.isEmpty then [] else utf8Bytes "WITNESS=" ++ r.witness ++ [10])
  let depLines := r.deps.foldl (fun acc d => acc ++ utf8Bytes "DEP=" ++ d ++ [10]) []
  let msgLine := if r.message.isEmpty then [] else utf8Bytes "MSG=" ++ r.message ++ [10]
  base ++ depLines ++ msgLine

/-- Outcome of a closure-aware `wake` or concurrent `race`. -/
inductive SysRaceOutcome where
  | blockedByRefutation (premiseKey : Bytes) (modSeal : ModSeal)
  | alreadySolved       (modSeal : ModSeal)
  | wonSolved           (branchName : Bytes) (modSeal : ModSeal) (sessionRef : Bytes)
  | wonRefuted          (branchName : Bytes) (modSeal : ModSeal) (sessionRef : Bytes)
  | delegationDenied    (detail : Bytes)
  | timeout             (detail : Bytes)
  | failed              (detail : Bytes)
  deriving Repr, DecidableEq, Inhabited

def formatSysRaceOutcome : SysRaceOutcome → Bytes
  | .blockedByRefutation p s =>
    utf8Bytes "BLOCKED_BY_REFUTATION premise=" ++ p ++
    utf8Bytes " mod=" ++ s.modName ++ utf8Bytes " snap=" ++ s.snapHash ++ [10]
  | .alreadySolved s =>
    utf8Bytes "ALREADY_SOLVED mod=" ++ s.modName ++ utf8Bytes " snap=" ++ s.snapHash ++ [10]
  | .wonSolved bn s ses =>
    utf8Bytes "WON_SOLVED branch=" ++ bn ++
    utf8Bytes " mod=" ++ s.modName ++ utf8Bytes " snap=" ++ s.snapHash ++
    utf8Bytes " session=" ++ ses ++ [10]
  | .wonRefuted bn s ses =>
    utf8Bytes "WON_REFUTED branch=" ++ bn ++
    utf8Bytes " mod=" ++ s.modName ++ utf8Bytes " snap=" ++ s.snapHash ++
    utf8Bytes " session=" ++ ses ++ [10]
  | .delegationDenied d =>
    utf8Bytes "ROLE_DELEGATION_DENIED: " ++ d ++ [10]
  | .timeout d =>
    utf8Bytes "TIMEOUT: " ++ d ++ [10]
  | .failed d =>
    utf8Bytes "FAILED: " ++ d ++ [10]

/-- Runtime configuration for closure-aware orchestration calls. -/
structure OrchRuntimeCfg where
  workspace         : Bytes
  kernelSock        : Bytes
  casDir            : Bytes
  orchBin           : Bytes
  assemblerBin      : Bytes
  closureHash       : Bytes
  parentClosureHash : Bytes := []
  parentRole        : Bytes := []
  timeoutOverride?  : Option Nat := none
  enableCheckpoint  : Bool := true
  deriving Repr, DecidableEq, Inhabited

/- ## 5. Closure-Bound Branch Resolution, Spawning, and Race/Preemption Engine -/

structure ResolvedBranch where
  idx            : Nat
  spec           : SysBranchSpec
  targetClosure  : Bytes
  closureDir     : Bytes
  childRole      : Bytes
  roleManifest   : RoleManifest
  workDir        : Bytes
  isTempEmpty    : Bool
  backend        : Bytes
  adapterExe     : Bytes

structure LiveSysBranch where
  resolved : ResolvedBranch
  live     : LiveChildHandle
  ipcBuf   : Bytes := []
  ipcEof   : Bool  := false

private def hasDuplicates : List Bytes → Bool
  | []      => false
  | x :: xs => xs.contains x || hasDuplicates xs

private def removeAt {α : Type} : Nat → List α → Option (α × List α)
  | _, []      => none
  | 0, x :: xs => some (x, xs)
  | n + 1, x :: xs => (removeAt n xs).map fun (y, rest) => (y, x :: rest)

private def updateAt {α : Type} : Nat → (α → α) → List α → List α
  | _, _, []      => []
  | 0, f, x :: xs => f x :: xs
  | n + 1, f, x :: xs => x :: updateAt n f xs

private def indexListAux {α : Type} (idx : Nat) : List α → List (Nat × α)
  | []      => []
  | x :: xs => (idx, x) :: indexListAux (idx + 1) xs

def readClockMsFree : FreeSys CoreCaps Nat := do
  let cRes : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock
  match cRes with
  | .ok ns => return ns / 1000000
  | _      => return 0

def cleanupTempsMachine (tempDirs : List Bytes) :=
  PosixMachine.loop tempDirs fun dirs =>
    PosixMachine.doneOr (A := List Bytes ⊕ Unit) <|
      match dirs with
      | []      => .inl (.inr ())
      | d :: ds => .inr ((rmTreeMachine d).map fun () => .inl ds)

def resolveSingleBranchMachine (cfg : OrchRuntimeCfg) (hostNodeDir : Bytes)
    (parentRole? : Option RoleManifest) (idx : Nat) (bSpec : SysBranchSpec) :=
  let targetClosure := if bSpec.closureHash.isEmpty then cfg.closureHash else bSpec.closureHash
  (PosixMachine.ofFree (A := Bytes) do
    if !bSpec.backend.isEmpty then return bSpec.backend
    let envRes : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
    let env := match envRes with | .ok xs => xs | _ => []
    return trimBytes (envGet env "LOJITA_BACKEND")
  ).bind fun envBackend =>
  PosixMachine.doneOr (A := Except Bytes (Bool × ResolvedBranch)) <|
    if targetClosure.isEmpty then
      .inl (.error (utf8Bytes "MISSING_CLOSURE_HASH"))
    else
      let cDir := activeClosureDir cfg.workspace targetClosure
      .inr <|
        (loadClosureManifestMachine cDir).bind fun cmRes =>
          PosixMachine.doneOr <|
            match cmRes with
            | .error e => .inl (.error e)
            | .ok cm =>
              let effChildRole := if bSpec.childRole.isEmpty then cm.defaultLeafRole else bSpec.childRole
              let parentClosure := if cfg.parentClosureHash.isEmpty then cfg.closureHash else cfg.parentClosureHash
              let preDenied? : Option Bytes :=
                match parentRole? with
                | some prm =>
                  if prm.allowsChildRole effChildRole then none
                  else if prm.allowsScopeTag (utf8Bytes "metaOrch") &&
                          (targetClosure != parentClosure || prm.allowedChildRoles.isEmpty) then none
                  else some (utf8Bytes "ROLE_DELEGATION_DENIED: role '" ++ prm.roleId ++
                             utf8Bytes "' cannot delegate to childRole '" ++ effChildRole ++ utf8Bytes "'")
                | none => none
              match preDenied? with
              | some e =>
                .inl (.ok (true, {
                  idx := idx, spec := bSpec, targetClosure := targetClosure, closureDir := cDir,
                  childRole := e, roleManifest := default, workDir := [], isTempEmpty := true,
                  backend := [], adapterExe := [] }))
              | none =>
                .inr <|
                  (loadRoleManifestMachine cDir effChildRole).map fun rmRes =>
                    match rmRes with
                    | .error e => .error (utf8Bytes "CHILD_ROLE_NOT_FOUND: " ++ e)
                    | .ok rm =>
                      let delRes : Except Bytes Unit :=
                        match parentRole? with
                        | some prm => checkClosureRoleDelegation parentClosure prm targetClosure effChildRole rm
                        | none     => .ok ()
                      match delRes with
                      | .error e =>
                        .ok (true, {
                          idx := idx, spec := bSpec, targetClosure := targetClosure, closureDir := cDir,
                          childRole := e, roleManifest := default, workDir := [], isTempEmpty := true,
                          backend := [], adapterExe := [] })
                      | .ok () =>
                        let isEmpty := bSpec.kind != utf8Bytes "persist"
                        let workDir :=
                          if isEmpty then
                            joinPath hostNodeDir
                              (utf8Bytes ".node/tmp/b_" ++ natToBytes idx ++ utf8Bytes "_" ++ bSpec.name)
                          else
                            resolveAbs cfg.workspace (if bSpec.dir.isEmpty then hostNodeDir else bSpec.dir)
                        let bk :=
                          if !bSpec.backend.isEmpty then bSpec.backend
                          else if !envBackend.isEmpty then envBackend
                          else rm.defaultBackend
                        let adapterExe :=
                          joinPath (joinPath cDir (utf8Bytes "bin")) (utf8Bytes "adapter-" ++ bk)
                        .ok (false, {
                          idx := idx, spec := bSpec, targetClosure := targetClosure, closureDir := cDir,
                          childRole := effChildRole, roleManifest := rm, workDir := workDir,
                          isTempEmpty := isEmpty, backend := bk, adapterExe := adapterExe })

private def resolveAllBranchesMachine (cfg : OrchRuntimeCfg) (hostNodeDir : Bytes)
    (parentRole? : Option RoleManifest) (items : List (Nat × SysBranchSpec)) :=
  let StepOut := (List (Nat × SysBranchSpec) × List ResolvedBranch) ⊕
                 (Bool × Except Bytes (List ResolvedBranch))
  PosixMachine.loop (items, ([] : List ResolvedBranch)) fun (rem, acc) =>
    PosixMachine.doneOr (A := StepOut) <|
      match rem with
      | [] => .inl (.inr (false, .ok acc.reverse))
      | (idx, bSpec) :: rest =>
        .inr <|
          (resolveSingleBranchMachine cfg hostNodeDir parentRole? idx bSpec).map fun r =>
            match r with
            | .error e => Sum.inr (false, .error e)
            | .ok (true, rb) => Sum.inr (true, .error rb.childRole)
            | .ok (false, rb) => Sum.inl (rest, rb :: acc)

def spawnSysAdapterFree (cfg : OrchRuntimeCfg) (taskKey : Bytes)
    (globalDeps : List Bytes) (rb : ResolvedBranch) (sessionRef : Bytes)
    (ckptSock reportKey : Bytes) : FreeSys CoreCaps (Except Bytes LiveSysBranch) := do
  match ← ensureNodeDirsFree rb.workDir with
  | .error _ => return .error (utf8Bytes "ENSURE_NODE_DIR_FAILED: " ++ rb.workDir)
  | .ok () =>
    let promptAbs := if rb.spec.promptFile.isEmpty then [] else resolveAbs cfg.workspace rb.spec.promptFile
    let specAbs := if rb.spec.specFile.isEmpty then [] else resolveAbs cfg.workspace rb.spec.specFile
    let scenAbs := if rb.spec.scenarioFile.isEmpty then [] else resolveAbs cfg.workspace rb.spec.scenarioFile
    let allDeps := dedupBytes ((globalDeps ++ rb.spec.deps).map (resolveAbs cfg.workspace))
    let envRes : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
    let parentEnv : List (Bytes × Bytes) := match envRes with | .ok xs => xs | _ => []
    let effModel := if rb.spec.model.isEmpty then envGet parentEnv "LOJITA_MODEL" else rb.spec.model
    let overrides : List (Bytes × Bytes) := [
      (utf8Bytes "LOJITA_WORKSPACE",           cfg.workspace),
      (utf8Bytes "LOJITA_NODE_DIR",            rb.workDir),
      (utf8Bytes "LOJITA_KERNEL_SOCK",         cfg.kernelSock),
      (utf8Bytes "LOJITA_CAS_DIR",             cfg.casDir),
      (utf8Bytes "LOJITA_ORCH_BIN",            cfg.orchBin),
      (utf8Bytes "LOJITA_ASSEMBLER_BIN",       cfg.assemblerBin),
      (utf8Bytes "LOJITA_CLOSURE_HASH",        rb.targetClosure),
      (utf8Bytes "LOJITA_CLOSURE_DIR",         rb.closureDir),
      (utf8Bytes "LOJITA_ROLE",                rb.childRole),
      (utf8Bytes "LOJITA_BRANCH_MODE",         rb.spec.role),
      (utf8Bytes "LOJITA_MODE",                rb.spec.mode),
      (utf8Bytes "LOJITA_BACKEND",             rb.backend),
      (utf8Bytes "LOJITA_MODEL",               effModel),
      (utf8Bytes "LOJITA_SESSION_REF",         sessionRef),
      (utf8Bytes "LOJITA_TASK_KEY",            taskKey),
      (utf8Bytes "LOJITA_PROMPT_FILE",         promptAbs),
      (utf8Bytes "LOJITA_SPEC_FILE",           specAbs),
      (utf8Bytes "LOJITA_SPEC_GOAL",           rb.spec.specGoalConst),
      (utf8Bytes "LOJITA_WITNESS",             rb.spec.witness),
      (utf8Bytes "LOJITA_DEPS",                joinComma allDeps),
      (utf8Bytes "LOJITA_SCENARIO_FILE",       scenAbs),
      (utf8Bytes "LOJITA_CHECKPOINT_SOCK",     ckptSock),
      (utf8Bytes "LOJITA_CHECKPOINT_REPORT_KEY", reportKey)
    ]
    let fullEnv := mergeEnv parentEnv overrides
    let spRes ← FreeSys.call (PolyOp.acquire (.socketPair false false true)).toSys hNet
    match spRes with
    | .err _ | .wouldBlock _ => return .error (utf8Bytes "SOCKETPAIR_FAILED")
    | .ok (parentFd, childPeerFd) =>
      setFdNonblockFree parentFd
      let nullFlags : OpenFlags := { access := .readOnly, cloexec := true }
      let logFlags  : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
      let logPath := joinPath rb.workDir (utf8Bytes ".node/last.log")
      let nullRes ← FreeSys.call (PolyOp.acquire (.openFile none (utf8Bytes "/dev/null") nullFlags 0)).toSys hFs
      let logRes  ← FreeSys.call (PolyOp.acquire (.openFile none logPath logFlags 0o644)).toSys hFs
      match nullRes, logRes with
      | .ok nullFd, .ok logFd =>
        let spec : SpawnSpec := {
          program         := rb.adapterExe
          argv            := [rb.adapterExe]
          envOverride     := some fullEnv
          cwd             := some rb.workDir
          fdMap           := [(nullFd, 0), (logFd, 1), (logFd, 2), (childPeerFd, 3)]
          newProcessGroup := true
        }
        let chRes ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
        let _ ← FreeSys.call (PolyOp.release (.fd childPeerFd)).toSys hIo
        let _ ← FreeSys.call (PolyOp.release (.fd nullFd)).toSys hIo
        let _ ← FreeSys.call (PolyOp.release (.fd logFd)).toSys hIo
        match chRes with
        | .ok cfd =>
          return .ok {
            resolved := rb
            live     := { childFd := cfd, ipcFd := parentFd, rdr := { fd := parentFd }, dirPath := rb.workDir }
          }
        | _ =>
          let _ ← FreeSys.call (PolyOp.release (.fd parentFd)).toSys hIo
          return .error (utf8Bytes "SPAWN_ADAPTER_FAILED: " ++ rb.adapterExe)
      | rN, rL =>
        let _ ← FreeSys.call (PolyOp.release (.fd parentFd)).toSys hIo
        let _ ← FreeSys.call (PolyOp.release (.fd childPeerFd)).toSys hIo
        match rN with
        | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure ()
        | _      => pure ()
        match rL with
        | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure ()
        | _      => pure ()
        return .error (utf8Bytes "OPEN_STDIO_FD_FAILED")

private def gracefulNotifyIpcPreemptFree (bs : List LiveSysBranch) : FreeSys CoreCaps Unit := do
  if bs.isEmpty then
    return ()
  else
    for b in bs do
      if b.live.ipcFd > 2 then
        let _ ← FreeSys.call (PolyOp.release (.sockHalf b.live.ipcFd true true)).toSys hNet
    let reqs : List PollReq := bs.filterMap fun b =>
      if b.live.childFd > 2 then some { fd := b.live.childFd, events := 1 } else none
    if !reqs.isEmpty then
      let _ ← FreeSys.call (PolyOp.await (.poll reqs (some 250) false)).toSys hIo
    return ()

private def spawnAllResolvedMachine (cfg : OrchRuntimeCfg) (taskKey : Bytes)
    (globalDeps : List Bytes) (ckptSock reportKey : Bytes) (resolved : List ResolvedBranch) :=
  PosixMachine.loop (resolved, ([] : List LiveSysBranch), ([] : List Bytes)) fun (rem, liveAcc, tmpAcc) =>
    PosixMachine.doneOr (A := (List ResolvedBranch × List LiveSysBranch × List Bytes) ⊕
                              Except Bytes (List LiveSysBranch × List Bytes)) <|
      match rem with
      | [] => .inl (.inr (.ok (liveAcc.reverse, tmpAcc.reverse)))
      | rb :: rest =>
        .inr <|
          (PosixMachine.doneOr (A := Bytes) <|
            if rb.isTempEmpty || rb.spec.mode != utf8Bytes "resume" then .inl []
            else .inr ((loadNodeStateMachine rb.workDir).map (fun st => st.sessionRef))
          ).bind fun sesRef =>
            (PosixMachine.ofFree
              (spawnSysAdapterFree cfg taskKey globalDeps rb sesRef ckptSock reportKey)).bind fun spOne =>
                PosixMachine.doneOr <|
                  match spOne with
                  | .ok h =>
                    let nextTmp := if rb.isTempEmpty then rb.workDir :: tmpAcc else tmpAcc
                    .inl (.inl (rest, h :: liveAcc, nextTmp))
                  | .error e =>
                    .inr <|
                      (PosixMachine.ofFree (gracefulNotifyIpcPreemptFree liveAcc)).bind fun () =>
                        (posixAbortMany hIo hProc (liveAcc.map (·.live))).bind fun _ =>
                          (cleanupTempsMachine tmpAcc).map fun () => .inr (.error e)

def reapSysBranchMachine (br : LiveSysBranch) :=
  (reapIpcChildBoundedMachine br.live.childFd br.live.ipcFd br.ipcBuf br.ipcEof 3000).map fun bs =>
    if bs.isEmpty then { ok := false, message := utf8Bytes "IPC_READ_EMPTY" }
    else parseSysAdapterReceipt bs

def persistBranchSessionMachine (br : LiveSysBranch) (newRef : Bytes) :=
  PosixMachine.doneOr (A := Unit) <|
    if br.resolved.isTempEmpty || newRef.isEmpty then
      .inl ()
    else
      .inr <|
        (loadNodeStateMachine br.resolved.workDir).bind fun st =>
          let st' := (nodeCoalg.step st (.setSession br.resolved.backend newRef
            br.resolved.targetClosure br.resolved.childRole)).2
          (saveNodeStateMachine br.resolved.workDir st').map fun _ => ()

def verifyAndRecordBranchMachine (cfg : OrchRuntimeCfg) (hostNodeDir taskKey : Bytes)
    (globalDeps : List Bytes) (br : LiveSysBranch) (restActive : List LiveSysBranch)
    (curSt : NodeState) (rec : SysAdapterReceipt) :=
  let LoopNext := (List LiveSysBranch × NodeState × Bytes) ⊕
                  (List LiveSysBranch × SysRaceOutcome)
  PosixMachine.doneOr (A := LoopNext) <|
    if !rec.ok then
      let err := if rec.message.isEmpty then utf8Bytes "ADAPTER_FAILED" else rec.message
      .inl (.inl (restActive, curSt, err))
    else if rec.file.isEmpty then
      .inl (.inl (restActive, curSt, utf8Bytes "ADAPTER_NO_FILE"))
    else
      let effRole := if rec.role.isEmpty then br.resolved.spec.role else rec.role
      let isRefute := effRole == utf8Bytes "refute"
      let fileAbs := resolveAbs br.resolved.workDir rec.file
      let rawDeps :=
        (globalDeps ++ br.resolved.spec.deps).map (resolveAbs cfg.workspace) ++
        rec.deps.map (resolveAbs br.resolved.workDir)
      let effDeps := (dedupBytes rawDeps).filter (fun d => d != fileAbs)
      let effWit := if rec.witness.isEmpty then br.resolved.spec.witness else rec.witness
      let gate : TypedWorldGateSpec := {
        mathSysMod        := br.resolved.roleManifest.mathSysMod
        mathSysDecl       := br.resolved.roleManifest.mathSysDecl
        worldPreludeFiles := br.resolved.roleManifest.worldPreludeFiles
        specFile          := br.resolved.spec.specFile
        specGoalConst     := br.resolved.spec.specGoalConst
        candFile          := fileAbs
        candWitnessConst  := effWit
        extraDepFiles     := effDeps
        nodeDir           := br.resolved.workDir
        autoDeps          := true
        mode              := if isRefute then .refute else .prove
      }
      .inr <|
        (verifyTypedWorldGate cfg.kernelSock cfg.workspace gate).bind fun vRes =>
          PosixMachine.doneOr (A := LoopNext) <|
            match vRes with
            | .error e => .inl (.inl (restActive, curSt, e))
            | .ok mSeal =>
              let stepRes :=
                if isRefute then
                  nodeCoalg.step curSt (.recordRefuted taskKey mSeal)
                else
                  nodeCoalg.step curSt (.recordSolved taskKey mSeal)
              let okRec : Bool := stepRes.1
              let st1 : NodeState := stepRes.2
              let st2 :=
                if !br.resolved.isTempEmpty && br.resolved.workDir == hostNodeDir && !rec.sessionRef.isEmpty then
                  (nodeCoalg.step st1 (.setSession br.resolved.backend rec.sessionRef
                    br.resolved.targetClosure br.resolved.childRole)).2
                else st1
              .inr <|
                (saveNodeStateMachine hostNodeDir st2).map fun _ =>
                  if okRec then
                    if isRefute then
                      Sum.inr (restActive, .wonRefuted br.resolved.spec.name mSeal rec.sessionRef)
                    else
                      Sum.inr (restActive, .wonSolved br.resolved.spec.name mSeal rec.sessionRef)
                  else
                    Sum.inr (restActive, .failed (utf8Bytes "LEDGER_MUTUAL_EXCLUSION_CONFLICT"))

/-- Supervised runtime state for `CheckpointServer`, directly driven by `ProtocolSpec.SrvSupervisor`. -/
private structure CkptRuntimeHandle where
  icfg         : PosixIslandConfig
  srv          : LiveServerHandle
  sup          : SrvSupervisor := {}
  listenOpen   : Bool          := true
  parentPipeR? : Option Fd     := none
  parentPipeW? : Option Fd     := none

private def closeListenOnBreakFree (ch : CkptRuntimeHandle) : FreeSys CoreCaps CkptRuntimeHandle := do
  if ch.listenOpen then
    let _ ← FreeSys.call (PolyOp.release (.fd ch.srv.listenFd)).toSys hIo
    let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none ch.srv.sockPath false))).toSys hFs
    return { ch with listenOpen := false }
  else
    return ch

private def unmountCkptRuntimeFree (ch : CkptRuntimeHandle) : FreeSys CoreCaps Unit := do
  match ch.srv.childFd? with
  | none => pure ()
  | some cfd =>
    let _ ← FreeSys.call (PolyOp.mutate (.signalChild cfd 9 true)).toSys hProc
    let _ ← FreeSys.call (PolyOp.observe (.childReap cfd false)).toSys hProc
    let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIo
  if ch.listenOpen then
    let _ ← FreeSys.call (PolyOp.release (.fd ch.srv.listenFd)).toSys hIo
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none ch.srv.sockPath false))).toSys hFs
  if let some pr := ch.parentPipeR? then
    let _ ← FreeSys.call (PolyOp.release (.fd pr)).toSys hIo
  if let some pw := ch.parentPipeW? then
    let _ ← FreeSys.call (PolyOp.release (.fd pw)).toSys hIo
  return ()

private def syncCkptStateFree (nowMs : Nat) (ch : CkptRuntimeHandle) :
    FreeSys CoreCaps CkptRuntimeHandle := do
  let sup0 := stepSrvBackoffTick ch.sup nowMs
  let ch0 := { ch with sup := sup0 }
  match ch0.srv.childFd? with
  | none => return ch0
  | some _ =>
    let (sh', didReap) ← reapIfExitedFree hIo hProc ch0.srv
    if !didReap then
      return { ch0 with srv := sh' }
    else
      let (sup1, shouldClose) := stepSrvExit ch0.sup nowMs
      let ch1 := { ch0 with srv := sh', sup := sup1 }
      if shouldClose then closeListenOnBreakFree ch1 else return ch1

private def resolveTargetFd (workers : List LiveSysBranch) (ckpt? : Option CkptRuntimeHandle) :
    PollTarget → Option Fd
  | .ckptListen =>
    match ckpt? with
    | some ch => if ch.listenOpen then some ch.srv.listenFd else none
    | none    => none
  | .ckptChild =>
    match ckpt? with
    | some ch => ch.srv.childFd?
    | none    => none
  | .workerIpc idx =>
    match workers[idx]? with
    | some br => some br.live.ipcFd
    | none    => none
  | .workerChild idx =>
    match workers[idx]? with
    | some br => some br.live.childFd
    | none    => none

private inductive OrchPollOutcome where
  | hit (target : PollTarget) (nextCursor : Nat)
  | tick
  | err
  deriving Repr, DecidableEq, Inhabited

/-- Formally-verified event-covered, starvation-free `ppoll` wrapper directly driven by
    `ProtocolSpec.buildOrchPollPlan` and `ProtocolSpec.selectReadyFair`. -/
private def pollOrchPlanFree (workers : List LiveSysBranch) (ckpt? : Option CkptRuntimeHandle)
    (cursor nowMs : Nat) (deadlineMs? : Option Nat) : FreeSys CoreCaps OrchPollOutcome := do
  let sup? := ckpt?.map (·.sup)
  let plan := buildOrchPollPlan sup? (workers.map (fun w => !w.ipcEof)) nowMs deadlineMs?
  let pairs : List (PollTarget × PollReq) := plan.targets.filterMap fun t =>
    (resolveTargetFd workers ckpt? t).map fun fd => (t, { fd := fd, events := 1 })
  let effTimeout? :=
    match plan.timeoutMs? with
    | some dt => some (min dt 5000)
    | none    => some 5000
  let pRes : Ret (List Nat) ←
    if pairs.isEmpty then pure (.ok [])
    else FreeSys.call (PolyOp.await (.poll (pairs.map Prod.snd) effTimeout? false)).toSys hIo
  match pRes with
  | .err .EINTR => return .tick
  | .err _ | .wouldBlock _ => return .err
  | .ok masks =>
    match selectReadyFair cursor masks with
    | none => return .tick
    | some (pos, nextCur) =>
      match pairs[pos]? with
      | some (tgt, _) => return .hit tgt nextCur
      | none          => return .tick

private def maybeMountCheckpointMachine (cfg : OrchRuntimeCfg) (hostNodeDir : Bytes)
    (primaryClosureDir : Bytes) :=
  PosixMachine.doneOr (A := Option (CkptRuntimeHandle × CheckpointKeys)) <|
    if !cfg.enableCheckpoint || cfg.orchBin.isEmpty then .inl none
    else
      let actConfPath := joinPath primaryClosureDir (utf8Bytes "activation.conf")
      let ckptDir := joinPath hostNodeDir (utf8Bytes ".node/checkpoint")
      .inr <|
        (loadActivationConfigMachine hIo hFs actConfPath).bind fun actRes =>
          let policyTbl := match actRes with | .ok tbl => tbl | .error _ => []
          PosixMachine.ofFree do
            let _ ← mkdirIfMissingFree ckptDir
            match ← mintCheckpointKeysFree with
            | .error _ => return none
            | .ok keys =>
              let pipeRes ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo
              let (pR?, pW?) : Option Fd × Option Fd :=
                match pipeRes with
                | .ok (pr, pw) => (some pr, some pw)
                | _            => (none, none)
              let iCfg := mkCheckpointIslandConfig cfg.orchBin policyTbl keys pR?
              match ← mountCheckpointServerFree iCfg ckptDir with
              | .ok srvH =>
                let nowMs ← readClockMsFree
                let initPhase : SrvPhase :=
                  match srvH.childFd? with
                  | some _ => .awake nowMs
                  | none   => .dormant
                return some ({
                  icfg         := iCfg
                  srv          := srvH
                  sup          := { phase := initPhase }
                  listenOpen   := true
                  parentPipeR? := pR?
                  parentPipeW? := pW?
                }, keys)
              | .error _ =>
                if let some pr := pR? then let _ ← FreeSys.call (PolyOp.release (.fd pr)).toSys hIo
                if let some pw := pW? then let _ ← FreeSys.call (PolyOp.release (.fd pw)).toSys hIo
                return none

def loadParentRoleManifestMachine (cfg : OrchRuntimeCfg) :=
  PosixMachine.doneOr (A := Except Bytes (Option RoleManifest)) <|
    if cfg.parentRole.isEmpty then .inl (.ok none)
    else
      let pClosure := if cfg.parentClosureHash.isEmpty then cfg.closureHash else cfg.parentClosureHash
      if pClosure.isEmpty then .inl (.error (utf8Bytes "MISSING_PARENT_CLOSURE_HASH"))
      else
        let pDir := activeClosureDir cfg.workspace pClosure
        .inr <| (loadRoleManifestMachine pDir cfg.parentRole).map fun r => r.map Option.some

/-- Optional hard-kill timeout override: `none` or `some 0` disables automatic hard-kill timeout;
    only an explicit positive `some t` (`t > 0`) enforces a hard deadline. -/
private def effectiveHardTimeoutMs (override? : Option Nat) : Option Nat :=
  match override? with
  | some t => if t == 0 then none else some t
  | none   => none

/-- Closure-aware concurrent `solve`/`refute` race engine:
    1. Checks monotonic ledger `checkDispatchGate` (0 processes if blocked/solved);
    2. Enforces parent `allowedChildRoles` (`ROLE_DELEGATION_DENIED` if unauthorized);
    3. Mounts supervised `CheckpointServer` (`lazy:200` / `alwaysOn`) with parent-liveness pipe;
    4. Runs `ProtocolSpec.buildOrchPollPlan` + `selectReadyFair` (monitors `listenFd`/`ckptChildFd`
       and every worker's `ipcFd` + `childFd`, incremental non-blocking IPC reads, crash backoff &
       circuit-breaker), independently verifies winners via `lojita-kerneld`, `-SIGKILL` preempts
       all losing racers via `posixAbortMany`, unmounts checkpoint server, and cleans temp dirs. -/
def raceBranchesMachine (cfg : OrchRuntimeCfg) (hostNodeDir taskKey : Bytes)
    (premises globalDeps : List Bytes) (branches : List SysBranchSpec) :=
  (PosixMachine.ofFree (ensureNodeDirsFree hostNodeDir)).bind fun dirRes =>
    PosixMachine.doneOr (A := SysRaceOutcome) <|
      match dirRes with
      | .error _ => .inl (.failed (utf8Bytes "HOST_NODE_DIR_FAILED"))
      | .ok () =>
        .inr <|
          (loadNodeStateMachine hostNodeDir).bind fun hostSt =>
            PosixMachine.doneOr <|
              match (nodeCoalg.step hostSt (.checkDispatchGate taskKey premises)).1 with
              | .blockedByRefutation rKey rSeal => .inl (.blockedByRefutation rKey rSeal)
              | .alreadySolved sSeal => .inl (.alreadySolved sSeal)
              | .allowed =>
                if branches.isEmpty then
                  .inl (.failed (utf8Bytes "NO_BRANCHES"))
                else
                  .inr <|
                    (loadParentRoleManifestMachine cfg).bind fun pRoleRes =>
                      PosixMachine.doneOr <|
                        match pRoleRes with
                        | .error e => .inl (.failed e)
                        | .ok parentRole? =>
                          .inr <|
                            (resolveAllBranchesMachine cfg hostNodeDir parentRole? (indexListAux 0 branches)).bind fun resAll =>
                              PosixMachine.doneOr <|
                                match resAll with
                                | (true, .error e) => .inl (.delegationDenied e)
                                | (_, .error e) => .inl (.failed e)
                                | (_, .ok resolved) =>
                                  let persistDirs := resolved.filterMap fun rb =>
                                    if !rb.isTempEmpty then some rb.workDir else none
                                  if hasDuplicates persistDirs then
                                    .inl (.failed (utf8Bytes "OVERLAPPING_PERSIST_DIRS"))
                                  else
                                    let primaryDir :=
                                      match resolved with
                                      | rb :: _ => rb.closureDir
                                      | []      => activeClosureDir cfg.workspace cfg.closureHash
                                    .inr <|
                                      (loadClosureManifestMachine primaryDir).bind fun cmPrimaryRes =>
                                        let maxConc :=
                                          match cmPrimaryRes with
                                          | .ok cm => if cm.maxConcurrency == 0 then 4 else cm.maxConcurrency
                                          | .error _ => 4
                                        PosixMachine.doneOr <|
                                          if resolved.length > maxConc then
                                            .inl (.failed (utf8Bytes "EXCEEDS_MAX_CONCURRENCY"))
                                          else
                                            .inr <|
                                              (maybeMountCheckpointMachine cfg hostNodeDir primaryDir).bind fun ckptOpt =>
                                                let (ckptSock, reportKey) :=
                                                  match ckptOpt with
                                                  | some (ch, keys) => (ch.srv.sockPath, keys.reportKey)
                                                  | none => ([], [])
                                                let ckptLive0 : Option CkptRuntimeHandle :=
                                                  ckptOpt.map Prod.fst
                                                (spawnAllResolvedMachine cfg taskKey globalDeps ckptSock reportKey resolved).bind fun spRes =>
                                                  eitherMachine <|
                                                    match spRes with
                                                    | .error e =>
                                                      .inl <|
                                                        PosixMachine.ofFree (A := SysRaceOutcome) do
                                                          if let some ch := ckptLive0 then
                                                            unmountCkptRuntimeFree ch
                                                          return .failed e
                                                    | .ok (active0, tempDirs) =>
                                                      .inr <|
                                                        (PosixMachine.ofFree readClockMsFree).bind fun startMs =>
                                                          let deadlineMs? : Option Nat :=
                                                            (effectiveHardTimeoutMs cfg.timeoutOverride?).map (fun t => startMs + t)
                                                          let LoopState := List LiveSysBranch × NodeState × Bytes × Option CkptRuntimeHandle × Nat
                                                          let LoopDone  := List LiveSysBranch × SysRaceOutcome × Option CkptRuntimeHandle
                                                          (PosixMachine.loop (active0, hostSt, ([] : Bytes), ckptLive0, (0 : Nat)) fun (active, curSt, lastErr, ckptCur, curCursor) =>
                                                            PosixMachine.doneOr (A := LoopState ⊕ LoopDone) <|
                                                              match active with
                                                              | [] =>
                                                                let msg := if lastErr.isEmpty then utf8Bytes "ALL_BRANCHES_FAILED" else lastErr
                                                                .inl (.inr ([], .failed msg, ckptCur))
                                                              | _ =>
                                                                .inr <|
                                                                  (PosixMachine.ofFree (A := Nat × Option CkptRuntimeHandle) do
                                                                    let nowMs ← readClockMsFree
                                                                    let ckptNext ←
                                                                      match ckptCur with
                                                                      | none => pure none
                                                                      | some ch => pure (some (← syncCkptStateFree nowMs ch))
                                                                    return (nowMs, ckptNext)
                                                                  ).bind fun (nowMs, ckpt1) =>
                                                                    let isExpired : Bool :=
                                                                      match deadlineMs? with
                                                                      | some dl => nowMs >= dl
                                                                      | none    => false
                                                                    PosixMachine.doneOr <|
                                                                      if isExpired then
                                                                        .inl (.inr (active, .timeout (utf8Bytes "RACE_TIMEOUT"), ckpt1))
                                                                      else
                                                                        .inr <|
                                                                          (PosixMachine.ofFree (pollOrchPlanFree active ckpt1 curCursor nowMs deadlineMs?)).bind fun pOut =>
                                                                            PosixMachine.doneOr <|
                                                                              match pOut with
                                                                              | .tick =>
                                                                                .inl (.inl (active, curSt, lastErr, ckpt1, curCursor))
                                                                              | .err =>
                                                                                .inl (.inr (active, .failed (utf8Bytes "POLL_ERROR"), ckpt1))
                                                                              | .hit tgt nextCur =>
                                                                                match tgt with
                                                                                | .ckptListen =>
                                                                                  .inr <|
                                                                                    eitherMachine <| .inl <|
                                                                                      PosixMachine.ofFree (A := LoopState ⊕ LoopDone) do
                                                                                        let tWake ← readClockMsFree
                                                                                        let ckpt2 ←
                                                                                          match ckpt1 with
                                                                                          | none => pure none
                                                                                          | some ch => do
                                                                                            if !ch.listenOpen then pure (some ch)
                                                                                            else
                                                                                              match ← wakeServerFree hIo hProc ch.icfg ch.srv with
                                                                                              | .ok (sh', _) =>
                                                                                                let (sup1, shouldClose) := stepSrvWake ch.sup tWake true
                                                                                                let ch1 := { ch with srv := sh', sup := sup1 }
                                                                                                let ch2 ← if shouldClose then closeListenOnBreakFree ch1 else pure ch1
                                                                                                pure (some ch2)
                                                                                              | .error _ =>
                                                                                                let (sup1, shouldClose) := stepSrvWake ch.sup tWake false
                                                                                                let ch1 := { ch with sup := sup1 }
                                                                                                let ch2 ← if shouldClose then closeListenOnBreakFree ch1 else pure ch1
                                                                                                pure (some ch2)
                                                                                        return .inl (active, curSt, lastErr, ckpt2, nextCur)
                                                                                | .ckptChild =>
                                                                                  .inr <|
                                                                                    eitherMachine <| .inl <|
                                                                                      PosixMachine.ofFree (A := LoopState ⊕ LoopDone) do
                                                                                        let tEx ← readClockMsFree
                                                                                        let ckpt2 ←
                                                                                          match ckpt1 with
                                                                                          | none => pure none
                                                                                          | some ch => pure (some (← syncCkptStateFree tEx ch))
                                                                                        return .inl (active, curSt, lastErr, ckpt2, nextCur)
                                                                                | .workerIpc idx =>
                                                                                  -- Non-blocking incremental IPC read; only reap/verify on EOF!
                                                                                  .inr <|
                                                                                    eitherMachine <| .inr <|
                                                                                      (PosixMachine.ofFree (A := Bool × List LiveSysBranch) do
                                                                                        match active[idx]? with
                                                                                        | none => return (false, active)
                                                                                        | some br =>
                                                                                          let rd : Ret ByteArray ←
                                                                                            FreeSys.call (PolyOp.observe (.stream br.live.ipcFd 16384 none)).toSys hIo
                                                                                          match rd with
                                                                                          | .ok ba =>
                                                                                            let chunk := ba.data.toList
                                                                                            if chunk.isEmpty then
                                                                                              return (true, updateAt idx (fun b => { b with ipcEof := true }) active)
                                                                                            else
                                                                                              let nextBuf := if br.ipcBuf.length < 1048576 then br.ipcBuf ++ chunk else br.ipcBuf
                                                                                              return (false, updateAt idx (fun b => { b with ipcBuf := nextBuf }) active)
                                                                                          | other =>
                                                                                            if isWouldBlockErr other || other == .err .EINTR then
                                                                                              return (false, active)
                                                                                            else
                                                                                              return (true, updateAt idx (fun b => { b with ipcEof := true }) active)
                                                                                      ).bind fun (gotEof, active1) =>
                                                                                        PosixMachine.doneOr (A := LoopState ⊕ LoopDone) <|
                                                                                          if !gotEof then
                                                                                            .inl (.inl (active1, curSt, lastErr, ckpt1, nextCur))
                                                                                          else
                                                                                            match removeAt idx active1 with
                                                                                            | none => .inl (.inl (active1, curSt, lastErr, ckpt1, nextCur))
                                                                                            | some (br, restActive) =>
                                                                                              .inr <|
                                                                                                (reapSysBranchMachine br).bind fun rec =>
                                                                                                  (persistBranchSessionMachine br rec.sessionRef).bind fun () =>
                                                                                                    (verifyAndRecordBranchMachine cfg hostNodeDir taskKey globalDeps br restActive curSt rec).map fun stepR =>
                                                                                                      match stepR with
                                                                                                      | .inl (nextAct, nextSt, nextErr) =>
                                                                                                        Sum.inl (nextAct, nextSt, nextErr, ckpt1, nextCur)
                                                                                                      | .inr (surv, outcome) =>
                                                                                                        Sum.inr (surv, outcome, ckpt1)
                                                                                | .workerChild idx =>
                                                                                  match removeAt idx active with
                                                                                  | none => .inl (.inl (active, curSt, lastErr, ckpt1, nextCur))
                                                                                  | some (br, restActive) =>
                                                                                    .inr <|
                                                                                      eitherMachine <| .inr <|
                                                                                        (PosixMachine.ofFree (A := Bool × List LiveSysBranch) (pure (true, active))).bind fun _ =>
                                                                                          PosixMachine.doneOr (A := LoopState ⊕ LoopDone) <|
                                                                                            .inr <|
                                                                                              (reapSysBranchMachine br).bind fun rec =>
                                                                                                (persistBranchSessionMachine br rec.sessionRef).bind fun () =>
                                                                                                  (verifyAndRecordBranchMachine cfg hostNodeDir taskKey globalDeps br restActive curSt rec).map fun stepR =>
                                                                                                    match stepR with
                                                                                                    | .inl (nextAct, nextSt, nextErr) =>
                                                                                                      Sum.inl (nextAct, nextSt, nextErr, ckpt1, nextCur)
                                                                                                    | .inr (surv, outcome) =>
                                                                                                      Sum.inr (surv, outcome, ckpt1)
                                                          ).bind fun (survivors, outcome, ckptEnd) =>
                                                            (PosixMachine.ofFree (gracefulNotifyIpcPreemptFree survivors)).bind fun () =>
                                                              (posixAbortMany hIo hProc (survivors.map (·.live))).bind fun _ =>
                                                              (PosixMachine.ofFree (A := Unit) do
                                                                if let some ch := ckptEnd then
                                                                  unmountCkptRuntimeFree ch
                                                                return ()
                                                              ).bind fun () =>
                                                                (cleanupTempsMachine tempDirs).map fun () => outcome

/-- Wake a single persistent child node (delegating through `raceBranchesMachine` with all gates). -/
def wakeChildMachine (cfg : OrchRuntimeCfg) (hostNodeDir childNodeDir taskKey : Bytes)
    (premises globalDeps : List Bytes) (branch : SysBranchSpec) :=
  let br : SysBranchSpec := { branch with kind := utf8Bytes "persist", dir := childNodeDir }
  raceBranchesMachine cfg hostNodeDir taskKey premises globalDeps [br]

/-- Non-intrusive audit probe: inspects node ledger, session metadata, and checkpoint log
    (via live `auditCheckpointMachine` when socket + `auditKey` are supplied, else persisted log). -/
def auditNodeMachine (nodeDir checkpointSock auditKey : Bytes) :=
  (loadNodeStateMachine nodeDir).bind fun st =>
    let header :=
      utf8Bytes "=== NODE AUDIT ===\n" ++
      utf8Bytes "SESSION\tbackend=" ++ st.backend ++
      utf8Bytes "\tref=" ++ st.sessionRef ++
      utf8Bytes "\tclosure=" ++ st.closureHash ++
      utf8Bytes "\trole=" ++ st.role ++ [10] ++
      utf8Bytes "LEDGER:\n" ++ formatLedger st.ledger
    eitherMachine <|
      if !checkpointSock.isEmpty && !auditKey.isEmpty then
        .inl <|
          (auditCheckpointMachine checkpointSock auditKey).map fun repRes =>
            let ckptBody :=
              match repRes with
              | .ok (.inr logBs) => logBs
              | .ok (.inl errBs) => utf8Bytes "AUDIT_DENIED: " ++ errBs ++ [10]
              | .error errBs     => utf8Bytes "AUDIT_IPC_ERR: " ++ errBs ++ [10]
            header ++ utf8Bytes "CHECKPOINT_LIVE:\n" ++ ckptBody
      else
        .inr <|
          let logPath := joinPath nodeDir (utf8Bytes ".node/checkpoint/log")
          (readTypedFileMachine hIo hFs logPath .bytes).map fun (rRes, logBs) =>
            let ckptBody :=
              match rRes with
              | .ok _    => logBs
              | .error _ => utf8Bytes "(no checkpoint log)\n"
            header ++ utf8Bytes "CHECKPOINT_DISK:\n" ++ ckptBody

end LojitaSys.Chassis.OrchEngine
