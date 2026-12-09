import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.PosixFunctor
import Ownership.PosixFunctor
import LojitaOrch.Spec
import LojitaOrch.PosixFunctor

namespace Gen.VerifierAudit
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Ownership.PosixFunctor LojitaOrch.Spec LojitaOrch.PosixFunctor

private def endsWith (suf xs : Bytes) : Bool :=
  hasPrefix suf.reverse xs.reverse

private def containsSub (needle : Bytes) : Bytes → Bool
  | [] => needle.isEmpty
  | xs@(_ :: tl) => if hasPrefix needle xs then true else containsSub needle tl

private def isDotOrDotDotBytes (bs : Bytes) : Bool :=
  bs == [46] || bs == [46, 46]

private def stripCommentsAndStrings (src : Bytes) : Bytes :=
  let rec go (rem : Bytes) (inLine : Bool) (blk : Nat) (inStr esc : Bool) (acc : Bytes) : Bytes :=
    if inLine then
      match rem with
      | [] => acc.reverse
      | 10 :: rest => go rest false 0 false false (10 :: acc)
      | _ :: rest => go rest true 0 false false acc
    else if blk > 0 then
      match rem with
      | [] => acc.reverse
      | 47 :: 45 :: rest2 => go rest2 false (blk + 1) false false acc
      | 45 :: 47 :: rest2 => go rest2 false (blk - 1) false false (32 :: acc)
      | 10 :: rest => go rest false blk false false (10 :: acc)
      | _ :: rest => go rest false blk false false acc
    else if inStr then
      match rem with
      | [] => acc.reverse
      | b :: rest =>
        if esc then go rest false 0 true false acc
        else if b == 92 then go rest false 0 true true acc
        else if b == 34 then go rest false 0 false false (32 :: acc)
        else if b == 10 then go rest false 0 true false (10 :: acc)
        else go rest false 0 true false acc
    else
      match rem with
      | [] => acc.reverse
      | 45 :: 45 :: rest2 => go rest2 true 0 false false (32 :: acc)
      | 47 :: 45 :: rest2 => go rest2 false 1 false false (32 :: acc)
      | 34 :: rest => go rest false 0 true false (32 :: acc)
      | b :: rest => go rest false 0 false false (b :: acc)
  termination_by rem.length
  decreasing_by all_goals (simp_wf; try omega)
  go src false 0 false false []

private def isIdentChar (b : UInt8) : Bool :=
  (b >= 48 && b <= 57) || (b >= 65 && b <= 90) || (b >= 97 && b <= 122) ||
  b == 95 || b == 46 || b == 39

private def tokenizeIdents (bs : Bytes) : List Bytes :=
  let rec go (rem cur : Bytes) (acc : List Bytes) : List Bytes :=
    match rem with
    | [] => (if cur.isEmpty then acc else cur.reverse :: acc).reverse
    | b :: rest =>
      if isIdentChar b then go rest (b :: cur) acc
      else if cur.isEmpty then go rest [] acc
      else go rest [] (cur.reverse :: acc)
  go bs [] []

private def hasBannedToken (toks : List Bytes) : List Bytes :=
  let checks : List (String × (Bytes → Bool)) := [
    ("SORRY", fun t => t == asciiBytes "sorry" || t == asciiBytes "admit"),
    ("PARTIAL", fun t => t == asciiBytes "partial" || t == asciiBytes "partial_fixpoint"),
    ("UNSAFE", fun t => t == asciiBytes "unsafe"),
    ("NONCOMPUTABLE", fun t => t == asciiBytes "noncomputable"),
    ("NATIVE_DECIDE", fun t => t == asciiBytes "native_decide"),
    ("IO_EFFECT", fun t =>
      t == asciiBytes "IO" || hasPrefix (asciiBytes "IO.") t ||
      t == asciiBytes "EIO" || hasPrefix (asciiBytes "EIO.") t ||
      t == asciiBytes "BaseIO" || hasPrefix (asciiBytes "BaseIO.") t)
  ]
  checks.filterMap fun (tag, pred) =>
    if toks.any pred then some (asciiBytes tag) else none

private def isImportOf (root : String) (line : Bytes) : Bool :=
  let t := trim line
  let pre := asciiBytes ("import " ++ root)
  if hasPrefix pre t then
    match t.drop pre.length with
    | [] => true
    | b :: _ => b == 46 || b == 32 || b == 9 || b == 13
  else false

private def isBlueprintFile (path : Bytes) : Bool :=
  endsWith (asciiBytes "/Base.lean") path ||
  endsWith (asciiBytes "/Spec.lean") path ||
  endsWith (asciiBytes "/Component/Profile.lean") path ||
  endsWith (asciiBytes "/LedgerSpec.lean") path

private def checkEnvelope (lines : List Bytes) : List Bytes :=
  let nonEmpty := lines.map trim |>.filter (fun l => !l.isEmpty)
  let rec scanBeforeNs : List Bytes → Option Bytes × List Bytes
    | [] => (none, [asciiBytes "MISSING_NAMESPACE"])
    | l :: rest =>
      if hasPrefix (asciiBytes "namespace ") l then
        let ns := (trim (l.drop 10)).takeWhile (fun b => b != 32 && b != 9 && b != 13)
        (some ns, [])
      else if hasPrefix (asciiBytes "import ") l then
        scanBeforeNs rest
      else if hasPrefix (asciiBytes "--") l then
        scanBeforeNs rest
      else if hasPrefix (asciiBytes "/--") l then
        (none, [asciiBytes "DOC_BEFORE_NAMESPACE"])
      else if hasPrefix (asciiBytes "/-!") l then
        (none, [asciiBytes "MODULE_DOC_BEFORE_NAMESPACE"])
      else
        (none, [asciiBytes "NON_IMPORT_BEFORE_NAMESPACE"])
  let (nsOpt, preErrs) := scanBeforeNs nonEmpty
  let endErrs :=
    match nsOpt, nonEmpty.reverse with
    | some ns, last :: _ =>
      let want := asciiBytes "end " ++ ns
      if last == want then [] else [asciiBytes "BAD_END_NAMESPACE"]
    | some _, [] => [asciiBytes "MISSING_END_NAMESPACE"]
    | none, _ => []
  preErrs ++ endErrs

private def hasModuleDocOutsideStrings (src : Bytes) : Bool :=
  let rec go (rem : Bytes) (inLine inStr esc : Bool) : Bool :=
    if inLine then
      match rem with
      | [] => false
      | 10 :: rest => go rest false false false
      | _ :: rest => go rest true false false
    else if inStr then
      match rem with
      | [] => false
      | b :: rest =>
        if esc then go rest false true false
        else if b == 92 then go rest false true true
        else if b == 34 then go rest false false false
        else go rest false true false
    else
      match rem with
      | [] => false
      | 47 :: 45 :: 33 :: _ => true
      | 45 :: 45 :: rest2 => go rest2 true false false
      | 34 :: rest => go rest false true false
      | _ :: rest => go rest false false false
  termination_by rem.length
  decreasing_by all_goals (simp_wf; try omega)
  go src false false false

private def auditOneFile (path raw : Bytes) : Bool × Bytes :=
  let lines := splitByte 10 raw
  let lineCount := lines.length
  let hasImpLean := lines.any (isImportOf "Lean")
  let allowMathlib := endsWith (asciiBytes "/ComputableSys.lean") path
  let hasImpMathlib := !allowMathlib && lines.any (isImportOf "Mathlib")
  let hasModDoc := hasModuleDocOutsideStrings raw
  let clean := stripCommentsAndStrings raw
  let toks := tokenizeIdents clean
  let tokErrs := hasBannedToken toks
  let envErrs := checkEnvelope lines
  let bpErr := if isBlueprintFile path && lineCount > 180 then [asciiBytes "BLUEPRINT_OVER_180"] else []
  let errs : List Bytes :=
    (if hasImpLean then [asciiBytes "IMPORT_LEAN"] else []) ++
    (if hasImpMathlib then [asciiBytes "IMPORT_MATHLIB"] else []) ++
    (if hasModDoc then [asciiBytes "MODULE_DOC_BAN"] else []) ++
    tokErrs ++ envErrs ++ bpErr
  let ok := errs.isEmpty
  let status :=
    if ok then asciiBytes "OK"
    else asciiBytes "FAIL(" ++ joinComma errs ++ asciiBytes ")"
  let msg :=
    asciiBytes "AUDIT " ++ path ++ asciiBytes " lines=" ++ natBytes lineCount ++
    asciiBytes " " ++ status
  (ok, msg)

private def readDirEntriesMachine (dirPath : Bytes) :=
  let dFlags : OpenFlags := { access := .readOnly, directory := true, cloexec := true }
  let openAct : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none dirPath dFlags 0)).toSys hFs
  (PosixMachine.ofFree openAct).bind fun oRes =>
    PosixMachine.doneOr (A := Except Bytes (List DirEntry)) <|
      match oRes with
      | .ok dfd =>
        .inr <|
          (PosixMachine.loop ([] : List DirEntry) fun acc =>
            PosixMachine.ofFree (A := List DirEntry ⊕ List DirEntry) do
              let r : Ret (List DirEntry) ← FreeSys.call (PolyOp.observe (.dirEntries dfd 128)).toSys hFs
              match r with
              | .ok [] => return .inr acc.reverse
              | .ok es => return .inl (es.reverse ++ acc)
              | _      => return .inr acc.reverse
          ).bind fun es =>
            PosixMachine.ofFree (A := Except Bytes (List DirEntry)) do
              let _ ← FreeSys.call (PolyOp.release (.fd dfd)).toSys hIo
              return .ok (es.filter (fun e => !isDotOrDotDotBytes e.name))
      | _ => .inl (.error (asciiBytes "OPEN_DIR_FAILED: " ++ dirPath))

private def auditTreeMachine (rootDir : Bytes) :=
  let State := List Bytes × List Bytes × Nat × Nat
  PosixMachine.loop ([rootDir], ([] : List Bytes), 0, 0) fun (stack, outLines, filesChecked, failCount) =>
    PosixMachine.doneOr (A := State ⊕ (Nat × Nat × List Bytes)) <|
      match stack with
      | [] => .inl (.inr (filesChecked, failCount, outLines.reverse))
      | cur :: rest =>
        .inr <|
          (readDirEntriesMachine cur).bind fun dRes =>
            eitherMachine <|
              match dRes with
              | .ok entries =>
                let subDirs := entries.filterMap fun e =>
                  if e.kind == .directory then some (joinPath cur e.name) else none
                let leanFiles := entries.filterMap fun e =>
                  if e.kind != .directory && endsWith (asciiBytes ".lean") e.name then
                    some (joinPath cur e.name)
                  else none
                .inl (PosixMachine.ofFree (A := State ⊕ (Nat × Nat × List Bytes))
                  (pure (.inl (leanFiles ++ subDirs ++ rest, outLines, filesChecked, failCount))))
              | .error _ =>
                .inr <|
                  (readFileBytesMachine cur).map fun rRes =>
                    match rRes with
                    | .ok raw =>
                      let (ok, msg) := auditOneFile cur raw
                      .inl (rest, msg :: outLines, filesChecked + 1, failCount + (if ok then 0 else 1))
                    | .error _ =>
                      let msg := asciiBytes "AUDIT " ++ cur ++ asciiBytes " FAIL(READ_ERR)"
                      .inl (rest, msg :: outLines, filesChecked + 1, failCount + 1)

private def isFrozenPath (p : Bytes) : Bool :=
  let stripPre (x : Bytes) : Bytes :=
    let pref := asciiBytes "lojita-slim-exp/"
    if hasPrefix pref x then x.drop pref.length else x
  let q := stripPre p
  hasPrefix (asciiBytes "LojitaCtx/") q ||
  hasPrefix (asciiBytes "Lojita/") q ||
  hasPrefix (asciiBytes "LojitaDaemonNext/") q ||
  hasPrefix (asciiBytes "Ownership/") q ||
  hasPrefix (asciiBytes "LojitaKernel/") q ||
  hasPrefix (asciiBytes "LojitaOrch/") q

private def checkGitStatusLines (raw : Bytes) : List Bytes × List Bytes :=
  let lines := (splitByte 10 raw).filter (fun l => !l.isEmpty)
  let bad := lines.filter fun l =>
    let rest := trim (l.drop 2)
    isFrozenPath rest || containsSub (asciiBytes "LojitaOrch/") rest ||
    containsSub (asciiBytes "LojitaCtx/") rest || containsSub (asciiBytes "Ownership/") rest ||
    containsSub (asciiBytes "LojitaKernel/") rest || containsSub (asciiBytes "LojitaDaemonNext/") rest ||
    containsSub (asciiBytes "/Lojita/") rest || hasPrefix (asciiBytes "Lojita/") rest
  (lines, bad)

private def runGitArgsMachine (gitArgs : List Bytes) :=
  let spawnAct : FreeSys CoreCaps (Except Bytes (Fd × Fd)) := do
    let spRes ← FreeSys.call (PolyOp.acquire (.socketPair false false true)).toSys hNet
    match spRes with
    | .ok (pFd, cFd) =>
      let nRes ← FreeSys.call (PolyOp.acquire (.openFile none (asciiBytes "/dev/null") { access := .readOnly, cloexec := true } 0)).toSys hFs
      match nRes with
      | .ok nFd =>
        let spec : SpawnSpec := {
          program := asciiBytes "/usr/bin/git"
          argv := asciiBytes "git" :: gitArgs
          envOverride := none
          cwd := none
          fdMap := [(nFd, 0), (cFd, 1), (cFd, 2)]
          newProcessGroup := true
        }
        let chRes ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
        let _ ← FreeSys.call (PolyOp.release (.fd nFd)).toSys hIo
        let _ ← FreeSys.call (PolyOp.release (.fd cFd)).toSys hIo
        match chRes with
        | .ok cfd => return .ok (cfd, pFd)
        | _ =>
          let _ ← FreeSys.call (PolyOp.release (.fd pFd)).toSys hIo
          return .error (asciiBytes "GIT_SPAWN_FAILED\n")
      | _ =>
        let _ ← FreeSys.call (PolyOp.release (.fd pFd)).toSys hIo
        let _ ← FreeSys.call (PolyOp.release (.fd cFd)).toSys hIo
        return .error (asciiBytes "OPEN_NULL_FAILED\n")
    | _ => return .error (asciiBytes "SOCKETPAIR_FAILED\n")
  (PosixMachine.ofFree spawnAct).bind fun res =>
    eitherMachine <|
      match res with
      | .error e => .inl ((writeStderrMachine e).map fun () => (2 : UInt32))
      | .ok (cfd, pFd) =>
        .inr <|
          (readAll hIo { fd := pFd }).bind fun (rRes, _) =>
            (PosixMachine.ofFree (A := Nat) do
              let r ← FreeSys.call (PolyOp.observe (.childReap cfd false)).toSys hProc
              let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIo
              let _ ← FreeSys.call (PolyOp.release (.fd pFd)).toSys hIo
              match r with
              | .ok (some cr) =>
                match cr.status with
                | .exited c => return c
                | .signaled s => return 128 + s
              | _ => return 1
            ).bind fun rc =>
              let raw := match rRes with | .ok bs => bs | _ => []
              (writeStdoutMachine raw).map fun () => UInt32.ofNat rc

private def runGitCleanMachine :=
  let spawnAct : FreeSys CoreCaps (Except Bytes (Fd × Fd)) := do
    let spRes ← FreeSys.call (PolyOp.acquire (.socketPair false false true)).toSys hNet
    match spRes with
    | .ok (pFd, cFd) =>
      let nRes ← FreeSys.call (PolyOp.acquire (.openFile none (asciiBytes "/dev/null") { access := .readOnly, cloexec := true } 0)).toSys hFs
      match nRes with
      | .ok nFd =>
        let spec : SpawnSpec := {
          program := asciiBytes "/usr/bin/git"
          argv := [asciiBytes "git", asciiBytes "status", asciiBytes "--porcelain"]
          envOverride := none
          cwd := none
          fdMap := [(nFd, 0), (cFd, 1), (cFd, 2)]
          newProcessGroup := true
        }
        let chRes ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
        let _ ← FreeSys.call (PolyOp.release (.fd nFd)).toSys hIo
        let _ ← FreeSys.call (PolyOp.release (.fd cFd)).toSys hIo
        match chRes with
        | .ok cfd => return .ok (cfd, pFd)
        | _ =>
          let _ ← FreeSys.call (PolyOp.release (.fd pFd)).toSys hIo
          return .error (asciiBytes "GIT_SPAWN_FAILED\n")
      | _ =>
        let _ ← FreeSys.call (PolyOp.release (.fd pFd)).toSys hIo
        let _ ← FreeSys.call (PolyOp.release (.fd cFd)).toSys hIo
        return .error (asciiBytes "OPEN_NULL_FAILED\n")
    | _ => return .error (asciiBytes "SOCKETPAIR_FAILED\n")
  (PosixMachine.ofFree spawnAct).bind fun res =>
    eitherMachine <|
      match res with
      | .error e => .inl ((writeStderrMachine e).map fun () => (2 : UInt32))
      | .ok (cfd, pFd) =>
        .inr <|
          (readAll hIo { fd := pFd }).bind fun (rRes, _) =>
            (PosixMachine.ofFree (A := Nat) do
              let r ← FreeSys.call (PolyOp.observe (.childReap cfd false)).toSys hProc
              let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIo
              let _ ← FreeSys.call (PolyOp.release (.fd pFd)).toSys hIo
              match r with
              | .ok (some cr) =>
                match cr.status with
                | .exited c => return c
                | .signaled s => return 128 + s
              | _ => return 1
            ).bind fun rc =>
              let raw := match rRes with | .ok bs => bs | _ => []
              let (lines, bad) := checkGitStatusLines raw
              let header :=
                if rc != 0 then asciiBytes "GIT_STATUS_FAILED rc=" ++ natBytes rc ++ [10]
                else if bad.isEmpty then
                  asciiBytes "GIT_FROZEN_CLEAN=true total_entries=" ++ natBytes lines.length ++ [10]
                else
                  asciiBytes "GIT_FROZEN_CLEAN=false violations=" ++ natBytes bad.length ++ [10] ++
                  joinLines bad ++ [10]
              let outRc : UInt32 := if rc == 0 && bad.isEmpty then 0 else 1
              (writeStdoutMachine header).map fun () => outRc

private def statElfsMachine (maxMb : Nat) (paths : List Bytes) :=
  let maxBytes := maxMb * 1048576
  PosixMachine.ofFree (A := Bool × Bytes) do
    let rec go (rem : List Bytes) (allOk : Bool) (acc : List Bytes) : FreeSys CoreCaps (Bool × Bytes) :=
      match rem with
      | [] => return (allOk, joinLines acc.reverse ++ [10])
      | p :: ps => do
        let st : Ret StatObs ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none p false))).toSys hFs
        match st with
        | .ok obs =>
          let ok := obs.size > 0 && obs.size < maxBytes
          let mbWhole := obs.size / 1048576
          let mbTenths := ((obs.size % 1048576) * 10) / 1048576
          let line :=
            asciiBytes "ELF " ++ p ++ asciiBytes " bytes=" ++ natBytes obs.size ++
            asciiBytes " (" ++ natBytes mbWhole ++ asciiBytes "." ++ natBytes mbTenths ++
            asciiBytes " MB) " ++ asciiBytes (if ok then "OK" else "TOO_LARGE")
          go ps (allOk && ok) (line :: acc)
        | _ =>
          let line := asciiBytes "ELF " ++ p ++ asciiBytes " MISSING"
          go ps false (line :: acc)
    go paths true []

private def listDirMachine (dirPath : Bytes) :=
  (readDirEntriesMachine dirPath).bind fun r =>
    match r with
    | .error e => (writeStderrMachine (e ++ [10])).map fun () => (1 : UInt32)
    | .ok es =>
      let lines := es.map fun e =>
        let tag := match e.kind with | .directory => "DIR  " | .symlink => "LINK " | _ => "FILE "
        asciiBytes tag ++ e.name
      (writeStdoutMachine (joinLines lines ++ [10])).map fun () => (0 : UInt32)

def app :=
  (PosixMachine.ofFree (A := List Bytes) do
    let argsRes : Ret (List Bytes) ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
    match argsRes with | .ok xs => return xs | _ => return []
  ).bind fun args =>
    eitherMachine <|
      match args with
      | cmd :: rest =>
        if cmd == asciiBytes "git-clean" then
          .inl <| eitherMachine <| .inl <| eitherMachine <| .inl runGitCleanMachine
        else if cmd == asciiBytes "git-diff" then
          .inl <| eitherMachine <| .inl <| eitherMachine <| .inr (runGitArgsMachine (asciiBytes "diff" :: rest))
        else if cmd == asciiBytes "audit-tree" then
          let target := match rest with | d :: _ => d | [] => asciiBytes "LojitaSys"
          .inl <| eitherMachine <| .inr <|
            (auditTreeMachine target).bind fun (files, fails, lines) =>
              let summary :=
                joinLines lines ++ (if lines.isEmpty then [] else [10]) ++
                asciiBytes "AUDIT_SUMMARY files=" ++ natBytes files ++
                asciiBytes " fails=" ++ natBytes fails ++ [10]
              (writeStdoutMachine summary).map fun () => if fails == 0 then (0 : UInt32) else (1 : UInt32)
        else if cmd == asciiBytes "stat-elf" then
          match rest with
          | mbRaw :: paths =>
            let maxMb := (parseNat mbRaw).getD 15
            .inr <| eitherMachine <| .inl <|
              (statElfsMachine maxMb paths).bind fun (ok, msg) =>
                (writeStdoutMachine msg).map fun () => if ok then (0 : UInt32) else (1 : UInt32)
          | [] =>
            .inr <| eitherMachine <| .inr <|
              eitherMachine <| .inr <|
                (writeStderrMachine (asciiBytes "Usage: stat-elf <maxMB> <path...>\n")).map fun () => (2 : UInt32)
        else if cmd == asciiBytes "list-dir" then
          let target := match rest with | d :: _ => d | [] => asciiBytes "."
          .inr <| eitherMachine <| .inr <|
            eitherMachine <| .inl (listDirMachine target)
        else
          .inr <| eitherMachine <| .inr <|
            eitherMachine <| .inr <|
              (writeStderrMachine (asciiBytes "Usage: verifier-audit <git-clean | audit-tree [dir] | stat-elf <maxMB> <paths...> | list-dir [dir]>\n")).map fun () => (2 : UInt32)
      | [] =>
        .inr <| eitherMachine <| .inr <|
          eitherMachine <| .inr <|
            (writeStderrMachine (asciiBytes "Usage: verifier-audit <git-clean | audit-tree [dir] | stat-elf <maxMB> <paths...> | list-dir [dir]>\n")).map fun () => (2 : UInt32)

end Gen.VerifierAudit
