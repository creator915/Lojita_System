import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.PosixFunctor
import LojitaSys.Scope.ScopedPath

namespace LojitaSys.Catalog.WorkdirIo
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle LojitaSys.Scope.ScopedPath

private def hIo : .fdIoCap   ∈ CoreCaps := .head _
private def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)

def utf8 (s : String) : Bytes :=
  s.toUTF8.data.toList

def natBytes (n : Nat) : Bytes :=
  (toString n).toUTF8.data.toList

def joinPath (dir sub : Bytes) : Bytes :=
  if dir.isEmpty then sub
  else if sub.isEmpty then dir
  else if dir.getLast? == some 47 then dir ++ sub
  else dir ++ [47] ++ sub

/-- An input file materialized into the isolated `workDir` before executing a black-box oracle or sealed deliverable. -/
structure WorkdirInputFile where
  /-- Safe relative path inside `workDir` (e.g. `sample.elf` or `sub/input.toml`; no leading `/` or `..`). -/
  path     : String
  /-- File contents: UTF-8 text when `isBase64 = false`, or standard Base64-encoded raw bytes when `isBase64 = true`. -/
  content  : String
  /-- Set `true` to Base64-decode `content` into raw binary bytes (for ELF, gzip, PNG, etc.). -/
  isBase64 : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- A safe environment variable override passed to the black-box oracle or sealed deliverable (e.g. `RICHGO_FORCE_COLOR`, `LS_COLORS`, `NO_COLOR`, `TZ`, `COLUMNS`, `TERM`). -/
structure WorkdirEnvVar where
  /-- Valid ASCII environment variable name (blocks `LD_*`, `LOJITA_*`, `PATH`, `HOME`, etc.). -/
  key   : String
  /-- UTF-8 environment variable value (must not contain NUL bytes). -/
  value : String
  deriving Repr, DecidableEq, Inhabited

private def isEnvKeyChar (first : Bool) (c : UInt8) : Bool :=
  let n := c.toNat
  (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122) || n == 95 || (!first && 48 ≤ n && n ≤ 57)

private def isBlockedEnvKey (k : String) : Bool :=
  let u := k.toUpper
  u.startsWith "LD_" || u.startsWith "DYLD_" || u.startsWith "LOJITA_" ||
  u.startsWith "PYTHON" || u.startsWith "PERL" ||
  u == "PATH" || u == "HOME" || u == "IFS" || u == "ENV" || u == "BASH_ENV" ||
  u == "GCONV_PATH" || u == "LOCPATH" || u == "NODE_OPTIONS"

/-- Validate and merge user-supplied `WorkdirEnvVar`s onto a base environment list. -/
def mergeSafeEnv (base : List (Bytes × Bytes)) (extra : List WorkdirEnvVar) :
    Except Bytes (List (Bytes × Bytes)) := do
  let mut acc := base
  for ev in extra do
    let kb := utf8 ev.key
    let vb := utf8 ev.value
    match kb with
    | [] => throw (utf8 "INVALID_ENV_KEY: empty")
    | c0 :: cs =>
      if !isEnvKeyChar true c0 || !cs.all (isEnvKeyChar false) then
        throw (utf8 "INVALID_ENV_KEY: " ++ kb)
      if isBlockedEnvKey ev.key then
        throw (utf8 "BLOCKED_ENV_KEY: " ++ kb)
      if vb.any (· == 0) then
        throw (utf8 "INVALID_ENV_VALUE_NUL: " ++ kb)
      acc := acc.filter (fun p => p.1 != kb) ++ [(kb, vb)]
  return acc

/- ## 1. Standard Base64 Codec (RFC 4648) -/

private def b64Val (c : UInt8) : Option Nat :=
  let n := c.toNat
  if 65 ≤ n && n ≤ 90 then some (n - 65)        -- 'A'-'Z'
  else if 97 ≤ n && n ≤ 122 then some (n - 71)  -- 'a'-'z'
  else if 48 ≤ n && n ≤ 57 then some (n + 4)    -- '0'-'9'
  else if n == 43 then some 62                  -- '+'
  else if n == 47 then some 63                  -- '/'
  else none

private def isWs (c : UInt8) : Bool :=
  c == 32 || c == 9 || c == 10 || c == 13

def decodeBase64Bytes (s : String) : Except Bytes Bytes :=
  let clean := s.toUTF8.data.toList.filter (!isWs ·)
  let rec go (xs : List UInt8) (acc : List UInt8) : Except Bytes Bytes :=
    match xs with
    | [] => .ok acc.reverse
    | a :: b :: c :: d :: rest =>
      match b64Val a, b64Val b with
      | some v0, some v1 =>
        let b0 : UInt8 := UInt8.ofNat ((v0 <<< 2) ||| (v1 >>> 4))
        if c == 61 && d == 61 then
          if rest.isEmpty then .ok (b0 :: acc).reverse
          else .error (utf8 "INVALID_BASE64_PADDING")
        else if d == 61 then
          match b64Val c with
          | some v2 =>
            let b1 : UInt8 := UInt8.ofNat (((v1 &&& 0x0f) <<< 4) ||| (v2 >>> 2))
            if rest.isEmpty then .ok (b1 :: b0 :: acc).reverse
            else .error (utf8 "INVALID_BASE64_PADDING")
          | none => .error (utf8 "INVALID_BASE64_CHAR")
        else
          match b64Val c, b64Val d with
          | some v2, some v3 =>
            let b1 : UInt8 := UInt8.ofNat (((v1 &&& 0x0f) <<< 4) ||| (v2 >>> 2))
            let b2 : UInt8 := UInt8.ofNat (((v2 &&& 0x03) <<< 6) ||| v3)
            go rest (b2 :: b1 :: b0 :: acc)
          | _, _ => .error (utf8 "INVALID_BASE64_CHAR")
      | _, _ => .error (utf8 "INVALID_BASE64_CHAR")
    | _ => .error (utf8 "INVALID_BASE64_LENGTH")
  go clean []

private def b64Chars : Array UInt8 :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toUTF8.data

private def b64Enc (idx : Nat) : UInt8 :=
  b64Chars[idx]?.getD 65

def encodeBase64Bytes (bs : Bytes) : Bytes :=
  let rec go (xs : List UInt8) (acc : List UInt8) : Bytes :=
    match xs with
    | [] => acc.reverse
    | [a] =>
      let n := a.toNat
      let c0 := b64Enc (n >>> 2)
      let c1 := b64Enc ((n &&& 0x03) <<< 4)
      (61 :: 61 :: c1 :: c0 :: acc).reverse
    | [a, b] =>
      let n := (a.toNat <<< 8) ||| b.toNat
      let c0 := b64Enc (n >>> 10)
      let c1 := b64Enc ((n >>> 4) &&& 0x3f)
      let c2 := b64Enc ((n &&& 0x0f) <<< 2)
      (61 :: c2 :: c1 :: c0 :: acc).reverse
    | a :: b :: c :: rest =>
      let n := (a.toNat <<< 16) ||| (b.toNat <<< 8) ||| c.toNat
      let c0 := b64Enc (n >>> 18)
      let c1 := b64Enc ((n >>> 12) &&& 0x3f)
      let c2 := b64Enc ((n >>> 6) &&& 0x3f)
      let c3 := b64Enc (n &&& 0x3f)
      go rest (c3 :: c2 :: c1 :: c0 :: acc)
  go bs []

/- ## 2. Safe Directory Creation, Recursive Cleanup & WorkDir Resolution -/

private def mkdirIfMissingFree (path : Bytes) : FreeSys CoreCaps (Except Errno Unit) := do
  match ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none path 0o755))).toSys hFs with
  | .ok ()        => return .ok ()
  | .err .EEXIST  => return .ok ()
  | .err e        => return .error e
  | .wouldBlock _ => return .error .EAGAIN

private def ensureSegsFree (base : Bytes) (segs : List Bytes) : FreeSys CoreCaps (Except Bytes Bytes) := do
  let mut cur := base
  for seg in segs do
    cur := joinPath cur seg
    match ← mkdirIfMissingFree cur with
    | .ok () => pure ()
    | .error _ => return .error (utf8 "MKDIR_FAILED: " ++ cur)
  return .ok cur

/-- Resolve `workDir` for oracle / testbed execution.
    - `workDirRel = ""` -> ephemeral `<tbRoot>/<prefix><stamp>` (`ephemeral = true`).
    - `workDirRel != ""` -> persisted `<nodeDir>/.node/scratch/<rel>` (`ephemeral = false`). -/
def resolveWorkDirFree (nodeDir tbRoot prefixName stamp : Bytes) (workDirRel : String) :
    FreeSys CoreCaps (Except Bytes (Bytes × Bool)) := do
  if workDirRel.isEmpty then
    let workDir := joinPath tbRoot (prefixName ++ stamp)
    match ← mkdirIfMissingFree workDir with
    | .ok () => return .ok (workDir, true)
    | .error _ => return .error (utf8 "MKDIR_WORKDIR_FAILED: " ++ workDir)
  else
    match ScopedRelPath.ofBytes (utf8 workDirRel) with
    | none => return .error (utf8 "INVALID_WORKDIR_REL: " ++ utf8 workDirRel)
    | some rel =>
      if rel.hasHiddenSegment then
        return .error (utf8 "HIDDEN_WORKDIR_REL_DENIED: " ++ utf8 workDirRel)
      else
        let dotNode := joinPath nodeDir (utf8 ".node")
        let scratchRoot := joinPath dotNode (utf8 "scratch")
        match ← mkdirIfMissingFree nodeDir with
        | .error _ => return .error (utf8 "MKDIR_FAILED: " ++ nodeDir)
        | .ok () =>
          match ← mkdirIfMissingFree dotNode with
          | .error _ => return .error (utf8 "MKDIR_FAILED: " ++ dotNode)
          | .ok () =>
            match ← mkdirIfMissingFree scratchRoot with
            | .error _ => return .error (utf8 "MKDIR_FAILED: " ++ scratchRoot)
            | .ok () =>
              match ← ensureSegsFree scratchRoot (rel.segments.map (·.bytes)) with
              | .error e => return .error e
              | .ok dirPath => return .ok (dirPath, false)

private def writeFileRawMachine (path content : Bytes) (mode : FileMode := 0o644) :=
  let flags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
  let openAct : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none path flags mode)).toSys hFs
  (PosixMachine.ofFree openAct).bind fun oRes =>
    PosixMachine.doneOr (A := Except Bytes Unit) <|
      match oRes with
      | .ok fd =>
        .inr <|
          (writeAll hIo { fd := fd, remaining := content }).bind fun (wRes, _) =>
            PosixMachine.ofFree (A := Except Bytes Unit) do
              let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
              match wRes with
              | .ok () => return .ok ()
              | _      => return .error (utf8 "WRITE_INPUT_FILE_FAILED: " ++ path)
      | _ => .inl (.error (utf8 "OPEN_INPUT_FILE_FAILED: " ++ path))

private def readFileRawMachine (path : Bytes) :=
  let flags : OpenFlags := { access := .readOnly, cloexec := true }
  let openAct : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none path flags 0)).toSys hFs
  (PosixMachine.ofFree openAct).bind fun oRes =>
    PosixMachine.doneOr (A := Except Bytes Bytes) <|
      match oRes with
      | .ok fd =>
        .inr <|
          (readAll hIo { fd := fd }).bind fun (rRes, _) =>
            PosixMachine.ofFree (A := Except Bytes Bytes) do
              let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
              match rRes with
              | .ok bs => return .ok bs
              | _      => return .error (utf8 "READ_OUTPUT_FILE_FAILED: " ++ path)
      | _ => .inl (.error (utf8 "OPEN_OUTPUT_FILE_FAILED: " ++ path))

private def loopMach {Δ : List Cap} {I S A : Type} (init : I)
    (body : I → PosixMachine Δ S (I ⊕ A)) : PosixMachine Δ (I × S) A where
  init := (init, (body init).init)
  step := fun (i, s) =>
    ((body i).step s).bind fun
      | .inl s'       => .pure (.inl (i, s'))
      | .inr (.inl j) => .pure (.inl (j, (body j).init))
      | .inr (.inr a) => .pure (.inr a)

/-- Materialize `inputFiles` inside `workDir` safely via `ScopedRelPath` before `execve`. -/
def materializeInputFilesMachine (workDir : Bytes) (files : List WorkdirInputFile) :=
  loopMach files fun rem =>
    PosixMachine.doneOr (A := List WorkdirInputFile ⊕ Except Bytes Unit) <|
      match rem with
      | [] => .inl (.inr (.ok ()))
      | f :: rest =>
        match ScopedRelPath.ofBytes (utf8 f.path) with
        | none => .inl (.inr (.error (utf8 "INVALID_INPUT_FILE_PATH: " ++ utf8 f.path)))
        | some rel =>
          let decoded : Except Bytes Bytes :=
            if f.isBase64 then decodeBase64Bytes f.content
            else .ok (utf8 f.content)
          match decoded with
          | .error e => .inl (.inr (.error (e ++ utf8 " in " ++ utf8 f.path)))
          | .ok payload =>
            let parentSegs := (rel.segments.map (·.bytes)).dropLast
            let fullPath := joinPath workDir rel.toBytes
            .inr <|
              (PosixMachine.ofFree (ensureSegsFree workDir parentSegs)).bind fun dRes =>
                PosixMachine.doneOr (A := List WorkdirInputFile ⊕ Except Bytes Unit) <|
                  match dRes with
                  | .error e => .inl (.inr (.error e))
                  | .ok _ =>
                    .inr <|
                      (writeFileRawMachine fullPath payload 0o644).map fun wRes =>
                        match wRes with
                        | .ok () => .inl rest
                        | .error e => .inr (.error e)

/- ## 3. Bounded Recursive Listing, Output Capture & Cleanup -/

private def listWorkdirTreeFree (workDir : Bytes) (maxFiles : Nat := 64) :
    FreeSys CoreCaps (List (Bytes × Nat)) := do
  let mut queue : List (Bytes × Bytes × Nat) := [(workDir, [], 0)]
  let mut found : List (Bytes × Nat) := []
  let mut steps : Nat := 0
  while steps < 256 do
    steps := steps + 1
    match queue with
    | [] => break
    | (absDir, relPrefix, depth) :: rest =>
      queue := rest
      let dFlags : OpenFlags := { access := .readOnly, directory := true, cloexec := true }
      match ← FreeSys.call (PolyOp.acquire (.openFile none absDir dFlags 0)).toSys hFs with
      | .ok dfd =>
        let r : Ret (List DirEntry) ← FreeSys.call (PolyOp.observe (.dirEntries dfd 256)).toSys hFs
        let _ ← FreeSys.call (PolyOp.release (.fd dfd)).toSys hIo
        match r with
        | .ok entries =>
          for e in entries do
            if e.name != [46] && e.name != [46, 46] && found.length < maxFiles then
              let rel := if relPrefix.isEmpty then e.name else joinPath relPrefix e.name
              let abs := joinPath absDir e.name
              let stR : Ret StatObs ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none abs false))).toSys hFs
              match stR with
              | .ok st =>
                if st.kind == .directory then
                  if depth < 4 then
                    queue := queue ++ [(abs, rel, depth + 1)]
                else
                  found := found ++ [(rel, st.size)]
              | _ => pure ()
        | _ => pure ()
      | _ => pure ()
  return found

private def isLikelyUtf8Text (bs : Bytes) : Bool :=
  if bs.any (· == 0) then false
  else (String.fromUTF8? (ByteArray.mk bs.toArray)).isSome

private def formatCapturedFile (rel : Bytes) (raw : Bytes) (maxBytes : Nat) (persistedHint : Bool) : Bytes :=
  let total := raw.length
  let slice := raw.take maxBytes
  let truncNote : Bytes :=
    if total > maxBytes then
      if persistedHint then
        utf8 "\n... [truncated " ++ natBytes maxBytes ++ utf8 "/" ++ natBytes total ++
        utf8 " bytes; full file persisted in workDirRel under .node/scratch/]"
      else
        utf8 "\n... [truncated " ++ natBytes maxBytes ++ utf8 "/" ++ natBytes total ++
        utf8 " bytes; pass workDirRel to persist and inspect full file via lojita_workbench_run]"
    else []
  if isLikelyUtf8Text slice then
    utf8 "\nFILE " ++ rel ++ utf8 " (" ++ natBytes total ++ utf8 " bytes):\n" ++ slice ++ truncNote ++ [10]
  else
    let b64 := encodeBase64Bytes (raw.take (min maxBytes 32768))
    let bNote :=
      if total > min maxBytes 32768 then
        utf8 "\n... [binary base64 truncated at " ++ natBytes (min maxBytes 32768) ++ utf8 "/" ++ natBytes total ++ utf8 " raw bytes]"
      else []
    utf8 "\nFILE_BASE64 " ++ rel ++ utf8 " (" ++ natBytes total ++ utf8 " bytes):\n" ++ b64 ++ bNote ++ [10]

/-- Inspect `workDir` after child exit: returns `WORKDIR_FILES` listing plus inline content of either
    `readOutputFiles` (up to 256 KiB total) or auto-captured newly created non-input files (up to 64 KiB total). -/
def collectWorkdirOutputsMachine (workDir : Bytes) (workDirRel : String)
    (inputFiles : List WorkdirInputFile) (readOutputFiles : List String) :=
  let persisted := !workDirRel.isEmpty
  let inputRels : List Bytes := inputFiles.filterMap fun f =>
    (ScopedRelPath.ofBytes (utf8 f.path)).map (·.toBytes)
  (PosixMachine.ofFree (listWorkdirTreeFree workDir 64)).bind fun listed =>
    let headerPart : Bytes :=
      (if persisted then utf8 "\nWORKDIR_PERSISTED=.node/scratch/" ++ utf8 workDirRel ++ [10] else []) ++
      (if listed.isEmpty then []
       else
         let rows := listed.foldl (init := utf8 "\nWORKDIR_FILES:\n") fun acc (rel, sz) =>
           acc ++ utf8 "  " ++ rel ++ utf8 " (" ++ natBytes sz ++ utf8 " bytes)\n"
         rows)
    let explicitTargets : List Bytes := readOutputFiles.filterMap fun p =>
      (ScopedRelPath.ofBytes (utf8 p)).map (·.toBytes)
    let (targets, totalBudget) : List Bytes × Nat :=
      if !explicitTargets.isEmpty then
        (explicitTargets.take 16, 262144)
      else
        let newFiles := listed.filterMap fun (rel, _) =>
          if inputRels.any (· == rel) then none else some rel
        (newFiles.take 4, 65536)
    (loopMach (targets, totalBudget, headerPart) fun (rem, budget, acc) =>
      PosixMachine.doneOr (A := (List Bytes × Nat × Bytes) ⊕ Bytes) <|
        match rem with
        | [] => .inl (.inr acc)
        | rel :: rest =>
          if budget == 0 then .inl (.inr acc)
          else
            let fullPath := joinPath workDir rel
            .inr <|
              (readFileRawMachine fullPath).map fun rRes =>
                match rRes with
                | .ok raw =>
                  let chunkBudget := min budget 65536
                  let block := formatCapturedFile rel raw chunkBudget persisted
                  let used := min raw.length chunkBudget
                  .inl (rest, budget - used, acc ++ block)
                | .error _ =>
                  .inl (rest, budget, acc ++ utf8 "\nFILE_READ_MISSING " ++ rel ++ [10])
    )

/-- Best-effort bounded recursive removal for ephemeral `workDir` cleanup (handles non-empty dirs & subdirs). -/
def rmTreeWorkdirFree (root : Bytes) : FreeSys CoreCaps Unit := do
  -- Collect directories bottom-up and unlink non-directories immediately
  let mut toVisit : List (Bytes × Nat) := [(root, 0)]
  let mut dirsToRmdir : List Bytes := []
  let mut steps : Nat := 0
  while steps < 512 do
    steps := steps + 1
    match toVisit with
    | [] => break
    | (d, depth) :: rest =>
      toVisit := rest
      dirsToRmdir := d :: dirsToRmdir
      let dFlags : OpenFlags := { access := .readOnly, directory := true, cloexec := true }
      match ← FreeSys.call (PolyOp.acquire (.openFile none d dFlags 0)).toSys hFs with
      | .ok dfd =>
        let r : Ret (List DirEntry) ← FreeSys.call (PolyOp.observe (.dirEntries dfd 256)).toSys hFs
        let _ ← FreeSys.call (PolyOp.release (.fd dfd)).toSys hIo
        match r with
        | .ok entries =>
          for e in entries do
            if e.name != [46] && e.name != [46, 46] then
              let p := joinPath d e.name
              let stR : Ret StatObs ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none p false))).toSys hFs
              match stR with
              | .ok st =>
                if st.kind == .directory && depth < 6 then
                  toVisit := (p, depth + 1) :: toVisit
                else
                  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none p false))).toSys hFs
                  pure ()
              | _ =>
                let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none p false))).toSys hFs
                pure ()
        | _ => pure ()
      | _ => pure ()
  for d in dirsToRmdir do
    let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none d true))).toSys hFs
    pure ()

end LojitaSys.Catalog.WorkdirIo
