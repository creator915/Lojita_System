import Fine.Builtins
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
import Fine.Types
import Fine.Script
namespace Fine.Process

open LojitaCtx.Posix Fine.Script Fine.Types

private abbrev Run := FreeSys CoreCaps
private abbrev Result (α : Type) := Except String α
private def hIo : .fdIoCap ∈ CoreCaps := .head _
private def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
private def hProc : .procCap ∈ CoreCaps :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
private def bytes (s : String) : Bytes := s.toUTF8.data.toList
private def hasNul (s : String) : Bool := s.contains (Char.ofNat 0)

private def toErr {α : Type} : Ret α → Except Errno α
  | .ok a => .ok a
  | .err e => .error e
  | .wouldBlock _ => .error .EAGAIN

private def errText (e : Errno) : String := match e.code with
  | 1 => "Operation not permitted"
  | 2 => "No such file or directory"
  | 3 => "No such process"
  | 4 => "Interrupted system call"
  | 5 => "Input/output error"
  | 6 => "No such device or address"
  | 7 => "Argument list too long"
  | 8 => "Exec format error"
  | 9 => "Bad file descriptor"
  | 10 => "No child processes"
  | 11 => "Resource temporarily unavailable"
  | 12 => "Cannot allocate memory"
  | 13 => "Permission denied"
  | 14 => "Bad address"
  | 17 => "File exists"
  | 18 => "Invalid cross-device link"
  | 19 => "No such device"
  | 20 => "Not a directory"
  | 21 => "Is a directory"
  | 22 => "Invalid argument"
  | 23 => "Too many open files in system"
  | 24 => "Too many open files"
  | 25 => "Inappropriate ioctl for device"
  | 26 => "Text file busy"
  | 27 => "File too large"
  | 28 => "No space left on device"
  | 29 => "Illegal seek"
  | 30 => "Read-only file system"
  | 31 => "Too many links"
  | 32 => "Broken pipe"
  | 34 => "Numerical result out of range"
  | 36 => "File name too long"
  | 38 => "Function not implemented"
  | 39 => "Directory not empty"
  | 40 => "Too many levels of symbolic links"
  | 88 => "Socket operation on non-socket"
  | 95 => "Operation not supported"
  | 98 => "Address already in use"
  | 106 => "Transport endpoint is already connected"
  | 107 => "Transport endpoint is not connected"
  | 110 => "Connection timed out"
  | 111 => "Connection refused"
  | n => "Unknown error " ++ toString n

private def osError (e : Errno) (context : String := "") : String :=
  "Error: " ++ context ++ errText e ++ " (os error " ++ toString e.code ++ ")\n"

-- Only use this on calls for which EINTR means that the operation did not complete.
private def retryIntr {α : Type} (p : Run (Ret α)) : Nat → Run (Ret α)
  | 0 => p
  | n+1 => do
    match ← p with
    | .err .EINTR => retryIntr p n
    | r => return r

private def closeFd (fd : Fd) : Run Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  pure ()

private def readFlags : OpenFlags := { access := .readOnly, cloexec := true }
private def writeFlags (append : Bool) : OpenFlags :=
  { access := .writeOnly, cloexec := true, create := true, trunc := !append, append }
private def openFd (path : String) (flags : OpenFlags) : Run (Ret Fd) :=
  if hasNul path then pure (.err .EINVAL) else
  retryIntr (FreeSys.call (PolyOp.acquire (.openFile none (bytes path) flags 0o666)).toSys hFs) 16

-- The continuation borrows fd; even an error-valued result releases it.
private def withFd {α : Type} (acq : Run (Ret Fd)) (bad : Errno → Run α)
    (useFd : Fd → Run α) : Run α := do
  match toErr (← acq) with
  | .error e => bad e
  | .ok fd =>
    let a ← useFd fd
    closeFd fd
    return a

private def newPipe : Run (Ret (Fd × Fd)) :=
  FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo

private def lookupVar (e : Env) (key : String) : Option String :=
  (e.find? (fun p => p.1 == key)).map Prod.snd

private def removeVar (e : Env) (key : String) : Env := e.filter (fun p => p.1 != key)

private def setVar (e : Env) (key val : String) : Env := (key,val) :: removeVar e key

-- Prefix assignments arrive in command-line order; the final one wins.
private def overlay (base additions : Env) : Env :=
  additions.foldl (fun e kv => setVar e kv.1 kv.2) base

private def joinPath (base path : String) : String :=
  if path.isEmpty || base.isEmpty || path.startsWith "/" then path
  else if base.endsWith "/" then base ++ path else base ++ "/" ++ path

private def parentPath (cwd : Option String) (s : String) : String :=
  joinPath (cwd.getD "") s

private def pathsFor (env : Env) (name : String) : List String :=
  if name.contains '/' || name.isEmpty then [name] else
  ((lookupVar env "PATH").getD "/bin:/usr/bin").splitOn ":" |>.map (fun d => joinPath d name)

private def accessX (s : String) : Run (Ret Unit) :=
  FreeSys.call (PolyOp.getAttr (.access none (bytes s) 1 true)).toSys hFs
private def statPath (s : String) : Run (Ret StatObs) :=
  FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes s) true))).toSys hFs

-- Pairs are (source fd in the parent, target fd in the child).
private abbrev FdMap := List (Fd × Fd)
private def atFd (m : FdMap) (dst : Fd) : Option Fd :=
  (m.find? (fun p => p.2 == dst)).map Prod.fst
private def bindFd (m : FdMap) (src dst : Fd) : FdMap :=
  (src,dst) :: m.filter (fun p => p.2 != dst)

-- A dup copies the *current binding*. Opening another file for the
-- source fd later cannot change an already-duplicated fd.
private def withRedirs {α : Type} (cwd : Option String)
    (bad : FdMap → String → Errno → Run α) (ready : FdMap → Run α) :
    List Redir → FdMap → Run α
  | [], m => ready m
  | r :: rs, m =>
    let more := fun src dst => withRedirs cwd bad ready rs (bindFd m src dst)
    match r with
    | .readFile fd path =>
      withFd (openFd (parentPath cwd path) readFlags)
        (bad m ("cannot open " ++ path)) (fun src => more src fd)
    | .writeFile fd path append =>
      withFd (openFd (parentPath cwd path) (writeFlags append))
        (bad m ("cannot create " ++ path)) (fun src => more src fd)
    | .dupFd dst src =>
      match atFd m src with
      | some f => more f dst
      | none => bad m (toString src) .EBADF

-- Snapshot sources that are themselves remap targets above the whole
-- target range. This also deals with identity dup2 on a CLOEXEC open.
private def stableMap {α : Type} (targets : List Fd) (floor : Fd)
    (bad : Errno → Run α) (useMap : FdMap → Run α) :
    FdMap → FdMap → Run α
  | [], acc => useMap acc.reverse
  | (src,dst) :: rs, acc =>
    if targets.contains src then
      withFd (FreeSys.call (PolyOp.acquire (.dupFrom src floor true)).toSys hIo)
        bad (fun fd => stableMap targets floor bad useMap rs ((fd,dst) :: acc))
    else stableMap targets floor bad useMap rs ((src,dst) :: acc)

private def spawnMapped (spec : SpawnSpec) (fds : FdMap) : Run (Ret Fd) :=
  let dst := fds.map Prod.snd
  stableMap dst (1 + dst.foldl max 2) (fun e => pure (.err e)) (fun m =>
    FreeSys.call (PolyOp.acquire (.spawnChild { spec with fdMap := m })).toSys hProc) fds []

-- Some libc process launchers fall back to a shell for executable text
-- without a shebang. Direct mode must instead surface Linux ENOEXEC.
private def recognized (path : String) : Run Bool := do
  match ← openFd path readFlags with
  | .ok fd =>
    let r ← FreeSys.call (PolyOp.observe (.stream fd 4 none)).toSys hIo
    closeFd fd
    match r with
    | .ok bytes =>
      let xs := bytes.data.toList
      return xs.take 2 == [35,33] || xs == [127,69,76,70]
    | _ => return true
  | _ => return true -- execute-only file; rely on the kernel permission check

-- A frozen spawn implementation can report a successful fork even if the
-- exec in the child fails. Check each candidate for file kind and X_OK;
-- still handle the spawn's own errno (e.g. races, missing interpreter).
private def tryProgram (allowScript : Bool) (cwd : Option String) (path : String) (spec : SpawnSpec)
    (fds : FdMap) : Run (Except Errno Fd) := do
  if path.isEmpty then return .error .ENOENT
  if hasNul path then return .error .EINVAL
  let whereAt := parentPath cwd path
  match toErr (← statPath whereAt) with
  | .error e => return .error e
  | .ok st =>
    if st.kind != .regular then return .error .EACCES
    match toErr (← accessX whereAt) with
    | .error e => return .error e
    | .ok () =>
      if !(← recognized whereAt) then
        if !allowScript then return .error (.other 8)
        let env := (bytes "FINE_INTERNAL", bytes "worker") ::
          ((spec.envOverride.getD []).filter (fun kv => kv.1 != bytes "FINE_INTERNAL"))
        let inner := { spec with
          program := bytes "/proc/self/exe"
          argv := [bytes "executable",bytes "--internal-file",bytes path] ++ spec.argv.tail
          envOverride := some env }
        return toErr (← spawnMapped inner fds)
      return toErr (← spawnMapped {spec with program := bytes path} fds)

private def searchExec (allowScript : Bool) (cwd : Option String) (spec : SpawnSpec) (fds : FdMap) :
    List String → Errno → Run (Except Errno Fd)
  | [], saved => pure (.error saved)
  | path :: ps, saved => do
    match ← tryProgram allowScript cwd path spec fds with
    | .error .EACCES => searchExec allowScript cwd spec fds ps .EACCES
    | .error .ENOENT | .error .ENOTDIR => searchExec allowScript cwd spec fds ps saved
    | x => return x

private def execArgs (allowScript : Bool) (cwd : Option String) (env : Env) (name : String)
    (args programs : List String) (fds : FdMap) : Run (Except Errno Fd) :=
  if hasNul name || args.any hasNul ||
      env.any (fun kv => hasNul kv.1 || hasNul kv.2 || kv.1.contains '=') then
    pure (.error .EINVAL)
  else
    let spec : SpawnSpec := {
      program := []
      argv := (name :: args).map bytes
      envOverride := some (env.map fun kv => (bytes kv.1, bytes kv.2))
      cwd := cwd.map bytes
    }
    match programs with
    | [path] => tryProgram allowScript cwd path spec fds
    | _ => searchExec allowScript cwd spec fds programs .ENOENT

structure ShellState where
  env : Env
  localVars : Env := []
  cwd : Option String := none
  last : Int := 0
  stopped : Bool := false

-- Only a singleton pipeline commits this shell state. A child handle,
-- when present, has exactly one owner until wait + close.
private structure Stage where
  sh : ShellState
  child : Option Fd := none
  forcedCode : Option Int := some 0

private def doneStage (sh : ShellState) (code : Int := 0) : Result Stage :=
  .ok { sh, forcedCode := some code }

-- Do not synchronously write a built-in's message to a possibly full pipe
-- before its reader has been launched. A direct printf child makes the
-- write independently runnable, even for arbitrarily small pipe capacity.
private def message (sh : ShellState) (m : FdMap) (dest : Fd) (msg : String)
    (code : Int) : Run (Result Stage) := do
  let some src := atFd m dest | return doneStage sh code
  let spec : SpawnSpec := {
    program := bytes "/proc/self/exe"
    argv := [bytes "executable", bytes "--internal-message", bytes msg]
    envOverride := some [(bytes "FINE_INTERNAL", bytes "worker")]
  }
  match toErr (← spawnMapped spec [(src,1),(src,2)]) with
  | .error e => return .error (osError e)
  | .ok fd => return .ok { sh, child := some fd, forcedCode := some code }

private def shellDiag (sh : ShellState) (m : FdMap) (msg : String) (code : Int) :=
  message sh m 2 ("sh: 1: " ++ msg ++ "\n") code

private def runExternal (sh : ShellState) (env : Env) (name : String)
    (args programs : List String) (m : FdMap) (direct : Bool) (orig : String) :
    Run (Result Stage) := do
  match ← execArgs (!direct) sh.cwd env name args programs m with
  | .ok fd => return .ok { sh, child := some fd, forcedCode := none }
  | .error e =>
    if direct then return .error (osError e ("Failed to run command '" ++ orig ++ "': "))
    if e == .ENOENT || e == .ENOTDIR then
      shellDiag sh m (name ++ ": not found") 127
    else shellDiag sh m (name ++ ": " ++ errText e) 126

private def assignVar (sh : ShellState) (kv : String × String) : ShellState :=
  if (lookupVar sh.env kv.1).isSome then { sh with env := setVar sh.env kv.1 kv.2 }
  else { sh with localVars := setVar sh.localVars kv.1 kv.2 }

private def exportVar (sh : ShellState) (key val : String) : ShellState :=
  { sh with env := setVar sh.env key val, localVars := removeVar sh.localVars key }

private def validName (name : String) : Bool := match name.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all (fun x => x.isAlphanum || x == '_')

private def exportArgs (visible : Env) : List String → ShellState → Except String ShellState
  | [], sh => .ok sh
  | arg :: args, sh =>
    let parts := arg.splitOn "="
    let key := parts.headD ""
    if !validName key then .error ("export: " ++ key ++ ": bad variable name")
    else
      let val := if parts.tail.isEmpty then
        (lookupVar (sh.localVars ++ sh.env) key <|> lookupVar visible key).getD ""
        else String.intercalate "=" parts.tail
      exportArgs visible args (exportVar sh key val)

private def unsetArgs : List String → ShellState → Except String ShellState
  | [], sh => .ok sh
  | arg :: args, sh =>
    if !validName arg then .error ("unset: " ++ arg ++ ": bad variable name")
    else unsetArgs args { sh with env := removeVar sh.env arg, localVars := removeVar sh.localVars arg }

private def shellCode (code : Int) : Int := if code < 0 then 128 - code else code

private def doExit (sh : ShellState) (m : FdMap) (args : List String) : Run (Result Stage) := do
  let quitting := { sh with stopped := true }
  let some a := args.head? | return doneStage quitting (shellCode sh.last)
  let decimal := if a.startsWith "+" then (a.drop 1).toString else a
  match decimal.toInt? with
  | some n => return doneStage quitting (n % 256)
  | none => shellDiag quitting m ("exit: Illegal number: " ++ a) 2

private def currentDir (sh : ShellState) : Run (Except Errno String) := do
  if let some p := sh.cwd then return .ok p
  match toErr (← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs) with
  | .error e => return .error e
  | .ok b => return (String.fromUTF8? b.toByteArray).elim (.error .EIO) Except.ok

private def logicalDir (absPath : String) : String :=
  let stack : List String := (absPath.splitOn "/").foldl (fun acc part =>
    if part.isEmpty || part == "." then acc
    else if part == ".." then acc.tail else part :: acc) []
  "/" ++ String.intercalate "/" stack.reverse

private def doCd (sh : ShellState) (visible : Env) (m : FdMap) (args : List String) :
    Run (Result Stage) := do
  let (physical, as) := match args with
    | "-P" :: xs => (true,xs)
    | "-L" :: xs => (false,xs)
    | _ => (false,args)
  let as := match as with | "--" :: xs => xs | _ => as
  let again := as.head? == some "-"
  let target := if again then lookupVar visible "OLDPWD" else as.head? <|> lookupVar visible "HOME"
  let some dest := target | shellDiag sh m (if again then "cd: OLDPWD not set" else "cd: HOME not set") 2
  let old ← currentDir sh
  let base := old.toOption.getD ""
  if !(dest.startsWith "/") && base.isEmpty then return .error (osError .ENOENT)
  let raw := if dest.isEmpty then base else joinPath base dest
  let dir := if physical then raw else logicalDir raw
  let bad := shellDiag sh m ("cd: can't cd to " ++ dest) 2
  let .ok st ← statPath dir | bad
  if st.kind != .directory then bad else
  let .ok () ← accessX dir | bad
  let sh' := exportVar (exportVar sh "OLDPWD" base) "PWD" dir
  let sh' := { sh' with cwd := some dir }
  if again then message sh' m 1 (dir ++ "\n") 0 else return doneStage sh'

-- Core shell utilities which are built-ins in sh keep working even with
-- PATH empty. Their actual I/O runs in executable children, not via sh.
private def utility (sh : ShellState) (visible env : Env) (m : FdMap) (name : String)
    (args : List String) (orig : String) : Run (Result Stage) :=
  let run := fun n as ps => runExternal sh env n as ps m false orig
  match name with
  | "true" => pure (doneStage sh)
  | "false" => pure (doneStage sh 1)
  | "echo" =>
    let (lf,words) := match args with | "-n" :: xs => (false,xs) | _ => (true,args)
    if args.any (·.contains '\\') || words.head?.any (·.startsWith "-") then
      run "printf" [if lf then "%b\n" else "%b", String.intercalate " " words] ["/usr/bin/printf"]
    else run name args ["/bin/echo"]
  | "printf" | "[" | "test" => run name args ["/usr/bin/" ++ name]
  | "pwd" => run name (if args.isEmpty then ["-L"] else args) ["/bin/pwd"]
  | _ => run name args (pathsFor visible name)

private def shellCmd (sh : ShellState) (cmd : Cmd) (m : FdMap) (orig : String) :
    Run (Result Stage) := do
  let env := overlay sh.env cmd.env
  let visible := overlay (sh.localVars ++ sh.env) cmd.env
  match cmd.args with
  | [] => return doneStage (cmd.env.foldl assignVar sh)
  | ":" :: _ => return doneStage sh
  | "exit" :: args => doExit sh m args
  | "cd" :: args => doCd sh visible m args
  | "export" :: args =>
    match exportArgs visible args sh with
    | .ok sh' => return doneStage sh'
    | .error msg => shellDiag { sh with stopped := true } m msg 2
  | "unset" :: args =>
    match unsetArgs args sh with
    | .ok sh' => return doneStage sh'
    | .error msg => shellDiag { sh with stopped := true } m msg 2
  | "exec" :: name :: args =>
    runExternal { sh with stopped := true } env name args (pathsFor visible name) m false orig
  | ["exec"] => return doneStage sh
  | name :: args => utility sh visible env m name args orig

private def writeRest (fd : Fd) : Bytes → Nat → Run Bool
  | [], _ => pure true
  | _::_, 0 => pure false
  | bs, n+1 => do
    let r : Ret Nat ← retryIntr (FreeSys.call (PolyOp.mutate (.stream fd bs.toByteArray none)).toSys hIo) 16
    match r with
    | .ok k => if k == 0 then return false else writeRest fd (bs.drop k) n
    | _ => return false
termination_by _ fuel => fuel

private def builtinWrite (sh : ShellState) (m : FdMap) (text : String) : Run (Result Stage) := do
  let some fd := atFd m 1 | return doneStage sh 1
  let bs := bytes text
  let ok ← writeRest fd bs bs.length
  return doneStage sh (if ok then 0 else 1)

private def fileTest (sh : ShellState) (flag path : String) : Run (Option Bool) := do
  let path := parentPath sh.cwd path
  if ["-r","-w","-x"].contains flag then
    let amode := if flag == "-r" then 4 else if flag == "-w" then 2 else 1
    match ← FreeSys.call (PolyOp.getAttr (.access none (bytes path) amode true)).toSys hFs with
    | .ok () => return some true
    | _ => return some false
  if !["-e","-d","-f","-s","-L","-h","-b","-c","-p","-S"].contains flag then return none
  let .ok st ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes path) (flag != "-L" && flag != "-h")))).toSys hFs
    | return some false
  return some (match flag with
    | "-d" => st.kind == .directory | "-f" => st.kind == .regular | "-s" => st.size > 0
    | "-L" | "-h" => st.kind == .symlink | "-p" => st.kind == .fifo
    | "-S" => st.kind == .socket | "-b" => st.kind == .block | "-c" => st.kind == .tty
    | _ => true)

private def readRecord (fd : Fd) : Nat → List Bytes → Run (Bool × String)
  | 0, rev => return (false, (String.fromUTF8? rev.reverse.flatten.toByteArray).getD "")
  | n+1, rev => do
    let r ← retryIntr (FreeSys.call (PolyOp.observe (.stream fd 4096 none)).toSys hIo) 16
    match r with
    | .ok buf =>
      if !buf.isEmpty then
        let bs := buf.data.toList
        let part := bs.takeWhile (· != 10)
        if part.length != bs.length then
          let after := bs.length - (part.length+1)
          if after != 0 then
            let _ ← FreeSys.call (PolyOp.setAttr (.seek fd (-Int.ofNat after) .cur)).toSys hIo
            pure ()
          return (true,(String.fromUTF8? ((part::rev).reverse.flatten.toByteArray)).getD "")
        return ← readRecord fd n (bs::rev)
    | _ => pure ()
    return (false,(String.fromUTF8? rev.reverse.flatten.toByteArray).getD "")

private def readVars (env : Env) (sh : ShellState) (names : List String) (line : String) : ShellState :=
  let ifs := ((lookupVar env "IFS").getD " \t\n").toList
  let rec put (s : ShellState) (keys : List String) (cs : List Char) : ShellState :=
    match keys with
    | [] => s
    | k :: rest =>
      let cs := cs.dropWhile ifs.contains
      let v := if rest.isEmpty then cs.reverse.dropWhile ifs.contains |>.reverse
               else cs.takeWhile (!ifs.contains ·)
      put (assignVar s (k,String.ofList v)) rest (cs.drop v.length)
  put sh names line.toList

private def fastBuiltin (sh : ShellState) (m : FdMap) (cmd : Cmd) : Run (Option (Result Stage)) := do
  match cmd.args with
  | "echo" :: args =>
    if args.any (·.contains "\\0") then return none
    return some (← builtinWrite sh m (Fine.Builtins.echo args))
  | "printf" :: args =>
    if let some text := Fine.Builtins.printf args then
      return some (← builtinWrite sh m text)
    return none
  | "[" :: _ | "test" :: _ =>
    let args := cmd.args.tail
    let bracket := cmd.args.head? == some "["
    if bracket && args.getLast? != some "]" then return none
    let vs := if bracket then args.dropLast else args
    let pred ← (do
      if let some b := Fine.Builtins.predicate vs then return some b
      if let [flag,path] := vs then return ← fileTest sh flag path
      return none : Run (Option Bool))
    return pred.map fun b => doneStage sh (if b then 0 else 1)
  | "read" :: vs =>
    let ks := if vs.head? == some "-r" then vs.tail else vs
    if ks.isEmpty || !ks.all validName then return none
    let some fd := atFd m 0 | return some (doneStage sh 1)
    let .ok stat ← FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys hIo | return some (doneStage sh 1)
    let (ok,data) ← readRecord fd (stat.size+1) []
    return some (doneStage (readVars (overlay (sh.localVars ++ sh.env) cmd.env) sh ks data) (if ok then 0 else 1))
  | ["pwd"] =>
    let .ok dir ← currentDir sh | return none
    return some (← builtinWrite sh m (dir ++ "\n"))
  | _ => return none

private def launch (sh : ShellState) (cmd : Cmd) (m : FdMap) (direct solo : Bool) (orig : String) :
    Run (Result Stage) :=
  withRedirs sh.cwd
    (fun fds msg e => if direct then pure (.error (osError e)) else
      shellDiag sh fds (msg ++ ": " ++ errText e) 2)
    (fun fds => do
      if !direct then
        if solo then
          if let some r ← fastBuiltin sh fds cmd then return r
        return ← shellCmd sh cmd fds orig
      else
      let env := overlay sh.env cmd.env
      let name := cmd.args.headD ""
      runExternal sh env name cmd.args.tail (pathsFor env name) fds true orig)
    cmd.redirs m

private def blockWait (fd : Fd) : Run (Ret (Option ChildReap)) :=
  retryIntr (FreeSys.call (PolyOp.observe (.childReap fd false)).toSys hProc) 32

private def signalGroup (fd : Fd) : Run Unit := do
  let _ ← FreeSys.call (PolyOp.mutate (.signalChild fd 9 true)).toSys hProc
  pure ()

private def reapClose (fd : Fd) : Run (Except Errno ChildReap) := do
  let r ← blockWait fd
  let result := match toErr r with
    | .ok (some usage) => Except.ok usage
    | .ok none => .error .ECHILD
    | .error e => .error e
  if result.isOk then closeFd fd else
    -- No successful blocking reap. Don't leave a live child behind on an
    -- abnormal return from the frozen interface.
    signalGroup fd
    let _ ← blockWait fd
    closeFd fd
  return result

private def abortAll (pending : List Stage) : Run Unit := do
  let handles := pending.filterMap Stage.child
  -- Signal every peer before waiting for any of them.
  for fd in handles do signalGroup fd
  for fd in handles do
    let _ ← reapClose fd
    pure ()

private def closeOpt : Option Fd → Run Unit
  | some fd => closeFd fd
  | none => pure ()

private structure Ports where
  readFd : Fd
  writeFd : Fd
  errFd : Fd

-- Ownership between iterations: at most the preceding pipe's read end
-- plus outstanding child handles. The three top-level ports are borrowed.
-- In particular, no parent-held pipe end survives into the wait phase.
private def startAll (sh : ShellState) (ports : Ports) (direct : Bool) (orig : String) :
    List Cmd → Option Fd → List Stage → Run (Result (List Stage))
  | [], prev, jobs => do
    closeOpt prev
    return .ok jobs
  | cmd :: rest, prev, jobs => do
    let pair : Except Errno (Option (Fd × Fd)) ←
      if rest.isEmpty then pure (.ok none) else do
        pure ((toErr (← newPipe)).map some)
    match pair with
    | .error e =>
      closeOpt prev
      abortAll jobs
      return .error (osError e)
    | .ok next =>
      let fds := [(prev.getD ports.readFd, 0),
                  ((next.map Prod.snd).getD ports.writeFd, 1), (ports.errFd, 2)]
      let started ← launch sh cmd fds direct (prev.isNone && rest.isEmpty && jobs.isEmpty) orig
      closeOpt prev
      closeOpt (next.map Prod.snd)
      match started with
      | .error msg =>
        closeOpt (next.map Prod.fst)
        abortAll jobs
        return .error msg
      | .ok j => startAll sh ports direct orig rest (next.map Prod.fst) (j :: jobs)

private def exitValue : ExitStatus → Int
  | .exited n => Int.ofNat n
  | .signaled n => -(Int.ofNat n)

private def total (a b : Sample) (code : Int) : Sample :=
  { realNs := 0, userNs := a.userNs + b.userNs, sysNs := a.sysNs + b.sysNs
    memoryBytes := max a.memoryBytes b.memoryBytes, exitCode := code }

private def stageSample (j : Stage) : Run (Result Sample) := do
  match j.child with
  | none => return .ok { realNs := 0, exitCode := j.forcedCode.getD 0 }
  | some fd =>
    match ← reapClose fd with
    | .error e => return .error (osError e)
    | .ok u => return .ok { realNs := 0, userNs := u.userNs, sysNs := u.sysNs,
                            memoryBytes := 1024 * u.maxRssKb,
                            exitCode := j.forcedCode.getD (exitValue u.status) }

-- Jobs are in reverse launch order. Only the rightmost command determines
-- pipeline status; every stage contributes CPU and peak RSS observations.
private def finishAll : List Stage → Sample → Bool → Run (Result Sample)
  | [], t, _ => pure (.ok t)
  | j :: js, t, lastStage => do
    match ← stageSample j with
    | .error e => abortAll js; return .error e
    | .ok a => finishAll js (total t a (if lastStage then a.exitCode else t.exitCode)) false

private def takeBranch (status : Int) : Guard → Bool
  | .always => true
  | .onSuccess => status == 0
  | .onFailure => status != 0

private def runParts (ports : Ports) (direct : Bool) (orig : String) :
    List Chain → ShellState → Sample → Run (Result (ShellState × Sample))
  | [], sh, t => pure (.ok (sh,t))
  | ch :: rest, sh, t => do
    if sh.stopped then return .ok (sh,t)
    if !takeBranch sh.last ch.guard then runParts ports direct orig rest sh t else
    match ← startAll sh ports direct orig ch.pipeline none [] with
    | .error msg => return .error msg
    | .ok jobs =>
      match ← finishAll jobs { realNs := 0 } true with
      | .error msg => return .error msg
      | .ok a =>
        let sh' := match jobs with | [j] => j.sh | _ => sh
        runParts ports direct orig rest { sh' with last := a.exitCode } (total t a a.exitCode)

private def sysFail {α : Type} (e : Errno) : Run (Result α) := pure (.error (osError e))

-- A producer may emit an unbounded byte stream. Keep the public interface
-- a finite FreeSys tree by giving the actual pipe to a concurrent reader
-- with bounded storage. Its rusage is never charged to the benchmark.
private def withDrainer {α : Type} (sink : Fd) (k : Fd → Run (Result α)) : Run (Result α) := do
  match toErr (← newPipe) with
  | .error e => sysFail e
  | .ok (r,w) =>
    let spec : SpawnSpec := {
      program := bytes "/proc/self/exe", argv := [bytes "executable",bytes "--internal-drain"]
      envOverride := some [(bytes "FINE_INTERNAL", bytes "worker")]
    }
    let drainer ← spawnMapped spec [(r,0),(sink,1),(sink,2)]
    closeFd r
    match toErr drainer with
    | .error e => closeFd w; sysFail e
    | .ok fd =>
      let result ← k w
      closeFd w
      let waited ← reapClose fd
      match result, waited with
      | .error msg, _ => return .error msg
      | .ok _, .error e => sysFail e
      | .ok val, .ok u => if u.status == .exited 0 then return .ok val else sysFail .EIO

private def withNullOut {α : Type} (k : Fd → Run (Result α)) : Run (Result α) :=
  withFd (openFd "/dev/null" { access := .writeOnly, cloexec := true }) sysFail k

private def withOutputs {α : Type} (output : String) (k : Fd → Fd → Run (Result α)) :
    Run (Result α) := match output with
  | "inherit" => k 1 2
  | "null" => withNullOut (fun fd => k fd fd)
  | "pipe" => withNullOut (fun sink => withDrainer sink (fun out => k out sink))
  | path => withFd (openFd path (writeFlags false)) sysFail (fun out => withNullOut (fun err => k out err))

private def clockNs : Run (Ret Nat) :=
  FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock

/-- Run a parsed command without consulting a host shell. The base input
and outputs span the entire chain; redirections and pipes are stage-local.
Elapsed time brackets every selected stage from before launch until reap. -/
def invoke (env : Fine.Script.Env) (chain : List Fine.Script.Chain)
    (input output : String) (direct : Bool) (orig : String) :
    FreeSys CoreCaps (Except String Fine.Types.Sample) :=
  withFd (openFd (if input == "null" then "/dev/null" else input) readFlags) sysFail fun infd =>
    withOutputs output fun out err => do
      match toErr (← clockNs) with
      | .error e => sysFail e
      | .ok t₀ =>
        let r ← runParts ⟨infd,out,err⟩ direct orig chain { env } { realNs := 0 }
        match r with
        | .error e => return .error e
        | .ok (_, a) =>
          match toErr (← clockNs) with
          | .error e => sysFail e
          | .ok t₁ => return .ok { a with realNs := t₁ - t₀ }

-- Fast path used for the timed executable itself. Prepare argv, environment,
-- PATH lookup and descriptor snapshots before starting the stopwatch. Read
-- wait4 counters and stop the monotonic clock before closing the child handle.
private def resolve : List String → Errno → Run (Except Errno String)
  | [], saved => pure (.error saved)
  | p :: ps, saved => do
    let r ← statPath p
    let .ok st := r | resolve ps saved
    if st.kind != .regular then resolve ps .EACCES else
    match ← accessX p with
    | .ok () => return .ok p
    | .err .EACCES => resolve ps .EACCES
    | _ => resolve ps saved

def measuredArgv (env : Env) (args : List String) (input output orig : String) :
    FreeSys CoreCaps (Except String Fine.Types.Sample) :=
  withFd (openFd (if input == "null" then "/dev/null" else input) readFlags) sysFail fun infd =>
    withOutputs output fun out err => do
      let name := args.headD ""
      let why := "Failed to run command '" ++ orig ++ "': "
      let resolved ← (do
        if name.contains '/' then
          match toErr (← statPath name) with
          | .error e => return .error e
          | .ok st =>
            if st.kind != .regular then return .error .EACCES
            match toErr (← accessX name) with
            | .error e => return .error e
            | .ok () => return .ok name
        else resolve (pathsFor env name) .ENOENT : Run (Except Errno String))
      match resolved with
      | .error e => return .error (osError e why)
      | .ok path =>
        if !(← recognized path) then return .error (osError (.other 8) why)
        let spec : SpawnSpec := {
          program := bytes path, argv := args.map bytes,
          envOverride := some (env.map fun (k,v) => (bytes k,bytes v)) }
        let base := [(infd,0),(out,1),(err,2)]
        stableMap [0,1,2] 3 sysFail (fun fds => do
          let spec := {spec with fdMap := fds}
          let .ok t₀ ← clockNs | return .error (osError .EIO)
          match toErr (← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc) with
          | .error e => return .error (osError e why)
          | .ok fd =>
            match toErr (← blockWait fd) with
            | .ok (some u) =>
              let t₁ ← clockNs
              closeFd fd
              let .ok t := t₁ | return .error (osError .EIO)
              return .ok { realNs := t - t₀, userNs := u.userNs, sysNs := u.sysNs,
                           memoryBytes := u.maxRssKb * 1024, exitCode := exitValue u.status }
            | _ =>
              signalGroup fd
              let _ ← reapClose fd
              return .error (osError .EIO)) base []

-- Evaluate a statement inside the isolated Lean command-language worker.
def statement (sh : ShellState) (orig : String) (cs : List Chain) : FreeSys CoreCaps (Except String ShellState) := do
  return (← runParts ⟨0,1,2⟩ false orig cs sh default).map Prod.fst

end Fine.Process
