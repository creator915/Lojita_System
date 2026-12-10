import Spin.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Spin.Host
open Spin.Types LojitaCtx.Posix

abbrev F := FreeSys CoreCaps
def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

def bytes (s : String) : Bytes := s.toUTF8.data.toList
def str (bs : Bytes) := (String.fromUTF8? bs.toByteArray).getD ""
def close (fd : Fd) : F Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return ()

structure EndMsg where
  code : UInt32 := 0
  out : String := ""
  err : String := ""
  deriving Inhabited

def failMsg (s : String) : EndMsg := {code := 1, err := "Error:   × " ++ s ++ "\n\n"}
def missing (p : String) : EndMsg :=
  {code := 1, err := "Error:   ⚠ \x1b[33m" ++ p ++ "\x1b[0m: No such file or directory\n\n"}
def osText (e : Errno) : String := match e with
  | .EACCES | .EPERM => "Permission denied"
  | .ENOENT => "No such file or directory"
  | .EISDIR => "Is a directory"
  | .ENOTDIR => "Not a directory"
  | .ELOOP => "Too many levels of symbolic links"
  | .EPIPE => "Broken pipe"
  | .EINVAL => "Invalid argument"
  | _ => "Input/output error"
def osDesc (e : Errno) := osText e ++ " (os error " ++ toString e.code ++ ")"
def pagerErr (e : Errno) : EndMsg :=
  {code := 1, err := "Error: less::command_spawn\n\n  × Could not run pager\n  ╰─▶ " ++ osDesc e ++ "\n\n"}
def pagerStatus : ExitStatus → EndMsg
  | .exited 0 => {}
  | s =>
    let desc := match s with
      | .exited n => "exit status: " ++ toString n
      | .signaled n => "signal: " ++ toString n
    {code := 1, err := "Error: less::non_zero_exit\n\n  × Pager exited with non-zero status: " ++ desc ++ "\n\n"}

structure SplitState where
  revWords : List String := []
  buf : List Char := []
  inWord : Bool := false
  quoteChar : Option Char := none
  esc : Bool := false
  commentMode : Bool := false
  deriving Inhabited

def splitStep (st : SplitState) (c : Char) : SplitState :=
  if st.commentMode then {st with commentMode := c != '\n'}
  else if st.esc && c == '\n' then {st with esc := false}
  else if st.esc then
    let buf := if st.quoteChar == some '"' && !(['"', '\\', '\n', '$', '\x60'].contains c)
               then c :: '\\' :: st.buf else c :: st.buf
    {st with esc := false, inWord := true, buf}
  else if c == '\\' && st.quoteChar != some '\'' then {st with esc := true}
  else match st.quoteChar with
    | some q =>
      if q == c then {st with quoteChar := none} else {st with buf := c :: st.buf}
    | none =>
      if c == '"' || c == '\'' then {st with inWord := true, quoteChar := some c}
      else if c == '#' && !st.inWord then {st with commentMode := true}
      else if c == ' ' || c == '\t' || c == '\n' then
        if st.inWord then { revWords := String.ofList st.buf.reverse :: st.revWords } else st
      else {st with inWord := true, buf := c :: st.buf}

def splitCmd (s : String) : Option (List String) :=
  let st := s.toList.foldl splitStep {}
  let st := if st.esc then {st with inWord := true, buf := '\\' :: st.buf} else st
  if st.quoteChar.isSome then none
  else some ((if st.inWord then String.ofList st.buf.reverse :: st.revWords else st.revWords).reverse)

abbrev Env := List (String × String)
inductive Source where
  | stdin
  | file (path : String)
  | command (argv : List String)
  deriving Inhabited

structure Plan where
  opts : Options
  src : Source
  pager : Option (List String) := none
  cfg : Option String := none
  searchDirs : List String := []
  tempRoot : String := "/tmp"
  deriving Inhabited

def tty (fd : Fd) : F Bool := do
  match ← FreeSys.call (PolyOp.getAttr (.isatty fd)).toSys hTty with
  | .ok x => return x
  | _ => return false

def prepare (parse : List String → ParseResult) : F (Except EndMsg Plan) := do
  let .ok av ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv | return .error (failMsg "Could not read arguments")
  let env : Env := match ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv with
    | .ok es => es.map fun (k,v) => (str k,str v)
    | _ => []
  let result := parse (av.map str)
  let .run o := result | match result with
    | .exit c out err =>
      let pagerEnv := (env.lookup "TAILSPIN_PAGER").getD ""
      return .error ⟨c, out.replace "TAILSPIN_PAGER=]" ("TAILSPIN_PAGER=" ++ pagerEnv ++ "]"), err⟩
    | _ => return .error (failMsg "Invalid arguments")
  if o.file.isSome && o.command.isSome then
    return .error (failMsg "Cannot read from both file and \x1b[35m--listen-command\x1b[0m")
  if let some p := o.file then
    let .ok st ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes p) true))).toSys hFs
      | return .error (missing p)
    if st.kind != .regular then return .error (failMsg "Path is not a file")
  let src : Source := match o.file with
    | some p => .file p
    | none => .stdin
  let mut source := src
  let mut usePager := o.file.isSome && !o.print
  if o.file.isNone && (← tty 0) then
    if let some cmd := o.command then
      let some cmdv := splitCmd cmd | return .error (failMsg "Could not parse command")
      if cmdv.isEmpty then return .error (failMsg "Could not parse command")
      source := .command cmdv
      usePager := !o.print
  let mut pager := none
  if usePager then
    if let some custom := o.pager.orElse (fun _ => env.lookup "TAILSPIN_PAGER") then
      match splitCmd custom with
      | some (prog :: a :: as) => pager := some (prog :: a :: as)
      | _ => return .error (failMsg "Could not parse custom pager command")
    else if ← tty 1 then
      pager := some (if o.follow || o.command.isSome then ["less","-R","+F","[FILE]"] else ["less","-R","[FILE]"])
  if !o.enabled.isEmpty && !o.disabled.isEmpty then
    return .error (failMsg "cannot both enable and disable highlighters")
  let cfgHome := (env.lookup "XDG_CONFIG_HOME").filter (!·.isEmpty)
  let home := (env.lookup "HOME").map (· ++ "/.config")
  let cfg := o.config.orElse fun _ => (cfgHome.orElse (fun _ => home)).map (· ++ "/tailspin/theme.toml")
  let dirs := ((env.lookup "PATH").getD "/usr/local/bin:/usr/bin:/bin").splitOn ":"
  let root := ((env.lookup "TMPDIR").filter (!·.isEmpty)).getD "/tmp"
  return .ok ⟨o,source,pager,cfg,dirs,root⟩

def trySpawn (paths : List String) (argv : List String) (fds : List (Fd × Fd))
    (last : Errno := .ENOENT) (isolated := false) : F (Ret Fd) := do
  match paths with
  | [] => return .err last
  | p :: ps =>
    let r ← FreeSys.call (PolyOp.acquire (.spawnChild {
      program := bytes p, argv := argv.map bytes, fdMap := fds, newProcessGroup := isolated
    })).toSys hProc
    match r with
    | .err .ENOENT | .err .ENOTDIR => trySpawn ps argv fds last isolated
    | .err .EACCES => trySpawn ps argv fds .EACCES isolated
    | other => return other

def spawn (dirs argv : List String) (fds : List (Fd × Fd) := []) (isolated := false) : F (Ret Fd) := do
  let p :: _ := argv | return .err .ENOENT
  if p.isEmpty then return .err .ENOENT
  let paths := if p.contains '/' then [p] else dirs.map (fun d => if d.isEmpty then p else d ++ "/" ++ p)
  -- Check candidates before execve so that a failed path lookup is not a
  -- running child that merely reports status 127.
  let rec choose : List String → Errno → F (Ret Fd)
    | [], e => pure (.err e)
    | path :: rest, e => do
      match ← FreeSys.call (PolyOp.getAttr (.access none (bytes path) 1 true)).toSys hFs with
      | .ok _ =>
        match ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes path) true))).toSys hFs with
        | .ok st => if st.kind = .regular then trySpawn [path] argv fds e isolated else choose rest .EACCES
        | _ => choose rest e
      | .err .EACCES => choose rest .EACCES
      | _ => choose rest e
  choose paths .ENOENT

def removePath (p : String) (dir : Bool := false) : F Unit := do
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none (bytes p) dir))).toSys hFs
  return ()

structure PagerTemp where
  dir : String
  file : String
  deriving Inhabited

private def uuid (raw : List UInt8) : String := Id.run do
  let alphabet := "0123456789abcdef".toList.toArray
  let mut acc := []
  for (v,i) in raw.zipIdx do
    if i == 4 || i == 6 || i == 8 || i == 10 then acc := '-' :: acc
    let n := if i == 6 then 64 + v.toNat%16 else if i == 8 then 128 + v.toNat%64 else v.toNat
    acc := alphabet[n%16]?.getD '0' :: alphabet[n/16]?.getD '0' :: acc
  return String.ofList acc.reverse

/-- Private spool directory and UUID-v4 basename. A collision never reuses
    an existing directory or file. -/
private def createTemp (root : String) : Nat → F (Ret (Fd × PagerTemp))
  | 0 => pure (.err .EEXIST)
  | n+1 => do
    let .ok seed ← FreeSys.call (PolyOp.observe (.entropy 22)).toSys hClock | return .err .EIO
    if seed.size != 22 then return .err .EIO
    let chars := "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789".toList.toArray
    let raw := seed.data.toList
    let suffix := String.ofList ((raw.take 6).map fun x => chars[x.toNat % 62]?.getD 'a')
    let dir := root ++ (if root.endsWith "/" then ".tmp" else "/.tmp") ++ suffix
    match ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none (bytes dir) 0o700))).toSys hFs with
    | .ok _ =>
      let file := dir ++ "/tailspin.temp." ++ uuid (raw.drop 6)
      match ← FreeSys.call (PolyOp.acquire (.openFile none (bytes file)
          {access := .writeOnly,create := true,excl := true,nofollow := true,cloexec := true} 0o600)).toSys hFs with
      | .ok fd => return .ok (fd,⟨dir,file⟩)
      | .err e => removePath dir true; return .err e
      | .wouldBlock b => removePath dir true; return .wouldBlock b
    | .err .EEXIST => createTemp root n
    | .err e => return .err e
    | .wouldBlock b => return .wouldBlock b

def tempFile (root : String) := createTemp root 8

end Spin.Host
