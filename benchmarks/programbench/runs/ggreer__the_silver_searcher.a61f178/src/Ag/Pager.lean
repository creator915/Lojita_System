import Ag.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
namespace Ag.Pager
open LojitaCtx.Posix LojitaCtx.Io Ag.Types

-- A word scanner only: quotes group characters, but nothing is expanded.
private def words? (s : String) : Option (List String) := Id.run do
  let mut rev : List String := []
  let mut word := ""
  let mut active := false
  let mut quote : Option Char := none
  let mut escaped := false
  for c in s.toList do
    if (c.toNat < 32 && c != '\t') || c.toNat == 127 then return none
    if escaped then
      word := word.push c
      escaped := false
    else if c == '\\' && quote != some '\'' then
      escaped := true
      active := true
    else if let some q := quote then
      if c == q then quote := none else word := word.push c
    else if c == '\'' || c == '"' then
      quote := some c
      active := true
    else if c == ' ' || c == '\t' then
      if active then rev := word :: rev
      active := false
      word := ""
    else
      active := true
      word := word.push c
  if escaped || quote.isSome then return none
  return some ((if active then word :: rev else rev).reverse)

private inductive Tool where
  | less | more | cat
  deriving BEq

private def Tool.name : Tool → String
  | .less => "less"
  | .more => "more"
  | .cat => "cat"

private inductive Location where
  | byName | usrBin | bin
  deriving BEq

private def tool? (s : String) : Option (Tool × Location) :=
  ([.less, .more, .cat] : List Tool).findSome? fun p =>
    if s == p.name then some (p, .byName)
    else if s == "/bin/" ++ p.name then some (p, .bin)
    else if s == "/usr/bin/" ++ p.name then some (p, .usrBin)
    else none

-- Allow presentation options, not filenames, command strings, key files,
-- log files, preprocessors, or pager startup actions.
private def shortFlags : Tool → String
  | .cat => "AbEenstTuv"
  | .more => "deflpcsu"
  | .less => "cCdeEfFgGiIJKLmMnNqQrRsSuUwWX"

private def longFlags : Tool → List String
  | .cat => ["--show-all", "--number-nonblank", "--show-ends", "--number",
             "--squeeze-blank", "--show-tabs", "--show-nonprinting"]
  | .more => ["--silent", "--logical", "--no-pause", "--print-over",
              "--clean-print", "--squeeze", "--plain", "--exit-on-eof"]
  | .less => ["--quit-at-eof", "--QUIT-AT-EOF", "--quit-if-one-screen", "--no-init",
              "--chop-long-lines", "--raw-control-chars", "--RAW-CONTROL-CHARS",
              "--line-numbers", "--LINE-NUMBERS", "--long-prompt", "--LONG-PROMPT",
              "--quiet", "--QUIET", "--squeeze-blank-lines", "--ignore-case",
              "--IGNORE-CASE", "--quit-on-intr", "--no-lessopen", "--status-column"]

private def digits (s : String) : Bool :=
  !s.isEmpty && s.length ≤ 6 && s.toList.all Char.isDigit

private def simplePrompt (s : String) : Bool :=
  !s.isEmpty && s.length ≤ 128 &&
    s.toList.all (fun c => c.isAlphanum || " .,_:?".toList.contains c)

-- Bind parameter values to their options: never leave a value as a potential
-- file operand for the child.
private def parameter? (p : Tool) (f v : String) : Option String :=
  match p with
  | .cat => none
  | .more => if (f == "-n" || f == "--lines") && digits v then some ("-n" ++ v) else none
  | .less =>
    if (f == "-P" || f == "--prompt") && simplePrompt v then some ("-P" ++ v)
    else if !digits v then none
    else if f == "-x" || f == "--tabs" then some ("-x" ++ v)
    else if f == "-z" || f == "--window" then some ("-z" ++ v)
    else if f == "-j" || f == "--jump-target" then some ("-j" ++ v)
    else none

private def oneFlag? (p : Tool) (a : String) : Option String :=
  if (longFlags p).contains a then some a
  else match a.toList with
    | '-' :: c :: rest =>
      if (c :: rest).all (shortFlags p).toList.contains then some a
      else if p == .more && digits (String.ofList (c :: rest)) then some a
      else if c == '-' then
        match a.splitOn "=" with
        | [f, v] => parameter? p f v
        | _ => none
      else parameter? p (String.ofList ['-', c]) (String.ofList rest)
    | _ => none

private def safeArgs (p : Tool) : List String → Option (List String)
  | [] => some []
  | a :: rest =>
    if a == "--" then
      if rest == [] || rest == ["-"] then some (a :: rest) else none
    else if a == "-" then
      if rest.isEmpty then some [a] else none
    else if let some f := oneFlag? p a then
      (f :: ·) <$> safeArgs p rest
    else match rest with
      | [] => none
      | v :: tail => do
        let f ← parameter? p a v
        return f :: (← safeArgs p tail)

private structure Invocation where
  tool : Tool
  location : Location
  args : List String

private inductive RequestPager where
  | found (inv : Invocation)
  | missing (name : String)

private inductive Plan where
  | plain
  | start (req : RequestPager)
  | invalid

private def simpleName (name : String) : Bool :=
  !name.isEmpty && name.toList.all (fun c => c.isAlphanum || "-._".toList.contains c)

private def plan (s : String) : Plan :=
  match words? s with
  | none => .invalid
  | some [] => .plain
  | some (name :: args) =>
    match tool? name with
    | none => if simpleName name then .start (.missing name) else .invalid
    | some (p, loc) =>
      match safeArgs p args with
      | some argv => .start (.found ⟨p, loc, argv⟩)
      | none => .invalid

private abbrev Job := FreeSys CoreCaps

private def hProc : .procCap ∈ CoreCaps :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

private def closeFd (fd : Fd) : Job Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return ()

private def highCopy (fd : Fd) : Job (Ret Fd) :=
  FreeSys.call (PolyOp.acquire (.dupFrom fd 3 true)).toSys hIo

private def copyToStdout (fd : Fd) : Job (Ret Fd) :=
  FreeSys.call (PolyOp.acquire (.dupExact fd 1)).toSys hIo

private def checkPath (path : String) : Job (Ret Bytes) := do
  let p := bs path
  let r ← FreeSys.call (PolyOp.getAttr (.access none p 1 true)).toSys hFs
  return r.map (fun _ => p)

private def resolve (inv : Invocation) : Job (Ret Bytes) := do
  let bin := "/bin/" ++ inv.tool.name
  let usr := "/usr/bin/" ++ inv.tool.name
  match inv.location with
  | .bin => checkPath bin
  | .usrBin => checkPath usr
  | .byName =>
    match ← checkPath usr with
    | .err .ENOENT | .err .ENOTDIR => checkPath bin
    | r => return r

-- Retain terminal type, not executable-search, loader, pager option, lesskey,
-- editor, or preprocessor settings from the calling environment.
private def terminalName (s : String) : Bool :=
  s.length ≤ 80 && (s.toList.head?.map Char.isAlphanum).getD false &&
    s.toList.all (fun c => c.isAlphanum || "-._+".toList.contains c)

private def pagerEnv : Job (List (Bytes × Bytes)) := do
  let env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let term := match env with
    | .ok es => ((es.find? (fun kv => kv.1 == bs "TERM")).map (fun kv => str kv.2)).getD ""
    | _ => ""
  let pairs : List (String × String) :=
    [("TERM", if terminalName term then term else "dumb"), ("LC_ALL", "C.UTF-8"),
     ("LESSSECURE", "1"), ("MORESECURE", "1"), ("PAGERSECURE", "1"),
     ("LESSHISTFILE", "-"), ("HOME", "/dev/null"), ("PATH", "/dev/null"),
     ("SHELL", "/dev/null"), ("VISUAL", "/dev/null"), ("EDITOR", "/dev/null")]
  return pairs.map (fun (k, v) => (bs k, bs v))

private inductive Verdict where
  | code (rc : UInt32)
  | error (msg : String)

private inductive Phase (S : Type) where
  | direct (s : S)
  | setup (req : RequestPager)
  | active (saved : Fd) (child : Option Fd) (broken : Bool) (s : S)
  | restore (saved : Fd) (child : Option Fd) (result : Verdict)
  | reap (child : Fd) (result : Verdict)
  | report (w : WriteProgress) (after : Phase S)
  | exitCode (rc : UInt32)

private def diagnostic {S} (msg : String) (after : Phase S) : Phase S :=
  .report (.ready { fd := 2, remaining := bs msg }) after

private def finish {S} : Verdict → Phase S
  | .code rc => .exitCode rc
  | .error msg => diagnostic ("ag: " ++ msg ++ "\n") (.exitCode 2)

-- All explicit child mappings go from CLOEXEC scratch descriptors above
-- stdio to 0, 1, 2. Do not accidentally give a previously closed stderr a
-- pipe end. The original low slots stay reserved until after the spawn.
private def spawnReading (spec : SpawnSpec) (rd wr saved : Fd) : Job (Ret Fd) := do
  let .ok input ← (if rd < 3 then highCopy rd else pure (.ok rd))
    | return .err .EIO
  let hasErr := rd != 2 && wr != 2
  let errCopy ← if hasErr then highCopy 2 else pure (.ok 2)
  let child ← match errCopy with
    | .ok e => do
      let maps := [(input, 0), (saved, 1)] ++ (if hasErr then [(e, 2)] else [])
      let r ← FreeSys.call (PolyOp.acquire (.spawnChild {spec with fdMap := maps})).toSys hProc
      if hasErr then closeFd e
      pure r
    | .err e => pure (.err e)
    | .wouldBlock w => pure (.wouldBlock w)
  if input != rd then closeFd input
  return child

-- Acquire stdout and the pipe before launching the child. After the dup2,
-- *every* path passes through restore, including an exec/setup failure.
private def attach {S} (init : S) (name : String) (spec : Option SpawnSpec) : Job (Phase S) := do
  let .ok saved ← highCopy 1
    | return finish (.error "cannot save stdout for pager")
  let .ok (rd, wr) ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo
    | closeFd saved
      return finish (.error "cannot create pager pipe")
  let .ok _ ← copyToStdout wr
    | closeFd wr
      closeFd rd
      closeFd saved
      return finish (.error "cannot redirect stdout to pager")
  let launched ← match spec with
    | none => pure (.err .ENOENT)
    | some sp => spawnReading sp rd wr saved
  closeFd wr
  closeFd rd
  match launched with
  | .ok child => return .active saved (some child) false init
  | .err .ENOENT =>
    return diagnostic ("sh: 1: " ++ name ++ ": not found\n") (.active saved none false init)
  | _ => return .restore saved none (.error "cannot start pager")

private def prepare {S} (s : S) : RequestPager → Job (Phase S)
  | .missing name => attach s name none
  | .found inv => do
    let name := match inv.location with
      | .byName => inv.tool.name
      | .bin => "/bin/" ++ inv.tool.name
      | .usrBin => "/usr/bin/" ++ inv.tool.name
    match ← resolve inv with
    | .ok program =>
      let env ← pagerEnv
      let spec : SpawnSpec := {
        program := program
        argv := (inv.tool.name :: inv.args).map bs
        envOverride := some env
        newProcessGroup := false
      }
      attach s name (some spec)
    | .err .ENOENT | .err .ENOTDIR => attach s name none
    | _ => return finish (.error ("cannot execute pager " ++ name))

-- Run the producer normally, remembering EPIPE even for an action that
-- ignores writeAll's return value. For a known absent reader, deliver that
-- reply in memory instead of raising a process-wide signal. Never suppress
-- writes to stderr, and do not count zero-byte writes as output.
private def watch {A} (absent broken : Bool) : Job A → Job (Bool × A)
  | .pure a => pure (broken, a)
  | .step (.write fd data) h k =>
    if absent && fd == 1 then
      if data.size == 0 then watch absent broken (k (.ok (0 : Nat)))
      else watch absent true (k (.err .EPIPE))
    else
      .step (.write fd data) h fun r =>
        let lost := match r with
          | .err .EPIPE => fd == 1 && data.size != 0
          | _ => false
        watch absent (broken || lost) (k r)
  | .step op h k => .step op h fun r => watch absent broken (k r)

private def afterRestore {S} (child : Option Fd) (v : Verdict) : Phase S :=
  match child with
  | none => finish v
  | some c => .reap c v

private def childVerdict (v : Verdict) (st : ExitStatus) : Verdict :=
  match v with
  | .code 0 => match st with
    | .exited c => .code (UInt32.ofNat c)
    | .signaled sig => .code (UInt32.ofNat (128 + sig))
  | other => other

private def advance {S} (action : PosixMachine CoreCaps S UInt32) :
    Phase S → Job (Phase S ⊕ UInt32)
  | .direct s => do
    match ← action.step s with
    | .inl t => return .inl (.direct t)
    | .inr n => return .inr n
  | .setup req => do return .inl (← prepare action.init req)
  | .active saved child broken s => do
    let (lost, r) ← watch child.isNone broken (action.step s)
    match r with
    | .inl t => return .inl (.active saved child lost t)
    | .inr n => return .inl (.restore saved child (.code (if lost then 141 else n)))
  | .restore saved child v => do
    match ← copyToStdout saved with
    | .ok _ =>
      closeFd saved
      return .inl (afterRestore child v)
    | .err .EINTR | .err (.other 16) | .wouldBlock _ =>
      return .inl (.restore saved child v)
    | _ =>
      -- If stdout cannot be restored, still drop the writer before waiting.
      closeFd 1
      closeFd saved
      return .inl (afterRestore child (.error "cannot restore stdout after pager"))
  | .reap c v => do
    match ← FreeSys.call (PolyOp.observe (.childReap c false)).toSys hProc with
    | .ok (some info) =>
      closeFd c
      return .inl (finish (childVerdict v info.status))
    | .err .EINTR => return .inl (.reap c v)
    | .wouldBlock _ | .ok none | .err .EAGAIN =>
      let _ ← FreeSys.call (PolyOp.await (.poll [{ fd := c, events := 1 }] none false)).toSys hIo
      return .inl (.reap c v)
    | _ =>
      closeFd c
      return .inl (finish (.error "cannot reap pager"))
  | .report w next =>
    match writeStep hIo w with
    | .ask op h k => .step op h fun r => pure (.inl (.report (k r) next))
    | .done (.wouldBlock _, buf) | .done (.err .EAGAIN, buf) => do
      let r ← FreeSys.call (PolyOp.await (.poll [{ fd := 2, events := 4 }] none false)).toSys hIo
      match r with
      | .err .EINTR | .ok _ | .wouldBlock _ => return .inl (.report (.ready buf) next)
      | _ => return .inl next
    | .done _ => pure (.inl next)
  | .exitCode n => pure (.inr n)

/-- State is private to the wrapper; the producer keeps its own state type. -/
def State (S : Type) : Type := Phase S

/-- Use only the explicitly supplied pager command. An empty command has
    exactly the producer's calls and exit status, without any pager setup. -/
def run {S : Type} (command : String) (action : PosixMachine CoreCaps S UInt32) :
    PosixMachine CoreCaps (State S) UInt32 :=
  ⟨match plan command with
   | .plain => .direct action.init
   | .invalid => finish (.error "unsupported pager command or arguments")
   | .start req => .setup req,
   advance action⟩

end Ag.Pager

