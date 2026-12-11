import Delta.Types
import Delta.Manual
import Delta.Cli
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Tty
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
namespace Delta.Runtime
open Delta.Types Delta.Manual Delta.Cli
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hNet : .netCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

def b (s : String) : Bytes := s.toUTF8.data.toList
-- Replace a malformed UTF-8 prefix, retaining surrounding non-ASCII spans.
def lossy (bs : Bytes) : String := Id.run do
  let mut s := ""
  let mut left := 0
  let mut acc := 0
  let mut lo := 128
  let mut hi := 191
  for byte in bs do
    let x := byte.toNat
    if left > 0 then
      if lo ≤ x && x ≤ hi then
        acc := acc*64 + x%64
        left := left-1
        lo := 128
        hi := 191
        if left == 0 then s := s.push (Char.ofNat acc)
        continue
      s := s.push '�'
      left := 0
    if x < 128 then s := s.push (Char.ofNat x)
    else if x < 194 || x > 244 then s := s.push '�'
    else
      left := if x < 224 then 1 else if x < 240 then 2 else 3
      acc := x % (if left == 1 then 32 else if left == 2 then 16 else 8)
      lo := if x == 224 then 160 else if x == 240 then 144 else 128
      hi := if x == 237 then 159 else if x == 244 then 143 else 191
  return if left == 0 then s else s.push '�'

def decode (bs : Bytes) : String :=
  match String.fromUTF8? bs.toByteArray with
  | some s => s
  | none => lossy bs

def decoded : Ret Bytes → String
  | .ok bs => decode bs
  | _ => ""

structure Result where
  out : String := ""
  error : String := ""
  code : UInt32 := 0
  paged : Bool := false
  hist : Option (String × String) := none

abbrev Plan := Result ⊕ (List String × (String → Result))
abbrev Prepare := Args → Options → String → Plan

def saveSearch (r : Result) :=
  PosixMachine.doneOr <| match r.hist with
  | none => .inl ()
  | some (dir,regex) => .inr <|
    (FsLib.mkdirP hFs (b dir)).bind fun _ =>
      let data := ".less-history-file:\n.search\n\"" ++ regex ++ "\n"
      (FsLib.writeFileAtomic hIo hFs (b (dir ++ "/lesshst")) (b data)).map fun _ => ()

def environment : FreeSys CoreCaps (List String × Options) := do
  let now : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock
  let clock := match now with | .ok n => toString n | _ => "0"
  let a ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let e ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let cw ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
  let ws ← FreeSys.call (PolyOp.getAttr (.ttyWinsize 1)).toSys hTty
  let args := match a with | .ok args => args.map decode | _ => []
  let env := match e with | .ok es => es.map fun kv => (decode kv.1, decode kv.2) | _ => []
  let width := match ws with | .ok x => x.cols | _ => 80
  let tty := match ws with | .ok _ => "true" | _ => "false"
  return (args, ("tty",tty) :: ("time",clock) :: ("cwd", decoded cw) :: ("width", toString width) :: env)

def acquireInput (argv : List String) : FreeSys CoreCaps (Option (Fd × Fd)) := do
  if argv.isEmpty then return some (0,0)
  let .ok (parent, child) ← FreeSys.call (PolyOp.acquire (.socketPair false false true)).toSys hNet
    | return none
  let cmd : SpawnSpec := {program := b "/usr/bin/git", argv := argv.map b, fdMap := [(0,0), (child,1), (child,2)], newProcessGroup := true}
  let res ← FreeSys.call (PolyOp.acquire (.spawnChild cmd)).toSys hProc
  let _ ← FreeSys.call (PolyOp.release (.fd child)).toSys hIo
  match res with
  | .ok handle => return some (parent,handle)
  | _ =>
    let _ ← FreeSys.call (PolyOp.release (.fd parent)).toSys hIo
    return none

def closeInput (fd handle : Fd) : FreeSys CoreCaps UInt32 := do
  if fd == 0 then return 0
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  let status ← FreeSys.call (PolyOp.observe (.childReap handle false)).toSys hProc
  let _ ← FreeSys.call (PolyOp.release (.fd handle)).toSys hIo
  match status with
  | .ok (some { status := .exited n, .. }) => return UInt32.ofNat n
  | _ => return 1

-- Pipe the terminal view directly to less. Keep the same foreground process
-- group, and turn off external commands and file-open hooks in the pager.
def openPager (enabled : Bool) : FreeSys CoreCaps (Fd × Fd) := do
  if !enabled then return (1,0)
  let .ok (parent,child) ← FreeSys.call (PolyOp.acquire (.socketPair false false true)).toSys hNet
    | return (1,0)
  let vars ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let env := match vars with
    | .ok es => es.filter fun (k,_) => ["TERM","LANG","LC_ALL","LC_CTYPE","COLORTERM"].any (fun x => b x == k)
    | _ => []
  let cmd : SpawnSpec := {program := b "/usr/bin/less", argv := [b "less", b "-RF"], envOverride := some ((b "LESSSECURE",b "1") :: (b "LESSANSIENDCHARS",b "mK") :: env), fdMap := [(child,0),(1,1),(2,2)], newProcessGroup := false}
  let res ← FreeSys.call (PolyOp.acquire (.spawnChild cmd)).toSys hProc
  let _ ← FreeSys.call (PolyOp.release (.fd child)).toSys hIo
  match res with
  | .ok handle => return (parent,handle)
  | _ =>
    let _ ← FreeSys.call (PolyOp.release (.fd parent)).toSys hIo
    return (1,0)

def output (r : Result) :=
  (saveSearch r).bind fun _ =>
  (writeAll hIo {fd := 2, remaining := b r.error}).bind fun _ =>
  (PosixMachine.ofFree (openPager r.paged)).bind fun (fd,handle) =>
    (writeAll hIo {fd, remaining := b r.out}).bind fun _ =>
      (PosixMachine.ofFree (closeInput (if handle == 0 then 0 else fd) handle)).map fun _ => r.code

def reflow (width : Nat) (s : String) : List String := Id.run do
  let indent := spaces 10
  let mut result := #[]
  let mut paragraph := ""
  for l in lines s do
    if l.startsWith indent then
      for w in words l do
        if paragraph == "" then paragraph := indent ++ w
        else if paragraph.length + 1 + w.length ≤ width then paragraph := paragraph ++ " " ++ w
        else
          result := result.push paragraph
          paragraph := indent ++ w
    else
      if paragraph != "" then result := result.push paragraph
      result := result.push l
      paragraph := ""
  if paragraph != "" then result := result.push paragraph
  return result.toList

def terminalHelp (s : String) (width : Nat) (long : Bool) : String :=
  let hdr := fun name => esc ++ "1m" ++ ansi "4" name
  let ls := (if long then reflow (width-2) s else lines s).map fun l =>
    if l == "Options:" || l == "Arguments:" then hdr l
    else if l.startsWith "Usage: delta " then hdr "Usage:" ++ " " ++ bold "delta" ++ drop l 12
    else if l.startsWith "      --" || l.startsWith "  -" then
      let flag := ((words l).headD "").replace "," ""
      let l := l.replace flag (bold flag)
      if flag.startsWith "--" then l else
        let name := ((words l)[1]?).getD ""
        if name.startsWith "--" then l.replace name (bold name) else l
    else l
  String.intercalate "\n" ls ++ "\n"

def runPlan (plan : Plan) :=
  PosixMachine.doneOr <| match plan with
  | .inl res => .inl res
  | .inr (argv,render) => .inr <|
    (PosixMachine.ofFree (acquireInput argv)).bind fun
    | none => PosixMachine.doneOr (.inl ({code := 1, error := "git diff: process failed\n"} : Result))
    | some (fd,handle) => PosixMachine.doneOr <| .inr <|
      (readAll hIo {fd}).bind fun (content,_) =>
        (PosixMachine.ofFree (closeInput fd handle)).map fun status =>
          let s := decoded content
          if !argv.isEmpty && (status > 1 || s.startsWith "error:" || s.startsWith "fatal:") then
            let msg := if status <= 1 then "" else "\"git diff\" process failed with exit status " ++ toString status ++ ". Command was: " ++ String.intercalate " " argv ++ "\n"
            {code := status, error := "git diff: " ++ (lines s).headD "" ++ "\n" ++ msg}
          else {render s with code := status}

def run (prepare : Prepare) :=
  ((PosixMachine.ofFree environment).bind fun (args,env) =>
    let parsed := parse args
    let opts := (parsed.toOption.getD {}).opts
    let skip := (lookup opts "no-gitconfig").isSome
    let global := (lookup env "GIT_CONFIG_GLOBAL").getD (((lookup env "HOME").getD "") ++ "/.gitconfig")
    let cfgPath := if skip then "" else (lookup opts "config").getD global
    let localPath := if skip || (lookup opts "config").isSome then "" else ".git/config"
    (FsLib.readFileAll hIo hFs (b cfgPath)).bind fun cfg =>
    (FsLib.readFileAll hIo hFs (b localPath)).bind fun lc =>
      runPlan (match parsed with
        | .error msg => .inl {error := msg, code := 2}
        | .ok a =>
          if let some k := lookup a.opts "help" then
            let tty := lookup env "tty" == some "true"
            let s := if k == "long" then longHelp else shortHelp
            .inl {out := if tty then terminalHelp s (((lookup env "width").getD "").toNat?.getD 80) (k == "long") else s, paged := tty}
          else if (lookup a.opts "version").isSome then .inl {out := "delta 0.18.2\n"}
          else prepare a env (decoded cfg ++ "\n" ++ decoded lc))).bind output
end Delta.Runtime
