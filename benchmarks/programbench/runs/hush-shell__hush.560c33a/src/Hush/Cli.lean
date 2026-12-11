import Hush.Raw
import LojitaCtx.Posix.Errno
import Hush.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace Hush.Cli
open LojitaCtx.Posix LojitaCtx.Io

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hEnv : .envCap ∈ CoreCaps := by decide
def hFs : .fsPathCap ∈ CoreCaps := by decide
def bytes := Hush.Raw.encode
def asString := Hush.Raw.decode

private def writeLoop (fd : Fd) : Nat → Bytes → FreeSys CoreCaps Unit
  | 0, _ | _, [] => pure ()
  | n+1, bs@(_ :: _) => do
    let r : Ret Nat ← FreeSys.call (PolyOp.mutate (.stream fd bs.toByteArray none)).toSys hIo
    match r with
    | .ok k => if k > 0 then writeLoop fd n (bs.drop k) else pure ()
    | .err .EINTR => writeLoop fd n bs
    | _ => pure ()

def directWrite (fd : Fd) (s : String) : FreeSys CoreCaps Unit :=
  let bs := bytes s
  writeLoop fd (bs.length + 32) bs

def help := "Hush 0.1.4\ngahag <gabriel.s.b@live.com>\nHush is a unix shell scripting language based on the Lua programming language\n\nUSAGE:\n    executable [FLAGS] [arguments]...\n\nFLAGS:\n        --ast        Print the AST\n        --check      Perform only static analysis instead of executing.\n    -h, --help       Prints help information\n        --lex        Print the lexemes\n        --program    Print the PROGAM\n    -V, --version    Prints version information\n\nARGS:\n    <arguments>...    Script and/or arguments\n"

def flags := ["ast", "check", "lex", "program"]
def allFlags := ["ast","check","help","lex","program","version"]

def similarity (x y : String) : Nat := Id.run do
  let xs := x.toList
  let ys := y.toList
  let d := (max xs.length ys.length) / 2 - 1
  let mut matched : List (Nat × Nat) := []
  for (a,i) in xs.zipIdx do
    if let some (_,j) := ys.zipIdx.find? fun (c,j) => c == a && j ≤ i+d && i ≤ j+d && !matched.any (fun z => z.2 == j) then
      matched := matched ++ [(i,j)]
  let m := matched.length
  if m == 0 then return 0
  let sa := matched.map fun z => xs[z.1]!
  let sb := (matched.map Prod.snd).mergeSort (· ≤ ·) |>.map fun j => ys[j]!
  let diff := ((sa.zip sb).filter fun (a,b) => a != b).length
  let score := (10000*m/xs.length + 10000*m/ys.length + 10000-5000*diff/m)/3
  let k := min 4 (((xs.zip ys).takeWhile fun (a,b) => a == b).length)
  return score + k*(10000-score)/10

def suggest (arg : String) := (allFlags.foldl (fun (acc : String × Nat) flag =>
  let s := similarity arg flag
  if s > acc.2 then (flag,s) else acc) ("",8000)).1

structure Config where
  enabled : List String := []
  args : List String := []
  deriving Inhabited

inductive Choice where
  | run (c : Config) | print (out err : String) (code : UInt32)
  deriving Inhabited

def usage (fs : List String) : String :=
  if fs.isEmpty then "[FLAGS] [arguments]..."
  else String.intercalate " " ((allFlags.filter fs.contains).map ("--" ++ ·))

def errMsg (msg : String) (fs : List String) : Choice :=
  .print "" ("error: " ++ msg ++ "\n\nUSAGE:\n    executable " ++ usage fs ++ "\n\nFor more information try --help\n") 1

def unknown (arg : String) (fs : List String) (hint := "") : Choice :=
  let msg := "Found argument '" ++ arg ++ "' which wasn't expected, or isn't valid in this context"
  if hint.isEmpty then errMsg msg fs
  else errMsg (msg ++ "\n\tDid you mean \x1b[32m--\x1b[0m\x1b[32m" ++ hint ++ "\x1b[0m?") (hint :: fs)

def parseArgs (fs : List String) : List String → Choice
  | [] => .run ⟨fs,[]⟩
  | a::as =>
    if a == "--" then .run ⟨fs,as⟩
    else if a.startsWith "--" then
      let name := (((a.drop 2).toString.splitOn "=").headD "")
      if name == "help" then .print help "" 0
      else if name == "version" then .print "Hush 0.1.4\n" "" 0
      else if fs.contains name then errMsg ("The argument '--" ++ name ++ "' was provided more than once, but cannot be used multiple times") fs
      else if flags.contains name then parseArgs (name::fs) as
      else unknown ("--" ++ name) fs (suggest name)
    else if a.startsWith "-" && a != "-" then
      match a.toList[1]? with
      | some 'h' => .print help "" 0
      | some 'V' => .print "Hush 0.1.4\n" "" 0
      | some c => unknown ("-" ++ String.singleton c) fs
      | _ => .run ⟨fs,a::as⟩
    else .run ⟨fs,a::as⟩

inductive Phase (S : Type) where
  | start
  | reading (fd : Fd) (file : String) (cfg : Config) (progress : ReadProgress)
  | running (step : S → FreeSys CoreCaps (S ⊕ UInt32)) (state : S)

def openInput (cfg : Config) : FreeSys CoreCaps (Fd × String × Config) := do
  if let a :: as := cfg.args then
    if a == "-" then return (0, "<stdin>", {cfg with args := as})
    if let .ok st ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes a) true))).toSys hFs then
      if st.kind == .regular then
        if let .ok fd ← FreeSys.call (PolyOp.acquire (.openFile none (bytes a) {cloexec := true} 0)).toSys hFs then
          return (fd, a, {cfg with args := as})
  return (0,"<stdin>",cfg)

def appWith {S : Type} (run : Config → String → Bytes → PosixMachine CoreCaps S UInt32) :
    PosixMachine CoreCaps (Phase S) UInt32 := ⟨.start, fun
  | .start => do
    let r ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
    let args := match r with | .ok xs => xs.map asString | _ => []
    match parseArgs [] args with
    | .print out err code =>
      directWrite 1 out
      directWrite 2 err
      return .inr code
    | .run c =>
      let (fd,file,cfg) ← openInput c
      return .inl (.reading fd file cfg (.ready {fd}))
  | .reading fd file cfg pr => do
    match ← (readAll hIo {fd}).step pr with
    | .inl nxt => return .inl (.reading fd file cfg nxt)
    | .inr (result,_) =>
      unless fd == 0 do
        let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
        pure ()
      let xs := match result with | .ok bs => bs | _ => []
      let program := run cfg file xs
      return .inl (.running program.step program.init)
  | .running next s => do
    match ← next s with
    | .inl s' => return .inl (.running next s')
    | .inr rc => return .inr rc⟩

end Hush.Cli
