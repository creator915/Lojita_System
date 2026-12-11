import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Syscall
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Rg.Types
namespace Rg.Runtime
open Rg.Types LojitaCtx.Posix LojitaCtx.Io

abbrev Machine (S A : Type) := PosixMachine CoreCaps S A

def cacheBind {S T A B : Type} (m : Machine S A) (k : A → Machine T B) :
    Machine (S ⊕ (Machine T B × T)) B :=
  ⟨.inl m.init, fun
    | .inl s => m.step s >>= fun
      | .inl n => pure (.inl (.inl n))
      | .inr a => let cont := k a; pure (.inl (.inr (cont,cont.init)))
    | .inr (cont,t) => cont.step t >>= fun
      | .inl n => pure (.inl (.inr (cont,n)))
      | .inr b' => pure (.inr b')⟩

def ready {A : Type} (a : A) : Machine Unit A := PosixMachine.ofFree (.pure a)

def doneOr {S A : Type} (p : A ⊕ Machine S A) : Machine (Option S) A :=
  match p with
  | .inl a => ⟨none, fun _ => pure (.inr a)⟩
  | .inr m => ⟨some m.init, fun s => (m.step (s.getD m.init)) >>= fun
      | .inl n => pure (.inl (some n)) | .inr a => pure (.inr a)⟩

def branch {S T A : Type} (p : Machine S A ⊕ Machine T A) : Machine (S ⊕ T) A :=
  match p with
  | .inl m => ⟨.inl m.init, fun s =>
      (m.step (match s with | .inl x => x | _ => m.init)) >>= fun
        | .inl n => pure (.inl (.inl n)) | .inr a => pure (.inr a)⟩
  | .inr m => ⟨.inr m.init, fun s =>
      (m.step (match s with | .inr x => x | _ => m.init)) >>= fun
        | .inl n => pure (.inl (.inr n)) | .inr a => pure (.inr a)⟩

def repeatM {S X A : Type} (x : X) (body : X → Machine S (X ⊕ A)) : Machine (X × S) A :=
  ⟨(x,(body x).init), fun (i,s) => (body i).step s >>= fun
    | .inl n => pure (.inl (i,n))
    | .inr (.inl j) => pure (.inl (j,(body j).init))
    | .inr (.inr a) => pure (.inr a)⟩

def ticks : FreeSys CoreCaps Nat := do
  match ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock with
  | .ok n => return n
  | _ => return 0

structure Context where
  args : List String
  env : List (String × String)
  stdinReadable : Bool
  tty : Bool
  cwd : String := "."
  cpuCount : Nat := 1
  stdinKind : String := "other"
  startTime : Nat
  deriving Inhabited

def Context.var (ctx : Context) (key : String) : String :=
  ((ctx.env.find? (fun p => p.1 == key)).map Prod.snd).getD ""

def getContext : FreeSys CoreCaps Context := do
  let startTime ← ticks
  let args ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let tty ← FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys hTty
  let stat ← FreeSys.call (PolyOp.getAttr (.stat (.fd 0))).toSys hIo
  let dir ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
  let info ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv
  return {
    cwd := match dir with | .ok d => str d | _ => "."
    cpuCount := match info with | .ok i => i.cpuCount | _ => 1
    stdinKind := match stat with
      | .ok s => match s.kind with | .regular => "file" | .fifo => "fifo" | .socket => "socket" | _ => "other"
      | _ => "other"
    args := match args with | .ok xs => xs.map str | _ => []
    env := match env with | .ok xs => xs.map (fun (k,v) => (str k, str v)) | _ => []
    tty := match tty with | .ok t => t | _ => false
    stdinReadable := match stat with
      | .ok s => match s.kind with | .regular | .fifo | .socket => true | _ => false
      | _ => false
    startTime }

def readInput (s : String) :=
  if s == "-" then branch <| .inl <| (readAll hIo {fd := 0}).map Prod.fst
  else branch <| .inr <| FsLib.readFileAll hIo hFs (b s)

def putBytes (fd : Fd) (bs : Bytes) :=
  (writeAll hIo {fd := fd, remaining := bs}).map Prod.fst

structure Reply where
  stdout : Bytes := []
  stderr : Bytes := []
  code : UInt32 := 0
  deriving Inhabited
def errorReply (s : String) : Reply := {stderr := b s, code := 2}
def flush (r : Reply) :=
  (putBytes 2 r.stderr).andThen <| (putBytes 1 r.stdout).map fun
    | .ok _ | .err .EPIPE => r.code
    | _ => 2

def configArgs (s : String) : List String :=
  ((s.splitOn "\n").map (fun x => x.trimAscii.toString)).filter (fun x => !x.isEmpty && !x.startsWith "#")

def config (ctx : Context) (skip silent : Bool) :=
  let p := ctx.var "RIPGREP_CONFIG_PATH"
  if skip || p.isEmpty then doneOr (.inl (ctx.args, ""))
  else doneOr <| .inr <| (FsLib.readFileAll hIo hFs (b p)).map fun
    | .ok bs => (configArgs (str bs) ++ ctx.args, "")
    | .err e => (ctx.args, if silent then "" else
        "rg: failed to read the file specified in RIPGREP_CONFIG_PATH: " ++ p ++ ": " ++ errText e ++ "\n")
    | _ => (ctx.args, "")

def recordLines {α : Type} [BEq α] (eol : α) (xs : List α) : List (List α) :=
  match (xs.splitOn eol).reverse with
  | [] :: rest => rest.reverse
  | other => other.reverse

def upperHex (n : Nat) : Char := if n < 10 then Char.ofNat (48+n) else Char.ofNat (55+n)
def quoteByte (x : UInt8) := String.ofList ['\\','x',upperHex (x.toNat / 16), upperHex (x.toNat % 16)]
def readBad (line : Bytes) : Nat × String := Id.run do
  let mut offset := 0
  let mut valid := true
  let mut display := ""
  for x in line do
    if x >= 128 then
      valid := false
      display := display ++ quoteByte x
    else
      display := display.push (Char.ofNat x.toNat)
      if valid then offset := offset + 1
  return (offset,display)

def filePatterns (name : String) (bs : Bytes) : Except String (List String) := do
  let mut pats := []
  let mut n := 1
  for raw in recordLines 10 bs do
    let line := if raw.getLast? == some 13 then raw.dropLast else raw
    let some pat := String.fromUTF8? line.toByteArray | do
      let (off,disp) := readBad line
      throw ("rg: " ++ name ++ ":" ++ toString n ++ ": found invalid UTF-8 in pattern at byte offset "
        ++ toString off ++ ": " ++ disp ++ " (disable Unicode mode and use hex escape sequences to match arbitrary bytes in a pattern, e.g., '(?-u)\\xFF')\n")
    pats := pat :: pats
    n := n+1
  return pats.reverse

abbrev Src := String × String
abbrev PatSt := List Src × List String

def loadPats (sources : List Src) :=
  repeatM (sources, ([] : List String)) fun (todo,acc) =>
    match todo with
    | [] => doneOr (.inl (.inr (.ok acc.reverse : Except String (List String))))
    | (k,v) :: next =>
      if k != "file" then doneOr (.inl (.inl (next, v :: acc)))
      else doneOr <| .inr <| (readInput v).map fun
        | .ok bs => match filePatterns (if v == "-" then "<stdin>" else v) bs with
          | .ok ps => .inl (next,ps.reverse ++ acc)
          | .error e => .inr (.error e)
        | .err e => .inr (.error ("rg: " ++ v ++ ": " ++ errText e ++ "\n"))
        | .wouldBlock _ => .inr (.error ("rg: " ++ v ++ ": Resource temporarily unavailable (os error 11)\n"))

end Rg.Runtime
