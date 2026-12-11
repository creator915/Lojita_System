import Stk.Types
import Stk.Cli
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
namespace Stk.Runtime
open LojitaCtx.Posix LojitaCtx.Io Stk.Types

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def fromBytes (bs : Bytes) : String := String.ofList (bs.map fun b => Char.ofNat b.toNat)
def toBytes (s : String) : Bytes := s.toList.map fun c => c.toNat.toUInt8

def parameters : FreeSys CoreCaps (List String × Bool × Bool) := do
  let args ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let tty ← FreeSys.call (PolyOp.getAttr (.isatty 0)).toSys hTty
  let env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let inOrder := match env with | .ok es => es.any (fun (k,_) => k == toBytes "POSIXLY_CORRECT") | _ => false
  return (match args with | .ok xs => xs.map fromBytes | _ => [],
    (match tty with | .ok t => t | _ => false),inOrder)

structure LoadState where
  files : List String
  data : Inputs
  cur : Option (Fd × List ByteArray) := none

def loadInputs (unpack : Bytes → Bytes) (paths : List String) (tty : Bool) (stopMissing : Bool) :
    PosixMachine CoreCaps LoadState Inputs :=
  ⟨{files := paths, data := {tty := tty}},fun st => do
    let path :: rest := st.files | return .inr st.data
    match st.cur with
    | none =>
      if (st.data.get path).isSome then return .inl {st with files := rest}
      if path == "-" then return .inl {st with cur := some (0,[])}
      let fd ← FreeSys.call (PolyOp.acquire (.openFile none (toBytes path) {cloexec := true} 0)).toSys hFs
      match fd with
      | .ok f => return .inl {st with cur := some (f,[])}
      | _ => if stopMissing then return .inr st.data else return .inl {st with files := rest}
    | some (fd,buf) =>
      let res : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys hIo
      if let .ok chunk := res then
        if !chunk.isEmpty then return .inl {st with cur := some (fd,chunk :: buf)}
      if let .err .EINTR := res then return .inl st
      if path != "-" then
        let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
      let data := (path,fromBytes (unpack (buf.reverse.flatMap (fun chunk => chunk.data.toList)))) :: st.data.data
      return .inl {files := rest, data := {st.data with data := data}}⟩

inductive FileState where
  | create (todo : List (String × String)) (held : List (Fd × String))
  | write (todo : List (Fd × String)) (pending : Option Bytes)
  | cancel (held : List (Fd × String)) (badPath : String)

def emitFiles (files : List (String × String)) : PosixMachine CoreCaps FileState (Option String) :=
  ⟨.create files [],fun st => do
    match st with
    | .create [] held => return .inl (.write held.reverse none)
    | .create ((name,s)::rest) held =>
      let res ← FreeSys.call (PolyOp.acquire (.openFile none (toBytes name)
        {access := .writeOnly, create := true, trunc := true, cloexec := true} 0o666)).toSys hFs
      match res with
      | .ok fd => return .inl (.create rest ((fd,s)::held))
      | _ => return .inl (.cancel held name)
    | .cancel [] path => return .inr (some path)
    | .cancel ((fd,_)::held) path =>
      let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
      return .inl (.cancel held path)
    | .write [] _ => return .inr none
    | .write ((fd,s)::rest) progress =>
      let bs := match progress with | none => toBytes s | some left => left
      if !bs.isEmpty then
        let r : Ret Nat ← FreeSys.call (PolyOp.mutate (.stream fd bs.toByteArray none)).toSys hIo
        if let .ok n := r then
          if n > 0 && n < bs.length then return .inl (.write ((fd,s)::rest) (some (bs.drop n)))
        if let .err .EINTR := r then return .inl st
      let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
      return .inl (.write rest none)⟩

def emit (r : Result) :=
  (emitFiles r.files).bind fun failed =>
    let e := r.err ++ (match failed with | none => "" | some n => "ERROR: failed to create file " ++ n ++ "\n")
    (writeAll hIo {fd := 2, remaining := toBytes e}).andThen <|
      (writeAll hIo {fd := 1, remaining := toBytes r.out}).map fun _ => if failed.isSome then 1 else r.code

def appWith (run : String → Opts → Inputs → Result) (unpack : Bytes → Bytes) :=
  (PosixMachine.ofFree parameters).bind fun (argv,tty,inOrder) =>
    let c := argv.head?.getD ""
    let o := Stk.Cli.options c (argv.drop 1) inOrder
    let missing := o.pos.isEmpty && argv.length > 1 &&
      (c == "gap" || c == "hety" || (c == "telo" && !tty &&
        (o.val 'm' "CCCTAA").toList.all (fun ch => "ACGTacgt".contains ch)))
    let rejectedSample := c == "sample" && o.has '2' && o.path == "-" &&
      (run c o {data := [("-","")], tty := tty}).code != 0
    let paths := if missing || rejectedSample then [] else Stk.Cli.inputPaths c o tty
    (loadInputs unpack paths tty (c != "seq" && c != "comp")).bind fun fs =>
      let r := if argv.isEmpty then failure Stk.Cli.mainUsage else
        if !Stk.Cli.isCmd c then failure ("[main] unrecognized command '" ++ c ++ "'. Abort!\n")
        else if missing then { code := 139 }
        else run c o fs
      emit {r with err := o.err ++ r.err}

end Stk.Runtime
