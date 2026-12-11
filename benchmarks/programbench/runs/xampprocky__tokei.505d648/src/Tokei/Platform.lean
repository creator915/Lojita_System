import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Tokei.Types
namespace Tokei.Platform
open LojitaCtx.Posix LojitaCtx.Io Tokei.Types

abbrev Call := FreeSys CoreCaps
def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def bytes (s : String) : Bytes := s.toUTF8.data.toList

def utf16word (le : Bool) (a b : UInt8) : Nat :=
  if le then a.toNat + b.toNat*256 else a.toNat*256 + b.toNat

def from16go (le : Bool) : Bytes → Nat → List Char → List Char
  | a :: b :: bs, hi, acc =>
    let n := utf16word le a b
    if hi != 0 && n ≥ 0xdc00 && n ≤ 0xdfff then
      from16go le bs 0 (Char.ofNat (0x10000 + 1024 * (hi-0xd800) + n-0xdc00) :: acc)
    else
      let acc := if hi != 0 then '�' :: acc else acc
      if n ≥ 0xd800 && n ≤ 0xdbff then from16go le bs n acc
      else from16go le bs 0 ((if n ≥ 0xdc00 && n ≤ 0xdfff then '�' else Char.ofNat n) :: acc)
  | [_], _, acc => ('�' :: acc).reverse
  | [], hi, acc => (if hi != 0 then '�' :: acc else acc).reverse

def from16 (le : Bool) (bs : Bytes) (acc : List Char) := from16go le bs 0 acc

def decodeUtf8 (ba : ByteArray) : String :=
  match String.fromUTF8? ba with
  | some s => s
  | none => String.ofList (ba.data.toList.map fun b => Char.ofNat b.toNat)

def decode (ba : ByteArray) : String :=
  if ba.size ≥ 3 && ba[0]! == 255 && ba[1]! == 254 then
    String.ofList (from16 true (ba.data.toList.drop 2) [])
  else if ba.size ≥ 3 && ba[0]! == 254 && ba[1]! == 255 then
    String.ofList (from16 false (ba.data.toList.drop 2) [])
  else if ba.size ≥ 3 && ba[0]! == 239 && ba[1]! == 187 && ba[2]! == 191 then
    decodeUtf8 (ba.extract 3 ba.size)
  else decodeUtf8 ba

def stat (p : String) (follow : Bool := true) : Call (Ret StatObs) :=
  FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes p) follow))).toSys hFs
def pathExists (p : String) : Call Bool := do
  match ← stat p with
  | .ok _ => return true
  | _ => return false

def joinPath (p q : String) : String :=
  if p.endsWith "/" || p.isEmpty then p ++ q else p ++ "/" ++ q

def stream (fd : Fd) : PosixMachine CoreCaps ByteArray (Ret ByteArray) :=
  ⟨ByteArray.empty, fun acc => do
    match ← FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys hIo with
    | .ok bs => return if bs.size == 0 then .inr (.ok acc) else .inl (ByteArray.append acc bs)
    | .err .EINTR => return .inl acc
    | .err e => return .inr (.err e)
    | .wouldBlock w => return .inr (.wouldBlock w)⟩

def readFile (path : String) :=
  FsLib.withFd hIo (FreeSys.call (PolyOp.acquire (.openFile none (bytes path)
    { cloexec := true, nonblock := true } 0)).toSys hFs) stream

/-- Read a snapshot of a regular metadata file. The stat size bounds the number of
    nonempty reads, even if the underlying fd supplies only one byte at a time. -/
def readSized (fd : Fd) : Nat → Nat → ByteArray → Call ByteArray
  | 0, _, acc => pure acc
  | k+1, left, acc => do
    if left == 0 then return acc
    match ← FreeSys.call (PolyOp.observe (.stream fd (min 65536 left) none)).toSys hIo with
    | .ok bs => if bs.size == 0 then return acc else readSized fd k (left-bs.size) (ByteArray.append acc bs)
    | .err .EINTR => readSized fd k left acc
    | _ => return acc

def metadata (p : String) : Call (Option String) := do
  let .ok st ← stat p | return none
  if st.kind != .regular then return none
  let .ok fd ← FreeSys.call (PolyOp.acquire (.openFile none (bytes p)
    { cloexec := true, nonblock := true } 0)).toSys hFs | return none
  let data ← readSized fd (st.size+1) st.size ByteArray.empty
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return String.fromUTF8? data

abbrev Env := List (String × String)

def envGet (env : Env) (k : String) : Option String := (env.find? (·.1 == k)).map Prod.snd

structure Startup where
  args : List String
  env : Env
  tty : Bool
  cols : Nat
  cwd : String

def startup : Call Startup := do
  let args ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let cwd ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
  let tty ← FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys hTty
  let cols ← FreeSys.call (PolyOp.getAttr (.ttyWinsize 1)).toSys hTty
  return {
    args := match args with | .ok xs => xs.map fun x => decodeUtf8 x.toByteArray | _ => []
    env := match env with | .ok es => es.map fun (k,v) => (decodeUtf8 k.toByteArray,decodeUtf8 v.toByteArray) | _ => []
    cwd := match cwd with | .ok x => decodeUtf8 x.toByteArray | _ => "."
    tty := match tty with | .ok b => b | _ => false
    cols := match cols with | .ok w => w.cols | _ => 0 }

def writeText (fd : Fd) (s : String) :=
  writeAll hIo { fd := fd, remaining := bytes s }

def respond (r : Reply) :=
  (writeText 1 r.out).andThen ((writeText 2 r.err).map fun _ => r.status)

end Tokei.Platform
