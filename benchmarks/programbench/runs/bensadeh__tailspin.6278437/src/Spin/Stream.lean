import Spin.Types
import Spin.Host
import LojitaCtx.Io.BufferState
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Spin.Stream
open Spin.Types Spin.Host LojitaCtx.Posix LojitaCtx.Io

structure Input where
  fd : Fd
  owned : Bool := false
  child : Option Fd := none

def openInput (p : Plan) : F (Except EndMsg Input) := do
  match p.src with
  | .stdin => return .ok ⟨0,false,none⟩
  | .file path =>
    match ← FreeSys.call (PolyOp.acquire (.openFile none (bytes path) {cloexec := true} 0)).toSys hFs with
    | .ok fd => return .ok ⟨fd,true,none⟩
    | .err e => return .error (failMsg (osDesc e))
    | _ => return .error (missing path)
  | .command av =>
    let .ok (rd,wr) ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo
      | return .error (failMsg "Could not create command pipe")
    let child ← spawn p.searchDirs av [(wr,1),(wr,2)] true
    close wr
    match child with
    | .ok fd => return .ok ⟨rd,true,some fd⟩
    | .err e => close rd; return .error (failMsg (osDesc e))
    | _ => close rd; return .error (failMsg "Could not start command")

def releaseChild (c : Fd) (group : Bool) : F Unit := do
  match ← FreeSys.call (PolyOp.observe (.childReap c true)).toSys hProc with
  | .ok none =>
    let _ ← FreeSys.call (PolyOp.mutate (.signalChild c 9 group)).toSys hProc
    let _ ← FreeSys.call (PolyOp.observe (.childReap c false)).toSys hProc
  | _ => pure ()
  close c

def releaseInput (i : Input) : F Unit := do
  if i.owned then close i.fd
  if let some c := i.child then releaseChild c true

structure Flow where
  inp : Input
  dst : Fd
  temp : Option PagerTemp := none
  tailRev : Bytes := []
  seenLine : Bool := false
  pastInitial : Bool := false
  pos : Nat := 0
  pagerChild : Option Fd := none

inductive Phase where
  | beginRun
  | read (r : Flow)
  | write (r : Flow) (remaining : Bytes) (thenEof : Bool)
  | eof (r : Flow)
  | idle (r : Flow)

def release (r : Flow) : F Unit := do
  releaseInput r.inp
  if let some p := r.temp then
    close r.dst
    removePath p.file
    removePath p.dir true
  if let some fd := r.pagerChild then releaseChild fd false

def initFlow (p : Plan) : F (Except EndMsg Flow) := do
  match ← openInput p with
  | .error e => return .error e
  | .ok inp =>
    if p.pager.isSome then
      match ← tempFile p.tempRoot with
      | .ok (fd,tmp) => return .ok { inp, dst := fd, temp := some tmp }
      | _ => releaseInput inp; return .error (failMsg "Could not create temporary file")
    return .ok {inp, dst := 1}

def isFile (p : Plan) : Bool := match p.src with | .file _ => true | _ => false
abbrev Highlight := Options → String → String

def batch (highlight : String → String) (fileMode : Bool) (lines : List Bytes) : Option Bytes := do
  let mut chunks : Array String := #[]
  for l in lines do
    let mut rev := l.reverse.drop 1
    if fileMode && rev.head? == some 13 then rev := rev.drop 1
    let s ← String.fromUTF8? rev.reverse.toByteArray
    chunks := chunks.push (highlight s ++ "\n")
  return bytes (String.join chunks.toList)

def readFail : EndMsg :=
  {code := 1,err := "Error:   × Failed to receive initial-read-complete signal\n  ╰─▶ channel closed\n  help: Ensure the IO task completes correctly and signals initial read\n        completion.\n\n"}

def finish (r : Flow) (msg : EndMsg) : F (Sum Phase EndMsg) := do
  release r
  return .inr msg

def pollFd (fd : Fd) (write : Bool) : F Unit := do
  let _ ← FreeSys.call (PolyOp.await (.poll [{fd, events := if write then 4 else 1}] none false)).toSys hIo
  return ()

def startPager (p : Plan) (r : Flow) (next : Flow → Phase) : F (Sum Phase EndMsg) := do
  let some argv := p.pager | return .inl (next r)
  let path := (r.temp.map (·.file)).getD ""
  match ← spawn p.searchDirs (argv.map (·.replace "[FILE]" path)) [(0,0),(1,1),(2,2)] with
  | .ok c => return .inl (next {r with pagerChild := some c})
  | .err e => finish r (pagerErr e)
  | _ => finish r (pagerErr .EIO)

def streamStep (p : Plan) (hl : String → String) : Phase → F (Sum Phase EndMsg)
  | .beginRun => do
    match ← initFlow p with
    | .error e => return .inr e
    | .ok r => return .inl (.read r)
  | .read r => do
    if let some c := r.pagerChild then
      if let .ok (some ch) ← FreeSys.call (PolyOp.observe (.childReap c true)).toSys hProc then
        return ← finish r (pagerStatus ch.status)
    if p.pager.isSome && r.inp.child.isSome then
      -- Do not block on a quiet producer if the user quits the live pager.
      let poll ← FreeSys.call (PolyOp.await (.poll [{fd := r.inp.fd, events := 1}] (some 150) false)).toSys hIo
      match poll with
      | .ok events =>
        if !events.any (· != 0) then
          if r.pagerChild.isNone then return ← startPager p r .read
          return .inl (.read r)
      | .err .EINTR => return .inl (.read r)
      | _ => return ← finish r readFail
    match ← FreeSys.call (PolyOp.observe (.stream r.inp.fd 32768 none)).toSys hIo with
    | .ok block =>
      if block.size == 0 then
        let initialEmpty := isFile p && !r.seenLine && !r.pastInitial
        let lead := if initialEmpty then "\n" else ""
        let showTail := !isFile p || !p.opts.print || p.opts.follow
        if showTail && !r.tailRev.isEmpty then
          let some s := String.fromUTF8? r.tailRev.reverse.toByteArray | return ← finish r readFail
          return .inl (.write {r with tailRev := [], pastInitial := true} (bytes (lead ++ hl s ++ "\n")) true)
        return .inl (.write {r with pastInitial := true} (bytes lead) true)
      else
        let b := (Framing.mk [] r.tailRev).chunk block.data.toList
        let lines := b.completeRev.reverse
        let some out := batch hl (isFile p) lines | return ← finish r readFail
        let next := {r with tailRev := b.tailRev, seenLine := r.seenLine || !lines.isEmpty, pos := r.pos + block.size}
        return .inl (.write next out false)
    | .err .EINTR => return .inl (.read r)
    | .err .EAGAIN | .wouldBlock _ => pollFd r.inp.fd false; return .inl (.read r)
    | _ => finish r readFail
  | .write r bs isEof => do
    if bs.isEmpty then
      if r.seenLine && !isEof && r.inp.child.isSome && r.pagerChild.isNone && p.pager.isSome then
        return ← startPager p r .read
      return .inl (if isEof then .eof r else .read r)
    match ← FreeSys.call (PolyOp.mutate (.stream r.dst bs.toByteArray none)).toSys hIo with
    | .ok (n : Nat) => if n == 0 then finish r (failMsg "Could not write output") else return .inl (.write r (bs.drop n) isEof)
    | .err .EINTR => return .inl (.write r bs isEof)
    | .err .EAGAIN | .wouldBlock _ => pollFd r.dst true; return .inl (.write r bs isEof)
    | .err .EPIPE => finish r {}
    | _ => finish r (failMsg "Could not write output")
  | .eof r => do
    if p.pager.isSome then
      if r.pagerChild.isNone then
        startPager p r .eof
      else if let some c := r.pagerChild then
        let follow := p.opts.follow && isFile p
        match ← FreeSys.call (PolyOp.observe (.childReap c follow)).toSys hProc with
        | .ok (some child) => finish r (pagerStatus child.status)
        | .ok none => return .inl (.idle r)
        | .err .EINTR => return .inl (.eof r)
        | _ => finish r (pagerErr .ECHILD)
      else finish r {}
    else if isFile p && p.opts.follow && p.opts.print then
      return .inl (.idle r)
    else finish r {}
  | .idle r => do
    let _ ← FreeSys.call (PolyOp.await (.sleep 100000000)).toSys hClock
    if let .file path := p.src then
      let newStat ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes path) true))).toSys hFs
      let curStat ← FreeSys.call (PolyOp.getAttr (.stat (.fd r.inp.fd))).toSys hIo
      if let .ok a := newStat then
        if let .ok b := curStat then
          if a.ino != b.ino || a.dev != b.dev then
            if let .ok newFd ← FreeSys.call (PolyOp.acquire (.openFile none (bytes path) {cloexec := true} 0)).toSys hFs then
              close r.inp.fd
              return .inl (.read { r with inp := ⟨newFd,true,none⟩, pos := 0, tailRev := [] })
          else if b.size < r.pos then
            let _ ← FreeSys.call (PolyOp.setAttr (.seek r.inp.fd 0 .set)).toSys hIo
            return .inl (.read {r with pos := 0, tailRev := []})
    return .inl (.read r)

def stream (p : Plan) (highlight : Highlight) : PosixMachine CoreCaps Phase EndMsg :=
  ⟨.beginRun, streamStep p (highlight p.opts)⟩

end Spin.Stream
