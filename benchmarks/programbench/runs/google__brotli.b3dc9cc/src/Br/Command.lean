import Br.Types
import Br.Unix
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.Errno
namespace Br.Command
open LojitaCtx.Posix Br.Types Br.Unix

structure Product where
  data : Octets := #[]
  ok : Bool := true
  diagnostic : String := ""
  extras : Nat := 0
  deriving Inhabited

abbrev Process := Opt → Octets → Octets → Bool → Product

def destination (opt : Opt) (src : Option String) : Except String (Option String) := do
  if opt.mode == .test then return none
  if let some name := opt.output then return some name
  if opt.stdout then return none
  let some name := src | return none
  if opt.mode == .compress then return some (name ++ opt.suffix)
  let base := ((name.replace "\\" "/").splitOn "/").getLast?.getD ""
  if base.utf8ByteSize <= opt.suffix.utf8ByteSize then
    throw ("empty output file name for [" ++ name ++ "] input file")
  if !name.endsWith opt.suffix then throw ("input file [" ++ name ++ "] suffix mismatch")
  return some (name.dropEnd opt.suffix.length).toString

private def decPad (n places : Nat) :=
  let s := toString n
  String.ofList (List.replicate (places - s.length) '0') ++ s

private def rounded (n divisor : Nat) :=
  let q := n / divisor
  let r := n % divisor
  if 2*r > divisor || (2*r == divisor && q % 2 == 1) then q+1 else q

def prettySize (n : Nat) : String := Id.run do
  if n < 1024 then return toString n ++ " B"
  let (scale, unit) := if n < 1024^2 then (1024," KiB")
    else if n < 1024^3 then (1024^2," MiB") else (1024^3," GiB")
  let k := rounded (n*1000) scale
  return toString (k/1000) ++ "." ++ decPad (k%1000) 3 ++ unit

structure Batch where
  opt : Opt
  dict : Octets
  rest : List String
  deriving Inhabited

structure Handles where
  iPath : Option String
  oPath : Option String
  reader : Fd
  writer : Fd
  stat : Option StatObs
  startNs : Nat
  deriving Inhabited

inductive Stage where
  | start
  | dictionary (opt : Opt) (name : String) (fd : Fd) (acc : ByteArray)
  | nextFile (c : Batch)
  | reading (c : Batch) (h : Handles) (acc : ByteArray)
  | writing (c : Batch) (h : Handles) (inSize : Nat) (result : Product) (offset : Nat)

abbrev Step := Sys (Sum Stage UInt32)

private def failure (msg : String) : Step := do
  err msg
  return .inr 1

private def sysMsg (what path : String) (e : Errno) :=
  what ++ " [" ++ path ++ "]: " ++ osError e

private def initial (opt : Opt) (dict : Octets) : Stage :=
  .nextFile { opt, dict, rest := if opt.files.isEmpty then ["-"] else opt.files }

private def dictLimit := 50331660
private def hugeDict (name : String) :=
  "dictionary [" ++ name ++ "] is larger than maximum allowed: " ++ toString dictLimit

private def startup (parse : List String → Parsed) : Step := do
  let prog ← invokedAs
  let argv ← getArgs
  let defaults := if prog == "brcat" then ["-dKc"] else if prog == "unbrotli" then ["-d"] else []
  match parse (defaults ++ argv) with
  | .stop code outMsg errMsg =>
    let name := if ["brotli","brcat","unbrotli"].contains prog then prog else "executable"
    put 2 (errMsg.replace "Usage: executable " ("Usage: " ++ name ++ " "))
    put 1 (outMsg.replace "Usage: executable " ("Usage: " ++ name ++ " "))
    return .inr code
  | .run opt =>
    let some name := opt.dictionary | return .inl (initial opt #[])
    match ofRet (← openIn name) with
    | .error e => failure (sysMsg "failed to open dictionary file" name e)
    | .ok fd =>
      match ← statFd fd with
      | .ok st =>
        if st.kind == .directory || st.size > dictLimit then
          let _ ← closeFd fd
          failure (hugeDict name)
        else return .inl (.dictionary opt name fd .empty)
      | _ =>
        let _ ← closeFd fd
        failure ("failed to read dictionary file [" ++ name ++ "]")

private def readDict (opt : Opt) (name : String) (fd : Fd) (acc : ByteArray) : Step := do
  match ofRet (← readChunk fd) with
  | .ok bs =>
    if bs.isEmpty then
      let _ ← closeFd fd
      return .inl (initial opt acc.data)
    else if acc.size + bs.size > dictLimit then
      let _ ← closeFd fd
      failure (hugeDict name)
    else return .inl (.dictionary opt name fd (acc ++ bs))
  | .error .EINTR => return .inl (.dictionary opt name fd acc)
  | .error e =>
    let _ ← closeFd fd
    failure (sysMsg "failed to read dictionary" name e)

private def beginFile (c : Batch) (iPath oPath : Option String) : Step := do
  let input ← match iPath with | none => pure (.ok 0) | some s => openIn s
  let .ok reader := ofRet input | failure (sysMsg "failed to open input file" (iPath.getD "con")
    (match input with | .err e => e | _ => .EIO))
  let st ← statFd reader
  let output ← match oPath with | none => pure (.ok 1) | some s => openOut s c.opt.force
  match ofRet output with
  | .error e =>
    let _ ← closeFile iPath reader
    failure (sysMsg "failed to open output file" (oPath.getD "con") e)
  | .ok writer =>
    let warning ← if c.opt.force then pure "" else
      if c.opt.mode == .compress then do
        if oPath.isNone && (← isTty writer) then pure "Use -h help. Use -f to force output to a terminal."
        else pure ""
      else do
        if iPath.isNone && (← isTty reader) then pure "Use -h help. Use -f to force input from a terminal."
        else pure ""
    if !warning.isEmpty then
      let _ ← closeFile iPath reader
      let _ ← closeFile oPath writer
      cleanFile oPath
      failure warning
    else
      let h : Handles := { iPath, oPath, reader, writer, stat := (ofRet st).toOption, startNs := ← clockNs }
      return .inl (.reading c h .empty)

private def errClose (h : Handles) (msg : String) : Step := do
  let _ ← closeFile h.iPath h.reader
  let _ ← closeFile h.oPath h.writer
  cleanFile h.oPath
  failure msg

private def readInput (process : Process) (c : Batch) (h : Handles) (acc : ByteArray) : Step := do
  match ofRet (← readChunk h.reader) with
  | .error .EINTR => return .inl (.reading c h acc)
  | .error e => errClose h (sysMsg "failed to read input" (h.iPath.getD "con") e)
  | .ok bs =>
    if bs.isEmpty then
      let known := h.iPath.isSome && (h.stat.map (fun st => st.kind == .regular)).getD false
      let r := process c.opt c.dict acc.data known
      return .inl (.writing c h acc.size r 0)
    else return .inl (.reading c h (acc ++ bs))

private def completeFile (c : Batch) (h : Handles) (inSize : Nat) (r : Product) : Step := do
  let outSize := r.data.size
  let inLabel := h.iPath.getD "con"
  let squash := c.opt.squash && c.opt.mode == .compress && outSize >= inSize
  if c.opt.verbose > 0 then
    for _ in [:r.extras] do err "extra input"
  if r.ok && c.opt.verbose > 0 then
    let elapsed := rounded ((← clockNs) - h.startNs) 10000000
    let secs := toString (elapsed/100) ++ "." ++ decPad (elapsed%100) 2
    let verb := if c.opt.mode == .compress then "Compressed" else "Decompressed"
    err (verb ++ " [" ++ inLabel ++ "]: " ++ prettySize inSize ++ " -> " ++ prettySize outSize ++
      " in " ++ secs ++ " sec")
    if squash then err "Output is larger than input"
  if !r.ok || !r.diagnostic.isEmpty then
    err ("corrupt input [" ++ inLabel ++ "]")
    if c.opt.verbose > 0 then err ("reason: " ++ r.diagnostic)
  let _ ← closeFile h.iPath h.reader
  match ofRet (← closeFile h.oPath h.writer) with
  | .error e =>
    cleanFile h.oPath
    failure (sysMsg "fclose failed" (h.oPath.getD "con") e)
  | .ok _ =>
    if !r.ok || squash then
      cleanFile h.oPath
    else
      if c.opt.copyStat && h.iPath.isSome then
        if let some o := h.oPath then
          if let some st := h.stat then copyAttrs o st
      if c.opt.remove then cleanFile h.iPath
    return if r.ok then .inl (.nextFile c) else .inr 1

private def writeOutput (c : Batch) (h : Handles) (n : Nat) (r : Product) (off : Nat) : Step := do
  if off >= r.data.size || c.opt.mode == .test then completeFile c h n r else
  match ofRet (← writeChunk h.writer ⟨r.data.extract off (min r.data.size (off+65536))⟩) with
  | .ok count =>
    if count == 0 then errClose h (sysMsg "failed to write output" (h.oPath.getD "con") .EIO)
    else return .inl (.writing c h n r (off+count))
  | .error .EINTR => return .inl (.writing c h n r off)
  | .error e =>
    let label := if r.data.size < 4096 then "fclose failed" else "failed to write output"
    errClose h (sysMsg label (h.oPath.getD "con") e)

def machine (parse : List String → Parsed) (process : Process) : PosixMachine CoreCaps Stage UInt32 :=
  ⟨.start, fun
    | .start => startup parse
    | .dictionary opt name fd acc => readDict opt name fd acc
    | .nextFile c => match c.rest with
      | [] => pure (.inr 0)
      | s :: ss =>
        let src := if s == "-" then none else some s
        match destination c.opt src with
        | .error msg => failure msg
        | .ok dst => beginFile {c with rest := ss} src dst
    | .reading c h acc => readInput process c h acc
    | .writing c h n r offset => writeOutput c h n r offset⟩

end Br.Command


