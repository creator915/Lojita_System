import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.PolyOp
import Lz.Types
import Lz.Platform
namespace Lz.Files
open LojitaCtx.Posix Lz.Types Lz.Platform

structure Codec where
  encode : Config → Bool → Buf → Buf → Action Buf
  decode : Config → Buf → Buf → DecodeResult

def logAt (cfg : Config) (minimum : Nat) (s : String) : Action Unit :=
  if cfg.displayLevel >= minimum then perror s else .done ()

def space (n : Nat) := String.ofList (List.replicate n ' ')
def clear := "\r" ++ space 79 ++ "\r"

def fixed2 (num den : Nat) : String :=
  let den := max 1 den
  let q := num*100/den
  let twice := 2*(num*100%den)
  let q := if twice > den || (twice == den && q%2 == 1) then q+1 else q
  toString (q/100) ++ "." ++ (if q%100 < 10 then "0" else "") ++ toString (q%100)

def decName (s : String) : String :=
  let name := (s.take 30).toString
  name ++ space (30 - name.toUTF8.size)

def srcFd (cfg : Config) (p : String) : Action (Option Fd) := letI := actionMonad; do
  if p == "stdin" then
    logAt cfg 4 "Using stdin for input \n"
    return some 0
  if let .ok st ← stat p then
    if st.kind == .directory then
      logAt cfg 1 ("lz4: " ++ p ++ " is a directory -- ignored \n")
      return none
  match ← openIn p with
  | .ok fd => return some fd
  | .err e =>
    logAt cfg 1 (p ++ ": " ++ errText e ++ " \n")
    return none
  | _ => return none

def dstFd (cfg : Config) (p : String) : Action (Option Fd) := letI := actionMonad; do
  if p == "stdout" then
    logAt cfg 4 "Using stdout for output \n"
    if cfg.sparse.isNone then
      logAt cfg 4 "Sparse File Support automatically disabled on stdout ; to force-enable it, add --sparse command \n"
    return some 1
  if p == "null" || p == "/dev/null" then
    return some 1
  if !cfg.force then
    if let .ok _ ← stat p then
      if cfg.displayLevel < 2 then
        perror (p ++ " already exists; not overwritten  \n")
        return none
      perror (p ++ " already exists; do you want to overwrite (y/N) ? ")
      let yes ← Action.answer none Action.done
      if !yes then
        perror "    not overwritten  \n"
        return none
  match ← openOut p with
  | .ok fd => return some fd
  | .err e =>
    logAt cfg 1 (p ++ ": " ++ errText e ++ "\n")
    return none
  | _ => return none

def releaseIf (fd : Fd) : Action Unit := letI := actionMonad; do
  if fd > 2 then
    let _ ← close fd
  return ()

def openPair (cfg : Config) (src dst : String) : Action (Option (Fd × Fd)) := letI := actionMonad; do
  if cfg.mode == "compress" then
    let some i ← srcFd cfg src | return none
    let some o ← dstFd cfg dst | releaseIf i; return none
    return some (i,o)
  else
    let some o ← dstFd cfg dst | return none
    let some i ← srcFd cfg src | releaseIf o; return none
    return some (i,o)

def storeBytes (cfg : Config) (path : String) (fd : Fd) (data : Buf) : Action UInt32 := letI := actionMonad; do
  if path == "null" || path == "/dev/null" || data.isEmpty then return 0
  if cfg.mode != "compress" && cfg.sparse.getD (fd != 1) then
    -- Seek over zero pages on regular output, leaving a hole rather than
    -- writing physical blocks. A final hole must still extend the file.
    let mut lastHole := false
    for j in [:((data.size+65535)/65536)] do
      let chunk := data.extract (j*65536) ((j+1)*65536)
      lastHole := chunk.all (· == 0)
      if lastHole || fd == 1 then
        let r ← perform (.setAttr (.seek fd (if lastHole then Int.ofNat chunk.size else 0) .cur)) hIo
        if let .err _ := r then
          let rem := data.extract (j*65536) data.size
          let firstNonzero := rem.findIdx? (· != 0)
          if firstNonzero.isNone then
            logAt cfg 1 "Error 69 : Final skip error (sparse file)\n \n"
            return 69
          if (firstNonzero.getD 0) < rem.size/8*8 then
            logAt cfg 1 "Error 72 : Sparse skip error(29): Illegal seek ; try --no-sparse \n"
            return 72
          logAt cfg 1 "Error 74 : Sparse skip error ; try --no-sparse \n"
          return 74
      if !lastHole then
        let r ← writeFd fd ⟨chunk⟩
        if let .err _ := r then
          logAt cfg 1 "Error 70 : Write error : cannot write decoded block \n"
          return 70
    if lastHole then
      let r ← perform (.setAttr (.truncate fd data.size)) hFs
      if let .err _ := r then
        logAt cfg 1 "Error 69 : Final skip error (sparse file support) \n"
        return 69
    return 0
  let r ← writeFd fd ⟨data⟩
  if let .err _ := r then
    logAt cfg 1 "Write error\n"
    return 1
  return 0

structure Result where
  rc : UInt32 := 0
  fatal : Bool := false
  amount : Nat := 0
  showed : Bool := false
  deriving Inhabited

def dictionary (cfg : Config) : Action (Option Buf) := letI := actionMonad; do
  if cfg.mode == "compress" && cfg.legacy then return some #[]
  let some p := cfg.dict | return some #[]
  let some fd ← srcFd cfg p
    | logAt cfg 1 "Error 27 : Dictionary error : could not open dictionary file \n"; return none
  let r ← readFd fd
  releaseIf fd
  match r with
  | .ok a => return some (a.data.extract (a.size-65536) a.size)
  | _ =>
    logAt cfg 1 "Error 27 : Dictionary error : could not open dictionary file \n"
    return none

def copyAttrs (fd : Fd) (dst : String) (st : StatObs) : Action Unit := letI := actionMonad; do
  let _ ← perform (.setAttr (.chmod (.fd fd) (st.mode % 4096))) (by simp [PolyOp.toSys, SysOp.cap, CoreCaps])
  let _ ← perform (.setAttr (.utimes none (some (b dst)) (.ns st.atimeNs) (.ns st.mtimeNs) true)) hFs
  return ()

def firstStream (src : Buf) : Nat → Nat → Nat × String
  | 0, pos => (pos,"")
  | fuel+1, pos =>
    if pos+4 > src.size then (pos,"")
    else
      let m := little src pos 4
      if m &&& 0xfffffff0 == 0x184d2a50 then
        let next := pos+8+little src (pos+4) 4
        let (q,msg) := firstStream src fuel next
        (q, "Skipping detected skippable area \n" ++ msg)
      else (pos, if m == 0x184c2102 then "Detected : Legacy format \n" else "")

def process (codec : Codec) (cfg : Config) (dict : Buf) (src dst : String)
    (showProgress : Bool) : Action Result := letI := actionMonad; do
  let some (fd,out) ← openPair cfg src dst | return { rc := 1 }
  let obs ← perform (.getAttr (.stat (.fd fd))) hIo
  let known := match obs with
    | .ok st => src != "stdin" && st.kind == .regular
    | _ => false
  let dataR ← readFd fd
  releaseIf fd
  let .ok raw := dataR
    | releaseIf out; logAt cfg 1 (src ++ ": Read error \n"); return { rc := 1 }
  let srcSize := raw.size
  let enc := cfg.mode == "compress"
  if enc && cfg.contentSize && (!known || srcSize == 0) && !cfg.legacy then
    logAt cfg 3 "Warning : cannot determine input content size \n"
  let r : DecodeResult ← if enc then do
    let coded ← codec.encode cfg known dict raw.data
    pure { bytes := coded }
  else pure (codec.decode {cfg with inputs := [src]} dict raw.data)
  let (headPos, det) := if enc then (0,"") else firstStream raw.data (srcSize/8+1) 0
  logAt cfg 4 det
  let code ← storeBytes cfg dst out r.bytes
  if code != 0 then
    releaseIf out
    return { rc := code, fatal := true }
  let n := r.bytes.size
  let magic := little raw.data headPos 4
  let ratio := fixed2 (100*n) srcSize
  let canProgress := if enc then !cfg.legacy || srcSize > 0 else
    (magic == 0x184D2204 && srcSize > headPos+4) || (magic == 0x184C2102 && n > 0)
  let showed := showProgress && cfg.displayLevel >= 2 && canProgress &&
                (r.code == 0 || r.code == 26 || n > 0)
  let late := !enc && r.code > 1 && (n != 0 || r.code == 26)
  if late then perror r.err
  if showed then
    if enc then
      let sample := if cfg.legacy || (srcSize > 4194304 && cfg.threads == 1) then 0 else min srcSize 4194304
      let pr := if cfg.legacy || (sample == 0 && srcSize != 0) then "inf" else fixed2 (100*n) sample
      perror ("\rRead : " ++ toString (sample/1048576) ++ " MiB   ==> " ++ pr ++ "%   ")
    else
      perror ("\rDecompressed : " ++ toString (min n (if magic == 0x184C2102 then 8388608 else 4194304) / 1048576) ++ " MiB  ")
  if !late then perror r.err
  if r.code > 1 then
    releaseIf out
    return {rc := r.code, fatal := true, showed}
  if cfg.displayLevel >= 2 then
    if enc then
      perror (clear ++ "Compressed " ++ toString srcSize ++ " bytes into " ++ toString n ++
        " bytes ==> " ++ ratio ++ "%" ++ (if cfg.legacy then " " else "") ++ "\n")
    else
      perror (clear ++ decName src ++ " : decoded " ++ toString n ++ " bytes \n")
  if out > 2 && known then
    if let .ok st := obs then
      if let .ok os ← perform (.getAttr (.stat (.fd out))) hIo then
        if os.kind == .regular then copyAttrs out dst st
  releaseIf out
  if cfg.removeSrc && known then
    let r ← perform (.mutate (.graph (.unlink none (b src) false))) hFs
    if let .err _ := r then
      logAt cfg 1 ("Error : " ++ src ++ ": cannot remove source file \n")
      return { rc := 1, showed }
  return { rc := r.code, amount := if enc then srcSize else n, showed }

end Lz.Files
