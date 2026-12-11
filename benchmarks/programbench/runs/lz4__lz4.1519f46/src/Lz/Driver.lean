import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
import Lz.Types
import Lz.Platform
import Lz.Files
namespace Lz.Driver
open LojitaCtx.Posix Lz.Types Lz.Platform Lz.Files

abbrev FileSet := List (String × Option Buf)
abbrev Report := UInt32 × String × String
structure Command where
  codec : Codec
  parse : List String → ParseResult × String
  list : Config → FileSet → Report
  bench : Config → Buf → FileSet → Action Report
  shortUsage : String
  version : String

def fetch (names : List String) : Action FileSet := letI := actionMonad; do
  let mut rev : FileSet := []
  for p in names do
    let mut someData := none
    if let .ok st ← stat p then
      if st.kind == .regular then
        if let .ok a ← readPath p then someData := some a.data
    rev := (p,someData) :: rev
  return rev.reverse

def clockNs : Action Nat := letI := actionMonad; do
  match ← perform (.getAttr (.clock false)) hClock with
  | .ok n => return n
  | _ => return 0

def cpuNs : Action Nat := letI := actionMonad; do
  let .ok a ← readPath "/proc/self/schedstat" | return 0
  return ((String.fromUTF8! a).splitOn " ").head!.toNat?.getD 0

-- The reference build's automatic worker budget on this runtime is 27;
-- never request more workers than logical processors available to us.
def threads : Action Nat := letI := actionMonad; do
  let available ← perform (.getAttr .sysInfo) hEnv
  match available with
  | .ok info => return min 27 (max 1 info.cpuCount)
  | _ => return 1

def envFlags (env : List (Bytes × Bytes)) : List String × String := Id.run do
  let mut args := []
  let mut err := ""
  for (name,opt) in [("LZ4_CLEVEL","-"),("LZ4_NBWORKERS","-T")] do
    if let some (_,val) := env.find? (fun kv => kv.1 == b name) then
      let s := str val
      let digits := s.toList.takeWhile Char.isDigit
      if !digits.isEmpty then
        let mult := match (s.toList.drop digits.length).head? with
          | some 'K' => 1024 | some 'M' => 1048576 | _ => 1
        let n := ((String.ofList digits).toNat?.getD 0 * mult) % 4294967296
        args := args ++ [opt ++ toString n]
      else
        err := err ++ "Ignore environment variable setting " ++ name ++ "=" ++ s ++ ": not a valid unsigned value \n"
  return (args,err)

def printReport (r : Report) : Action UInt32 := letI := actionMonad; do
  printAt 1 r.2.1
  perror r.2.2
  return r.1

def canStrip (p : String) : Bool := p.endsWith ".lz4" && p.length > 4

def runFiles (codec : Codec) (cfg : Config) (dict : Buf) (names : List String)
    (dst0 : Option String) : Action Result := letI := actionMonad; do
  let mut res : Result := {}
  for p in names do
    if cfg.mode != "compress" && dst0.isNone && !canStrip p then
      logAt cfg 1 ("File extension doesn't match expected LZ4_EXTENSION (.lz4); will not process file: " ++ p ++ "\n")
      res := {res with rc := res.rc+1}
    else
      let dst := dst0.getD (if cfg.mode == "compress" then p ++ ".lz4" else (p.dropEnd 4).toString)
      let r ← process codec cfg dict p dst (!res.showed || cfg.displayLevel >= 4)
      if r.fatal then return r
      res := { rc := res.rc + r.rc, amount := res.amount + r.amount, showed := res.showed || r.showed }
  return res

def dispatch (cmd : Command) (cfg0 : Config) : Action UInt32 := letI := actionMonad; do
  perror cfg0.notes
  logAt cfg0 3 cmd.version
  logAt cfg0 4 "_POSIX_C_SOURCE defined: 200809L\n_POSIX_VERSION defined: 200809L\nPLATFORM_POSIX_VERSION defined: 200809L\n"
  let inputs ← if cfg0.recursive then expand cfg0.inputs else pure cfg0.inputs
  if cfg0.mode == "bench" then
    let mut dict : Buf := #[]
    if let some path := cfg0.dict then
      let f ← fetch [path]
      if let some (_,some bts) := f.head? then dict := bts.extract (bts.size-65536) bts.size
      if dict.isEmpty then
        logAt cfg0 1 "Error 25 : Dictionary error : could not stat dictionary file\n"
        return 25
    let files ← fetch inputs
    let groups := if cfg0.benchSeparate && !files.isEmpty then files.map (fun f => [f]) else [files]
    for g in groups do
      let r ← cmd.bench cfg0 dict g
      let rc ← printReport (r.1, r.2.1, if cfg0.displayLevel == 0 then "" else r.2.2)
      if rc != 0 then return rc
    return 0
  let names := if inputs.isEmpty then ["stdin"] else inputs
  let first := names.headD "stdin"
  let fromStdin := first == "stdin"
  let inTty ← perform (.getAttr (.isatty 0)) hTty
  if fromStdin then
    if let .ok true := inTty then
      logAt cfg0 1 "refusing to read from a console\n"
      return 1
    if cfg0.contentSize then logAt cfg0 2 "warning : --content-size cannot determine size when used with stdin\n"
  if cfg0.mode == "list" then
    return ← printReport (cmd.list cfg0 (← fetch inputs))
  let mode := if cfg0.mode == "auto" then
                (if first.endsWith ".lz4" then "decompress" else "compress") else cfg0.mode
  let cfg := {cfg0 with mode, passThrough := (cfg0.passThrough && cfg0.force) && mode != "test"}
  let mut dst := cfg.output
  if cfg.multi && !inputs.isEmpty then
    if mode != "compress" && (dst == some "null" || dst == some "/dev/null") then dst := some "stdout"
    else if dst != some "stdout" then dst := none
  if cfg.toStdout then dst := some "stdout"
  if fromStdin && dst.isNone then dst := some "stdout"
  if mode == "test" then dst := some (if cfg.multi && !inputs.isEmpty then "stdout" else "null")
  if !cfg.multi && dst.isNone then
    if mode == "compress" then
      dst := some (first ++ ".lz4")
      logAt cfg 2 ("Compressed filename will be : " ++ first ++ ".lz4 \n")
    else if canStrip first then
      let path := (first.dropEnd 4).toString
      dst := some path
      logAt cfg 2 ("Decoding file " ++ path ++ " \n")
    else
      logAt cfg 1 ("Cannot determine an output filename \nIncorrect parameters\n" ++ cmd.shortUsage)
      return 1
  if dst == some "stdout" && !cfg.toStdout then
    let tty ← perform (.getAttr (.isatty 1)) hTty
    if let .ok true := tty then
      logAt cfg 1 "refusing to write to console without -c \n"
      return 1
  let cfg := {cfg with displayLevel := if cfg.displayLevel == 2 && (cfg.multi || dst == some "stdout")
                                        then 1 else cfg.displayLevel}
  let n ← if mode == "compress" && cfg.threads == 0 then threads else pure cfg.threads
  if mode == "compress" && cfg.displayLevel >= 3 then
    if n > 200 then perror ("Requested " ++ toString n ++ " threads too large => automatically reduced to 200 \n")
    else if n > 1 then perror ("Using " ++ toString n ++ " threads for compression \n")
    if cfg.legacy then perror "! Generating LZ4 Legacy format (deprecated) ! \n"
  let cfg := {cfg with threads := min 200 n}
  let some dict ← dictionary cfg | return 27
  let start ← if cfg.displayLevel >= 3 then clockNs else pure 0
  let cs ← if cfg.displayLevel >= 3 then cpuNs else pure 0
  let r ← runFiles cmd.codec cfg dict names dst
  if cfg.displayLevel >= 3 && !r.fatal && (mode == "compress" || cfg.multi || r.rc != 0) then
    let wall := (← clockNs) - start
    let cpu := (← cpuNs) - cs
    perror ("Done in " ++ fixed2 wall 1000000000 ++ " s ==> " ++ fixed2 (r.amount*1000000000) (wall*1048576) ++
      " MiB/s  (cpu load : " ++ toString (cpu*100 / max 1 wall) ++ "%)\n")
  return r.rc

def execute (cmd : Command) : Action UInt32 := letI := actionMonad; do
  let .ok av ← perform (.getAttr .args) hEnv | return 1
  let env ← perform (.getAttr .environ) hEnv
  let (pre,notes) := match env with | .ok env => envFlags env | _ => ([],"")
  perror notes
  let exe ← perform (.getAttr .argv0) hEnv
  let prog := match exe with | .ok nm => (str nm |>.splitOn "/").getLast?.getD "" | _ => ""
  let alias := if prog == "lz4cat" then ["-dfcm"] else if prog == "unlz4" then ["-d"] else []
  let (args,trailer) := cmd.parse (pre ++ alias ++ av.map str)
  let result ← match args with
    | .done rc out err => printReport (rc,out,err)
    | .run cfg => dispatch cmd cfg
  if !trailer.isEmpty then
    perror trailer
    let _ ← perform (.observe (.stream 0 1 none)) hIo
  return result

def app (cmd : Command) := runAction (execute cmd)

end Lz.Driver
