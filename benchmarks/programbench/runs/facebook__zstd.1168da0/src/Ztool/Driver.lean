import LojitaCtx.Posix.Types
import LojitaCtx.Posix.PolyOp
import Ztool.Types
import Ztool.Fs
import Ztool.Display
import Ztool.Params
import Ztool.Files
import Ztool.Format
import Ztool.Decode
namespace Ztool.Driver
open LojitaCtx.Posix Ztool.Types Ztool.Fs Ztool.Display Ztool.Files Ztool.Format

structure Totals where
  before : Nat := 0
  after : Nat := 0
  count : Nat := 0
  status : UInt32 := 0
  deriving Inhabited

def failed (o : Options) (t : Totals) (msg : String) (code : UInt32 := 1) : Job Totals := letI := jobMonad; do
  warn o 1 msg
  return {t with status := code}

def clockCap : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def ticks : Job Nat := letI := jobMonad; do
  let .ok (n : Nat) ← call (.getAttr (.clock false)) clockCap | return 0
  return n

def progressLine (o : Options) (src : String) (idx num n k : Nat) (known : Bool) : String := Id.run do
  let clear := "\r" ++ spaces 79 ++ "\r"
  if o.mode != "compress" then
    if idx > 0 then return clear
    return "\r" ++ nameWidth (srcName src) 20 ++ " : 0 B...     " ++ clear
  if idx != 0 then return clear
  let c := if known then k - (if o.format == "zstd" && o.check then 4 else 0) else 0
  let b := if known then n else 0
  let pct := if b == 0 then 0 else c*100/b
  let count := if num<=1 then "" else "Compress: " ++ toString (idx+1) ++ "/" ++ toString num ++ " files. Current: " ++ width (srcName src) 17 ++ " "
  if o.verbosity >= 3 then
    return clear ++ "(L" ++ toString o.level ++ ") Buffered:    0 B - Consumed: " ++ width (toString b) 4 ++ " B - Compressed: " ++ width (toString c) 4 ++ " B => " ++ fixedRatio (c*100) (max b 1) 2 ++ "% " ++ clear
  return clear ++ count ++ "Read:" ++ sizeText b true ++ " " ++ (if known then "/" ++ sizeText n true ++ " " else " ") ++ "==> " ++ width (toString pct) 2 ++ "%" ++ clear

def traceHeader := "Algorithm, Version, Method, Mode, Level, Workers, Dictionary Size, Uncompressed Size, Compressed Size, Duration Nanos, Compression Ratio, Speed MB/s\n"

def traceRecord (path : String) (comp : Bool) (o : Options) (plain packed dict dur : Nat) : Job Unit := letI := jobMonad; do
  let ratio := fixedRatio plain (max 1 packed) 2
  let speed := fixedRatio (plain*1000) (max dur 1) 2
  let row := "zstd, 10600, " ++ (if comp then "compress" else "decompress") ++ ", streaming, " ++ (if comp then toString o.level else "0") ++ ", 0, " ++ toString dict ++ ", " ++ toString plain ++ ", " ++ toString packed ++ ", " ++ toString dur ++ ", " ++ ratio ++ ", " ++ speed ++ "\n"
  let _ ← writeFile path row.toUTF8.data true
  return ()

def handleOne (enc : Encoder) (o : Options) (dict : Data) (src : String)
    (idx num : Nat) (shared usingStdin progress : Bool) (trace : Option String) (t : Totals) : Job Totals := letI := jobMonad; do
  let comp := o.mode == "compress"
  if comp && o.excludeCompressed && compressedName src then
    return {t with count := t.count+1}
  let .ok dest := outputName o src | do
    let .error msg := outputName o src | return t
    return ← failed o t msg
  let stdin := src == "-"
  let mut inputStat : Option StatObs := none
  if stdin then
    warn o 4 "Using stdin for input \n"
  else
    let sr ← stat src
    let .ok st := sr | return ← failed o t ("zstd: can't stat " ++ src ++ " : " ++ reason sr ++ " -- ignored \n")
    if st.kind == .directory then return ← failed o t ("zstd: " ++ src ++ " is a directory -- ignored \n")
    if st.kind != .regular && st.kind != .fifo && !o.force then
      return ← failed o t ("zstd: " ++ src ++ " is not a regular file -- ignored \n")
    if let some dp := o.dict then
      if let .ok dst ← stat dp then
        if dst.dev == st.dev && st.ino == dst.ino then return ← failed o t ("zstd: cannot use " ++ src ++ " as an input file and dictionary \n")
    inputStat := some st
  if !shared then
    if !(← prepareOutput o dest inputStat usingStdin) then return {t with status := 1}
  let disk := dest != "-" && o.mode != "test"
  if disk && !shared then
    let wr ← writeFile dest #[] false
    let .ok () := wr | return ← failed o t ("zstd: " ++ dest ++ ": " ++ reason wr ++ "\n")
  if dest == "-" then
    warn o 4 "Using stdout for output \n"
    if !comp && !o.args.contains "--sparse" && !o.args.contains "--no-sparse" then
      warn o 4 "Sparse File Support is automatically disabled on stdout ; try --sparse \n"
  let sr ← readInput src
  let .ok data := sr | do
    if disk && !shared && dest != "/dev/null" then cleanup dest
    return ← failed o t ("zstd: " ++ srcName src ++ ": " ++ reason sr ++ "\n")
  let known := match inputStat with | some st => st.kind == .regular | none => false
  let cpu₀ ← if o.verbosity>=4 && comp then cpuTicks else pure none
  let start ← ticks
  let r := Ztool.Format.process enc o data dict src dest known
  let stop ← ticks
  let cpu₁ ← if cpu₀.isSome then cpuTicks else pure none
  if r.code != 0 then
    if dest == "-" && !r.bytes.isEmpty then let _ ← writeFd 1 r.bytes
    if disk && !shared && dest != "/dev/null" then cleanup dest
    return ← failed o t r.err r.code

  let writeSparse := !comp && !o.args.contains "--no-sparse" && (disk || o.args.contains "--sparse")
  let wr ← if disk then
      if writeSparse then sparseFile dest r.bytes shared else (fun res => res.map fun _ => (0 : UInt32)) <$> writeFile dest r.bytes true
    else if dest == "-" then
      if writeSparse then sparseFd 1 r.bytes else (fun res => res.map fun _ => (0 : UInt32)) <$> writeFd 1 r.bytes
    else pure (.ok 0)
  if let .ok flag := wr then
    if flag == 92 then return ← failed o t "zstd: error 92 : Sparse skip error ; try --no-sparse \n" 92
    if flag == 69 then return ← failed o t "zstd: error 69 : Final skip error (sparse file support) \n" 69
  if let .wouldBlock _ := wr then
    if disk && !shared && dest != "/dev/null" then cleanup dest
    return ← failed o t ("zstd: " ++ dest ++ ": Resource temporarily unavailable\n")
  if let .err e := wr then
    if disk && !shared && dest != "/dev/null" then cleanup dest
    return ← failed o t ("zstd: " ++ dest ++ ": " ++ strerror e ++ "\n")
  if disk && !shared && dest != "/dev/null" then
    if let some st := inputStat then
      if st.kind == .regular then
        if let .ok y ← stat dest false then
          if y.kind == .regular then syncMeta dest st
    if o.remove && !stdin then let _ ← removeFile src
  if !r.passed then
    if let some path := trace then
      if o.format == "zstd" then traceRecord path comp o (if comp then data.size else r.bytes.size) (if comp then r.bytes.size else data.size) dict.size (stop-start)
    let showInfo := o.verbosity>=3 || (o.verbosity==2 && (dest !="-" || progress) && num==1)
    if o.verbosity>=5 && comp && !stdin then put 2 (src ++ ": " ++ toString data.size ++ " bytes \n")
    if comp && o.format=="zstd" && o.verbosity>=4 then
      put 2 ("Decompression will require " ++ toString (frameInfo r.bytes 0).window ++ " B of memory\n")
    if progress && o.verbosity>=2 then put 2 (progressLine o src idx num data.size r.bytes.size known)
    if showInfo then
      put 2 (if comp then cSummary src dest data.size r.bytes.size else dSummary src r.bytes.size)
    if comp && o.verbosity>=4 then
      let loadText := if let (some c0, some c1) := (cpu₀,cpu₁) then "  (cpu load : " ++ toString ((c1-c0)*100/max (stop-start) 1) ++ "%)" else ""
      put 2 (nameWidth (srcName src) 20 ++ " : Completed in " ++ fixedRatio (stop-start) 1000000000 2 ++ " sec" ++ loadText ++ "\n")
  return {t with before := t.before+data.size, after := t.after+(if r.passed then 0 else r.bytes.size), count := t.count+1}

def precompression (o : Options) (files : List String) : Job Unit := letI := jobMonad; do
  let showP := o.args.contains "--show-default-cparams"
  if !showP && o.verbosity < 4 then return ()
  let worker := if o.singleThread then "0" else if o.args.any (fun a => a.startsWith "-T") then toString o.threads else "4294967295"
  warn o 4 ("Compressing with " ++ worker ++ " worker threads \n")
  for f in files do
    let mut size := none
    if f != "-" then
      if let .ok st ← stat f then
        if st.kind == .regular then size := some st.size
    if showP then put 2 (Ztool.Params.description o f size true)
    warn o 4 (Ztool.Params.description o f size false)
  let mem := if o.memLimit>0 then o.memLimit else (1 <<< (min 31 (o.longLog.getD 27)))
  let ext := suffix o
  let threads := if o.singleThread then 0 else o.threads
  let val (key : String) := Ztool.Params.bytesParam ((optArg o.args key).getD "")
  let numeric (key : String) := if val key == 0 then "" else " " ++ key ++ "=" ++ toString (val key)
  let adapt := match o.adaptRange with
    | some (lo,hi) => " --adapt=min=" ++ toString lo ++ ",max=" ++ toString hi
    | none => ""
  let lit := if o.args.contains "--no-compress-literals" then " --no-compress-literals" else if o.args.contains "--compress-literals" then " --compress-literals" else ""
  warn o 4 ("--format=" ++ ext ++ (if o.args.contains "--sparse" then " --sparse" else " --no-sparse") ++ (if o.args.contains "--no-dictID" then " --no-dictID" else "") ++ (if o.check then "" else " --no-check") ++ " --jobsize=" ++ toString (val "--jobsize") ++ adapt ++ (if o.args.contains "--row-match-finder" || o.args.contains "--no-row-match-finder" then " --row-match-finder" else "") ++ (if o.args.contains "--rsyncable" then " --rsyncable" else "") ++ numeric "--stream-size" ++ numeric "--size-hint" ++ numeric "--target-compressed-block-size" ++ lit ++ " --memory=" ++ toString mem ++ " --threads=" ++ toString threads ++ (if o.contentSize then " --content-size" else " --no-content-size") ++ "\n")
  warn o 5 ("set nb workers = " ++ toString threads ++ " \n")

def autoThreads (o : Options) : Job Options := letI := jobMonad; do
  if o.singleThread || o.threads != 0 then return o
  let logical := optArg o.args "--auto-threads" == some "logical"
  let cpu ← readFile "/proc/cpuinfo"
  let mut cores := 1
  if let .ok a := cpu then
    let rows := (((String.fromUTF8? ⟨a⟩).getD "").splitOn "\n\n").filter (!·.isEmpty)
    if logical then cores := max 1 rows.length else
      let mut uniq : List (String × String) := []
      for row in rows do
        let fields := row.splitOn "\n"
        let phy := (fields.find? (·.startsWith "physical id")).getD "0"
        let core := (fields.find? (·.startsWith "core id")).getD row
        if !uniq.contains (phy,core) then uniq := (phy,core)::uniq
      cores := max 1 uniq.length
  warn o 3 ("Note: " ++ toString cores ++ (if logical then " logical" else " physical") ++ " core(s) detected \n")
  return {o with threads := cores}

def run (enc : Encoder) (o : Options) (inputNames : List String) : Job UInt32 := letI := jobMonad; do
  let names := if inputNames.isEmpty then ["-"] else inputNames
  let o ← autoThreads o
  let stdin := names.contains "-"
  let comp := o.mode == "compress"
  if stdin && !o.force && ((← isTerminal 0) || o.args.contains "--fake-stdin-is-console") then
    warn o 1 "stdin is a console, aborting\n"
    return 1
  if comp && !o.stdout && !o.force && o.output.isNone && stdin && ((← isTerminal 1) || o.args.contains "--fake-stdout-is-console") then
    warn o 1 "stdout is a console, aborting\n"
    return 1
  if o.patch && names.length>1 then return ← (failed o {} "error : can't use --patch-from=# on multiple files \n").thenDo (fun t => .ret t.status)
  if o.mode == "decompress" && o.args.contains "--show-default-cparams" then
    warn o 1 "error : can't use --show-default-cparams in decompression mode \n"
    return 1
  if comp then precompression o names
  let allStd := (o.stdout || (names == ["-"] && o.output.isNone)) && o.mode != "test"
  if allStd && o.remove then warn o 3 "Note: src files are not removed when output is stdout \n"
  if o.singleThread && o.args.any (·.startsWith "--adapt") then
    warn o 1 "zstd: error 1 : Adaptive mode is not compatible with single thread mode \n \n"
    return 1
  if o.singleThread && o.args.contains "--rsyncable" then
    warn o 1 "zstd: error 1 : Rsyncable mode is not compatible with single thread mode \n \n"
    return 1
  if (comp && (Ztool.Params.invalid o.args || (Ztool.Params.bytesParam ((optArg o.args "--target-compressed-block-size").getD "")) > 131072)) || (o.memLimit > 0 && o.memLimit < 1024 && !comp) || (o.longLog.any (fun k => k>31 || (k>0 && k<10)) && comp) then
    warn o 1 "zstd: error 11 : Parameter is out of bound \n"
    return 11
  let dr ← dictionary o
  let .ok dict := dr | do
    let .error code := dr | return 1
    return code
  if !Ztool.Decode.dictValid dict o.patch then
    warn o 1 "zstd: error 11 : Allocation error : not enough memory \n"
    return 11
  if comp && o.patch && stdin && o.streamSize.getD 0 == 0 then
    warn o 1 "zstd: error 42 : Using --patch-from with stdin requires --stream-size \n"
    return 42
  let multi := names.length>1
  let shared := !allStd && o.mode !="test" && o.output.isSome && multi
  if multi && allStd then
    warn o 3 "zstd: WARNING: all input files will be processed and concatenated into stdout. \nThe concatenated output CANNOT regenerate original file names nor directory structure. \n"
  if shared then
    let dest := o.output.getD ""
    if !(← concatOK o names dest) then return 1
    if !(← prepareOutput o dest none stdin) then return 1
    let r ← writeFile dest #[] false
    if let .err e := r then
      warn o 1 ("zstd: " ++ dest ++ ": " ++ strerror e ++ "\n")
      return 1
  let trace := optArg o.args "--trace"
  if let some p := trace then
    let mut fresh := true
    if let .ok st ← stat p then fresh := st.size==0
    let _ ← writeFile p (if fresh then traceHeader.toUTF8.data else #[]) true
  let progress := !o.args.contains "--no-progress" && (o.args.contains "--progress" || o.args.contains "--fake-stderr-is-console" || (← isTerminal 2))
  let mut totals : Totals := {}
  for (n,i) in names.zipIdx do
    totals ← handleOne enc o dict n i names.length shared stdin progress trace totals
    if totals.status > 1 then return totals.status
  if o.outDir.isSome && !o.mirror && multi && o.output.isNone && !allStd then
    let ns := (names.map (fun f => (f.splitOn "/").getLast?.getD "" )).mergeSort
    for (x,y) in ns.zip (ns.drop 1) do
      if x == y then warn o 2 ("WARNING: Two files have same filename: " ++ x ++ "\n")
  if multi && totals.count>0 && (!allStd || progress || o.verbosity>=3) then
    if progress && o.verbosity>=2 then put 2 ("\r" ++ spaces 79 ++ "\r")
    warn o 2 (manySummary comp totals.count totals.before totals.after)
  return totals.status

end Ztool.Driver
