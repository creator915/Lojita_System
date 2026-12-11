import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Syscall
import Seven.Types
import Seven.Lz
namespace Seven.Bench
open LojitaCtx.Posix Seven.Types

private abbrev F := FreeSys CoreCaps
private abbrev Bm := ExceptT String F
private def hIo : .fdIoCap ∈ CoreCaps := .head _
private def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
private def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

private def sendAux (fd : Fd) (xs : Bytes) : Nat → F Bool
  | 0 => pure xs.isEmpty
  | fuel+1 => do
    if xs.isEmpty then return true
    let r : Ret Nat ← FreeSys.call (PolyOp.mutate (.stream fd xs.toByteArray none)).toSys hIo
    match r with
    | .ok n =>
      if n == 0 || n > xs.length then return false
      sendAux fd (xs.drop n) fuel
    | .err .EINTR => sendAux fd xs fuel
    | .wouldBlock _ =>
      let p ← FreeSys.call (PolyOp.await (.poll [{fd := fd, events := 4}] (some 1000) false)).toSys hIo
      match p with
      | .ok masks =>
        if masks.any (fun m => m &&& 4 != 0) then sendAux fd xs fuel else return false
      | .err .EINTR => sendAux fd xs fuel
      | _ => return false
    | _ => return false

private def send (fd : Fd) (s : String) : F Bool :=
  let xs := b s
  sendAux fd xs (xs.length+32)

private def put (s : String) : Bm Unit := do
  if !(← liftM (send 1 s)) then throw "Write error"

private def readFd (fd : Fd) (left : Nat) (buf : Array UInt8) : Nat → F (Array UInt8)
  | 0 => pure buf
  | fuel+1 => do
    if left == 0 then return buf
    let r : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream fd (min 4096 left) none)).toSys hIo
    match r with
    | .ok x =>
      if x.size == 0 || x.size > left then return buf
      readFd fd (left-x.size) (buf ++ x.data) fuel
    | .err .EINTR => readFd fd left buf fuel
    | _ => return buf

-- Hardware counters are optional. On non-Linux/proc-less systems missing
-- fields remain missing, rather than substituting some benchmark host's data.
private def readPath (path : String) (limit : Nat) : F (Array UInt8) := do
  let r ← FreeSys.call (PolyOp.acquire (.openFile none (b path) {access := .readOnly, cloexec := true} 0)).toSys hFs
  match r with
  | .ok fd =>
    let xs ← readFd fd limit #[] (limit+8)
    let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
    return xs
  | _ => return #[]

private def readText (path : String) (limit := 8192) : F String := do
  return (str (← readPath path limit).toList).trimAscii.toString

private def words (s : String) := ((s.replace "\t" " ").splitOn " ").filter (!·.isEmpty)
private def field (s key : String) : Option String :=
  (s.splitOn "\n").findSome? fun line =>
    match line.splitOn ":" with
    | k :: v :: vs => if k.trimAscii.toString == key then some ((String.intercalate ":" (v::vs)).trimAscii.toString) else none
    | _ => none
private def firstNat (s : String) : Option Nat := (words s).head? >>= String.toNat?
private def pad (w : Nat) (s : String) := String.ofList (List.replicate (w-s.length) ' ') ++ s
private def optNat (n : Option Nat) := (n.map toString).getD "-"

private def fromAux (a : Array UInt8) (width key : Nat) : Option Nat :=
  (List.range (a.size/(2*width))).findSome? fun i =>
    let pos := i*2*width
    if getLE a pos width == key then some (getLE a (pos+width) width) else none

private def cpuRange (s : String) : Option (Nat × Nat) :=
  match s.splitOn "-" with
  | [one] => one.toNat?.map fun n => (n,1)
  | [lo,hi] => do
    let l ← lo.toNat?
    let h ← hi.toNat?
    if h < l then none else some (l,h+1-l)
  | _ => none

private structure Host where
  count : Nat
  cpu : Nat
  os : String
  model : String
  ident : String
  page : Option Nat
  thp : String
  hw1 : Option Nat
  hw2 : Option Nat
  mb : Option Nat
  ticks : Option Nat

private def readHost : F Host := do
  let sys : Ret SysInfo ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv
  let status ← readText "/proc/self/status"
  let ranges := (((field status "Cpus_allowed_list").getD "").splitOn ",").filterMap cpuRange
  let count := ranges.foldl (fun n r => n+r.2) 0
  let (nc,os,rel,mach) := match sys with
    | .ok s => (s.cpuCount, str s.sysname, str s.release, str s.machine)
    | _ => (count,"","","")
  let ver ← readText "/proc/sys/kernel/version" 512
  let info ← readText "/proc/cpuinfo"
  let id? : Option Nat := do
    let fam ← field info "cpu family" >>= String.toNat?
    let m ← field info "model" >>= String.toNat?
    let st ← field info "stepping" >>= String.toNat?
    return ((fam-min fam 15) <<< 20) + ((m/16) <<< 16) + ((min fam 15) <<< 8) + ((m%16) <<< 4) + st
  let av ← readPath "/proc/self/auxv" 1024
  let width := if mach.endsWith "64" || mach == "" then 8 else 4
  let pages := fromAux av width 6
  let thp ← readText "/sys/kernel/mm/transparent_hugepage/enabled" 128
  let mode := (words thp).find? (fun w => w.startsWith "[" && w.endsWith "]")
  let ram ← readText "/proc/meminfo" 1024
  return {
    count := max 1 (if count == 0 then nc else if nc == 0 then count else min nc count)
    cpu := (ranges.head?.map Prod.fst).getD 0
    os := String.intercalate " : " ([os,rel,ver,mach].filter (!·.isEmpty))
    model := ((field info "model name").orElse fun _ => field info "Hardware").getD ""
    ident := (id?.map (fun n => String.ofList ((hexN 8 n).toList.dropWhile (· == '0')))).getD ""
    page := pages.map (· / 1024)
    thp := (mode.map fun w => String.ofList ((w.toList.drop 1).take (w.length-2))).getD "-"
    hw1 := fromAux av width 16
    hw2 := fromAux av width 26
    mb := (field ram "MemTotal" >>= firstNat).map (· / 1024)
    ticks := (fromAux av width 17).filter (fun hz => 0 < hz && hz <= 1000000)
  }

private def clock : Bm Nat := do
  let r : Ret Nat ← liftM <| FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock
  match r with
  | .ok t => return t
  | _ => throw "Monotonic clock unavailable"

private def processNs (ticks : Option Nat) : F (Option Nat) := do
  let some hz := ticks | return none
  let s ← readText "/proc/self/stat" 2048
  -- comm can itself contain spaces or a ')'. The suffix starts at field 3.
  let fs := words (((s.splitOn ") ").getLast?).getD "")
  return do
    let u ← fs[11]? >>= String.toNat?
    let k ← fs[12]? >>= String.toNat?
    return (u+k)*1000000000/hz

private def invalid := "E_INVALIDARG : One or more arguments are invalid"

private def passes (o : Options) : Except String Nat :=
  let args := (if o.arc.isEmpty then [] else [o.arc]) ++ o.names
  match args with
  | [] => .ok 1
  | s :: rest => match s.toNat? with
    | some n =>
      if n > 0xffffffff then .error s
      else match rest with | [] => .ok n | t::_ => .error t
    | none => .error s

private def withoutEq (s : String) := if s.startsWith "=" then (s.drop 1).toString else s
private def dictVal (s : String) : Option Nat := do
  let raw := withoutEq s.toLower
  if let some e := raw.toNat? then
    if e <= 32 then return 1 <<< e else none
  else
    let digits := raw.toList.takeWhile Char.isDigit
    let n ← (String.ofList digits).toNat?
    let k ← match String.ofList (raw.toList.drop digits.length) with
      | "b" => some 0
      | "k" | "kb" | "kib" => some 10
      | "m" | "mb" | "mib" => some 20
      | "g" | "gb" | "gib" => some 30
      | _ => none
    let d := n <<< k
    if 0 < d && d <= 0x100000000 then return d else none

private inductive Kind | lzma | lzma2 | crc32
  deriving BEq, Inhabited
private structure Config where
  workers : Nat := 1
  dict : Option Nat := none
  kinds : List Kind := [.lzma]

private def parse (cpus : Nat) (switches : List String) : Except String Config := do
  let mut cfg : Config := {workers := cpus}
  for sw in switches do
    let s := sw.toLower
    if s.startsWith "-mmt" then
      let v := withoutEq (s.drop 4).toString
      if v == "on" || v.isEmpty then cfg := {cfg with workers := cpus}
      else if v == "off" then cfg := {cfg with workers := 1}
      else if let some n := v.toNat? then
        if n > 1024 then throw invalid
        cfg := {cfg with workers := max 1 n}
      else throw invalid
    else if s.startsWith "-md" then
      let some n := dictVal (s.drop 3).toString | throw invalid
      cfg := {cfg with dict := some n}
    else if s.startsWith "-mm" then
      let k := withoutEq (s.drop 3).toString
      let kinds ← match k with
        | "lzma" | "lzma1" => pure [Kind.lzma]
        | "lzma2" => pure [Kind.lzma2]
        | "crc32" => pure [Kind.crc32]
        | "*" => pure [Kind.lzma,Kind.lzma2,Kind.crc32]
        | _ => throw invalid
      cfg := {cfg with kinds := kinds}
    else if s.startsWith "-m" then throw invalid
  -- CPU-bound jobs. Report the actual worker count, not an oversubscribed
  -- requested count. Bound the simultaneously live Lean list workspaces.
  return {cfg with workers := max 1 (min 32 (min cpus cfg.workers))}

private def echoLine (switches : List String) :=
  let opts := (switches.filter (fun s => s.toLower.startsWith "-m")).map fun s => (s.drop 2).toString
  if opts.isEmpty then "" else " " ++ String.intercalate " " opts ++ "\n"

private def xstep (x : UInt32) : UInt32 :=
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 17)
  x ^^^ (x <<< 5)

-- These tasks compute only pure values. Clock, telemetry and output stay in F.
private def batch {α : Type} (lanes : Nat) (f : Nat → α) : Array α := Id.run do
  if lanes == 1 then return #[f 0]
  let mut tasks := #[]
  for i in [:lanes] do tasks := tasks.push (Task.spawn (fun _ => f i))
  let mut vals := #[]
  for task in tasks do vals := vals.push task.get
  return vals

private def currentMHz (cpu : Nat) : F (Option Nat) := do
  let s ← readText ("/sys/devices/system/cpu/cpu" ++ toString cpu ++ "/cpufreq/scaling_cur_freq") 32
  if let some khz := s.toNat? then return some ((khz+500)/1000)
  let c ← readText "/proc/cpuinfo" 4096
  return do
    let mhz ← field c "cpu MHz"
    (mhz.splitOn ".").head? >>= String.toNat?

private def warm (x : Nat) : UInt32 := Id.run do
  let mut v := UInt32.ofNat x ||| 1
  for _ in [:32768] do v := xstep v
  return v

private def frequencies (h : Host) (lanes : Nat) : Bm Unit := do
  put (toString lanes ++ "T CPU Freq (MHz):")
  for i in [:7] do
    let ns ← clock
    let vs := batch lanes (fun l => warm (ns+i+l))
    if vs.any (· == 0) then throw "CPU calibration failed"
    let mhz ← liftM (currentMHz h.cpu)
    if mhz.isNone then
      put "  unavailable"
      break
    put ("  " ++ optNat mhz)
  put "\n"

private def hostHeader (h : Host) (threads : Nat) : Bm Unit := do
  put ("Compiler:  Lean 4\n" ++ (if h.os.isEmpty then "" else h.os ++ "\n") ++
    "PageSize:" ++ optNat h.page ++ "KB THP:" ++ h.thp ++ " hwcap:" ++ optNat h.hw1 ++
    " hwcap2:" ++ optNat h.hw2 ++ "\n" ++
    (if h.model.isEmpty then "" else h.model ++ "\n") ++
    (if h.ident.isEmpty then "" else "(" ++ h.ident ++ ")\n") ++ "\n")
  frequencies h 1
  if threads > 1 then frequencies h (max 2 (threads/2))
  put ("\nRAM size: " ++ pad 7 (optNat h.mb) ++ " MB,  # CPU hardware threads: " ++ pad 3 (toString h.count) ++ "\n")

private structure Stamp where
  wall : Nat
  cpu : Option Nat

private def cpuTime (h : Host) (workers : Nat) : F (Option Nat) := do
  if workers == 1 then
    let s ← readText "/proc/thread-self/schedstat" 128
    if let some n := firstNat s then return some n
  processNs h.ticks

private def beginTime (h : Host) (workers : Nat) : Bm Stamp := do
  let cpu ← liftM (cpuTime h workers)
  return {wall := ← clock, cpu := cpu}

private def endTime (h : Host) (workers : Nat) (start : Stamp) : Bm Stamp := do
  let stop ← clock
  let cpu ← liftM (cpuTime h workers)
  if stop <= start.wall then throw "Monotonic clock did not advance"
  let delta := do
    let a ← start.cpu
    let b ← cpu
    if b > a then some (b-a) else none
  return ⟨stop-start.wall,delta⟩

-- A reproducible mixture of literals, short-distance copies, and copies from
-- anywhere in the requested dictionary. Use independent input for each lane.
private def corpus (n dict seed : Nat) : Bytes := Id.run do
  let mut a : Array UInt8 := Array.emptyWithCapacity n
  let mut x := UInt32.ofNat seed ||| 1
  for _ in [:n] do
    if a.size == n then break
    x := xstep x
    if a.size > 0 && x % 4 != 0 then
      let w := min a.size (if x &&& 4 == 0 then min 256 dict else dict)
      let d := 1+(x >>> 8).toNat % w
      x := xstep x
      let len := min (n-a.size) (3+x.toNat%62)
      for _ in [:len] do a := a.push a[a.size-d]!
    else
      let len := min (n-a.size) (1+x.toNat%32)
      for _ in [:len] do
        x := xstep x
        a := a.push x.toUInt8
  return a.toList

private def lzProps (dict : Nat) (lz2 : Bool) : Bytes :=
  if !lz2 then 0x5d :: le 4 (min dict 0xffffffff)
  else
    let k := (List.range 40).find? fun i => (2+i%2) <<< (i/2+11) >= dict
    [UInt8.ofNat (k.getD 40)]

private structure Sample where
  bytes : Nat := 0
  commands : Nat := 0
  wall : Nat := 0
  cpu : Option Nat := some 0

private def Sample.add (s t : Sample) : Sample :=
  ⟨s.bytes+t.bytes,s.commands+t.commands,s.wall+t.wall,
   (do let a ← s.cpu; let b ← t.cpu; return a+b)⟩

private def rounded (x y : Nat) := (x + y/2)/y
private def Sample.speed (s : Sample) (unit : Nat) := rounded (s.bytes*1000000000) (unit*s.wall)
private def Sample.usage (s : Sample) := s.cpu.map fun t => rounded (100*t) s.wall
private def Sample.rating (s : Sample) := rounded (1000*s.commands) s.wall
private def Sample.perCpu (s : Sample) := s.cpu.bind fun t =>
  if t == 0 then none else some (rounded (1000*s.commands) t)

private def lzMeasures (h : Host) (workers dict nonce : Nat) (lz2 : Bool) : Bm (Sample × Sample) := do
  -- List-backed buffers are much larger than packed bytes. Limit the sample
  -- per lane, not the byte count used to calculate the reported throughput.
  let perLane := min (min 524288 (2097152/workers)) (max 65536 (dict+16384))
  let n := perLane/2
  let inputs := batch workers fun i =>
    let seed := nonce + (2*i+1)*2246822519
    (corpus (n-1) dict seed, corpus (n-1) dict (seed+2246822519))
  if inputs.any (fun (a,b) => a.length+1 != n || b.length+1 != n) then throw "Benchmark generator error"
  let props := lzProps dict lz2
  let start ← beginTime h workers
  -- A one-byte frame tag depends on the observed start time. This keeps the
  -- pure compressor causally inside the timed FreeSys continuation.
  let tag := UInt8.ofNat start.wall
  let packed := batch workers fun i =>
    let (a,b) := inputs[i]!
    (Seven.Lz.encode (tag::a) lz2, Seven.Lz.encode (tag::b) lz2)
  if packed.any (fun (a,b) => a.isEmpty || b.isEmpty) then throw "Benchmark compression error"
  let enc ← endTime h workers start
  let start ← beginTime h workers
  -- Time selects the order of two independent packets, even with one worker.
  -- Both are decoded; the same number of bytes is measured either way.
  let swap := start.wall % 2 == 1
  let plain : Array ((Except String Bytes) × (Except String Bytes)) := batch workers fun i =>
    let p := packed[i]!
    let (a,b) := if swap then (p.2,p.1) else p
    (Seven.Lz.decode a props n lz2, Seven.Lz.decode b props n lz2)
  let bad := fun (r : Except String Bytes) => match r with | .error _ => true | .ok xs => xs.isEmpty
  if plain.any (fun (a,b) => bad a || bad b) then throw "Benchmark decompression error"
  let dec ← endTime h workers start
  -- Verification is outside the timed interval; every job has joined.
  for i in [:workers] do
    let p := inputs[i]!
    let (a,b) := if swap then (p.2,p.1) else p
    match plain[i]? with
    | some (Except.ok x, Except.ok y) => if x != (tag::a) || y != (tag::b) then throw "CRC Failed"
    | _ => throw "Benchmark decompression error"
  let size := workers*2*n
  let packSize := packed.foldl (fun acc (a,b) => acc+a.length+b.length) 0
  let d := dict.log2-18
  -- 7-Zip-style normalized instruction estimates, not hardware counters.
  return (⟨size,size*(870+5*d*d),enc.wall,enc.cpu⟩,
          ⟨size,190*packSize+4*size,dec.wall,dec.cpu⟩)

private def side (s : Sample) (speed : Bool) : String :=
  (if speed then pad 10 (toString (s.speed 1024)) else "          ") ++
  pad 6 (optNat s.usage) ++ pad 7 (optNat s.perCpu) ++ pad 7 (toString s.rating)

private def lzHeader :=
  "                       Compressing  |                  Decompressing\n" ++
  "Dict     Speed Usage    R/U Rating  |      Speed Usage    R/U Rating\n" ++
  "         KiB/s     %   MIPS   MIPS  |      KiB/s     %   MIPS   MIPS\n\n"

private def dictionaries (last : Nat) : List Nat :=
  let lg := last.log2
  let first := min 22 lg
  (List.range (lg-first)).map (fun i => 1 <<< (i+first)) ++ [last]

private def lzBench (h : Host) (cfg : Config) (count : Nat) (lz2 : Bool) : Bm Unit := do
  put lzHeader
  let mut comp : Sample := {}
  let mut decomp : Sample := {}
  let ds := dictionaries (cfg.dict.getD (1 <<< 25))
  for pass in [:count] do
    for d in ds do
      put (pad 2 (toString d.log2) ++ ": ")
      let (c,u) ← lzMeasures h cfg.workers d (1+pass*2654435761+d) lz2
      comp := comp.add c
      decomp := decomp.add u
      put (side c true ++ "  | " ++ side u true ++ "\n")
  if count > 0 then
    let both := comp.add decomp
    let avgRate := rounded (comp.rating+decomp.rating) 2
    let avgUse := do let a ← comp.usage; let b ← decomp.usage; return rounded (a+b) 2
    let avgRU := do let a ← comp.perCpu; let b ← decomp.perCpu; return rounded (a+b) 2
    if both.bytes == 0 then throw "Empty benchmark sample"
    put ("----------------------------------  |  ------------------------------\n" ++
      "Avr:" ++ side comp false ++ "  | " ++ side decomp false ++ "\n" ++
      "Tot:          " ++ pad 6 (optNat avgUse) ++ pad 7 (optNat avgRU) ++ pad 7 (toString avgRate) ++ "\n")

private def bitCRC (x : UInt32) := (x >>> 1) ^^^ (if x &&& 1 == 0 then 0 else 0xedb88320)
private def byteCRC (x : UInt32) : UInt32 := Id.run do
  let mut v := x
  for _ in [:8] do v := bitCRC v
  return v
private def table : Array UInt32 := ((List.range 256).map (fun n => byteCRC (UInt32.ofNat n))).toArray

private def hashRounds (data : ByteArray) (rounds seed : Nat) : UInt32 := Id.run do
  let mut c := UInt32.ofNat seed ^^^ 0xffffffff
  for _ in [:rounds] do
    for i in [:data.size] do
      let idx := ((c ^^^ data[i]!.toUInt32) &&& 255).toNat
      c := (c >>> 8) ^^^ table[idx]!
  return c ^^^ 0xffffffff

-- Independent expected CRC for a repeated page, via GF(2) concatenation:
-- crc(x ++ y) = shiftBySizeOfY(crc(x)) XOR crc(y).
private def mxTimes (m : Array UInt32) (v : UInt32) : UInt32 := Id.run do
  let mut x := v
  let mut y : UInt32 := 0
  for i in [:32] do
    if x &&& 1 != 0 then y := y ^^^ m[i]!
    x := x >>> 1
  return y

private def refHash (page : Bytes) (pageLog totalLog : Nat) : Array UInt32 × UInt32 := Id.run do
  let mut m := ((List.range 32).map (fun i => byteCRC ((1 : UInt32) <<< UInt32.ofNat i))).toArray
  for _ in [:pageLog] do m := m.map (mxTimes m)
  let mut c := UInt32.ofNat (crc32 page)
  for _ in [:totalLog-pageLog] do
    c := mxTimes m c ^^^ c
    m := m.map (mxTimes m)
  return (m,c)

private def crcData (lg seed : Nat) : ByteArray × Bytes := Id.run do
  let k := min lg 10
  let mut x := UInt32.ofNat seed ||| 1
  let mut buf := ByteArray.emptyWithCapacity (1 <<< k)
  for _ in [:(1 <<< k)] do
    x := xstep x
    buf := buf.push x.toUInt8
  let page := buf.data.toList
  for _ in [:lg-k] do buf := buf ++ buf
  return (buf,page)

private def threadCases (n : Nat) : List Nat :=
  ((List.range n.log2).map (fun i => 1 <<< i)) ++
    (if n == (1 <<< n.log2) then [n] else [1 <<< n.log2,n])

private def crcMeasure (h : Host) (data : ByteArray) (m : Array UInt32) (expect : UInt32)
    (workers rounds seed : Nat) : Bm Sample := do
  let start ← beginTime h workers
  let frameSeed := seed+start.wall
  let values := batch workers fun i => hashRounds data rounds (frameSeed+i)
  -- Check every independently seeded stream against the polynomial identity;
  -- the measured calculation cannot be replaced by a single shared result.
  for i in [:workers] do
    if values[i]! != (mxTimes m (UInt32.ofNat (frameSeed+i)) ^^^ expect) then throw "CRC Failed"
  let dt ← endTime h workers start
  return ⟨workers*rounds*data.size,0,dt.wall,dt.cpu⟩

private def crcBench (h : Host) (cfg : Config) (count : Nat) : Bm Unit := do
  let last := (cfg.dict.getD (1 <<< 27)).log2
  -- Do not pretend to measure a huge buffer while repeatedly reading a tiny
  -- one. Reject a size above the live contiguous-buffer budget instead.
  if last > 27 then throw "E_OUTOFMEMORY : Not enough memory resources are available"
  let widths := threadCases cfg.workers
  put ("THRD" ++ String.join (widths.map fun n => pad 15 (toString n)) ++ "\n    " ++
    String.join (widths.map fun _ => " Usage       BW") ++ "\nSize" ++
    String.join (widths.map fun _ => "     %     MB/s") ++ "\n")
  for pass in [:count] do
    let first := min 10 last
    for k in [:last+1-first] do
      let lg := first+k
      put (pad 2 (toString lg) ++ ": ")
      let seed := pass*2654435761+lg+1
      let (data,page) := crcData lg seed
      if data.size != (1 <<< lg) then throw "Benchmark generator error"
      let total := max lg 18
      let (m,c) := refHash page (min lg 10) total
      for n in widths do
        let s ← crcMeasure h data m c n (1 <<< (total-lg)) seed
        put (pad 6 (optNat s.usage) ++ pad 9 (toString (s.speed 1048576)))
      put "\n"

private def bench (o : Options) (count : Nat) : Bm Unit := do
  let echo := echoLine o.switches
  if !echo.isEmpty then put echo
  let h ← liftM readHost
  let parsed := parse h.count o.switches
  let workers := match parsed with | .ok c => c.workers | _ => 1
  hostHeader h workers
  let cfg ← match parsed with | .error e => throw e | .ok c => pure c
  let status ← liftM (readText "/proc/self/status")
  let rss := (field status "VmRSS" >>= firstNat).map (fun kb => (kb+1023)/1024)
  put ("RAM usage: " ++ pad 6 (optNat rss) ++ " MB,  # Benchmark threads: " ++
    pad 6 (toString cfg.workers) ++ "\n\n")
  for k in cfg.kinds do
    if cfg.kinds.length > 1 then put (match k with | .lzma => "LZMA\n" | .lzma2 => "LZMA2\n" | .crc32 => "CRC32\n")
    match k with
    | .lzma => lzBench h cfg count false
    | .lzma2 => lzBench h cfg count true
    | .crc32 => crcBench h cfg count

/-- Run the benchmark after the caller has emitted the banner. All filesystem,
    clock and stream operations go through the frozen POSIX waist. -/
def run (o : Seven.Types.Options) : FreeSys CoreCaps UInt32 := do
  match passes o with
  | .error s =>
    let _ ← send 2 ("\n\nCommand Line Error:\nIncorrect number of benchmark iterations\n" ++ s ++ "\n")
    return 7
  | .ok count =>
    match ← (bench o count).run with
    | .ok () => return 0
    | .error e =>
      let _ ← send 2 ("\n\nSystem ERROR:\n" ++ e ++ "\n")
      return if e.startsWith "E_OUTOFMEMORY" then 8 else 2

end Seven.Bench
