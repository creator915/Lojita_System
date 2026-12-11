import LojitaCtx.Posix.Types
import LojitaCtx.Posix.PolyOp
import Ztool.Types
import Ztool.Fs
import Ztool.Display
namespace Ztool.Bench
open LojitaCtx.Posix Ztool.Types Ztool.Fs

abbrev Encoder := Options → Data → Data → Bool → Data
abbrev Decoder := Options → Data → Data → Except String Data
abbrev Blocks := Array Data

structure Controls where
  first : Int
  last : Option Int := none
  seconds : Nat := 3
  blockBytes : Nat := 0
  separately : Bool := false
  decodeOnly : Bool := false
  percent : Nat := 50
  volumeDelta : Int := 0
  deriving Inhabited

-- A short option can be followed immediately by the next short option.
def digits (cs : List Char) (acc : Nat := 0) : Nat × List Char :=
  match cs with
  | [] => (acc, [])
  | c :: more =>
    if c.isDigit then digits more (10 * acc + c.toNat - '0'.toNat)
    else (acc, cs)

def levelArg (cs : List Char) : Option Int × List Char := Id.run do
  let neg := cs.head? == some '-'
  let body := if neg then cs.drop 1 else cs
  if !(body.head?.any Char.isDigit) then return (none, cs)
  let (n, rest) := digits body
  return (some (if neg then -(Int.ofNat n) else Int.ofNat n), rest)

def blockArg (n : Nat) (cs : List Char) : Nat × List Char :=
  match cs with
  | c :: more =>
    let exp := match c with
      | 'K' | 'k' => 1
      | 'M' | 'm' => 2
      | 'G' | 'g' => 3
      | _ => 0
    if exp == 0 then (n, cs) else
      let rest := match more with
        | 'i' :: 'B' :: tail | 'B' :: tail => tail
        | _ => more
      (n * 1024^exp, rest)
  | [] => (n, [])

def scanGroup : Nat → List Char → Controls → Controls
  | 0, _, p => p
  | _+1, [], p => p
  | k+1, c :: cs, p =>
    match c with
    | 'b' | 'e' =>
      let (lvl, rest) := levelArg cs
      let p' := match lvl with
        | none => p
        | some x => if c == 'b' then {p with first := x} else {p with last := some x}
      scanGroup k rest p'
    | 'i' | 'B' | 'P' =>
      if cs.head?.any Char.isDigit then
        let (v, rest) := digits cs
        if c == 'B' then
          let (n, tail) := blockArg v rest
          scanGroup k tail {p with blockBytes := n}
        else if c == 'i' then scanGroup k rest {p with seconds := v}
        else scanGroup k rest {p with percent := min 100 v}
      else scanGroup k cs p
    | 'q' => scanGroup k cs {p with volumeDelta := p.volumeDelta - 1}
    | 'v' => scanGroup k cs {p with volumeDelta := p.volumeDelta + 1}
    | 'd' => scanGroup k cs {p with decodeOnly := true}
    | 'S' => scanGroup k cs {p with separately := true}
    | 'D' | 'o' => p
    | _ => scanGroup k cs p

def scanArgs : List String → Controls → Controls
  | [], p => p
  | "--" :: _, p => p
  | "-D" :: _ :: more, p | "-o" :: _ :: more, p => scanArgs more p
  | "--quiet" :: more, p => scanArgs more {p with volumeDelta := p.volumeDelta - 1}
  | "--verbose" :: more, p => scanArgs more {p with volumeDelta := p.volumeDelta + 1}
  | "--decompress" :: more, p => scanArgs more {p with decodeOnly := true}
  | arg :: more, p =>
    let p' := match arg.toList with
      | '-' :: '-' :: _ => p
      | '-' :: cs => scanGroup cs.length cs p
      | _ => p
    scanArgs more p'

def controls (o : Options) : Controls :=
  scanArgs o.args {first := o.level, decodeOnly := o.mode == "decompress"}

-- Keep file boundaries. Never cut the middle of a frame in decode-only mode.
def splitBlocks (files : Blocks) (blockBytes : Nat) : Blocks := Id.run do
  if blockBytes == 0 then return files
  let mut result := #[]
  for file in files do
    if file.size ≤ blockBytes then result := result.push file
    else
      let count := (file.size - 1) / blockBytes + 1
      for i in [:count] do
        let off := i * blockBytes
        result := result.push (file.extract off (min (off + blockBytes) file.size))
  return result

def byteCount (blocks : Blocks) : Nat :=
  blocks.foldl (fun n b => n + b.size) 0

-- Deterministic mix of runs and pseudorandom literals. Generate outside the timers.
def generated (size percent : Nat) : Data := Id.run do
  let mut bytes : Data := Array.emptyWithCapacity size
  let mut state : UInt32 := 333
  for group in [:(size + 99) / 100] do
    let n := min 100 (size - 100 * group)
    let runLength := min n percent
    let repeated := UInt8.ofNat (group % 16)
    for _ in [:runLength] do bytes := bytes.push repeated
    for _ in [runLength:n] do
      state := state * 1664525 + 1013904223
      bytes := bytes.push ((state >>> 24).toUInt8)
  return bytes

def encodeBlocks (enc : Encoder) (o : Options) (dict : Data) (input : Blocks) : Blocks :=
  input.map fun b => enc o b dict true

def decodeBlocks (dec : Decoder) (o : Options) (dict : Data) (frames : Blocks) :
    Except String Blocks :=
  frames.mapM fun b => dec o b dict

def tick : Job (Ret Nat) := letI := jobMonad; do
  Ztool.Fs.call (.getAttr (.clock false))
    (show Cap.clockCap ∈ CoreCaps from .tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

inductive Failure where
  | codec (detail : String)
  | clock (detail : String)

structure Sample (α : Type) where
  result : α
  passes : Nat
  nanos : Nat

-- The pass is applied to its input *inside* the timed loop, not supplied as
-- an already computed value. Branch on its result before asking for the end
-- timestamp. Only the most recent batch is retained.
@[noinline] def measureLoop {α β : Type} (pass : α → Except String β) (input : α)
    (budget start : Nat) (fuel prev runs stalled : Nat) :
    Job (Except Failure (Sample β)) := letI := jobMonad; do
  match pass input with
  | .error e => return .error (.codec e)
  | .ok result =>
    let .ok stop ← tick | return .error (.clock "could not read monotonic clock")
    if stop < prev then return .error (.clock "monotonic clock went backwards")
    let elapsed := stop - start
    if elapsed ≥ budget then
      return .ok {result := result, passes := runs + 1, nanos := elapsed}
    let stalls := if stop == prev then stalled + 1 else 0
    if stalls ≥ 128 then return .error (.clock "monotonic clock did not advance")
    match fuel with
    | 0 => return .error (.clock "monotonic clock did not advance")
    | n+1 => measureLoop pass input budget start n stop (runs+1) stalls

def measure {α β : Type} (seconds : Nat) (pass : α → Except String β) (input : α) :
    Job (Except Failure (Sample β)) := letI := jobMonad; do
  let .ok start ← tick | return .error (.clock "could not read monotonic clock")
  let budget := seconds * 1000000000
  -- At least one pass even for -i0; no minimum sleep, synthetic duration or
  -- fixed repetition count. 128 consecutive equal clock readings are an error
  -- for positive budgets, so this structural bound covers every advancing run.
  measureLoop pass input budget start ((budget + 1) * 128) start 0 0

def ratioText (raw packed : Nat) : String :=
  if packed == 0 then "n/a" else
    let places := if raw < packed * 10 then 3 else if raw < packed * 100 then 2
                  else if raw < packed * 1000 then 1 else 0
    Ztool.Display.fixedRatio raw packed places

-- Decimal MB/s; ns/s divided by bytes/MB gives a factor of 1000.
def rateText (raw : Nat) (s : Sample α) (places : Nat) : String :=
  if s.nanos == 0 then "n/a"
  else Ztool.Display.fixedRatio (raw * s.passes * 1000) s.nanos places

def sourceLine (label : String) (raw : Nat) : String :=
  let short := String.ofList (label.toList.drop (label.length - 17))
  " |-" ++ Ztool.Display.nameWidth short 17 ++ " :" ++ Ztool.Display.width (toString raw) 10 ++ " -> "

def sizeLine (label : String) (raw packed : Nat) : String :=
  sourceLine label raw ++ Ztool.Display.width (toString packed) 9 ++ " (x" ++ ratioText raw packed ++ ")"

def speedField (r : String) : String := Ztool.Display.width r 6 ++ " MB/s"

def banner (o : Options) (p : Controls) (raw : Nat) : Job Unit := letI := jobMonad; do
  if o.verbosity == 1 then
    put 1 s!"bench 1.6.0 : input {raw} bytes, {p.seconds} seconds, {p.blockBytes/1024} KB chunks\n"
  else if o.verbosity ≥ 2 then
    put 1 ("\r" ++ String.ofList (List.replicate 70 ' ') ++ "\r")

def finishLine (o : Options) (label : String) (raw packed : Nat) (encodeRate : Option String)
    (decodeRate : String) : Job Unit := letI := jobMonad; do
  if o.verbosity == 1 then
    let tag := "-" ++ Ztool.Display.nameWidth (toString o.level) 3
    let size := Ztool.Display.width (toString packed) 10 ++ " (" ++ ratioText raw packed ++ ")"
    let c := encodeRate.elim "" fun r => " " ++ speedField r
    put 1 (tag ++ " " ++ size ++ c ++ " " ++ speedField decodeRate ++ "  " ++ label ++ "\n")
  else if o.verbosity ≥ 2 then
    let c := encodeRate.elim "" fun r => ", " ++ speedField r
    put 1 ("\r" ++ sizeLine label raw packed ++ c ++ ", " ++ speedField decodeRate ++
      "\r" ++ Ztool.Display.width (toString o.level) 2 ++ "#\n")

-- At silent verbosity the exit status still records the failure.
def diagnostic (o : Options) (s : String) : Job Unit := letI := jobMonad; do
  if o.verbosity > 0 then put 2 s

def failRun (o : Options) (decodeOnly : Bool) (why : Failure) : Job UInt32 := letI := jobMonad; do
  match why with
  | .clock detail => diagnostic o ("Benchmark error: " ++ detail ++ "\n")
  | .codec detail =>
    if decodeOnly then
      diagnostic o "Error 32 : Error while trying to assess decompressed size: data may be invalid \n"
    else diagnostic o ("Benchmark decompression error: " ++ detail ++ "\n")
  return 1

def decoderOptions (o : Options) : Options :=
  {o with mode := "decompress", passThrough := some false}

def roundTrip (o : Options) (p : Controls) (dict : Data) (label : String) (raw : Nat)
    (input : Blocks) (enc : Encoder) (dec : Decoder) : Job UInt32 := letI := jobMonad; do
  if o.verbosity ≥ 2 then put 1 (sourceLine label raw)
  let c ← measure p.seconds (fun blocks => .ok (encodeBlocks enc o dict blocks)) input
  match c with
  | .error e => failRun o false e
  | .ok compressed =>
    let packed := byteCount compressed.result
    let cr := rateText raw compressed (if o.verbosity == 1 then 2 else 1)
    if o.verbosity ≥ 2 then put 1 ("\r" ++ sizeLine label raw packed ++ ", " ++ speedField cr ++ " ")
    let d ← measure p.seconds (decodeBlocks dec (decoderOptions o) dict) compressed.result
    match d with
    | .error e => failRun o false e
    | .ok decoded =>
      -- Outside both timed sections: compare every byte, not just the lengths.
      if decoded.result != input then
        diagnostic o "Benchmark error: decompressed data does not match input\n"
        return 1
      finishLine o label raw packed (some cr) (rateText raw decoded 1)
      return 0

def decodeFrames (o : Options) (p : Controls) (dict : Data) (label : String) (first : Bool)
    (frames : Blocks) (expected : Option Blocks) (dec : Decoder) : Job UInt32 := letI := jobMonad; do
  let d ← measure p.seconds (decodeBlocks dec (decoderOptions o) dict) frames
  match d with
  | .error e => failRun o true e
  | .ok decoded =>
    if let some original := expected then
      if decoded.result != original then
        diagnostic o "Benchmark error: decompressed data does not match input\n"
        return 1
    let raw := byteCount decoded.result
    if first then banner o p raw
    finishLine o label raw (byteCount frames) none (rateText raw decoded 1)
    return 0

def clampLevel (n : Int) : Int := max (-131072) (min 22 n)

def runGroup (o : Options) (p : Controls) (dict : Data) (label : String)
    (files : Blocks) (synthetic : Bool) (enc : Encoder) (dec : Decoder) :
    Job UInt32 := letI := jobMonad; do
  let blocks := if p.decodeOnly && !synthetic then files else splitBlocks files p.blockBytes
  let raw := byteCount blocks
  if !p.decodeOnly then banner o p raw
  let start := clampLevel p.first
  let stop := clampLevel (p.last.getD start)
  for i in [:(stop - start).toNat + 1] do
    let lvl := start + Int.ofNat i
    let opts := {o with mode := "compress", level := lvl}
    let rc ← if p.decodeOnly then
        -- A supplied file is *already* a compressed stream. Only the
        -- no-file synthetic workload needs a frame made outside the timer.
        let frames := if synthetic then encodeBlocks enc opts dict blocks else blocks
        decodeFrames opts p dict label (i == 0) frames (if synthetic then some blocks else none) dec
      else roundTrip opts p dict label raw blocks enc dec
    if rc != 0 then return rc
  return 0

def readInput (name : String) : Job (Ret Data) := letI := jobMonad; do
  if name == "-" then readFd 0 else readFile name

def runFiles (o : Options) (p : Controls) (dict : Data) (names : List String)
    (enc : Encoder) (dec : Decoder) : Job UInt32 := letI := jobMonad; do
  let mut files : Blocks := #[]
  let mut failed := false
  for name in names do
    match ← readInput name with
    | .ok bytes =>
      if o.verbosity ≥ 2 then put 1 ("Loading " ++ name ++ "...       \r")
      files := files.push bytes
    | _ => failed := true
  if failed then
    diagnostic o "Error loading files"
    return 15
  let label := match names with
    | [name] => name
    | _ => s!"{names.length} files"
  runGroup o p dict label files false enc dec

/-- The codec arguments are options, source bytes, dictionary bytes, and
    (for compression) the fact that the in-memory source size is known. -/
def run (o : Options) (names : List String)
    (enc : Options → Data → Data → Bool → Data)
    (dec : Options → Data → Data → Except String Data) : Job UInt32 := letI := jobMonad; do
  let p := controls o
  -- Do not apply -q twice when the caller has already parsed verbosity.
  let o := if o.verbosity == 2 then {o with verbosity := 2 + p.volumeDelta} else o
  let mut dict : Data := #[]
  if let some d := o.dict then
    match ← readInput d with
    | .ok bytes => dict := bytes
    | _ =>
      diagnostic o "Error loading dictionary\n"
      return 15
  if names.isEmpty then
    let label := s!"Synthetic {p.percent}%"
    return ← runGroup o p dict label #[generated 10000000 p.percent] true enc dec
  if p.separately then
    let mut status : UInt32 := 0
    for name in names do
      let rc ← runFiles o p dict [name] enc dec
      status := max status rc
    return status
  runFiles o p dict names enc dec

end Ztool.Bench
