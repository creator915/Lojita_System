import LojitaCtx.Posix.Types
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Syscall
import Lz.Types
import Lz.Platform
namespace Lz.Bench

open Lz.Types Lz.Platform LojitaCtx.Posix

private def spaces (n : Nat) : String := String.ofList (List.replicate n ' ')

private def leftPad (w : Nat) (s : String) : String :=
  spaces (w - s.length) ++ s

private def rightPad (w : Nat) (s : String) : String :=
  s ++ spaces (w - s.length)

/-- Fixed-point printf-style formatting, including leading fractional zeroes.
    Used on the exact ratios of byte, pass and nanosecond counters. -/
private def fixed (digits num den : Nat) : String :=
  let scale := 10^digits
  let n := num * scale
  let q := n / den
  let r := n % den
  let k := if den != 0 && (2*r > den || (2*r == den && q % 2 == 1)) then q+1 else q
  let frac := toString (k % scale)
  if digits == 0 then toString k else
    toString (k / scale) ++ "." ++ String.ofList (List.replicate (digits - frac.length) '0') ++ frac

private def sampleSize : Nat := 10000000
private def pageSize : Nat := 4194304

/-- Take a slice of an infinite periodic byte string (small temporary storage,
    logarithmically many bulk appends even for a multi-MB slice). -/
private def cycleSlice (pat : ByteArray) (off n : Nat) : ByteArray := Id.run do
  if n == 0 || pat.size == 0 then return ByteArray.empty
  let i := off % pat.size
  let stop := i + n
  let mut p := pat
  for _ in [:stop.log2 + 1] do
    if p.size >= stop then break
    p := p ++ p
  return p.extract i stop

/-- A varying printable-text region. Each four-byte window identifies its
    phase (by the space) and its word (by the three digits in base 26).
    The repeat distance 4 * 26^3 exceeds a block match offset. -/
private def variedSlice (off n : Nat) : ByteArray := Id.run do
  if n == 0 then return ByteArray.empty
  let skip := off % 4
  let words := min (26^3) ((skip + n + 3) / 4)
  let mut p := ByteArray.emptyWithCapacity (4*words)
  for j in [:words] do
    let w := ((off/4 + j)*199 + 17) % (26^3)
    p := (((p.push 32).push (65 + (w % 26).toUInt8)).push
      (65 + (w / 26 % 26).toUInt8)).push (65 + (w / 676).toUInt8)
  return cycleSlice p skip n

/-- Reproducible stand-in for the unprovided Lorem ipsum corpus. Mix a
    repeated phrase with varied text in the proportion inferred from the
    sample's size and raw-block ratio. The corpus is independent of level
    and block size. Generate only the requested block, not a 10 MB global
    initializer. No precomputed *compressed* bytes or size. -/
private def sampleSlice (off n : Nat) : Buf := Id.run do
  let stop := min sampleSize (off+n)
  let mut out := ByteArray.emptyWithCapacity (stop-off)
  for page in [off / pageSize : (stop + pageSize - 1) / pageSize] do
    let lo := page * pageSize
    let hi := min sampleSize (lo + pageSize)
    let tail := hi * 4651071 / sampleSize - lo * 4651071 / sampleSize
    let split := hi - tail
    let start := max off lo
    out := out ++ cycleSlice "Lorem ipsum ".toUTF8 (start-lo) (min stop split - start)
    if off <= split && split < stop then out := out.push 10
    let start := max off (split+1)
    out := out ++ variedSlice (start-(split+1)) (min stop hi - start)
  return out.data

private inductive Source where
  | file (data : Buf)
  | lorem

private def Source.size : Source → Nat
  | .file b => b.size
  | .lorem => sampleSize

private def Source.slice (src : Source) (off n : Nat) : Buf :=
  match src with
  | .file b => if off == 0 && n >= b.size then b else b.extract off (off+n)
  | .lorem => sampleSlice off n

private def collect : List (String × Option Buf) → List Source → Except String (List Source)
  | [], acc => .ok acc.reverse
  | (name, none) :: _, _ => .error name
  | (_, some b) :: xs, acc => collect xs (.file b :: acc)

private def label : List (String × Option Buf) → String
  | [] => "Lorem ipsum"
  | [(name, _)] => name
  | xs => leftPad 2 (toString xs.length) ++ " files"

private def blocks (n cap : Nat) : Nat :=
  if n = 0 then 0 else (n-1)/cap + 1

/-- In a nonempty source, the last block starts before EOF and covers it.
    Applying this separately per file is what prevents cross-file matches. -/
private theorem blocks_cover {n cap : Nat} (hn : 0 < n) (hc : 0 < cap) :
    (blocks n cap - 1) * cap < n ∧ n ≤ blocks n cap * cap := by
  have hm := Nat.mod_lt (n - 1) hc
  have hs := Nat.mod_add_div (n - 1) cap
  rw [Nat.mul_comm cap] at hs
  simp only [blocks, if_neg (Nat.ne_of_gt hn), Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
  omega

private structure Block where
  plain : Buf
  coded : Buf := #[]
  decoded : Buf := #[]

private abbrev Blocks := Array Block

/-- Prepare immutable, independent inputs *outside* the measured region.
    Neither trials nor levels regenerate the sample or re-slice file data. -/
private def prepare (xs : List Source) (cap : Nat) : Blocks := Id.run do
  let mut plan := #[]
  for src in xs do
    for i in [:blocks src.size cap] do
      let off := i * cap
      plan := plan.push { plain := src.slice off (min cap (src.size - off)) }
  return plan

private def encodePass (compress : Config → Buf → Buf → Buf) (cfg : Config)
    (xs : Blocks) : Option Blocks :=
  xs.mapM fun b =>
    let coded := compress cfg #[] b.plain
    if coded.isEmpty then none else some { b with coded }

private def decodePass (unpack : Buf → Nat → Option Buf) (xs : Blocks) : Option Blocks :=
  xs.mapM fun b => do
    let decoded ← unpack b.coded b.plain.size
    if decoded.size != b.plain.size then none else some { b with decoded }

private def roundTripOK (xs : Blocks) : Bool :=
  xs.all fun b => b.decoded == b.plain

private theorem roundTripOK_iff (xs : Blocks) :
    roundTripOK xs = true ↔ ∀ i (hi : i < xs.size), xs[i].decoded = xs[i].plain := by
  simp [roundTripOK]

/-- One batch reuses a block table, not a list of `count` copies of a corpus.
    The actual bounds come from the first clock reply. A failed codec pass
    returns before the second clock request. -/
@[noinline] private def batch (pass : Blocks → Option Blocks)
    (first past : Nat) (init : Blocks) : Option Blocks := Id.run do
  let mut xs := init
  for _ in [first:past] do
    let some ys := pass xs | return none
    xs := ys
  return some xs

private def clockNs : Action (Ret Nat) :=
  perform (.getAttr (.clock false)) hClock

private structure Latency where
  ns : Nat
  passes : Nat

private def bestOf (prev : Option Latency) (s : Latency) : Latency :=
  match prev with
  | none => s
  | some p => if s.ns * p.passes < p.ns * s.passes then s else p

/-- Bound both passes and work per batch. A single large corpus still gets
    one full pass. Time predictions only schedule work; they are not samples. -/
private def batchLimit (bytes : Nat) : Nat :=
  max 1 (min 4096 (67108864 / max 1 bytes))

private def nextCount (limit passes ns left : Nat) : Nat :=
  let window := min left 100000000
  let estimate := (window * passes + ns - 1) / ns
  max 1 (min limit (min (4*passes) estimate))

private theorem nextCount_bounds {limit passes ns left : Nat} (hl : 0 < limit) (hp : 0 < passes) :
    0 < nextCount limit passes ns left ∧ nextCount limit passes ns left ≤ limit ∧
    nextCount limit passes ns left ≤ 4*passes := by
  dsimp only [nextCount]
  exact ⟨Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left ..),
    Nat.max_le.mpr ⟨hl, Nat.min_le_left ..⟩,
    Nat.max_le.mpr ⟨by omega, Nat.le_trans (Nat.min_le_right ..) (Nat.min_le_left ..)⟩⟩

private abbrev Measured := Except String (Latency × Blocks)

/-- Accumulate *measured* time for this direction; retain the smallest exact
    ns/pass ratio, not the fastest rounded integer rate. On a zero tick we
    may retry at a larger bounded batch size, never invent an elapsed time. -/
private def measure (pass : Blocks → Option Blocks) (check : Blocks → Bool)
    (bad : String) (limit remaining passes : Nat) (best : Option Latency) (xs : Blocks) :
    Action Measured := letI := Lz.Platform.actionMonad; do
  let .ok t₀ ← clockNs | return .error "Benchmark: monotonic clock unavailable\n"
  let some ys := batch pass t₀ (t₀ + passes) xs | return .error bad
  let .ok t₁ ← clockNs | return .error "Benchmark: monotonic clock unavailable\n"
  if t₁ < t₀ then return .error "Benchmark: monotonic clock went backwards\n"
  if !check ys then return .error bad
  if t₁ = t₀ then
    if remaining > 0 ∧ passes < limit then
      measure pass check bad limit remaining (min limit (2*passes+1)) best ys
    else return .error "Benchmark: no elapsed clock ticks\n"
  else
    let ns := t₁ - t₀
    let b := bestOf best ⟨ns, passes⟩
    if remaining ≤ ns then return .ok (b, ys)
    let left := remaining - ns
    measure pass check bad limit left (nextCount limit passes ns left) (some b) ys
termination_by (remaining, limit - passes)
decreasing_by
  all_goals simp_wf
  all_goals omega

private structure Stats where
  packed : Nat
  enc : Latency
  dec : Latency

private def timedLevel (compress : Config → Buf → Buf → Buf) (unpack : Buf → Nat → Option Buf)
    (cfg : Config) (plan : Blocks) (bytes : Nat) : Action (Except String Stats) :=
  letI := Lz.Platform.actionMonad; do
    let target := cfg.benchTime * 1000000000
    let limit := batchLimit bytes
    match ← measure (encodePass compress cfg) (fun _ => true) "Benchmark: compression failed\n"
        limit target 1 none plan with
    | .error e => return .error e
    | .ok (enc, coded) =>
      let packed := coded.foldl (fun n b => n + b.coded.size) 0
      match ← measure (decodePass unpack) roundTripOK "Benchmark: decompression verification failed\n"
          limit target 1 none coded with
      | .error e => return .error e
      | .ok (dec, _) => return .ok ⟨packed, enc, dec⟩

private def rate (digits bytes : Nat) (s : Latency) : String :=
  fixed digits (1000 * bytes * s.passes) s.ns

private def report (compress : Config → Buf → Buf → Buf) (unpack : Buf → Nat → Option Buf)
    (cfg : Config) (name : String) (xs : List Source) : Action (UInt32 × String × String) :=
  letI := Lz.Platform.actionMonad; do
    let bytes := xs.foldl (fun n x => n + x.size) 0
    if bytes == 0 then return (12, "", "Error 12 : no data to bench\n")
    let cap := if cfg.benchBlockSize == 0 then bytes else cfg.benchBlockSize
    let plan := prepare xs cap
    let cfg := {cfg with level := min 12 cfg.level}
    let last := if cfg.benchEndSet then max cfg.level (Int.ofNat (min cfg.benchEnd 12)) else cfg.level
    let shortName := String.ofList (name.toList.drop (name.length-17))
    let line := rightPad 17 shortName ++ " :" ++ leftPad 10 (toString bytes) ++ " ->"
    let mut err := ""
    let mut out := ""
    if cfg.displayLevel >= 2 && cfg.level < last then
      err := "Benchmarking levels from " ++ toString cfg.level ++ " to " ++ toString last ++ "\n"
    if cfg.displayLevel == 1 then
      err := "bench 1.10.0 : input " ++ toString bytes ++ " bytes, " ++
        toString cfg.benchTime ++ " seconds, " ++ toString (cfg.benchBlockSize / 1024) ++ " KB blocks\n"
    for j in [:(last - cfg.level).toNat + 1] do
      let lvl := cfg.level + Int.ofNat j
      match ← timedLevel compress unpack {cfg with level := lvl} plan bytes with
      | .error e => return (1, out, err ++ e)
      | .ok s =>
        let ratio := fixed 3 bytes s.packed
        if cfg.displayLevel >= 2 then
          err := err ++ "\r" ++ spaces 79 ++ "\r |-" ++ line ++ "\r"
          let body := line ++ leftPad 10 (toString s.packed) ++ " (" ++ ratio ++ "), " ++
            leftPad 5 (rate 1 bytes s.enc) ++ " MB/s"
          out := out ++ " /-" ++ body ++ "\r =-" ++ body ++ ", " ++
            leftPad 6 (rate 1 bytes s.dec) ++ " MB/s\r" ++ leftPad 2 (toString lvl) ++ "#\n"
        else if cfg.displayLevel == 1 then
          out := out ++ rightPad 4 ("-" ++ toString lvl) ++ leftPad 11 (toString s.packed) ++
            " (" ++ ratio ++ ") " ++ leftPad 6 (rate 2 bytes s.enc) ++ " MB/s " ++
            leftPad 6 (rate 1 bytes s.dec) ++ " MB/s  " ++ name ++ " \n"
    return (0, out, err)

/-- Benchmark raw independent blocks with an empty dictionary. Each direction
    runs once for -i0, otherwise until its measured batches span the requested
    duration. Decode results are byte-compared to their source outside the
    timed interval. Only an empty file *list* selects the built-in corpus. -/
def runTimed (compress : Config → Buf → Buf → Buf) (unpack : Buf → Nat → Option Buf)
    (cfg : Config) (files : List (String × Option Buf)) : Lz.Platform.Action (UInt32 × String × String) :=
  match collect files [] with
  | .error path => .done (10, "", "Error 10 : impossible to open file " ++ path ++ "\n")
  | .ok [] => report compress unpack cfg "Lorem ipsum" [.lorem]
  | .ok (x::xs) => report compress unpack cfg (label files) (x::xs)

private theorem collect_missing (before : List (String × Buf)) (p : String)
    (after : List (String × Option Buf)) (acc : List Source) :
    collect (before.map (fun f => (f.1, some f.2)) ++ (p,none)::after) acc = .error p := by
  induction before generalizing acc with
  | nil => rfl
  | cons f _ ih => exact ih (.file f.2 :: acc)

/-- No clock reads or partial statistics on a failed open. -/
theorem runTimed_missing (compress : Config → Buf → Buf → Buf) (unpack : Buf → Nat → Option Buf)
    (cfg : Config) (before : List (String × Buf)) (p : String) (after : List (String × Option Buf)) :
    runTimed compress unpack cfg (before.map (fun f => (f.1, some f.2)) ++ (p,none)::after) =
      .done (10, "", "Error 10 : impossible to open file " ++ p ++ "\n") := by
  unfold runTimed
  rw [collect_missing]

theorem runTimed_empty_file (compress : Config → Buf → Buf → Buf) (unpack : Buf → Nat → Option Buf)
    (cfg : Config) (p : String) :
    runTimed compress unpack cfg [(p, some #[])] = .done (12, "", "Error 12 : no data to bench\n") := rfl

end Lz.Bench
