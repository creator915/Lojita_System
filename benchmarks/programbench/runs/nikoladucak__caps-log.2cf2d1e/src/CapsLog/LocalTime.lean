import LojitaCtx.Posix.Types
namespace CapsLog.LocalTime

open LojitaCtx.Posix (Bytes)

-- Offsets in the computation are always seconds EAST of UT. The reversed
-- sign of a named POSIX offset is handled only at its text boundary.
private inductive RuleDay where
  | julian (n : Nat)                    -- J1 .. J365; skips Feb 29
  | ordinal (n : Nat)                   -- 0 .. 365; includes Feb 29
  | weekday (month week day : Nat)      -- week 5 means last

private structure Rule where
  day : RuleDay
  clock : Int := 7200                   -- wall time before the change

private inductive Zone where
  | fixed (east : Int)
  | seasonal (std dst : Int) (start finish : Rule)

private abbrev Chars := List Char

private def eat (c : Char) : Chars → Option Chars
  | d :: ds => if d == c then some ds else none
  | [] => none

private def digits (limit acc : Nat) : Chars → Option (Nat × Chars)
  | [] => some (acc, [])
  | c :: cs => do
    if !c.isDigit then return (acc, c :: cs)
    let n := acc * 10 + (c.toNat - 48)
    guard (n ≤ limit)
    digits limit n cs

private def number (limit : Nat) (cs : Chars) : Option (Nat × Chars) := do
  let c ← cs.head?
  guard c.isDigit
  digits limit 0 cs

private def clockPart : Chars → Option (Nat × Chars)
  | ':' :: cs => number 59 cs
  | cs => some (0, cs)

private def clock (maxHour : Nat) (allowSign : Bool) (s : Chars) : Option (Int × Chars) := do
  let (neg, cs) := match s with
    | '-' :: cs => (true, cs)
    | '+' :: cs => (false, cs)
    | _ => (false, s)
  guard (allowSign || !(s.head? == some '-' || s.head? == some '+'))
  let (h, cs) ← number maxHour cs
  let (m, cs) ← clockPart cs
  let (sec, cs) ← clockPart cs
  let value := Int.ofNat (3600 * h + 60 * m + sec)
  return (if neg then -value else value, cs)

private def afterName (cs : Chars) : Option Chars := do
  match cs with
  | '<' :: xs =>
    let ok := fun (c : Char) => c.isAlpha || c.isDigit || c == '+' || c == '-'
    guard ((xs.takeWhile ok).length ≥ 3)
    eat '>' (xs.dropWhile ok)
  | xs =>
    guard ((xs.takeWhile Char.isAlpha).length ≥ 3)
    return xs.dropWhile Char.isAlpha

private def ruleDay : Chars → Option (RuleDay × Chars)
  | 'J' :: cs => do
    let (n, rest) ← number 365 cs
    guard (n ≥ 1)
    return (.julian n, rest)
  | 'M' :: cs => do
    let (m, cs) ← number 12 cs
    let (w, cs) ← number 5 (← eat '.' cs)
    let (d, cs) ← number 6 (← eat '.' cs)
    guard (m ≥ 1 && w ≥ 1)
    return (.weekday m w d, cs)
  | cs => do
    let (n, rest) ← number 365 cs
    return (.ordinal n, rest)

private def rule (extended : Bool) (cs : Chars) : Option (Rule × Chars) := do
  let (day, cs) ← ruleDay cs
  match cs with
  | '/' :: xs =>
    let (atSec, xs) ← clock (if extended then 167 else 24) extended xs
    return (⟨day, atSec⟩, xs)
  | _ => return ({ day }, cs)

private def posixZone (extended : Bool) (cs : Chars) : Option Zone := do
  let (west, cs) ← clock 24 true (← afterName cs)
  let std := -west
  if cs.isEmpty then return .fixed std
  let cs ← afterName cs
  let (dst, cs) ← match cs with
    | [] | ',' :: _ => some (std + 3600, cs)
    | _ => (clock 24 true cs).map fun (w, rest) => (-w, rest)
  -- POSIX leaves omitted DST rules to the implementation. Use contemporary
  -- US rules; a caller wanting installed historical rules can use :EST5EDT.
  if cs.isEmpty then
    return .seasonal std dst { day := .weekday 3 2 0 } { day := .weekday 11 1 0 }
  let (a, cs) ← rule extended (← eat ',' cs)
  let (b, cs) ← rule extended (← eat ',' cs)
  guard cs.isEmpty
  return .seasonal std dst a b

private inductive Source where
  | file (path : String)
  | inlineZone (z : Zone)
  | invalid

private def fileSource (s : String) : Source :=
  if s.isEmpty || s.toList.contains (Char.ofNat 0) then .invalid
  else if s.startsWith "/" then .file s
  else
    let safe := fun (p : String) =>
      !p.isEmpty && p != "." && p != ".." && p.toList.all fun c =>
        c.isAlpha || c.isDigit || c == '_' || c == '-' || c == '+' || c == '.'
    if (s.splitOn "/").all safe then .file ("/usr/share/zoneinfo/" ++ s) else .invalid

private def source : Option String → Source
  | none => .file "/etc/localtime"
  | some s =>
    if s.isEmpty || s == "UTC" || s == "GMT" then .inlineZone (.fixed 0)
    else match s.toList with
      | ':' :: cs => fileSource (String.ofList cs)
      | cs@('+' :: _) | cs@('-' :: _) =>
        match clock 24 true cs with
        | some (east, []) => .inlineZone (.fixed east) -- bare ISO sign
        | _ => .invalid
      | cs =>
        match posixZone true cs with
        | some z => .inlineZone z
        | none => fileSource s

/-- Unset TZ selects /etc/localtime. A leading colon requests a file; relative
    zone names are rooted in /usr/share/zoneinfo. Empty TZ, UTC/GMT, bare
    signed offsets (east positive), and POSIX rules need no file. -/
def zoneFile (tz : Option String) : Option String :=
  match source tz with
  | .file path => some path
  | _ => none

private def leapYear (y : Nat) : Bool :=
  y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

-- 719162 is the distance from 0001-01-01 to 1970-01-01. Splitting a
-- Gregorian 400-year era keeps runtime independent of the size of the year.
private def jan1 (y : Nat) : Int :=
  let n := y - 1
  Int.ofNat (365*n + n/4 - n/100 + n/400) - 719162

private def yearAt (sec : Nat) : Nat :=
  let d := sec / 86400 + 719162
  let r := d % 146097
  let c := min (r / 36524) 3
  let s := r - c * 36524
  1 + d / 146097 * 400 + c * 100 + s / 1461 * 4 + min (s % 1461 / 365) 3

private def monthStart (y m : Nat) : Nat :=
  let base := match m with
    | 1 => 0 | 2 => 31 | 3 => 59 | 4 => 90 | 5 => 120 | 6 => 151
    | 7 => 181 | 8 => 212 | 9 => 243 | 10 => 273 | 11 => 304 | 12 => 334
    | _ => 365
  base + (if m > 2 && leapYear y then 1 else 0)

private def dayInYear (y : Nat) : RuleDay → Nat
  | .ordinal n => n
  | .julian n => n - 1 + (if n ≥ 60 && leapYear y then 1 else 0)
  | .weekday m w d =>
    let first := monthStart y m
    let dow := ((jan1 y + Int.ofNat first + 4) % 7).toNat  -- epoch Thursday
    let nth := (d + 7 - dow) % 7 + 7 * (w - 1)
    if first + nth < monthStart y (m+1) then first + nth else first + nth - 7

private def transitionAt (r : Rule) (east : Int) (y : Nat) : Int :=
  (jan1 y + Int.ofNat (dayInYear y r.day)) * 86400 + r.clock - east

private def latest (sec : Nat) (r : Rule) (east : Int) : Int :=
  let y := yearAt sec
  let f := transitionAt r east
  -- A rule can spill a few days over New Year in either direction. The
  -- y-2 occurrence is definitely in the past, even for extended clocks.
  [y-1, y, y+1].foldl (fun last yy =>
    let t := f yy
    if t ≤ Int.ofNat sec then max last t else last) (f (y-2))

private def zoneOffset (sec : Nat) : Zone → Int
  | .fixed east => east
  | .seasonal std dst a b =>
    if latest sec a std ≥ latest sec b dst then dst else std

-- TZif: byte positions and unsigned counts use unbounded Nat. Check the
-- entire computed layout before any count controls a loop or an allocation.
private abbrev Octets := Array UInt8

private def octet (a : Octets) (i : Nat) : Nat := (a[i]?.getD 0).toNat

private def unsignedBE (a : Octets) (p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => unsignedBE a p n * 256 + octet a (p+n)

private def signedBE (a : Octets) (p w : Nat) : Int :=
  let u := unsignedBE a p w
  let modulus := 256 ^ w
  if 2*u < modulus then Int.ofNat u else Int.ofNat u - Int.ofNat modulus

private structure Counts where
  ut : Nat
  std : Nat
  leap : Nat
  time : Nat
  kind : Nat
  char : Nat

private structure Block where
  version : Nat
  w : Nat                   -- bytes per transition instant / leap occurrence
  n : Counts
  times : Nat
  indices : Nat
  types : Nat
  names : Nat
  leaps : Nat
  std : Nat
  ut : Nat
  stop : Nat

private def blockAt (a : Octets) (p w : Nat) : Option Block := do
  guard (p + 44 ≤ a.size)
  guard (unsignedBE a p 4 == 0x545a6966) -- "TZif"
  let version := octet a (p+4)
  guard (version == 0 || version == 50 || version == 51)
  let count := fun i => unsignedBE a (p+i) 4
  let n : Counts := ⟨count 20, count 24, count 28, count 32, count 36, count 40⟩
  guard (n.kind != 0 && n.char != 0)
  guard ((n.ut == 0 || n.ut == n.kind) && (n.std == 0 || n.std == n.kind))
  let times := p + 44
  let indices := times + n.time * w
  let types := indices + n.time
  let names := types + n.kind * 6
  let leaps := names + n.char
  let std := leaps + n.leap * (w+4)
  let ut := std + n.std
  let stop := ut + n.ut
  guard (stop ≤ a.size)
  return { version, w, n, times, indices, types, names, leaps, std, ut, stop }

private def validTypes (a : Octets) (b : Block) : Bool := Id.run do
  -- The final NUL terminates every in-range designation, even a suffix.
  if octet a (b.leaps-1) != 0 then return false
  for i in [:b.n.kind] do
    let p := b.types + 6*i
    if unsignedBE a p 4 == 0x80000000 || octet a (p+4) > 1 ||
       octet a (p+5) ≥ b.n.char then return false
    let s := if i < b.n.std then octet a (b.std+i) else 0
    let u := if i < b.n.ut then octet a (b.ut+i) else 0
    if s > 1 || u > s then return false
  return true

-- The realtime clock is POSIX time; TZif transition timestamps include
-- the file's preceding leap corrections. Do NOT add leap corrections when
-- computing the final civil day or evaluating the POSIX footer.
private def leapTime (a : Octets) (b : Block) (sec : Nat) : Option Int := do
  let mut prevTime : Int := -1
  let mut prevCorr : Int := 0
  let mut applicable : Int := 0
  for i in [:b.n.leap] do
    let p := b.leaps + i*(b.w+4)
    let t := signedBE a p b.w
    let corr := signedBE a (p+b.w) 4
    guard (prevTime < t && (corr == prevCorr+1 || corr == prevCorr-1))
    let cut := t - min prevCorr corr -- first POSIX second of the new UTC month
    guard (cut ≥ 0 && cut % 86400 == 0)
    let y := yearAt cut.toNat
    let doy := (cut / 86400 - jan1 y).toNat
    guard ((List.range 12).any fun m => monthStart y (m+1) == doy)
    if Int.ofNat sec ≥ cut then applicable := corr
    prevTime := t
    prevCorr := corr
  return Int.ofNat sec + applicable

private def readFooter (a : Octets) (b : Block) : Option (Option Zone) := do
  guard (b.stop + 2 ≤ a.size)
  let last := a.size - 1
  guard (octet a b.stop == 10 && octet a last == 10)
  if b.stop + 1 == last then return none
  let chars := (a.extract (b.stop+1) last).toList.map fun c => Char.ofNat c.toNat
  return some (← posixZone (b.version == 51) chars)

private def blockOffset (a : Octets) (b : Block) (sec : Nat) (tailZone : Option Zone) :
    Option Int := do
  guard (validTypes a b)
  let t ← leapTime a b sec
  let mut prev : Option Int := none
  let mut kind := 0          -- type 0 before the first transition
  for i in [:b.n.time] do
    let instant := signedBE a (b.times + i*b.w) b.w
    let k := octet a (b.indices+i)
    guard (k < b.n.kind)
    if let some prevT := prev then guard (prevT < instant)
    if instant ≤ t then kind := k
    prev := some instant
  -- Empty footer or v1: continue the last indicated offset. With no
  -- transitions a nonempty footer applies to ALL instants.
  if let some z := tailZone then
    if prev.all (· ≤ t) then return zoneOffset sec z
  let p := b.types + 6*kind
  let name := b.names + octet a (p+5)
  if name + 4 ≤ b.leaps && unsignedBE a name 4 == 0x2d303000 then return 0 -- "-00"
  return signedBE a p 4

private def tzifOffset (sec : Nat) (bs : Bytes) : Option Int := do
  let a := bs.toArray
  let first ← blockAt a 0 4
  if first.version == 0 then
    guard (first.stop == a.size)
    return ← blockOffset a first sec none
  -- In v2/v3 the first block is a compatibility copy, not the clock model.
  let b ← blockAt a first.stop 8
  guard (b.version == first.version)
  let footer ← readFooter a b
  blockOffset a b sec footer

/-- Day index for Calendar.dateFromDays, not a UTC date or an HHMM offset.
    On a missing file or parse failure use UTC. Before local 1970-01-01 the
    Nat result saturates at zero. This function never performs a file read. -/
def localDay (seconds : Nat) (tz : Option String) (tzfile : Bytes) : Nat :=
  let east := match source tz with
    | .inlineZone z => zoneOffset seconds z
    | .file _ => (tzifOffset seconds tzfile).getD 0
    | .invalid => 0
  (Int.ofNat seconds + east).toNat / 86400

-- Small hand-encoded fixtures: -1 and a second transition; type 1 is
-- -00:30 (standard), type 0 is +00:30 (DST). No serializer under test is
-- used to manufacture the signed fields.
private def katHeader (v transitions kinds names : UInt8) : Bytes :=
  [84,90,105,102,v] ++ List.replicate 27 0 ++
  [0,0,0,transitions, 0,0,0,kinds, 0,0,0,names]

private def katTypes : Bytes :=
  [0,0,7,8,1,0, 255,255,248,248,0,4, 68,83,84,0,83,84,68,0]

private def katV1 : Bytes :=
  katHeader 0 2 2 8 ++ [255,255,255,255, 0x65,0x91,0xf9,0x78, 1,0] ++ katTypes

private def katEmpty (v : UInt8) : Bytes := katHeader v 0 1 1 ++ List.replicate 7 0

private def katV2 : Bytes :=
  katEmpty 50 ++ katHeader 50 2 2 8 ++ List.replicate 8 255 ++
  [0,0,0,1,0xb0,0x9e,0x11,0xf8, 1,0] ++ katTypes ++ [10,10]

private def katV3 : Bytes :=
  katEmpty 51 ++ katEmpty 51 ++ "\n<-03>3<-02>,M3.5.0/-2,M10.5.0/-1\n".toUTF8.data.toList

theorem localDay_emptyTZ (seconds : Nat) (tzfile : Bytes) :
    localDay seconds (some "") tzfile = seconds / 86400 := rfl

/-- A westward offset at New Year reads Dec 31; the forward transition at
    2023-12-31 23:30Z reads Jan 1 starting at that exact second.
    The v2 fixture repeats the test at the turn of 2200 (beyond 32 bits). -/
theorem localDay_kat :
    localDay 1672531200 none katV1 = 19357 ∧
    localDay 1704065399 none katV1 = 19722 ∧
    localDay 1704065400 none katV1 = 19723 ∧
    localDay 1704067200 none katV2 = 19722 ∧
    localDay 7258116599 none katV2 = 84005 ∧
    localDay 7258116600 none katV2 = 84006 :=
  by decide +kernel

theorem localDay_text_kat :
    localDay 1704065400 (some "+03") [] = 19723 ∧
    localDay 1704067200 (some "UTC+3") [] = 19722 ∧
    localDay 1704067200 (some "UTC0") katV2 = 19723 ∧
    localDay 0 (some "-03") [] = 0 ∧
    localDay 1704083400 (some "EST5EDT") [] = 19722 ∧
    localDay 1719808200 (some "EST5EDT") [] = 19905 :=
  by decide +kernel

theorem localDay_footer_kat :
    localDay 1704076200 none katV3 = 19722 ∧
    localDay 1719801000 none katV3 = 19905 := by decide +kernel

-- Invalid future index, forged count, and truncated footer. Each good
-- fixture would return a DIFFERENT day at the corresponding instant.
theorem localDay_malformed_kat :
    localDay 1672531200 none (katV1.set 53 2) = 19358 ∧
    localDay 1704065400 none (katV1.set 32 255) = 19722 ∧
    localDay 7258116600 none (katV2.take (katV2.length - 1)) = 84005 := by decide +kernel

end CapsLog.LocalTime
