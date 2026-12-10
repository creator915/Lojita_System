import LojitaCtx.Posix.Types
namespace Outdated.Zone

private def byte (d : ByteArray) (p : Nat) : Option Nat :=
  d[p]?.map UInt8.toNat

private def beAux (d : ByteArray) : Nat → Nat → Nat → Option Nat
  | 0, _, acc => some acc
  | n + 1, p, acc => do
    let b ← byte d p
    beAux d n (p + 1) (acc * 256 + b)

private def be (d : ByteArray) (p width : Nat) : Option Nat :=
  beAux d width p 0

private def signed (d : ByteArray) (p width : Nat) : Option Int := do
  let n ← be d p width
  let signBit := 2 ^ (8 * width - 1)
  return if n < signBit then Int.ofNat n else Int.ofNat n - Int.ofNat (2 * signBit)

-- Absolute byte positions and counts for one TZif data block.
private structure Block where
  version : Nat
  width : Nat
  timeCnt : Nat
  typeCnt : Nat
  charCnt : Nat
  times : Nat
  indices : Nat
  infos : Nat
  chars : Nat
  stop : Nat

private def block (d : ByteArray) (header width : Nat) : Option Block := do
  guard (header + 44 ≤ d.size)
  guard ((← byte d header) = 84 ∧ (← byte d (header + 1)) = 90 ∧
         (← byte d (header + 2)) = 105 ∧ (← byte d (header + 3)) = 102)
  let version ← byte d (header + 4)
  guard (version = 0 ∨ version = 50 ∨ version = 51 ∨ version = 52)
  let utCnt ← be d (header + 20) 4
  let stdCnt ← be d (header + 24) 4
  let leapCnt ← be d (header + 28) 4
  let timeCnt ← be d (header + 32) 4
  let typeCnt ← be d (header + 36) 4
  let charCnt ← be d (header + 40) 4
  guard (0 < typeCnt ∧ typeCnt ≤ 256 ∧ 0 < charCnt)
  guard ((utCnt = 0 ∨ utCnt = typeCnt) ∧ (stdCnt = 0 ∨ stdCnt = typeCnt))
  let times := header + 44
  let indices := times + timeCnt * width
  let infos := indices + timeCnt
  let chars := infos + typeCnt * 6
  let stop := chars + charCnt + leapCnt * (width + 4) + stdCnt + utCnt
  -- All size arithmetic is on Nat. Check the whole extent before any counted loop.
  guard (stop ≤ d.size)
  return { version, width, timeCnt, typeCnt, charCnt, times, indices, infos, chars, stop }

private def tableOffset (d : ByteArray) (b : Block) (t : Int) :
    Option (Int × Option Int) := do
  guard ((← byte d (b.chars + b.charCnt - 1)) = 0)
  for i in [:b.typeCnt] do
    let p := b.infos + 6 * i
    guard ((← byte d (p + 4)) ≤ 1 ∧ (← byte d (p + 5)) < b.charCnt)
  -- Type zero covers times before the first transition (also an empty table).
  let mut idx := 0
  let mut prev : Option Int := none
  for i in [:b.timeCnt] do
    let ts ← signed d (b.times + b.width * i) b.width
    let k ← byte d (b.indices + i)
    guard (k < b.typeCnt)
    if let some s := prev then guard (s < ts)
    if ts ≤ t then idx := k
    prev := some ts
  let offset ← signed d (b.infos + 6 * idx) 4
  return (offset, prev)

-- POSIX footer. The cursor excludes both delimiting newlines; names need not be copied.
private structure Cursor where
  data : ByteArray
  pos : Nat
  limit : Nat

private def Cursor.peek (c : Cursor) : Option Nat :=
  if c.pos < c.limit then byte c.data c.pos else none

private def Cursor.bump (c : Cursor) : Cursor := { c with pos := c.pos + 1 }

private def Cursor.atChar (c : Cursor) (ch : Char) : Bool := c.peek == some ch.toNat

private def Cursor.eat (c : Cursor) (ch : Char) : Option Cursor :=
  if c.atChar ch then some c.bump else none

private def digit (b : Nat) : Bool := 48 ≤ b && b ≤ 57

private def letter (b : Nat) : Bool := (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122)

private def nameEnd (c : Cursor) : Option Cursor := do
  let quoted := c.atChar '<'
  let beginName := if quoted then c.bump else c
  let ok := fun b => letter b || (quoted && (digit b || b == 43 || b == 45))
  let rec scan : Nat → Cursor → Cursor
    | 0, q => q
    | n + 1, q =>
      match q.peek with
      | some b => if ok b then scan n q.bump else q
      | none => q
  let q := scan (c.limit - beginName.pos) beginName
  guard (beginName.pos + 3 ≤ q.pos)
  if quoted then q.eat '>' else pure q

private def number (c : Cursor) (bound : Nat) : Option (Nat × Cursor) := do
  guard (digit (← c.peek))
  let rec scan : Nat → Cursor → Nat → Option (Nat × Cursor)
    | 0, q, acc => some (acc, q)
    | n + 1, q, acc =>
      match q.peek with
      | some b =>
        if digit b then
          let v := acc * 10 + (b - 48)
          if v ≤ bound then scan n q.bump v else none
        else some (acc, q)
      | none => some (acc, q)
  scan (c.limit - c.pos) c 0

private def hms (c : Cursor) (maxHour : Nat) : Option (Int × Cursor) := do
  let neg := c.atChar '-'
  let q := if neg || c.atChar '+' then c.bump else c
  let (h, q) ← number q maxHour
  let (m, q) ← if q.atChar ':' then number q.bump 59 else pure (0, q)
  let (s, q) ← if q.atChar ':' then number q.bump 59 else pure (0, q)
  let v := Int.ofNat (h * 3600 + m * 60 + s)
  return ((if neg then -v else v), q)

private inductive DateRule where
  | julian (n : Nat)                      -- J1 .. J365, omitting Feb 29
  | ordinal (n : Nat)                     -- 0 .. 365, counting Feb 29
  | inMonth (month week weekday : Nat)    -- week 5 means last

private inductive ClockBasis where
  | wall | standard | utc

private structure Switch where
  date : DateRule
  seconds : Int
  basis : ClockBasis

private def dateSpec (c : Cursor) : Option (DateRule × Cursor) := do
  if c.atChar 'M' then
    let (m, c) ← number c.bump 12
    let (w, c) ← number (← c.eat '.') 5
    let (d, c) ← number (← c.eat '.') 6
    guard (m ≥ 1 ∧ w ≥ 1)
    return (.inMonth m w d, c)
  if c.atChar 'J' then
    let (j, c) ← number c.bump 365
    guard (j ≥ 1)
    return (.julian j, c)
  let (n, c) ← number c 365
  return (.ordinal n, c)

private def switchSpec (c : Cursor) : Option (Switch × Cursor) := do
  let (r, q) ← dateSpec c
  if !(q.atChar '/') then return (⟨r, 7200, .wall⟩, q)
  let (s, q) ← hms q.bump 167
  if q.atChar 's' then return (⟨r, s, .standard⟩, q.bump)
  if q.atChar 'u' || q.atChar 'g' || q.atChar 'z' then return (⟨r, s, .utc⟩, q.bump)
  return (⟨r, s, .wall⟩, if q.atChar 'w' then q.bump else q)

-- Gregorian day arithmetic, using 0001-01-01 (a Monday) as day zero.
private def leap (y : Nat) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

private def yearStart (y : Nat) : Nat :=
  let n := y - 1
  365 * n + n / 4 - n / 100 + n / 400

private def utcYear (unixSeconds : Nat) : Nat :=
  let days := yearStart 1970 + unixSeconds / 86400
  let inEra := days % 146097
  let c := min (inEra / 36524) 3
  let inCentury := inEra - c * 36524
  1 + 400 * (days / 146097) + 100 * c + 4 * (inCentury / 1461) +
    min ((inCentury % 1461) / 365) 3

private def monthStart (y m : Nat) : Nat :=
  if m ≤ 2 then 31 * (m - 1)
  else 59 + (if leap y then 1 else 0) + (153 * (m - 3) + 2) / 5

private def ruleDay (y : Nat) : DateRule → Nat
  | .julian j => j - 1 + (if leap y && j ≥ 60 then 1 else 0)
  | .ordinal n => n
  | .inMonth m w d =>
    let first := monthStart y m
    let weekday := (yearStart y + first + 1) % 7
    let nth := (d + 7 - weekday) % 7 + 7 * (w - 1)
    first + (if first + nth < monthStart y (m + 1) then nth else nth - 7)

private def eventUTC (sw : Switch) (y : Nat) (std prior : Int) : Int :=
  let day := Int.ofNat (yearStart y + ruleDay y sw.date) - Int.ofNat (yearStart 1970)
  let east := match sw.basis with
    | .standard => std
    | .wall => prior
    | .utc => 0
  day * 86400 + sw.seconds - east

-- A signed rule time or offset can move an event into a neighboring UTC year.
-- With |hh| ≤ 167 and time-zone offsets bounded by hms, y-2 is always in the past.
private def latest (sw : Switch) (y : Nat) (std prior t : Int) : Int :=
  let event := fun yr => eventUTC sw yr std prior
  let a := event (y + 1)
  if a ≤ t then a else
  let b := event y
  if b ≤ t then b else
  let c := event (y - 1)
  if c ≤ t then c else event (y - 2)

private def footerOffset (c : Cursor) (unixSeconds : Nat) : Option Int := do
  let q ← nameEnd c
  let (west, q) ← hms q 24
  -- POSIX offsets are the opposite sign of TZif ttinfo offsets.
  let std := -west
  if q.pos = q.limit then return std
  let q ← nameEnd q
  let (dst, q) ← if q.atChar ',' then pure (std + 3600, q) else do
    let (west, q) ← hms q 24
    pure (-west, q)
  -- A DST name without transition rules requires external policy, not in the file.
  let (start, q) ← switchSpec (← q.eat ',')
  let (finish, q) ← switchSpec (← q.eat ',')
  guard (q.pos = q.limit)
  let y := utcYear unixSeconds
  let t := Int.ofNat unixSeconds
  -- Comparing the latest of each event works in either hemisphere. Prefer start at
  -- a tie (the year-round DST extension joins successive seasons at one instant).
  return if latest finish y std dst t ≤ latest start y std std t then dst else std

/-- Local offset in seconds east of UTC for a nonnegative Unix timestamp.
    The 64-bit table is authoritative in TZif v2--4. After its last transition
    (or throughout an empty table), use the POSIX footer if supplied. A missing or
    empty footer leaves the table offset in effect. An unusable required rule gives
    `none` rather than guessing. Leap and indicator sections are skipped by size;
    this interface compares Unix timestamps, not leap-second clock readings. -/
def offsetAt (data : ByteArray) (unixSeconds : Nat) : Option Int := do
  let first ← block data 0 4
  let b ← if first.version = 0 then pure first else do
    let second ← block data first.stop 8
    guard (second.version = first.version)
    pure second
  let t := Int.ofNat unixSeconds
  let (offset, lastTime) ← tableOffset data b t
  if b.version = 0 ∨ b.stop = data.size then return offset
  guard (b.stop + 2 ≤ data.size)
  guard ((← byte data b.stop) = 10 ∧ (← byte data (data.size - 1)) = 10)
  if b.stop + 2 = data.size then return offset
  if let some s := lastTime then
    if t ≤ s then return offset
  footerOffset ⟨data, b.stop + 1, data.size - 1⟩ unixSeconds

end Outdated.Zone
