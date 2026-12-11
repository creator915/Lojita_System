import Br.DictData
import Std.Data.HashMap.Basic
namespace Br.Words

/-- Byte edits, not Unicode case conversions (RFC 7932 §8). -/
inductive Edit where
  | keep | first | all
  | omitFirst (n : Nat) | omitLast (n : Nat)
  deriving Repr, Inhabited, BEq

structure Transform where
  pre : Array UInt8
  edit : Edit
  post : Array UInt8
  deriving Inhabited

private def row (pre : String) (edit : Edit) (post : String) : Transform :=
  ⟨pre.toUTF8.data, edit, post.toUTF8.data⟩

/-- RFC 7932 Appendix B, in wire-ID order. Row 102 has a two-byte prefix. -/
def transforms : Array Transform := #[
  row "" .keep "", -- 0
  row "" .keep " ", -- 1
  row " " .keep " ", -- 2
  row "" (.omitFirst 1) "", -- 3
  row "" .first " ", -- 4
  row "" .keep " the ", -- 5
  row " " .keep "", -- 6
  row "s " .keep " ", -- 7
  row "" .keep " of ", -- 8
  row "" .first "", -- 9
  row "" .keep " and ", -- 10
  row "" (.omitFirst 2) "", -- 11
  row "" (.omitLast 1) "", -- 12
  row ", " .keep " ", -- 13
  row "" .keep ", ", -- 14
  row " " .first " ", -- 15
  row "" .keep " in ", -- 16
  row "" .keep " to ", -- 17
  row "e " .keep " ", -- 18
  row "" .keep "\"", -- 19
  row "" .keep ".", -- 20
  row "" .keep "\">", -- 21
  row "" .keep "\n", -- 22
  row "" (.omitLast 3) "", -- 23
  row "" .keep "]", -- 24
  row "" .keep " for ", -- 25
  row "" (.omitFirst 3) "", -- 26
  row "" (.omitLast 2) "", -- 27
  row "" .keep " a ", -- 28
  row "" .keep " that ", -- 29
  row " " .first "", -- 30
  row "" .keep ". ", -- 31
  row "." .keep "", -- 32
  row " " .keep ", ", -- 33
  row "" (.omitFirst 4) "", -- 34
  row "" .keep " with ", -- 35
  row "" .keep "'", -- 36
  row "" .keep " from ", -- 37
  row "" .keep " by ", -- 38
  row "" (.omitFirst 5) "", -- 39
  row "" (.omitFirst 6) "", -- 40
  row " the " .keep "", -- 41
  row "" (.omitLast 4) "", -- 42
  row "" .keep ". The ", -- 43
  row "" .all "", -- 44
  row "" .keep " on ", -- 45
  row "" .keep " as ", -- 46
  row "" .keep " is ", -- 47
  row "" (.omitLast 7) "", -- 48
  row "" (.omitLast 1) "ing ", -- 49
  row "" .keep "\n\t", -- 50
  row "" .keep ":", -- 51
  row " " .keep ". ", -- 52
  row "" .keep "ed ", -- 53
  row "" (.omitFirst 9) "", -- 54
  row "" (.omitFirst 7) "", -- 55
  row "" (.omitLast 6) "", -- 56
  row "" .keep "(", -- 57
  row "" .first ", ", -- 58
  row "" (.omitLast 8) "", -- 59
  row "" .keep " at ", -- 60
  row "" .keep "ly ", -- 61
  row " the " .keep " of ", -- 62
  row "" (.omitLast 5) "", -- 63
  row "" (.omitLast 9) "", -- 64
  row " " .first ", ", -- 65
  row "" .first "\"", -- 66
  row "." .keep "(", -- 67
  row "" .all " ", -- 68
  row "" .first "\">", -- 69
  row "" .keep "=\"", -- 70
  row " " .keep ".", -- 71
  row ".com/" .keep "", -- 72
  row " the " .keep " of the ", -- 73
  row "" .first "'", -- 74
  row "" .keep ". This ", -- 75
  row "" .keep ",", -- 76
  row "." .keep " ", -- 77
  row "" .first "(", -- 78
  row "" .first ".", -- 79
  row "" .keep " not ", -- 80
  row " " .keep "=\"", -- 81
  row "" .keep "er ", -- 82
  row " " .all " ", -- 83
  row "" .keep "al ", -- 84
  row " " .all "", -- 85
  row "" .keep "='", -- 86
  row "" .all "\"", -- 87
  row "" .first ". ", -- 88
  row " " .keep "(", -- 89
  row "" .keep "ful ", -- 90
  row " " .first ". ", -- 91
  row "" .keep "ive ", -- 92
  row "" .keep "less ", -- 93
  row "" .all "'", -- 94
  row "" .keep "est ", -- 95
  row " " .first ".", -- 96
  row "" .all "\">", -- 97
  row " " .keep "='", -- 98
  row "" .first ",", -- 99
  row "" .keep "ize ", -- 100
  row "" .all ".", -- 101
  ⟨#[0xC2, 0xA0], .keep, #[]⟩, -- 102
  row " " .keep ",", -- 103
  row "" .first "=\"", -- 104
  row "" .all "=\"", -- 105
  row "" .keep "ous ", -- 106
  row "" .all ", ", -- 107
  row "" .first "='", -- 108
  row " " .first ",", -- 109
  row " " .all "=\"", -- 110
  row " " .all ", ", -- 111
  row "" .all ",", -- 112
  row "" .all "(", -- 113
  row "" .all ". ", -- 114
  row " " .all ".", -- 115
  row "" .all "='", -- 116
  row " " .all ". ", -- 117
  row " " .first "=\"", -- 118
  row " " .all "='", -- 119
  row " " .first "='" ] -- 120

private def xorAt (w : Array UInt8) (i : Nat) (mask : UInt8) : Array UInt8 :=
  if h : i < w.size then w.set i (w[i] ^^^ mask) else w

-- The second result is the stride even when the final fragment is incomplete.
private def fermentAt (w : Array UInt8) (i : Nat) : Array UInt8 × Nat :=
  if h : i < w.size then
    let c := w[i]
    if c < 192 then
      (if 97 ≤ c && c ≤ 122 then w.set i (c ^^^ 32) else w, 1)
    else if c < 224 then (xorAt w (i+1) 32, 2)
    else (xorAt w (i+2) 5, 3)
  else (w, 1)

private def fermentAll (w : Array UInt8) : Array UInt8 := Id.run do
  let mut out := w
  let mut i := 0
  -- At least one byte is consumed per step.
  for _ in [:w.size] do
    if i ≥ w.size then break
    let (next, stride) := fermentAt out i
    out := next
    i := i + stride
  return out

def Edit.run (edit : Edit) (w : Array UInt8) : Array UInt8 :=
  match edit with
  | .keep => w
  | .first => (fermentAt w 0).1
  | .all => fermentAll w
  | .omitFirst k => w.extract k w.size
  | .omitLast k => w.extract 0 (w.size - k)

def Transform.run (t : Transform) (w : Array UInt8) : Array UInt8 :=
  t.pre ++ t.edit.run w ++ t.post

private structure Group where
  start : Nat
  count : Nat

-- NDBITS[4..24], Appendix A. Derive all byte offsets by the §8 recurrence.
private def groups : Array Group := Id.run do
  let depths : Array Nat := #[10,10,11,11,10,10,10,10,10,9,9,8,7,7,8,7,7,6,6,5,5]
  let mut gs : Array Group := #[]
  let mut start := 0
  for depth in depths do
    let len := 4 + gs.size
    let count := 2 ^ depth
    gs := gs.push ⟨start, count⟩
    start := start + len * count
  return gs

private def group? (len : Nat) : Option Group :=
  if len < 4 then none else groups[len - 4]?

/-- Checked lookup against the supplied Appendix A bytes. A truncated entry is not
    a shorter word; only an omission *transform* may yield a short or empty copy. -/
def lookupIn (dict : Array UInt8) (copyLength wordId : Nat) : Option (Array UInt8) := do
  let g ← group? copyLength
  let t ← transforms[wordId / g.count]?
  let start := g.start + copyLength * (wordId % g.count)
  let stop := start + copyLength
  guard (stop ≤ dict.size)
  return t.run (dict.extract start stop)

/-- Decode a dictionary reference. The caller subtracts maxBackwardDistance + 1
    from the distance. copyLength is the length *before* transformation. -/
def lookup (copyLength wordId : Nat) : Option (Array UInt8) :=
  lookupIn Br.DictData.bytes copyLength wordId

/-- An encoder emits copyLength and a distance derived from wordId, but consumes
    outputLength bytes of input. These lengths need not agree. -/
structure Match where
  copyLength : Nat
  wordId : Nat
  outputLength : Nat
  deriving BEq, Repr, Inhabited

def Match.distance (m : Match) (maxBackwardDistance : Nat) : Nat :=
  maxBackwardDistance + 1 + m.wordId

/-- Default: all affix combinations with an identity or Ferment edit (103 IDs).
    This requires only three edited stems per base word. -/
def commonTransforms : Array Nat := Id.run do
  let mut ids := #[]
  for h : i in [:transforms.size] do
    match transforms[i].edit with
    | .keep | .first | .all => ids := ids.push i
    | _ => pure ()
  return ids

private structure Ending where
  id : Nat
  post : Array UInt8

private structure Front where
  pre : Array UInt8
  endings : Array Ending

private structure Plan where
  edit : Edit
  fronts : Array Front

private def addEnding (fs : Array Front) (pre : Array UInt8) (e : Ending) : Array Front :=
  match fs.findIdx? (fun f => f.pre == pre) with
  | none => fs.push ⟨pre, #[e]⟩
  | some j => fs.modify j (fun f => { f with endings := f.endings.push e })

private def plansFor (ids : Array Nat) : Array Plan := Id.run do
  let mut plans : Array Plan := #[]
  for h : i in [:transforms.size] do
    if ids.contains i then
      let t := transforms[i]
      let e : Ending := ⟨i, t.post⟩
      if let some j := plans.findIdx? (fun p => p.edit == t.edit) then
        plans := plans.modify j (fun p => { p with fronts := addEnding p.fronts t.pre e })
      else
        plans := plans.push ⟨t.edit, #[⟨t.pre, #[e]⟩]⟩
  return plans

-- Pack four bytes exactly. The hash table also checks key equality on collisions.
private def key4? (a : Array UInt8) (i : Nat) : Option Nat :=
  if h : i + 3 < a.size then
    some (((a[i].toNat * 256 + a[i+1].toNat) * 256 + a[i+2].toNat) * 256 + a[i+3].toNat)
  else none

private structure Stem where
  bytes : Array UInt8
  copyLength : Nat
  index : Nat
  groupCount : Nat

private abbrev Buckets := Std.HashMap Nat (List Stem)

private structure Family where
  fronts : Array Front
  buckets : Buckets

/-- Reusable prefix index; there is deliberately no eagerly built global index. -/
structure Index where
  private mk ::
  private families : Array Family

private def addStem (m : Buckets) (key : Nat) (s : Stem) : Buckets :=
  m.insert key (s :: m.getD key [])

/-- Key *after* the transform prefix: a common prefix like " the " must not put
    every base word in a single bucket. Share one stem across all its affixes. -/
private def indexFamily (dict : Array UInt8) (p : Plan) : Family := Id.run do
  let mut buckets : Buckets := {}
  for h : j in [:groups.size] do
    let g := groups[j]
    let len := j + 4
    let available := min g.count ((dict.size - g.start) / len)
    for i in [:available] do
      let start := g.start + i * len
      let body := p.edit.run (dict.extract start (start+len))
      let s : Stem := ⟨body, len, i, g.count⟩
      if let some k := key4? body 0 then
        buckets := addStem buckets k s
      else
        -- A short edited stem can still emit >= 4 bytes: e.g. ID 49, "tim"+"ing ".
        let mut keys : Array Nat := #[]
        for f in p.fronts do
          for e in f.endings do
            if let some k := key4? (body ++ e.post) 0 then
              if !keys.contains k then
                keys := keys.push k
                buckets := addStem buckets k s
  return ⟨p.fronts, buckets⟩

/-- Build once on Br.DictData.bytes, not once per input position. With
    `Array.range 121` as transformIds, search all forms emitting at least four
    bytes. Unknown or duplicate IDs in the selection have no effect. -/
def buildIndex (dict : Array UInt8) (transformIds : Array Nat := commonTransforms) : Index :=
  ⟨(plansFor transformIds).map (indexFamily dict)⟩

private def startsAt (src : Array UInt8) (pos : Nat) (pat : Array UInt8) : Bool := Id.run do
  if h : pos + pat.size ≤ src.size then
    for hi : i in [:pat.size] do
      have hi' : i < pat.size := by get_elem_tactic
      have hs : pos+i < src.size := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi' pos) h
      if src[pos+i] != pat[i] then return false
    return true
  else return false

/-- Fold over exact prefix matches at pos. A four-byte key only selects
    candidates: compare the entire prefix, edited stem and suffix. -/
def foldMatches (ix : Index) (src : Array UInt8) (pos : Nat) (init : α)
    (visit : α → Match → α) : α := Id.run do
  let mut acc := init
  if pos + 4 > src.size then return acc
  for fam in ix.families do
    for f in fam.fronts do
      if startsAt src pos f.pre then
        let bodyAt := pos + f.pre.size
        if let some k := key4? src bodyAt then
          for s in fam.buckets.getD k [] do
            if startsAt src bodyAt s.bytes then
              let tailAt := bodyAt + s.bytes.size
              for e in f.endings do
                if startsAt src tailAt e.post then
                  let n := f.pre.size + s.bytes.size + e.post.size
                  if n ≥ 4 then
                    acc := visit acc ⟨s.copyLength, e.id*s.groupCount + s.index, n⟩
  return acc

def findMatches (ix : Index) (src : Array UInt8) (pos : Nat) : Array Match :=
  foldMatches ix src pos #[] Array.push

/-- A simple estimate, not an encoded bit count: two prefix symbols estimated
    at 12 bits together, §5 copy extra bits, and §4 normal (non-short)
    distance extra bits for NPOSTFIX=NDIRECT=0. -/
def Match.estimatedBits (m : Match) (maxBackwardDistance : Nat) : Nat :=
  let copyExtra := if m.copyLength < 10 then 0 else if m.copyLength < 14 then 1
                   else if m.copyLength < 22 then 2 else 3
  12 + copyExtra + ((m.distance maxBackwardDistance + 3).log2 - 1)

-- At equal savings prefer longer coverage, then a smaller distance, then copy length.
private def tieBetter (m old : Match) : Bool :=
  m.outputLength > old.outputLength ||
    (m.outputLength == old.outputLength &&
      (m.wordId < old.wordId || (m.wordId == old.wordId && m.copyLength < old.copyLength)))

/-- Maximize positive bit savings over 8-bit literals using a caller-supplied
    command cost. Use foldMatches instead for a context-dependent parser. -/
def bestMatchBy (ix : Index) (src : Array UInt8) (pos : Nat) (cost : Match → Nat) : Option Match :=
  let best := foldMatches ix src pos (none : Option (Nat × Match)) fun old m =>
    let saved := 8*m.outputLength - cost m
    if saved == 0 then old else
      match old with
      | none => some (saved, m)
      | some (s, prev) =>
        if saved > s || (saved == s && tieBetter m prev) then some (saved, m) else old
  best.map Prod.snd

/-- maxBackwardDistance is min(window size, bytes produced at the copy). -/
def bestMatch (ix : Index) (src : Array UInt8) (pos maxBackwardDistance : Nat) : Option Match :=
  bestMatchBy ix src pos (fun m => m.estimatedBits maxBackwardDistance)

end Br.Words

