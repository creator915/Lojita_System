import Rip.Types
namespace Rip.Filter

open Rip.Types

/-- Lower tail of the number of distinct symbols in n draws from an m-letter alphabet.
    The descending update keeps the preceding row at k and k-1 intact. -/
def occupancy (n m distinct : Nat) : Float := Id.run do
  if distinct >= min m n then return 1
  let mut row := Array.replicate (distinct+1) (1.0 : Float)
  let f := m.toFloat
  for _ in [:n] do
    for j in [:distinct+1] do
      let k := distinct-j
      let t := k.toFloat / f
      let prev := if k == 0 then 0 else row[k-1]!
      row := row.set! k (t * row[k]! + (1-t)*prev)
    if row[distinct]! < 1.0e-7 then return 0
  return row[distinct]!

/-- Inclusive lower and upper binomial tails. Accumulate relative to the mode,
    so a long candidate doesn't underflow the starting mass. -/
def tails (n k a m : Nat) : Float × Float := Id.run do
  if a == 0 then return (1, if k == 0 then 1 else 0)
  if a >= m then return (if k >= n then 1 else 0, 1)
  let mode := ((n+1)*a)/m
  let mut norm : Float := 1
  let mut lo : Float := if mode <= k then 1 else 0
  let mut hi : Float := if k <= mode then 1 else 0
  let odds := a.toFloat / (m-a).toFloat
  let mut w : Float := 1
  for t in [:mode] do
    let i := mode-t
    w := w * i.toFloat / ((n-i+1).toFloat * odds)
    if w < 1.0e-18 then break
    norm := norm+w
    if i-1 <= k then lo := lo+w
    if k <= i-1 then hi := hi+w
  w := 1
  for t in [:n-mode] do
    let i := mode+t
    w := w * (n-i).toFloat * odds / (i+1).toFloat
    if w < 1.0e-18 then break
    norm := norm+w
    if i+1 <= k then lo := lo+w
    if k <= i+1 then hi := hi+w
  return (lo/norm, hi/norm)

def tailMin (n k a m : Nat) : Float :=
  let p := tails n k a m
  min p.1 p.2

/-- Common adjacent bytes from the synthetic differential corpus. Indexed by the first
    printable ASCII byte minus 32; each row contains the accepted second bytes. -/
def followers : Array String := #[
  "", "", "", "", "", "", "", "", -- 32..39
  "", "", "", "", "", "kop", "./chkoprt", "EOcdefikmop", -- 40..47
  "0123456789ABCDEF", "/012345679ABDEF_", "0123458ABCDF", "/01245ABCD", "013458DEF", "012456789CEF", "0124579ABF", "/01234789ABDEF", -- 48..55
  "015789ADE", "0158CEF", "", "", "", "=", "", "", -- 56..63
  "", "0367ABCDE_ms", "01678CEF", "0168ADEFTo", "025679AEFei", "01245678ABCDEFNRVYqx", "01345678ABCDEF", "r", -- 64..71
  "", "nt", "", "Ee", "_i", "", "o", "Sfr", -- 72..79
  "K_a", "u", "S_e", "ALSTetu", "EXehoy", "n", "P", "", -- 80..87
  "_", "_", "", "", "", "", "", "1CKPabcdefgklmnoprstv", -- 88..95
  "", "_bcdgilmnprst", ".elrs", "/aehklortu", "._aeios", "-./LS_acdfglmnrstvwxy", ".aioy", "eimu", -- 96..103
  "_aert", "abcdefglmnostvz", "", "ei", "-aefilosuy", "abeglmopt", ".137EGLOT_acdegikost", "/S_cdklmnprtuv", -- 104..111
  "aehklort", "u", "-.ET_acdeiorsty", "./ET_aeiklpstw", "-./T_aehimorsuy", "abdelmnrst", "aei", "_o", -- 112..119
  "cpt", "._mnpw", "e", "", "", "", "" -- 120..126
]

def commonPair (prev curr : Nat) : Bool :=
  32 <= prev && prev <= 126 && curr <= 126 &&
    followers[prev-32]!.contains (Char.ofNat curr)

structure Counts where
  n : Nat := 0
  distinct : Nat := 0
  digits : Nat := 0
  rawDigits : Nat := 0
  pairs : Nat := 0
  upper : Nat := 0
  lower : Nat := 0
  allHex : Bool := true
  allUpperNum : Bool := true
  deriving Inhabited

def counts (s : String) : Counts := Id.run do
  let mut seen := Array.replicate 256 false
  let mut c : Counts := {}
  let mut prev := 256
  for b in s.toUTF8.data do
    let n := b.toNat
    let d := 48 <= n && n <= 57
    let up := 65 <= n && n <= 90
    let low := 97 <= n && n <= 122
    c := { n := c.n+1, distinct := c.distinct + (if seen[n]! then 0 else 1),
           digits := c.digits + (if d && n < 57 then 1 else 0),
           rawDigits := c.rawDigits + (if d then 1 else 0),
           pairs := c.pairs + (if commonPair prev n then 1 else 0),
           upper := c.upper + (if up && n < 90 then 1 else 0),
           lower := c.lower + (if low && n < 122 then 1 else 0),
           allHex := c.allHex && (d || (up && n <= 70) || (low && n <= 102)),
           allUpperNum := c.allUpperNum && (up || d) }
    seen := seen.set! n true
    prev := n
  return c

/-- Captures of at least 171 UTF-8 bytes are reported without these tests.
    For shorter captures, use the alphabet of the entire value. The 16-byte
    encoded regimes and the half-open counted ranges are observable in the CLI. -/
def randomCapture (s : String) : Bool :=
  if s.utf8ByteSize > 170 then true else
  let c := counts s
  let m := if c.n >= 16 && c.allHex then 16 else if c.n >= 16 && c.allUpperNum then 36 else 64
  let p := occupancy c.n m c.distinct
  let d := tailMin c.n c.digits 10 m
  let tests := if m == 16 then d else
    let ud := min d (tailMin c.n c.upper 26 m)
    if m == 36 then ud else min ud (tailMin c.n c.lower 26 m)
  let cutoff : Float := if c.rawDigits == 0 then 0.0001 else 0.00001
  let pairFactor := if m == 64 then tailMin c.n c.pairs 488 4096 else 1
  c.n != 0 && decide (p * tests * pairFactor >= cutoff)

/-- Group 1 is the surrounding disjunction. Among participating inner groups,
    capture precedence is by id, not list position or shortest span. -/
def inner (m : Found) : Option (Nat × Nat × Nat) :=
  m.caps.foldl (fun best c =>
    if c.1 <= 1 then best else
      match best with
      | none => some c
      | some old => if c.1 < old.1 then some c else best) none

def selected (m : Found) : Nat × Nat × Bool :=
  match inner m with
  | some (_, a, b) => (a,b,true)
  | none => (m.start,m.stop,false)

def value? (line : Array Char) (ignoredSecrets : List String) (m : Found) : Option String :=
  let (a,b,test) := selected m
  if b < a || (b == a && test) || b > line.size then none else
    let s := String.ofList (line.extract a b).toList
    if ignoredSecrets.contains s || (test && !randomCapture s) then none else some s

/-- Following a first hit, a pragma in the remaining suffix cancels the line.
    Ignore entries compare with the selected value, not its containing line. -/
def values (line : Array Char) (ms : List Found) (ignoredSecrets : List String) : List String :=
  match ms with
  | [] => []
  | first :: _ =>
    let (_, b, _) := selected first
    if (String.ofList (line.extract b line.size).toList).contains "pragma: allowlist secret" then []
    else ms.filterMap (value? line ignoredSecrets)

end Rip.Filter
