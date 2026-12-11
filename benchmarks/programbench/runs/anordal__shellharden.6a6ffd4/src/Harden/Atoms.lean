import LojitaCtx.Posix.Types
import Harden.Types
namespace Harden.Atoms
open Harden.Types

-- All positions, including fault widths and delegated command boundaries, are byte offsets.
private def scanAux (d : Input) (p : Nat → Bool) : Nat → Nat → Nat
  | 0, i => i
  | n+1, i => if p (atN d i) then scanAux d p n (i+1) else i

private def scan (d : Input) (i : Nat) (p : Nat → Bool) : Nat :=
  scanAux d p (d.size - i) i

private inductive Form where
  | other | name | positional | special | param | cmd | tick | calc
  deriving BEq

private def fixedSpecial (c : Nat) : Bool :=
  c == 35 || c == 33 || c == 36 || c == 63

private def formAt (d : Input) (i : Nat) : Form :=
  let c := atN d i
  if c == 96 then .tick else if c != 36 then .other else
    let n := atN d (i+1)
    if letter n then .name
    else if digit n then .positional
    else if n == 123 then .param
    else if n == 40 then (if atN d (i+2) == 40 then .calc else .cmd)
    else if fixedSpecial n || n == 64 || n == 42 || n == 45 then .special
    else .other

private def wantsQuotes (d : Input) (i : Nat) : Form → Bool
  | .name | .positional | .tick | .cmd => true
  | .param => !fixedSpecial (atN d (i+2))
  | .special => !fixedSpecial (atN d (i+1))
  | .other | .calc => false

private def positionError (d : Input) (i : Nat) : Parsed :=
  let msg := "This does not mean what it looks like. You may be forgiven to think that the full string of numerals is the variable name. Only the fist is.\n\nTry this and be shocked: f() { echo \"$9\" \"$10\"; }; f a b c d e f g h i j\n\nHere is where braces should be used to disambiguate, e.g. \"${10}\" vs \"${1}0\".\n\nSyntactic pitfalls are deemed too dangerous to fix automatically\n(the purpose of Shellharden is to fix vulnerable code – code that mostly does what it looks like, as opposed to code that never does what it looks like):\n* Fixing what it does would be 100% subtle and might slip through code review unnoticed.\n* Fixing its look would make a likely bug look intentional."
  ⟨i, [], some (.syntaxAt i (scan d (i+1) digit - i) "Unsupported syntax: Syntactic pitfall" msg)⟩

private def eofAt (i : Nat) : Parsed := ⟨i, [], some .eof⟩

private def escapeAt (d : Input) (i : Nat) : Parsed :=
  let j := min (i+2) d.size
  ⟨j, [seg d .escape i j], if j < i+2 then some .eof else none⟩

private def singleAt (d : Input) (i : Nat) : Parsed :=
  let j := scan d (i+1) (· != 39)
  if j < d.size then token d .singleQ i (j+1)
  else ⟨j, [seg d .singleQ i j], some .eof⟩

-- Within a parameter operator's word we only locate the end, not re-lex its
-- contents as command arguments. In particular the entire range stays variable-colored.
private def paramScan (d : Input) : Nat → Nat → Nat → Nat × Bool
  | 0, i, _ => (i,false)
  | n+1, i, depth =>
    let c := atN d i
    if c == 256 then (i,false)
    else if c == 125 && depth == 0 then (i+1,true)
    else if c == 125 then paramScan d n (i+1) (depth-1)
    else if c == 92 then paramScan d n (min (i+2) d.size) depth
    else if c == 36 && atN d (i+1) == 123 then paramScan d n (i+2) (depth+1)
    else paramScan d n (i+1) depth

private inductive Zone where
  | bare | joining | quoted
  deriving BEq

-- A synthetic opening quote can swallow a subsequent literal opening quote.
-- Don't fuse a name with identifier bytes which will be on the other side.
private def guardName (d : Input) (i j : Nat) : Bool :=
  let k := scan d j (· == 34)
  let n := atN d k
  k-i ≥ 128 || n == 256 || ident n

-- The scanner commits a fragment of a long identifier at each full window.
-- Each committed fragment in a newly braced name closes that fragment.
private def nameRuns (d : Input) (j : Nat) : Nat → Nat → Nat → List Piece
  | 0, k, _ => [seg d .variable k j, add .variable "}"]
  | f+1, k, w =>
    if k+w > j then [seg d .variable k j, add .variable "}"]
    else seg d .variable k (k+w) :: add .variable "}" :: nameRuns d j f (k+w) 128

private def namedAt (d : Input) (i : Nat) (z : Zone) : Parsed :=
  let j := scan d (i+1) ident
  if z == .joining && guardName d i j then
    ⟨j, seg d .variable i (i+1) :: add .variable "{" :: nameRuns d j ((j-i)/128+1) (i+1) 127, none⟩
  else token d .variable i j

private def paramAt (d : Input) (i : Nat) (z : Zone) (term : Nat) : Parsed :=
  let k := i+2
  let e := scan d k ident
  let lead := atN d e
  let fromPos := min d.size (if lead == 125 then e else if lead == 91 && atN d (e+1) != 125 then e+2 else e+1)
  let (j, closed) := paramScan d (d.size - fromPos + 1) fromPos 0
  let named := letter (atN d k)
  let ps :=
    if closed && (z == .joining || (z == .quoted && term == 34 && atN d j == 34)) && named && e+1 == j && !guardName d i j then
      [seg d .variable i (i+1), cut .variable (slice d (i+1) k), seg d .variable k e,
       cut .variable (slice d e j)]
    else if z == .joining && startsAt d e "[*" then
      [seg d .variable i (e+1), cut .variable (slice d (e+1) (e+2)), add .variable "@",
       seg d .variable (e+2) j]
    else [seg d .variable i j]
  ⟨j, ps, if closed then none else some .eof⟩

private def commandAt (d : Input) (sub : SubParser) (i : Nat) (tick convert : Bool) : Parsed :=
  let k := i + (if tick then 1 else 2)
  let stop := if tick then 96 else 41
  let e := k+4
  let q := if startsAt d k (if tick then "pwd`" else "pwd)") then scan d e (· == 34) else d.size
  let brace := ident (atN d q)
  if q < d.size && q-i < 128 && (!tick || convert || !brace) then
    let rhs := if brace then "{PWD}" else "PWD"
    let ps := if tick then [cut .variable (slice d i e), add .variable ("$" ++ rhs)]
              else [seg d .variable i (i+1), cut .variable (slice d (i+1) e), add .variable rhs]
    ⟨e, ps, none⟩
  else
    let mid := sub k stop
    let rewrite := tick && convert
    let opn := if rewrite then [cut .plain (slice d i k), add .plain "$("] else [seg d .plain i k]
    match mid.fault with
    | some f => ⟨mid.next, opn ++ mid.pieces, some f⟩
    | none =>
      let j := mid.next
      if atN d j != stop then ⟨j, opn ++ mid.pieces, some .eof⟩
      else
        let cls := if rewrite then [cut .plain (slice d j (j+1)), add .plain ")"]
                   else [seg d .plain j (j+1)]
        ⟨j+1, opn ++ (mid.pieces ++ cls), none⟩

private inductive Frame where
  | start (safe : Bool) (term : Nat) (ambient : Style)
  | joinQ (term : Nat)
  | dq (initial : Bool)
  | ansi
  | arith (depth : Nat)

private abbrev Step := Parsed × List Frame

private def expanded (d : Input) (sub : SubParser) (i : Nat) (f : Form) (z : Zone)
    (term : Nat) (first : Bool) (tail : List Frame) : Step :=
  if f == .positional && digit (atN d (i+2)) then (positionError d i, [])
  else
    let p := match f with
      | .name => namedAt d i z
      | .positional => token d .variable i (i+2)
      | .special => token d .variable i (i+2)
      | .param => paramAt d i z term
      | .cmd => commandAt d sub i false false
      | .tick => commandAt d sub i true (z != .bare)
      | .calc => token d .math i (i+3)
      | .other => token d .plain i (i+1)
    let p := if first then {p with pieces := add .doubleQ "\"" :: p.pieces} else p
    (p, if f == .calc then .arith 2 :: tail else tail)

-- Literal bytes accepted between two expansions sharing an inserted pair
-- of double quotes. In particular, '*' and '?' stop the lookahead.
private def bridgeByte (c : Nat) : Bool :=
  ident c || (128 ≤ c && c < 256) || c == 47 || c == 58 || c == 46 ||
  c == 45 || c == 43 || c == 44 || c == 61 || c == 64 || c == 91 || c == 93 ||
  c == 123 || c == 125 || c == 94 || c == 126

private def lookWidth (d : Input) (j : Nat) : Form → Nat
  | .name => scan d (scan d (j+1) ident) (· == 34) - j + 1
  | .param =>
    let k := scan d (j+2) ident
    if atN d k == 125 && !digit (atN d (j+2)) then scan d (k+1) (· == 34) - j + 1 else k-j+1
  | .positional => 3
  | .cmd | .tick =>
    let tick := atN d j == 96
    let k := j+(if tick then 1 else 2)
    let e := scan d k (fun c => 97 ≤ c && c ≤ 122)
    if atN d e == (if tick then 96 else 41) then scan d (e+1) (· == 34) - j + 1 else e-j+1
  | .calc => 3
  | .special => 2
  | .other => 1

-- Is the first transition of an atom determined by this lookahead window?
-- The test-command recognizer does not commit its operator change on an
-- incomplete operand prefix, even though the EOF pass still colors that atom.
def canStartOperand (d : Input) (i cap : Nat) : Bool :=
  let f := formAt d i
  f == .other || lookWidth d i f ≤ min cap (d.size - i) || (f == .positional && i+2 ≤ d.size)

private def step (d : Input) (sub : SubParser) (i : Nat) (frame : Frame)
    (tail : List Frame) : Step :=
  let c := atN d i
  let k := atN d (i+1)
  match frame with
  | .start safe term ambient =>
    if c == 256 || c == term then (⟨i, [], none⟩, tail)
    else if c == 92 then (escapeAt d i, tail)
    else if c == 39 then (singleAt d i, tail)
    else if c == 34 then (token d .doubleQ i (i+1), .dq true :: tail)
    else if c == 36 && k == 39 then (token d .ansiQ i (i+2), .ansi :: tail)
    else
      let form := formAt d i
      if form == .other then (token d ambient i (i+1), tail)
      else if !safe && form == .special && k == 42 then
        (⟨i+2, [add .doubleQ "\"", seg d .variable i (i+1), cut .variable (slice d (i+1) (i+2)), add .variable "@\""], none⟩, tail)
      else if !safe && wantsQuotes d i form then
        expanded d sub i form .joining term true (.joinQ term :: tail)
      else expanded d sub i form .bare term false tail
  | .joinQ term =>
    let j := scanAux d (fun b => b != term && bridgeByte b) (min 128 (d.size-i)) i
    let b := atN d j
    let bridge := if i == j then [] else [seg d .doubleQ i j]
    if b == 34 && b != term && j-i < 128 then
      (⟨j+1, bridge ++ [cut .doubleQ (slice d j (j+1))], none⟩, .dq true :: tail)
    else
      let form := formAt d j
      if b == term || form == .other || (i < j && j-i + lookWidth d j form > min 128 (d.size-i)) then (⟨i, [add .doubleQ "\""], none⟩, tail)
      else
        let (p, cont) := expanded d sub j form .joining term false (.joinQ term :: tail)
        ({p with pieces := bridge ++ p.pieces}, cont)
  | .ansi =>
    if c == 256 then (eofAt i, [])
    else if c == 39 then (token d .ansiQ i (i+1), tail)
    else if c == 92 then (escapeAt d i, .ansi :: tail)
    else
      let j := scan d (i+1) (fun b => b != 39 && b != 92)
      (token d .ansiQ i j, .ansi :: tail)
  | .dq init =>
    if c == 256 then (eofAt i, [])
    else if c == 34 then (token d .doubleQ i (i+1), tail)
    else if c == 92 then (escapeAt d i, .dq init :: tail)
    else
      let f := formAt d i
      if f != .other then expanded d sub i f .quoted (if init then 34 else 0) false (.dq false :: tail)
      else
        let j := scan d (i+1) (fun b => b != 36 && b != 96 && b != 34 && b != 92)
        (token d .doubleQ i j, .dq false :: tail)
  | .arith depth =>
    let cont := .arith depth :: tail
    if c == 256 then (eofAt i, [])
    else if c == 40 then (token d .math i (i+1), .arith (depth+1) :: tail)
    else if c == 41 && depth ≤ 1 then (token d .math i (i+1), tail)
    else if c == 41 then (token d .math i (i+1), .arith (depth-1) :: tail)
    else if c == 92 then (escapeAt d i, cont)
    else if c == 39 then (singleAt d i, cont)
    else if c == 34 then (token d .doubleQ i (i+1), .dq true :: cont)
    else if c == 36 && k == 39 then (token d .ansiQ i (i+2), .ansi :: cont)
    else
      let f := formAt d i
      if f != .other then expanded d sub i f .bare 41 false cont
      else
        let j := scan d (i+1) fun b =>
          b != 40 && b != 41 && b != 92 && b != 39 && b != 34 && b != 36 && b != 96
        (token d .math i j, cont)

private def drive (d : Input) (sub : SubParser) : Nat → Nat → List Frame → List Piece → Parsed
  | _, i, [], rev => ⟨i, rev.reverse, none⟩
  | 0, i, _ :: _, rev => ⟨i, rev.reverse, some .eof⟩
  | n+1, i, f :: fs, rev =>
    let (p, cont) := step d sub i f fs
    let rev := p.pieces.foldl (fun acc x => x :: acc) rev
    match p.fault with
    | some err => ⟨p.next, rev.reverse, some err⟩
    | none => drive d sub n p.next cont rev

-- Every continuing transition consumes at least one byte. The two extra
-- transitions suffice to commit a pending quote boundary and report EOF.
def atom (d : Input) (sub : SubParser) : AtomParser :=
  fun start safe endByte ambient =>
    drive d sub (d.size - start + 2) start [.start safe endByte ambient] []

end Harden.Atoms
