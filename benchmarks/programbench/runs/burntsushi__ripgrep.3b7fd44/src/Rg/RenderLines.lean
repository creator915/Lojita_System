import Rg.Types
import LojitaCtx.Posix.Types
namespace Rg.RenderLines
open Rg.Types LojitaCtx.Posix

-- hi excludes the terminator, stop includes it. For an unterminated last
-- line hi = stop. There is no synthetic empty record after a final delimiter.
structure Line where
  num : Nat
  lo : Nat
  hi : Nat
  stop : Nat
  deriving Inhabited, Repr

structure Block where
  lines : List Line
  hits : List Hit
  deriving Inhabited, Repr

def slice (buf : ByteArray) (lo hi : Nat) : Bytes :=
  if hi ≤ lo then [] else (buf.extract lo hi).data.toList

def recordSep (nul : Bool) : UInt8 := if nul then 0 else 10

def endBytes (nul crlf : Bool) : Bytes :=
  if nul then [0] else if crlf then [13, 10] else [10]

def scanLines (sep : UInt8) (crlf : Bool) : Bytes → Nat → Nat → Nat → Bool → List Line → List Line
  | [], pos, lo, n, _, acc =>
    if pos == lo then acc.reverse else (⟨n, lo, pos, pos⟩ :: acc).reverse
  | x :: xs, pos, lo, n, wasCR, acc =>
    if x == sep then
      let hi := if crlf && wasCR then pos - 1 else pos
      scanLines sep crlf xs (pos+1) (pos+1) (n+1) false (⟨n, lo, hi, pos+1⟩ :: acc)
    else scanLines sep crlf xs (pos+1) lo n (x == 13) acc

def linesOf (data : Bytes) (nul crlf : Bool) : List Line :=
  scanLines (recordSep nul) (crlf && !nul) data 0 0 1 false []

def moveHit (byN : Nat) (h : Hit) : Hit :=
  ⟨byN + h.start, byN + h.stop, h.caps.map fun (k, lo, hi) => (k, byN+lo, byN+hi)⟩

def searchLine (buf : ByteArray) (findHits : Finder) (l : Line) : Block :=
  let hs := findHits (slice buf l.lo l.hi)
  ⟨[l], if l.lo == 0 then hs else hs.map (moveHit l.lo)⟩

-- Assign starts monotonically to physical records. An empty match at EOF
-- belongs to the last record only if the record was not already terminated.
def claimStarts (l : Line) (acc : List Hit) : List Hit → List Hit × List Hit
  | [] => (acc, [])
  | h :: hs =>
    if h.start < l.stop || (h.start == l.stop && l.hi == l.stop) then
      claimStarts l (h :: acc) hs
    else (acc, h :: hs)

def flush (revLines : List Line) (revHits : List Hit) (acc : List Block) : List Block :=
  if revLines.isEmpty then acc else ⟨revLines.reverse, revHits.reverse⟩ :: acc

-- Fuse consecutive lines into a single match block *only* when a hit
-- crosses their boundary. Replacement can then consume the internal newline.
def groupLoop : List Line → List Hit → Nat → List Line → List Hit → List Block → List Block
  | [], _, _, ls, hs, acc => (flush ls hs acc).reverse
  | l :: rest, hits, frontier, revLines, revHits, acc =>
    let (newRev, tailHits) := claimStarts l [] hits
    let cont := l.lo < frontier
    let finish := newRev.foldl (fun m h => max m h.stop) frontier
    let acc := if cont then acc else flush revLines revHits acc
    let ls := l :: (if cont then revLines else [])
    let hs := newRev ++ (if cont then revHits else [])
    groupLoop rest tailHits finish ls hs acc

def groupMulti (ls : List Line) (hits : List Hit) : List Block :=
  groupLoop ls hits 0 [] [] []

-- Index-based escapes for byte-valued field/context separators. Ordinary
-- path, file content and replacement bytes are never round-tripped via UTF-8.
def digit16 (x : UInt8) : Option Nat :=
  let v := x.toNat
  if 48 ≤ v && v ≤ 57 then some (v-48)
  else if 65 ≤ v && v ≤ 70 then some (v-55)
  else if 97 ≤ v && v ≤ 102 then some (v-87)
  else none

def unescapeAux : Bytes → Bytes → Bytes
  | 92 :: 120 :: a :: c :: xs, acc =>
    match digit16 a, digit16 c with
    | some i, some j => unescapeAux xs (UInt8.ofNat (16*i+j) :: acc)
    | _, _ => unescapeAux xs (c :: a :: 120 :: 92 :: acc)
  | 92 :: x :: xs, acc =>
    let y : Option UInt8 := if x == 48 then some 0 else if x == 110 then some 10
      else if x == 114 then some 13 else if x == 116 then some 9
      else if x == 92 then some 92 else none
    match y with
    | some v => unescapeAux xs (v :: acc)
    | none => unescapeAux xs (x :: 92 :: acc)
  | x :: xs, acc => unescapeAux xs (x :: acc)
  | [], acc => acc.reverse

def separator (s : String) : Bytes := unescapeAux (b s) []

inductive Token where
  | lit (v : Bytes)
  | cap (key : String)
  deriving Repr, Inhabited

def isNameByte (x : UInt8) : Bool :=
  (x ≥ 48 && x ≤ 57) || (x ≥ 65 && x ≤ 90) || (x ≥ 97 && x ≤ 122) || x == 95

def flushLit (litRev : Bytes) (acc : List Token) : List Token :=
  if litRev.isEmpty then acc else Token.lit litRev.reverse :: acc

-- The budget is the template length, an upper bound on lexing steps.
-- Braced names need a closing brace. Bare references use longest name.
def lexAux : Nat → Bytes → Bytes → List Token → List Token
  | 0, _, rev, acc => (flushLit rev acc).reverse
  | _+1, [], rev, acc => (flushLit rev acc).reverse
  | n+1, 36 :: 36 :: xs, rev, acc => lexAux n xs (36 :: rev) acc
  | n+1, 36 :: 123 :: xs, rev, acc =>
    let name := xs.takeWhile (· != 125)
    match xs.drop name.length with
    | _ :: rest => lexAux n rest [] (.cap (str name) :: flushLit rev acc)
    | [] => lexAux n xs (123 :: 36 :: rev) acc
  | n+1, 36 :: xs, rev, acc =>
    let name := xs.takeWhile isNameByte
    if name.isEmpty then lexAux n xs (36 :: rev) acc
    else lexAux n (xs.drop name.length) [] (.cap (str name) :: flushLit rev acc)
  | n+1, x :: xs, rev, acc => lexAux n xs (x :: rev) acc

def template (s : String) : List Token :=
  let bs := b s
  lexAux bs.length bs [] []

def capture (buf : ByteArray) (h : Hit) (k : String) : Bytes :=
  if k == "0" then slice buf h.start h.stop else
  match h.caps.find? (fun p => p.1 == k) with
  | some (_, lo, hi) => slice buf lo hi
  | none => []

def expand (buf : ByteArray) (t : List Token) (h : Hit) : Bytes :=
  t.flatMap fun
    | .lit v => v
    | .cap key => capture buf h key

-- An early stop in a reader callback reports bytes already retired from the
-- rolling input buffer, unlike a slice search which reports its cursor.
def committed (data : Bytes) (term : UInt8) (through history : Nat) : Nat :=
  let n := if through == data.length && data.getLast? != some term then through else
    if through <= 3 then 0 else if through <= 65536 then 3 else ((through-1) / 65536)*65536
  let ls := (linesOf (data.take n) (term == 0) false).reverse
  let complete := ls.dropWhile (fun l => l.hi == l.stop)
  let keep := if history > 0 then history+1 else 0
  ((complete.drop keep).head?.map (·.stop)).getD 0

end Rg.RenderLines
