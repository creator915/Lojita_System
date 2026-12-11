import LojitaCtx.Posix.Types
import Harden.Types
namespace Harden.Commands
open Harden.Types
open LojitaCtx.Posix

structure Lexers where
  atom : Input → SubParser → AtomParser
  compound : Input → AtomParser → Nat → Nat → Option Parsed
  condCmd : Input → AtomParser → Nat → Nat → Option Parsed
  heredoc : Input → Nat → Option Parsed

inductive Phase where
  | head | cmd | args | assignment | array | pattern
  deriving BEq, Inhabited

structure Cursor where
  phase : Phase := .head
  cases : Nat := 0
  deriving Inhabited

def scanAux (d : Input) (p : Nat → Bool) : Nat → Nat → Nat
  | 0, i => i
  | f+1, i => if p (atN d i) then scanAux d p f (i+1) else i

def scan (d : Input) (i : Nat) (p : Nat → Bool) : Nat := scanAux d p (d.size - i) i

def whitespace (n : Nat) : Bool := n ≤ 32

def sep (n : Nat) : Bool := n == 10 || n == 59 || n == 124 || n == 38

def wordLimit (n : Nat) : Bool :=
  whitespace n || sep n || n == 40 || n == 41 || n == 60 || n == 62 || n == 96 || n == 256

def expansion (n : Nat) : Bool := n == 34 || n == 39 || n == 36 || n == 92 || n == 96

def keyword (bs : Bytes) : Bool :=
  (["if","then","elif","else","fi","do","done","until","while","{","}","!","function","declare","local","export","readonly"].map byt).contains bs

def subscripts (d : Input) (limit : Nat) : Nat → Nat → Nat
  | 0, i => i
  | f+1, i =>
    if atN d i == 91 then
      let j := scanAux d (· != 93) (limit-(i+1)) (i+1)
      if j < limit then subscripts d limit f (j+1) else limit
    else i

def assignPos (d : Input) (i j : Nat) : Option (Nat × Nat) :=
  let lim := min d.size (i+128)
  let k := subscripts d lim (lim-j) j
  if k ≥ i + 128 then none
  else if atN d k == 61 then some (k,k+1)
  else if k+1 < i+128 && atN d k == 43 && atN d (k+1) == 61 then some (k,k+2)
  else none

def commentTok (d : Input) (i : Nat) : Parsed :=
  token d .comment i (scan d (i+1) (· != 10))

def groupTok (d : Input) (sub : SubParser) (i : Nat) : Parsed :=
  let body := sub (i+1) 41
  let op := seg d .plain i (i+1)
  if body.fault.isSome then {body with pieces := op :: body.pieces}
  else if atN d body.next == 41 then
    ⟨body.next+1, op :: (body.pieces ++ [seg d .plain body.next (body.next+1)]), none⟩
  else ⟨body.next, op :: body.pieces, some .eof⟩

def endCaseTok (d : Input) (i : Nat) (missing : Bool) : Parsed :=
  let original := seg d .keyword i (i+4)
  ⟨i+4, if missing then [add .plain ";; ", original] else [original], none⟩

-- Scan a run with uniform style. Never cross the delimiter owned by the caller.
def literalEnd (d : Input) (i stop : Nat) (ph : Phase) : Nat :=
  scan d (i+1) fun n =>
    n != stop && !expansion n && n != 60 && n != 62 &&
    match ph with
    | .cmd => !whitespace n && !sep n && n != 40
    | .args => !sep n && n != 35
    | .assignment => !whitespace n && !sep n && n != 40
    | .array => n != 41 && n != 35
    | _ => false

def wordAt (lex : Lexers) (d : Input) (atom : AtomParser)
    (i stop : Nat) (ph : Phase) : Parsed := Id.run do
  let c := atN d i
  let sty : Style := if ph == .cmd then .command else .plain
  if c == 60 then
    if let some r := lex.heredoc d i then
      return {r with pieces := r.pieces.map (fun p => if p.style == .plain then {p with style := sty} else p)}
  if c == 62 && atN d (i+1) == 38 then
    return token d sty i (i+2)
  if expansion c then return atom i (ph == .assignment || ph == .pattern) stop sty
  return token d sty i (literalEnd d i stop ph)

def handleHead (lex : Lexers) (d : Input) (atom : AtomParser) (sub : SubParser)
    (i stop : Nat) (cur : Cursor) : Parsed × Cursor := Id.run do
  let c := atN d i
  if whitespace c then return (token d .plain i (scan d (i+1) whitespace), cur)
  if c == 35 then return (commentTok d i, cur)
  if sep c || c == 60 || c == 62 then return (token d .plain i (i+1), cur)
  if c == 92 && atN d (i+1) == 10 then return (token d .escape i (i+2), cur)
  if cur.cases != 0 && startsAt d i "esac" && !(97 ≤ atN d (i+4) && atN d (i+4) ≤ 122) then
    return (endCaseTok d i true, ⟨.head,cur.cases-1⟩)
  let j := if letter c then scan d (i+1) ident else i+1
  if letter c then
    if let some (k,n) := assignPos d i j then
      return (⟨n,[seg d .lhs i k,seg d .plain k n],none⟩, {cur with phase := .assignment})
  let boundary := wordLimit (atN d j)
  if c == 40 || c == 91 || (boundary && (c == 102 || c == 115 || c == 99)) then
    if let some r := lex.compound d atom i stop then
      if startsAt d i "case" then
        return (r, ⟨.pattern, cur.cases + 1⟩)
      return (r,cur)
  if c == 40 then return (groupTok d sub i, cur)
  if c == 91 || c == 116 then
    if let some r := lex.condCmd d atom i stop then
      return (r,{cur with phase := .args})
  if boundary then
    if keyword (slice d i j) then return (token d .keyword i j, cur)
  return (wordAt lex d atom i stop .cmd, {cur with phase := .cmd})

def step (lex : Lexers) (d : Input) (sub : SubParser) (i stop : Nat)
    (cur : Cursor) : Parsed × Cursor := Id.run do
  let c := atN d i
  let ph := cur.phase
  let atom := lex.atom d sub
  let mov := fun (phase : Phase) => {cur with phase := phase}
  if ph == .pattern then
    if c == 35 then return (commentTok d i, cur)
    if startsAt d i "esac" && !(97 ≤ atN d (i+4) && atN d (i+4) ≤ 122) then
      return (endCaseTok d i false, ⟨.head,cur.cases-1⟩)
    if c == 41 then return (token d .plain i (i+1), mov .head)
    if expansion c then return (atom i true stop .plain, cur)
    if 97 ≤ c && c ≤ 122 then return (token d .plain i (scan d (i+1) (fun n => 97 ≤ n && n ≤ 122)), cur)
    return (token d .plain i (i+1), cur)
  if ph == .array then
    if c == 41 then return (token d .plain i (i+1), mov .assignment)
    if c == 35 then return (commentTok d i,cur)
    return (wordAt lex d atom i 41 ph,cur)
  if c == 59 && cur.cases != 0 && atN d (i+1) == 59 then
    return (token d .plain i (i+2),mov .pattern)
  if ph == .head then return handleHead lex d atom sub i stop cur
  if sep c then return (token d .plain i (i+1), mov .head)
  if ph == .cmd then
    if c == 40 then return handleHead lex d atom sub i stop (mov .head)
    if whitespace c then return (token d .plain i (i+1),mov .args)
  if ph == .assignment then
    if whitespace c then return (token d .plain i (i+1),mov .head)
    if c == 40 then return (token d .plain i (i+1),mov .array)
  if ph == .args && c == 35 then return (commentTok d i,cur)
  return (wordAt lex d atom i stop ph,cur)

def run (lex : Lexers) (d : Input) : Nat → Nat → Nat → Cursor → List Piece → Parsed
  | 0, i, _, _, acc => ⟨i,acc.reverse,some .eof⟩
  | f+1, i, stop, cur, acc =>
    if i ≥ d.size then
      ⟨i,acc.reverse, if stop != 256 || cur.cases != 0 || cur.phase == .array then some .eof else none⟩
    else if atN d i == stop && (cur.phase != .array || stop == 41) && cur.phase != .pattern then
      ⟨i,acc.reverse,if cur.cases == 0 then none else some .eof⟩
    else
      let (r,nxt) := step lex d (fun j t => run lex d f j t {} []) i stop cur
      let acc' := r.pieces.reverseAux acc
      if r.fault.isSome then ⟨r.next,acc'.reverse,r.fault⟩
      else if r.next ≤ i then
        run lex d f (i+1) stop nxt ((seg d .plain i (i+1)) :: acc')
      else run lex d f r.next stop nxt acc'

def parse (lex : Lexers) (d : Input) : Parsed :=
  run lex d (d.size + 2) 0 256 {} []

end Harden.Commands
