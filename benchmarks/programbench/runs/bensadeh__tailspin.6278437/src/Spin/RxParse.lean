import Spin.Types
import Spin.TomlBase
import Spin.RxBase
namespace Spin.RxParse

open Spin.Types Spin.TomlBase Spin.RxBase

abbrev Pred := Char → Bool

def between (f : Flags) (a b : Char) : Pred := withCase f (fun c => a ≤ c && c ≤ b)

def classStart (s : Chars) (f : Flags) (i : Nat) : Nat × Nat × Bool × Pred := Id.run do
  let j := skip s f (i+1)
  let neg := atC s j == '^'
  let j := if neg then skip s f (j+1) else j
  return if atC s j == ']' then (j+1,j+1,neg,(· == ']')) else (j,j,neg,fun _ => false)

def posixClass (s : Chars) (f : Flags) (i : Nat) : Option (UnitPat × Nat) := do
  if atC s (i+1) != ':' then none else
    let neg := atC s (i+2) == '^'
    let start := i + (if neg then 3 else 2)
    let stop := span Char.isAlpha s start
    if atC s stop != ':' || atC s (stop+1) != ']' then none else
      let p ← asciiTest (sub s start stop)
      let p := withCase f p
      some (⟨none, inverse neg p⟩,stop+2)

mutual
  def elemP (s : Chars) (f : Flags) : Nat → Nat → Result (UnitPat × Nat)
    | 0, i => failAt i i "unclosed character class"
    | n+1, i => do
      if atC s i == '\\' then
        let (a,j) ← escUnit s f i
        if !f.unicode && (a.plain.any fun c => c.toNat ≥ 128) then return ← failAt i j "Unicode not allowed here"
        return (a,j)
      if atC s i != '[' then
        if !f.unicode && (atC s i).toNat ≥ 128 then return ← failAt i (i+1) "Unicode not allowed here"
        return (chr f (atC s i),i+1)
      if let some res := posixClass s f i then
        if !f.unicode && res.1.test (Char.ofNat 255) then return ← failAt i res.2 "pattern can match invalid UTF-8"
        return res
      let (j,hey,neg,acc) := classStart s f i
      let (p,stop) ← classP s f n i hey j id acc
      if !f.unicode && neg != p (Char.ofNat 255) then return ← failAt i stop "pattern can match invalid UTF-8"
      return (⟨none,inverse neg p⟩,stop)
  def classP (s : Chars) (f : Flags) : Nat → Nat → Nat → Nat → (Pred → Pred) → Pred → Result (Pred × Nat)
    | 0, start, hi, _, _, _ => failAt start hi "unclosed character class"
    | n+1, start, hi, offset, outer, acc => do
      let i := skip s f offset
      if i ≥ s.size then return ← failAt start hi "unclosed character class"
      let c := atC s i
      if c == ']' then return (outer acc,i+1)
      if ['&','~','-'].contains c && atC s (i+1) == c then
        let left := outer acc
        let g := fun (right : Pred) (x : Char) => match c with
          | '&' => left x && right x
          | '~' => left x != right x
          | _ => left x && !right x
        return ← classP s f n start hi (i+2) g (fun _ => false)
      let (a,endA) ← elemP s f n i
      let dash := skip s f endA
      let j := skip s f (dash+1)
      if atC s dash == '-' && j < s.size && atC s j != ']' && atC s j != '-' then
        let (b,stop) ← elemP s f n j
        let some l := a.plain | return ← failAt i endA "invalid range boundary, must be a literal"
        let some r := b.plain | return ← failAt j stop "invalid range boundary, must be a literal"
        if l > r then return ← failAt i stop "invalid character class range, the start must be <= the end"
        return ← classP s f n start hi stop outer (fun x => acc x || between f l r x)
      classP s f n start hi endA outer (fun x => acc x || a.test x)
end

structure Ctx where
  flags : Flags := {}
  seqRev : List Node := []
  altsRev : List Node := []
  deriving Inhabited

def joined (op : Node → Node → Node) : List Node → Node
  | [] => .empty
  | h :: t => t.foldl (fun a x => op x a) h

def Ctx.node (c : Ctx) := joined .alt (joined .seq c.seqRev :: c.altsRev)
def Ctx.add (c : Ctx) (n : Node) := { c with seqRev := n :: c.seqRev }

structure Frame where
  start : Nat
  capture : Bool
  parent : Ctx
  deriving Inhabited

def countBounds (s : Chars) (i : Nat) : Result (Nat × Option Nat × Nat) := do
  let q := atC s i
  if q == '*' then return (0,none,i+1)
  if q == '+' then return (1,none,i+1)
  if q == '?' then return (0,some 1,i+1)
  let a := span (space true) s (i+1)
  let b := span Char.isDigit s a
  let invalid := "repetition quantifier expects a valid decimal"
  let unclosed := "unclosed counted repetition"
  if a ≥ s.size then return ← failAt i a unclosed
  let some n := (sub s a b).toNat? | return ← failAt a (a+1) invalid
  if n > 4294967295 then return ← failAt a b "decimal literal invalid"
  let c := span (space true) s b
  if atC s c == '}' then return (n,some n,c+1)
  if atC s c != ',' then return ← failAt i c unclosed
  let d := span (space true) s (c+1)
  if atC s d == '}' then return (n,none,d+1)
  if d ≥ s.size then return ← failAt i d unclosed
  let e := span Char.isDigit s d
  let some hi := (sub s d e).toNat? | return ← failAt d (d+1) invalid
  if hi > 4294967295 then return ← failAt d e "decimal literal invalid"
  let z := span (space true) s e
  if atC s z != '}' then return ← failAt i z unclosed
  if hi < n then return ← failAt i (z+1) "invalid repetition count range, the start must be <= the end"
  pure (n,some hi,z+1)

def flagAux (s : Chars) : Nat → Nat → Flags → Bool → List (Char × Nat) → Result (Flags × Nat)
  | 0, i, _, _, _ => failAt i i "expected flag but got end of regex"
  | fuel+1, i, f, on, seen => do
    let c := atC s i
    if i ≥ s.size then return ← failAt i i "expected flag but got end of regex"
    if c == ')' || c == ':' then
      if (seen.head?.map Prod.fst) == some '-' then return ← failAt (i-1) i "dangling flag negation operator"
      return (f,i)
    if let some old := seen.lookup c then
      return ← bothAt ⟨old,old+1⟩ ⟨i,i+1⟩ (if c == '-' then "flag negation operator repeated" else "duplicate flag")
    if c == '-' then return ← flagAux s fuel (i+1) f false ((c,i) :: seen)
    let next? : Option Flags := match c with
      | 'i' => some { f with insensitive := on } | 'm' => some { f with multiline := on }
      | 's' => some { f with dotNL := on } | 'x' => some { f with verbose := on }
      | 'U' => some { f with swap := on } | 'u' => some { f with unicode := on }
      | 'R' => some { f with crlf := on } | _ => none
    let some next := next? | return ← failAt i (i+1) "unrecognized flag"
    flagAux s fuel (i+1) next on ((c,i) :: seen)

def escapeNode (s : Chars) (f : Flags) (i : Nat) : Result (Node × Nat) := do
  let c := atC s (i+1)
  if c == 'A' then return (.anchor fun _ p => p == 0, i+2)
  if c == 'z' then return (.anchor fun a p => p == a.size, i+2)
  if ['b','B','<','>'].contains c then
    let k := match c with | 'B' => "not" | '<' => "start" | '>' => "end" | _ => ""
    if c == 'b' && atC s (i+2) == '{' && (atC s (i+3)).isAlpha then
      let z := span (fun d => d != '}') s (i+3)
      if z ≥ s.size then return ← failAt (i+2) z "special word boundary assertion is either unclosed or contains an invalid character"
      let field := sub s (i+3) z
      if !["start","end","start-half","end-half"].contains field then
        return ← failAt (i+3) z "unrecognized special word boundary assertion, valid choices are: start, end, start-half or end-half"
      return (.anchor (testWord f.unicode field),z+1)
    return (.anchor (testWord f.unicode k),i+2)
  let (x,j) ← escUnit s f i
  return (.lit x.test,j)

def parseAux (s : Chars) : Nat → Nat → Ctx → List Frame → Nat → List (String × Loc) → Result (Node × Nat)
  | 0, i, _, _, _, _ => failAt i i "pattern nested too deeply"
  | fuel+1, offset, ctx, frames, count, names => do
    let f := ctx.flags
    let i := skip s f offset
    if i ≥ s.size then
      if let fr :: _ := frames then return ← failAt fr.start (fr.start+1) "unclosed group"
      return (ctx.node,count)
    let c := atC s i
    if c == '|' then
      return ← parseAux s fuel (i+1) { ctx with seqRev := [], altsRev := joined .seq ctx.seqRev :: ctx.altsRev } frames count names
    if c == ')' then
      let fr :: rest := frames | return ← failAt i (i+1) "unopened group"
      let r := if fr.capture then Node.cap ctx.node else ctx.node
      return ← parseAux s fuel (i+1) (fr.parent.add r) rest count names
    if c == '(' then
      let j := i+1
      if atC s j != '?' then return ← parseAux s fuel j { flags := f } (⟨i,true,ctx⟩ :: frames) (count+1) names
      let a := j+1
      if a ≥ s.size then return ← failAt i (i+1) "unclosed group"
      let t := atC s a
      if t == ')' then return ← failAt j (j+1) "repetition operator missing expression"
      if t == '!' || t == '=' || t == '<' && ['!','='].contains (atC s (a+1)) then
        return ← failAt i (if t == '<' then a+2 else a+1) "look-around, including look-ahead and look-behind, is not supported"
      if t == '<' || t == 'P' && atC s (a+1) == '<' then
        let start := if t == '<' then a+1 else a+2
        let z := span (· != '>') s start
        if z ≥ s.size then return ← failAt z z "unclosed capture group name"
        if z == start then return ← failAt start (start+1) "empty capture group name"
        for k in [start:z] do
          let ch := atC s k
          if !(letter true ch || ch == '_' || k > start && (ch.isDigit || ch == '.' || ch == '[' || ch == ']')) then
            return ← failAt k (k+1) "invalid capture group character"
        let name := sub s start z
        if let some old := names.lookup name then return ← bothAt old ⟨start,z⟩ "duplicate capture group name"
        return ← parseAux s fuel (z+1) {flags := f} (⟨i,true,ctx⟩ :: frames) (count+1) ((name,⟨start,z⟩) :: names)
      let (f',z) ← flagAux s (s.size-a+1) a f true []
      if atC s z == ')' then
        return ← parseAux s fuel (z+1) { ctx with flags := f' } frames count names
      return ← parseAux s fuel (z+1) { flags := f' } (⟨i,false,ctx⟩ :: frames) count names
    if ['*','+','?','{'].contains c then
      let cur :: rest := ctx.seqRev | return ← failAt i (i+1) "repetition operator missing expression"
      let (lo,hi,z) ← countBounds s i
      let z := skip s f z
      let nongreedy := atC s z == '?'
      let r := Node.repeat cur lo hi (nongreedy == f.swap)
      return ← parseAux s fuel (if nongreedy then z+1 else z) {ctx with seqRev := r :: rest} frames count names
    if c == '.' && !f.unicode then return ← failAt i (i+1) "pattern can match invalid UTF-8"
    let (r,j) ← if c == '[' then do
        let (e,j) ← elemP s f (2*(s.size-i)+3) i
        pure (Node.lit e.test,j)
      else if c == '\\' then escapeNode s f i
      else if c == '^' then pure (.anchor (fun a p => p == 0 || f.multiline && p > 0 && atC a (p-1) == '\n'),i+1)
      else if c == '$' then pure (.anchor (fun a p => p == a.size || f.multiline && atC a p == '\n'),i+1)
      else if c == '.' then pure (.lit (fun d => f.dotNL || d != '\n' && (!f.crlf || d != '\r')),i+1)
      else pure (.lit (chr f c).test,i+1)
    parseAux s fuel j (ctx.add r) frames count names

def parse (pattern : String) : Except String (Node × Nat) :=
  let s := pattern.toList.toArray
  (parseAux s (s.size+1) 0 {} [] 0 []).mapError (rxErr pattern)

end Spin.RxParse


