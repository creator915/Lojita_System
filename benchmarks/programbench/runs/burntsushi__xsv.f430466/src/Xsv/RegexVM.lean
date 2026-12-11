import Xsv.Types
import Xsv.RegexChars
namespace Xsv.RegexVM
open Xsv.RegexChars

inductive Assertion where
  | start (multi : Bool)
  | stop (multi : Bool)
  | boundary (unicode positive : Bool)

inductive Expr where
  | eps
  | atom (unicode : Bool) (test : Pred)
  | check (a : Assertion)
  | cat (l r : Expr)
  | alt (l r : Expr)
  | repeat (e : Expr) (lo : Nat) (hi : Option Nat)

def joinSeq : Expr → Expr → Expr
  | .eps, r => r
  | l, .eps => l
  | l, r => .cat l r

def repeatExpr : Expr → Nat → Option Nat → Expr
  | .eps, _, _ | _, _, some 0 => .eps
  | e, 1, some 1 => e
  | e, lo, hi => .repeat e lo hi

inductive Inst where
  | accept
  | fork (left right : Nat)
  | eat (unicode : Bool) (test : Pred) (next : Nat)
  | check (a : Assertion) (next : Nat)

structure Program where
  code : Array Inst
  entry : Nat

private def emit (code : Array Inst) (inst : Inst) : Nat × Array Inst :=
  (code.size, code.push inst)

private def copies (sub : Nat → Array Inst → Nat × Array Inst) (optional : Bool) :
    Nat → Nat → Array Inst → Nat × Array Inst
  | 0, k, code => (k, code)
  | count+1, k, code =>
    let (body, code) := sub k code
    let (start, code) := if optional then emit code (.fork body k) else (body, code)
    copies sub optional count start code

-- Emit backwards from a shared continuation, without expanding the syntax tree.
private def build : Expr → Nat → Array Inst → Nat × Array Inst
  | .eps, k, code => (k, code)
  | .atom u p, k, code => emit code (.eat u p k)
  | .check a, k, code => emit code (.check a k)
  | .cat l r, k, code =>
    let (mid, code) := build r k code
    build l mid code
  | .alt l r, k, code =>
    let (a, code) := build l k code
    let (b, code) := build r k code
    emit code (.fork a b)
  | .repeat e lo (some hi), k, code =>
    let (tail, code) := copies (build e) true (hi-lo) k code
    copies (build e) false lo tail code
  | .repeat e lo none, k, code =>
    let fork := code.size
    let (body, code) := build e fork (code.push .accept)
    let code := code.setIfInBounds fork (.fork body k)
    if lo == 0 then (fork, code) else copies (build e) false (lo-1) body code

private def instCount : Expr → Nat
  | .eps => 0
  | .check _ | .atom .. => 1
  | .cat l r => instCount l + instCount r
  | .alt l r => instCount l + instCount r + 1
  | .repeat e lo none => instCount e * max 1 lo + 1
  | .repeat e lo (some hi) => instCount e * hi + (hi - lo)

def compile (e : Expr) : Except String Program := do
  if instCount e > 327680 then throw "CompiledTooBig(10485760)"
  let (start, code) := build e 0 #[.accept]
  return ⟨code, start⟩

-- Decode only from this byte offset. An invalid byte is not U+FFFD: it cannot
-- satisfy a Unicode atom, but it can satisfy an explicitly byte-mode atom.
private def scalarAt (bytes : Array UInt8) (i : Nat) : Option (Char × Nat) := do
  let x := (← bytes[i]?).toNat
  if x < 128 then return (Char.ofNat x, 1)
  if x < 194 || 244 < x then none else
    let y := (← bytes[i+1]?).toNat
    if y < 128 || 191 < y then none else
      if x < 224 then return (Char.ofNat ((x-192)*64 + (y-128)), 2)
      let z := (← bytes[i+2]?).toNat
      if z < 128 || 191 < z then none else
        let n := (x % 16)*4096 + (y-128)*64 + (z-128)
        if x < 240 then
          if n < 2048 || (55296 ≤ n && n < 57344) then none else return (Char.ofNat n, 3)
        else
          let w := (← bytes[i+3]?).toNat
          let cp := n*64 + (w-128)
          if w < 128 || 191 < w || cp < 65536 || cp > 1114111 then none
          else return (Char.ofNat cp, 4)

private def prevScalar (bytes : Array UInt8) (i : Nat) : Option Char :=
  ([1,2,3,4] : List Nat).findSome? fun width =>
    if i < width then none else
      (scalarAt bytes (i-width)).bind fun (c,n) => if n == width then some c else none

private def assertionHolds (bytes : Array UInt8) (i : Nat) : Assertion → Bool
  | .start m => i == 0 || (m && bytes[i-1]? == some 10)
  | .stop m => i == bytes.size || (m && bytes[i]? == some 10)
  | .boundary u pos =>
    if u then
      let l := prevScalar bytes i
      let r := scalarAt bytes i
      -- Negated Unicode boundaries are not spurious empty matches in the
      -- middle of a multibyte scalar.
      let valid := (i == 0 || l.isSome) && (i == bytes.size || r.isSome)
      let boundary := l.any (word true) != r.any (fun (c,_) => word true c)
      if pos then boundary else valid && !boundary
    else
      let left := i != 0 && (bytes[i-1]?).any (fun b => word false (Char.ofNat b.toNat))
      let right := (bytes[i]?).any (fun b => word false (Char.ofNat b.toNat))
      (left != right) == pos

private structure Pending where
  one : List Nat := []
  two : List Nat := []
  three : List Nat := []
  four : List Nat := []

private def Pending.schedule (s : Pending) (width next : Nat) : Pending :=
  match width with
  | 1 => {s with one := next :: s.one}
  | 2 => {s with two := next :: s.two}
  | 3 => {s with three := next :: s.three}
  | _ => {s with four := next :: s.four}

private inductive Step where
  | found
  | more (seen : Array Nat) (later : Pending)

-- Thompson NFA: at a given offset, expand each instruction at most once.
-- Even a nullable body under '*' has a finite epsilon closure.
private def expand (code : Array Inst) (bytes : Array UInt8) (i : Nat)
    (scalar : Option (Char × Nat)) (byte : Option UInt8) :
    Nat → List Nat → Array Nat → Pending → Step
  | 0, _, seen, later | _, [], seen, later => .more seen later
  | fuel+1, pc :: rest, seen, later =>
    if seen[pc]? == some (i+1) then expand code bytes i scalar byte fuel rest seen later else
      let seen := seen.setIfInBounds pc (i+1)
      match code[pc]? with
      | none => expand code bytes i scalar byte fuel rest seen later
      | some .accept => .found
      | some (.fork l r) => expand code bytes i scalar byte fuel (l::r::rest) seen later
      | some (.check a k) =>
        let todo := if assertionHolds bytes i a then k::rest else rest
        expand code bytes i scalar byte fuel todo seen later
      | some (.eat u p k) =>
        let later := if u then
            match scalar with
            | some (c,w) => if p c then later.schedule w k else later
            | none => later
          else if byte.any (fun b => p (Char.ofNat b.toNat)) then later.schedule 1 k else later
        expand code bytes i scalar byte fuel rest seen later

def Program.matches (p : Program) (field : Xsv.Types.Field) : Bool :=
  let bytes := field.toArray
  go bytes (bytes.size + 1) 0 (Array.replicate p.code.size 0) {}
where
  go (bytes : Array UInt8) : Nat → Nat → Array Nat → Pending → Bool
    | 0, _, _, _ => false
    | remaining+1, i, seen, s =>
      let todo := p.entry :: s.one
      let later : Pending := ⟨s.two,s.three,s.four,[]⟩
      -- Each first visit can add at most two items to the stack.
      match expand p.code bytes i (scalarAt bytes i) bytes[i]?
              (todo.length + 2*p.code.size + 1) todo seen later with
      | .found => true
      | .more seen later => go bytes remaining (i+1) seen later

end Xsv.RegexVM
