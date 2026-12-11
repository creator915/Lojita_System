import Cheat.Regex
import Cheat.PatternChar
namespace Cheat.Pattern
open Cheat.Regex Cheat.PatternChar

structure Flags where
  icase : Bool := false
  multiline : Bool := false
  dotAll : Bool := false

structure Frame where
  flags : Flags
  branches : Option Expr := none
  branch : Expr := .empty

def Frame.close (f : Frame) : Expr :=
  match f.branches with
  | none => f.branch
  | some e => .alt e f.branch

structure Quant where
  lo : Nat
  hi : Option Nat
  token : Chars
  rest : Chars

private def count? (xs : Chars) : Option (Nat × Chars × Chars) := do
  let digits := xs.takeWhile Char.isDigit
  if digits.isEmpty || (digits.head? == some '0' && digits.length > 1) then none else
    let n := digits.foldl (fun n d => min 1001 (10*n + d.toNat - 48)) 0
    some (n, digits, xs.drop digits.length)

private def quant? : Chars → Option Quant
  | '*' :: xs => some ⟨0,none,['*'],xs⟩
  | '+' :: xs => some ⟨1,none,['+'],xs⟩
  | '?' :: xs => some ⟨0,some 1,['?'],xs⟩
  | '{' :: xs => do
    let (lo,ds,rest) ← count? xs
    match rest with
    | '}' :: ys => some ⟨lo,some lo,'{' :: ds ++ ['}'],ys⟩
    | ',' :: '}' :: ys => some ⟨lo,none,'{' :: ds ++ [',','}'],ys⟩
    | ',' :: more =>
      let (hi,ds',rest') ← count? more
      let '}' :: ys := rest' | none
      some ⟨lo,some hi,'{' :: ds ++ [','] ++ ds' ++ ['}'],ys⟩
    | _ => none
  | _ => none

private def lazySuffix (q : Quant) : Quant :=
  match q.rest with
  | '?' :: xs => { q with token := q.token ++ ['?'], rest := xs }
  | _ => q

private def quantified (e : Expr) (xs : Chars) : Res (Expr × Chars) := do
  let some q := quant? xs | return (e,xs)
  if q.lo > 1000 || q.hi.any (fun n => n < q.lo || n > 1000) ||
      max 1 (q.hi.getD q.lo) * repeatFactor e > 1000 then
    throw (msg "invalid repeat count" q.token)
  let q := lazySuffix q
  if let some q' := quant? q.rest then
    throw (msg "invalid nested repetition operator" (q.token ++ (lazySuffix q').token))
  return (.rep e q.lo q.hi,q.rest)

private def flagsOf (old : Flags) (xs : Chars) : Res (Flags × Bool × Chars) :=
  go old true false [] xs
where
  go (f : Flags) (onOff seen : Bool) (rev : Chars) : Chars → Res (Flags × Bool × Chars)
    | ('i' :: rest) => go {f with icase := onOff} onOff true ('i'::rev) rest
    | ('s' :: rest) => go {f with dotAll := onOff} onOff true ('s'::rev) rest
    | ('m' :: rest) => go {f with multiline := onOff} onOff true ('m'::rev) rest
    | ('U' :: rest) => go f onOff true ('U'::rev) rest
    | ('-' :: rest) =>
      if onOff then go f false false ('-'::rev) rest else
        .error (msg "invalid or unsupported Perl syntax" (['(','?'] ++ ('-'::rev).reverse))
    | (':' :: rest) =>
      if onOff || seen then .ok (f,true,rest) else
        .error (msg "invalid or unsupported Perl syntax" (['(','?'] ++ (':'::rev).reverse))
    | (')' :: rest) =>
      if onOff || seen then .ok (f,false,rest) else
        .error (msg "invalid or unsupported Perl syntax" (['(','?'] ++ (')'::rev).reverse))
    | ys => .error (msg "invalid or unsupported Perl syntax" (['(','?'] ++ rev.reverse ++ ys.take 1))

private def named (initName : Chars) (cs : Chars) : Res Chars :=
  let name := cs.takeWhile (· != '>')
  let rest := cs.drop name.length
  if rest.isEmpty || name.isEmpty || !name.all wordChar then
    .error (msg "invalid named capture" (initName ++ name ++ rest.take 1))
  else .ok (rest.drop 1)

private def escapeAtom (f : Flags) (xs : Chars) : Res (Expr × Chars) := do
  if let c :: cs := xs then
    match c with
    | 'b' => return (.anchor .wordBreak,cs)
    | 'B' => return (.anchor .nonBreak,cs)
    | 'A' => return (.anchor .startText,cs)
    | 'z' => return (.anchor .endText,cs)
    | 'p' | 'P' =>
      let (p,ys) ← unicodeEsc f.icase (c == 'P') cs
      return (.char p,ys)
    | _ => pure ()
    if let some p := perlClass? f.icase c then return (.char p,cs)
  let (c,cs) ← escaped xs
  return (literal f.icase c,cs)

private def quoted (acc : Chars) : Chars → Chars × Chars
  | [] => (acc.reverse,[])
  | '\\' :: 'E' :: ys => (acc.reverse,ys)
  | x :: xs => quoted (x::acc) xs

/-- A single left-to-right pass over the grouping operators. Frames explicitly
    restore nestedFlags flags when returning from a group. No backtracking. -/
def parse (pattern : String) : Res Expr :=
  let xs := pattern.toList
  go (xs.length+1) {flags := {}} [] xs
where
  go : Nat → Frame → List Frame → Chars → Res Expr
    | 0, _, _, _ => .error (msg "expression too large" pattern.toList)
    | _+1, f, stack, [] => if stack.isEmpty then .ok f.close else
        .error (msg "missing closing )" pattern.toList)
    | fuel+1, f, stack, c::cs => do
      let addAtom := fun (base : Frame) (outer : List Frame) (e : Expr) (xs : Chars) => do
        let (e, rest) ← quantified e xs
        go fuel {base with branch := concat base.branch e} outer rest
      match c with
      | '(' =>
        match cs with
        | '?' :: 'P' :: '<' :: ys =>
          let rest ← named ['(','?','P','<'] ys
          go fuel {flags := f.flags} (f::stack) rest
        | '?' :: '<' :: ys =>
          let rest ← named ['(','?','<'] ys
          go fuel {flags := f.flags} (f::stack) rest
        | '?' :: ys =>
          let (flg, nestedFlags, rest) ← flagsOf f.flags ys
          if nestedFlags then go fuel {flags := flg} (f::stack) rest
          else go fuel {f with flags := flg} stack rest
        | ys => go fuel {flags := f.flags} (f::stack) ys
      | ')' =>
        let prev :: more := stack | throw (msg "unexpected )" pattern.toList)
        addAtom prev more f.close cs
      | '|' => go fuel { f with branches := some f.close, branch := .empty } stack cs
      | _ =>
        if let some q := quant? (c::cs) then
          throw (msg "missing argument to repetition operator" q.token)
        match c,cs with
        | '\\', 'Q' :: ys =>
          let (lit, rest) := quoted [] ys
          match lit.reverse with
          | [] => go fuel f stack rest
          | last :: rev =>
            let pre := rev.reverse.foldl (fun r x => concat r (literal f.flags.icase x)) f.branch
            addAtom {f with branch := pre} stack (literal f.flags.icase last) rest
        | '\\', ys =>
          let (e,rest) ← escapeAtom f.flags ys
          addAtom f stack e rest
        | '[', ys =>
          let (e,rest) ← bracket f.flags.icase ys
          addAtom f stack e rest
        | '^', ys => addAtom f stack (.anchor (if f.flags.multiline then .startLine else .startText)) ys
        | '$', ys => addAtom f stack (.anchor (if f.flags.multiline then .endLine else .endText)) ys
        | '.', ys => addAtom f stack (.char fun x => f.flags.dotAll || x != '\n') ys
        | x, ys => addAtom f stack (literal f.flags.icase x) ys

def build (pattern : String) : Res Machine := (parse pattern).map compile

end Cheat.Pattern
