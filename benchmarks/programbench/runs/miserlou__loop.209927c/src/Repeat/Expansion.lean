import Repeat.Types
import Repeat.Raw
import Repeat.Arith
namespace Repeat.Expansion

open Repeat.Types Repeat.Raw

-- A zero-width mark retains even an empty quoted string. Fixed characters
-- cannot split a field; loose characters are results of unquoted expansion.
inductive Atom where
  | mark | fixed (c : Char) | loose (c : Char)
  deriving DecidableEq, Inhabited

def charOf : Atom → Option Char
  | .mark => none
  | .fixed c | .loose c => some c

def putString (quoted : Bool) (s : String) (rev : List Atom) : List Atom :=
  s.toList.foldl (fun r c => (if quoted then Atom.fixed c else Atom.loose c) :: r) rev

def scalar (rev : List Atom) : String := String.ofList ((rev.filterMap charOf).reverse)

-- Keep IFS whitespace pending: if followed by a non-whitespace IFS
-- delimiter it belongs to that *same* delimiter. A trailing delimiter
-- does not by itself start another field.
def fields (ifs : List Char) : List Atom → List Char → Bool → Bool → List String → List String
  | [], buf, present, _, out =>
    (if present then String.ofList buf.reverse :: out else out).reverse
  | a :: rest, buf, present, pending, out =>
    match a with
    | .loose c =>
      if ifs.contains c then
        if Repeat.Arith.ws c then fields ifs rest buf present true out
        else fields ifs rest [] false false (String.ofList buf.reverse :: out)
      else if pending && present then
        fields ifs rest [c] true false (String.ofList buf.reverse :: out)
      else fields ifs rest (c :: buf) true false out
    | _ =>
      let cut := pending && present
      let b := if cut then [] else buf
      let r := if cut then String.ofList buf.reverse :: out else out
      fields ifs rest (match charOf a with | some c => c :: b | none => b) true false r

def parameter (braced : Bool) : List Char → Option (String × List Char)
  | c :: cs =>
    if nameHead c then some (String.ofList (c :: cs.takeWhile nameTail), cs.dropWhile nameTail)
    else if digit c && braced then some (String.ofList (c :: cs.takeWhile digit), cs.dropWhile digit)
    else if digit c || ['?', '$', '#', '!', '-', '*', '@'].contains c then
      some (String.singleton c, cs)
    else none
  | [] => none

def value (env : Env) (status : Nat) (key : String) : Option String :=
  if key == "?" then some (toString status)
  else if key == "#" then some ((Repeat.Arith.lookup env key).getD "0")
  else Repeat.Arith.lookup env key

inductive Subst where
  | val (s : String)
  | word (cs : List Char)
  | assign (key : String) (cs : List Char)
  | trim (v : String) (fromEnd longest : Bool) (pat : List Char)
  deriving Inhabited

def badSub : String := "sh: 1: Bad substitution\n"

def selectSub (env : Env) (status : Nat) (body : List Char) : Except String Subst := do
  if let '#' :: ds := body then
    if let some (key, []) := parameter true ds then
      return .val (toString ((value env status key).getD "").length)
  let some (key, tail) := parameter true body | .error badSub
  let v := value env status key
  let s := v.getD ""
  if tail.isEmpty then
    if v.isNone && ((value env status "-").getD "").contains 'u' then throw ("sh: 1: " ++ key ++ ": parameter not set\n")
    return .val s
  let colon := tail.head? == some ':'
  let op := if colon then tail.drop 1 else tail
  let useWord := v.isNone || (colon && s.isEmpty)
  match op with
  | '-' :: ds => return if useWord then .word ds else .val s
  | '+' :: ds => return if !useWord then .word ds else .val ""
  | '=' :: ds => return if useWord then .assign key ds else .val s
  | '?' :: ds =>
    if useWord then
      let msg := if ds.isEmpty then "parameter not set" else String.ofList ds
      .error ("sh: 1: " ++ key ++ ": " ++ msg ++ "\n")
    else return .val s
  | c :: ds =>
    if !colon && (c == '#' || c == '%') then
      let twice := ds.head? == some c
      return .trim s (c == '%') twice (if twice then ds.drop 1 else ds)
    else .error badSub
  | [] => .error badSub

-- Row i records whether a glob matches the first i characters. Using a
-- prefix scan for '*' avoids backtracking. Quotes/escapes protect * and ?.
def starRow (prev : Bool) : List Bool → List Bool
  | [] => []
  | v :: vs => (prev || v) :: starRow (prev || v) vs

def patternRow (cs : List Char) (old : List Bool) (a : Atom) : List Bool :=
  match a with
  | .loose '*' => starRow false old
  | .mark => old
  | _ => false :: List.zipWith (fun ok c =>
      ok && (a == .loose '?' || charOf a == some c)) old cs

def matchingLen (longest : Bool) (i : Nat) (best : Option Nat) : List Bool → Option Nat
  | [] => best
  | v :: vs =>
    if v && !longest then some i
    else matchingLen longest (i+1) (if v then some i else best) vs

def trimMatch (s : String) (fromEnd longest : Bool) (revPat : List Atom) : String :=
  let cs := if fromEnd then s.toList.reverse else s.toList
  let pat := if fromEnd then revPat else revPat.reverse
  let row := pat.foldl (patternRow cs) (true :: List.replicate cs.length false)
  match matchingLen longest 0 none row with
  | none => s
  | some n => String.ofList (if fromEnd then (cs.drop n).reverse else cs.drop n)

inductive Mode where
  | plain | single | double
  deriving DecidableEq, Inhabited

-- Accumulate atoms in reverse order. Parameter-selected words and the
-- insides of arithmetic expansions are recursively scanned as *words*, not
-- commands; text obtained from an environment value is never evaluated as
-- source text.
def atoms (status : Nat) :
    Nat → Env → Bool → Bool → Mode → List Char → List Atom → Except String (List Atom × Env)
  | 0, _, _, _, _, _, _ => .error (diagnostic 1 "incomplete expansion")
  | _+1, env, _, _, m, [], rev =>
    if m == .plain then .ok (rev,env) else .error (diagnostic 1 "Unterminated quoted string")
  | n+1, env, outerDQ, splitLits, m, c :: cs, rev => do
    let quoted := outerDQ || m != .plain
    let more := atoms status n env outerDQ splitLits m
    let ordinary := if !quoted && (splitLits || Repeat.Arith.ws c) then Atom.loose c else Atom.fixed c
    if m == .single then
      if c == '\'' then atoms status n env outerDQ splitLits .plain cs rev
      else more cs (.fixed c :: rev)
    else if c == '\\' then
      match cs with
      | [] => more [] (.fixed c :: rev)
      | '\n' :: ds => more ds rev
      | d :: ds =>
        if !quoted || ['$', '`', '"', '\\'].contains d || (outerDQ && d == '}') then
          more ds (.fixed d :: rev)
        else more cs (.fixed c :: rev)
    else if c == '"' then
      if m == .double then atoms status n env outerDQ splitLits .plain cs rev
      else atoms status n env outerDQ splitLits .double cs (.mark :: rev)
    else if c == '\'' && !quoted then
      atoms status n env outerDQ splitLits .single cs (.mark :: rev)
    else if c == '$' then
      match cs with
      | '(' :: '(' :: ds =>
        let b ← scanAux true false false (n+2) [.arith] [] 1 ds
        let (inside,env) ← atoms status n env false false .plain b.chars []
        let expr := scalar inside
        let some i := Repeat.Arith.calculate env expr
          | .error ("sh: 1: arithmetic expression: invalid: \"" ++ expr ++ "\"\n")
        atoms status n env outerDQ splitLits m b.rest (putString quoted (toString i) rev)
      | '{' :: ds =>
        let b ← scanAux true quoted false (n+2) [.param] [] 1 ds
        match ← selectSub env status b.chars with
        | .val s => more b.rest (putString quoted s rev)
        | .word w =>
          let (r,e) ← atoms status n env quoted true .plain w rev
          atoms status n e outerDQ splitLits m b.rest r
        | .assign k w =>
          let (rhs,e) ← atoms status n env quoted true .plain w []
          let v := scalar rhs
          atoms status n ((k,v)::e) outerDQ splitLits m b.rest (putString quoted v rev)
        | .trim v fromEnd longest pat =>
          let (p,e) ← atoms status n env false true .plain pat []
          atoms status n e outerDQ splitLits m b.rest (putString quoted (trimMatch v fromEnd longest p) rev)
      | '(' :: _ => .error (diagnostic 1 "command substitution not supported")
      | _ =>
        match parameter false cs with
        | some (key, rs) =>
          let v := value env status key
          if v.isNone && ((value env status "-").getD "").contains 'u' then throw ("sh: 1: " ++ key ++ ": parameter not set\n")
          else more rs (putString quoted (v.getD "") rev)
        | none => more cs (ordinary :: rev)
    else if c == '`' then .error (diagnostic 1 "command substitution not supported")
    else more cs (ordinary :: rev)

def hasJoin : List Char → Bool
  | '\\' :: '\n' :: _ => true
  | _ :: cs => hasJoin cs
  | [] => false

def wordState (env : Env) (status : Nat) (word : String) : Except String (List Atom × Env) := do
  let raw := word.toList
  let n := 2 * raw.length + 8
  let cs ← if hasJoin raw then
    (scanAux false false false n [] [] 1 raw).map Chunk.chars
    else pure raw
  match cs with
  | '~' :: ds =>
    if (ds.isEmpty || ds.head? == some '/') then
      match Repeat.Arith.lookup env "HOME" with
      | some h => atoms status n env false false .plain ds (putString true h [.mark])
      | none => atoms status n env false false .plain cs []
    else atoms status n env false false .plain cs []
  | _ => atoms status n env false false .plain cs []

def wordAtoms (env : Env) (status : Nat) (word : String) : Except String (List Atom) :=
  (wordState env status word).map Prod.fst

def fullWord (env : Env) (status : Nat) (word : String) : Except String (List String × String × Env) := do
  let (rev,after) ← wordState env status word
  let ifs := (Repeat.Arith.lookup after "IFS").getD " \t\n"
  let words := fields ifs.toList rev.reverse [] false false []
  return (words,scalar rev,(after.take (after.length-env.length)).reverse)

def expandChecked (env : Env) (status : Nat) (word : String) : Except String (List String) := do
  let rev ← wordAtoms env status word
  let ifs := (Repeat.Arith.lookup env "IFS").getD " \t\n"
  return fields ifs.toList rev.reverse [] false false []

def expandScalar (env : Env) (status : Nat) (word : String) : Except String String :=
  (wordAtoms env status word).map scalar

end Repeat.Expansion
