import Xq.Types
import Xq.CssPattern
import Xq.CssLex
import Xq.CssMatch
namespace Xq.CssQuery

open Xq.Types Xq.CssLex Xq.CssMatch

def valPart : Part → Option String
  | .word s | .quoted s => some s
  | _ => none

def attrOp : List Part → Option (String × List Part)
  | .sym '=' :: ps => some ("=",ps)
  | .sym c :: .sym '=' :: ps =>
    if ['~','|','^','$','*','!'].contains c then some (String.singleton c ++ "=",ps) else none
  | _ => none

def attrSelector (ps : List Part) : Option TestFn := do
  let .word name :: rest := trim ps | none
  let k := name.toLower
  let rest := rest.dropWhile isWs
  if rest.isEmpty then return attrTest k "" "" false
  if let [.sym '#', .sym '=', .quoted pat] := rest then
    let f ← CssPattern.compile pat
    return onNode fun n => (attr? n k).any f
  let (op,rhs) ← attrOp rest
  let p :: tail := rhs.dropWhile isWs | none
  let v ← valPart p
  match tail.dropWhile isWs with
  | [] => return attrTest k op v false
  | [.word mode] =>
    if mode.toLower == "i" || mode.toLower == "s" then return attrTest k op v (mode.toLower == "i")
    else none
  | _ => none

abbrev Recur := Bool → List Part → Option Selectors

def functionPseudo (recur : Recur) (name : String) (ps : List Part) : Option TestFn := do
  match name with
  | "not" | "is" | "where" =>
    let qs ← recur false ps
    let test := matchGroup qs
    if name == "not" then return fun p => !test p else return test
  | "has" | "haschild" => return hasMatch (name == "haschild") (← recur true ps)
  | "nth-child" | "nth-last-child" | "nth-of-type" | "nth-last-of-type" =>
    let valid := ps.all fun | .word _ | .sym '+' | .ws => true | _ => false
    if !valid then none else
      let (a,b) ← nthFormula (spellAll (trim ps))
      return nth (name.startsWith "nth-last") (name.endsWith "of-type") a b
  | "matches" | "matchesown" =>
    let f ← CssPattern.compile (spellAll ps)
    return onNode fun n => f (if name == "matches" then n.text else ownText n)
  | "contains" | "containsown" =>
    let args := trim ps
    if args.isEmpty then none else
      let needle := (spellAll args).toLower
      return onNode fun n => (if name == "contains" then n.text else ownText n).toLower.contains needle
  | "lang" =>
    let [arg] := trim ps | none
    let v ← valPart arg
    return langIs v.toLower
  | _ => none

def qualifiers (recur : Recur) : List Part → Option (List TestFn)
  | [] => some []
  | .sym '#' :: .word idVal :: rest => do
    return attrTest "id" "=" idVal false :: (← qualifiers recur rest)
  | .sym '.' :: .word cls :: rest => do
    return attrTest "class" "~=" cls false :: (← qualifiers recur rest)
  | .box '[' ps :: rest => do
    return (← attrSelector ps) :: (← qualifiers recur rest)
  | .sym ':' :: .word name :: .box '(' ps :: rest => do
    return (← functionPseudo recur name.toLower ps) :: (← qualifiers recur rest)
  | .sym ':' :: .word name :: rest => do
    return (← simplePseudo name.toLower) :: (← qualifiers recur rest)
  | _ => none

def compound (recur : Recur) : List Part → Option TestFn
  | [] => none
  | .sym '*' :: rest => do
    let qs ← qualifiers recur rest
    return fun p => qs.all (· p)
  | .word tag :: rest => do
    let qs ← qualifiers recur rest
    let tag := tag.toLower
    return fun p => onNode (fun n => n.name == tag) p && qs.all (· p)
  | ps => do
    let qs ← qualifiers recur ps
    return fun p => qs.all (· p)

def comb : Part → Option Rel
  | .sym '>' => some .child
  | .sym '+' => some .adj
  | .sym '~' => some .sib
  | _ => none

def chainLoop (recur : Recur) : Nat → Rel → List Part → Chain → Option Chain
  | 0, _, _, _ => none
  | k+1, r, ps, rev => do
    let (spec,tail) := ps.span fun p => !isWs p && (comb p).isNone
    let q ← compound recur spec
    let rev := {rel := r, check := q} :: rev
    match tail.dropWhile isWs with
    | [] => return rev.reverse
    | p :: rest =>
      match comb p with
      | some link => chainLoop recur k link (rest.dropWhile isWs) rev
      | none => chainLoop recur k .desc (p::rest) rev

def chain (recur : Recur) (rel : Bool) (ps : List Part) : Option Chain := do
  let p :: rest := ps.dropWhile isWs | none
  match comb p with
  | some link =>
    if rel then chainLoop recur (rest.length+1) link (rest.dropWhile isWs) [] else none
  | none => chainLoop recur (rest.length+2) .desc (p::rest) []

def parseGroups : Nat → Recur
  | 0 => fun _ _ => none
  | k+1 => fun rel ps => (groups ps).mapM (chain (parseGroups k) rel)

def compile (s : String) : Option TestFn := do
  let ps ← lex s
  let qs ← parseGroups (s.length+1) false ps
  return matchGroup qs

end Xq.CssQuery
