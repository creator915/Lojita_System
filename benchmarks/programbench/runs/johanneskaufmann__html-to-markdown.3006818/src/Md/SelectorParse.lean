import Md.Types
import Md.SelectorModel
import Md.SelectorLex
import Md.SelectorRegex
namespace Md.SelectorParse
open Md.Types Md.SelectorLex Md.SelectorModel

abbrev Parse := Chars → Except String (Pred × Chars)

def rawQuote (s : String) := "\"" ++ s ++ "\""

def attributeSelector (xs : Chars) : Except String (Pred × Chars) := do
  let (key,r) ← ident (skip xs)
  let key := lowerText key
  let r := skip r
  if r.head? == some ']' then return (attrTest "" key "" false,r.drop 1)
  if (String.ofList r).utf8ByteSize < 3 then throw "unexpected EOF in attribute selector"
  let (op,r) ← match r with
    | '=' :: tail => pure ("=",tail)
    | x :: '=' :: tail => pure (String.ofList [x,'='],tail)
    | _ => throw ("expected equality operator, found " ++ rawQuote (String.ofList (r.take 2)) ++ " instead")
  let r := skip r
  let (value,r) ← if op == "#=" then regexSlice r else identOrString r
  let regexTest ← if op == "#=" then Md.SelectorRegex.compile value else pure (fun _ => false)
  let r := skip r
  let fold := r.head?.any (fun c => c.toLower == 'i')
  let r := if fold then skip (r.drop 1) else r
  let some x := r.head? | throw "unexpected EOF in attribute selector"
  if x != ']' then throw ("expected ']', found '" ++ String.singleton x ++ "' instead")
  if op == "#=" then return (fun c => c.f.n.attrs.any (fun p => p.1 == key && regexTest p.2),r.drop 1)
  if !["=","~=","|=","^=","$=","*=","!="].contains op then
    throw ("attribute operator " ++ rawQuote op ++ " is not supported")
  return (attrTest op key value fold,r.drop 1)

def pseudoElements :=
  ["after","before","backdrop","cue","first-line","first-letter","grammar-error","marker","placeholder","selection","spelling-error"]

def pseudo (nested : Parse) (xs : Chars) : Except String (Pred × Chars) := do
  if xs.isEmpty then throw "got empty pseudoclass (or pseudoelement)"
  let onlyEl := xs.head? == some ':'
  let (name,r) ← ident (if onlyEl then xs.drop 1 else xs)
  let name := name.toLower
  if pseudoElements.contains name then
    throw ("pseudo-element " ++ name ++ " found, but pseudo-elements support is disabled")
  if onlyEl then throw ("unknown pseudoelement :" ++ name)
  match name with
  | "root" => return (fun c => c.document && (match c.above with | [_] => true | _ => false) && element c, r)
  | "empty" => return (empty,r)
  | "first-child" | "last-child" | "first-of-type" | "last-of-type" =>
    return (nthPos (name.endsWith "of-type") (name.startsWith "last") 0 1,r)
  | "only-child" | "only-of-type" => return (onlyPos (name.endsWith "of-type"),r)
  | "nth-child" | "nth-last-child" | "nth-of-type" | "nth-last-of-type" =>
    let ((a,b),tail) ← nthFormula (← opParen r)
    return (nthPos (name.endsWith "of-type") (name.startsWith "nth-last") a b, ← endParen tail)
  | "not" | "has" | "haschild" =>
    let (sub,tail) ← nested (← opParen r)
    let ok := if name == "not" then fun c => element c && !sub c else has (name == "haschild") sub
    return (ok, ← endParen tail)
  | "contains" | "containsown" | "lang" =>
    let tail ← opParen r
    if tail.isEmpty then throw "unmatched '('"
    let (v,tail) ← if name == "lang" then ident tail else identOrString tail
    if (skip tail).isEmpty then throw "unexpected EOF in pseudo selector"
    let tail ← endParen tail
    let v := lowerText v
    if name == "lang" then return (fun c => hasLanguage v (c.f.n :: c.above.map Frame.n),tail)
    let contents := if name == "containsown" then ownText else recursiveText
    return (fun c => (lowerText (contents c.f.tree)).contains v,tail)
  | "matches" | "matchesown" =>
    let (v,tail) ← regexSlice (← opParen r)
    let rx ← Md.SelectorRegex.compile v
    let contents := if name == "matchesown" then ownText else recursiveText
    return (fun c => rx (contents c.f.tree), ← endParen tail)
  | "link" => return (fun c => linkNode c.f.n,r)
  | "input" => return (fun c => isInput c.f.n,r)
  | "disabled" => return (disabled,r)
  | "enabled" => return (enabled,r)
  | "checked" => return (checked,r)
  | "active" | "focus" | "hover" | "target" | "visited" => return (fun _ => false,r)
  | _ => throw ("unknown pseudoclass or pseudoelement :" ++ name)

def isSimple (c : Char) : Bool := ['#','.',':','['].contains c

def simpleLoop (nested : Parse) : Nat → Option Pred → Parse
  | 0, p, xs => .ok (p.getD element,xs)
  | k+1, p, xs => do
    let some x := xs.head? | return (p.getD element,[])
    if !isSimple x then return (p.getD element,xs)
    let r := xs.drop 1
    let (s,r) ← match x with
      | '#' => do let (name,t) ← hashName r; pure (attrTest "=" "id" name false, t)
      | '.' => do let (name,t) ← ident r; pure (attrTest "~=" "class" name false,t)
      | '[' => attributeSelector r
      | ':' => pseudo nested r
      | _ => return (p.getD element,xs)
    let both := match p with | none => s | some old => fun c => old c && s c
    simpleLoop nested k (some both) r

def compound (nested : Parse) (xs : Chars) : Except String (Pred × Chars) := do
  let some x := xs.head? | throw "expected selector, found EOF instead"
  if x == '*' then simpleLoop nested (xs.length+1) none (xs.drop 1)
  else if isSimple x then simpleLoop nested (xs.length+1) none xs
  else
    let (t,r) ← ident xs
    simpleLoop nested (xs.length+1) (some (tag t)) r

def chainLoop (nested : Parse) : Nat → Pred → Parse
  | 0,p,r => .ok (p,r)
  | k+1,p,r => do
    let t := skip r
    let some c := t.head? | return (p,t)
    if c == ')' || c == ',' then return (p,t)
    let explicit := ['>','+','~'].contains c
    if !explicit && r.length == t.length then return (p,t)
    let (s,tail) ← compound nested (if explicit then skip (t.drop 1) else t)
    chainLoop nested k (combine (if explicit then c else ' ') p s) tail

def chain (nested : Parse) (xs : Chars) : Except String (Pred × Chars) := do
  let (p,r) ← compound nested (skip xs)
  chainLoop nested (xs.length+1) p r

def groupLoop (nested : Parse) : Nat → Pred → Parse
  | k+1,p,',' :: r => do
    let (s,tail) ← chain nested r
    groupLoop nested k (fun c => p c || s c) tail
  | _,p,r => .ok (p,r)

def group : Nat → Parse
  | 0 => fun _ => .error "expected selector, found EOF instead"
  | k+1 => fun xs => do
    let (p,r) ← chain (group k) xs
    groupLoop (group k) (xs.length+1) p r

def parseRaw (s : String) : Except String Pred := do
  let xs := s.toList
  if xs.all wsUnicode then throw "empty string"
  let (p,r) ← group (xs.length+1) xs
  if !r.isEmpty then throw ("parsing " ++ goQuote s ++ ": " ++ toString (String.ofList r).utf8ByteSize ++ " bytes left over")
  return p

def parse (s : String) : Except String Pred :=
  (parseRaw s).mapError (fun e => "invalid css selector: " ++ e)

end Md.SelectorParse
