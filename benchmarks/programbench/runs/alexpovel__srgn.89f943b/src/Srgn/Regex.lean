import Srgn.Types
import Srgn.RuneData
import Srgn.Interpolation
import Std.Data.HashSet.Basic
namespace Srgn.Regex

open Srgn.Types

private abbrev Chars := Array Char

private def inside (n a b : Nat) : Bool := a ≤ n && n ≤ b
private def asciiAlpha (n : Nat) := inside n 65 90 || inside n 97 122
private def asciiDigit (n : Nat) := inside n 48 57
private def hexDigit (n : Nat) := asciiDigit n || inside n 65 70 || inside n 97 102
private def asciiSpace (n : Nat) := n == 32 || inside n 9 13
private def space (n : Nat) := asciiSpace n || n == 0x85 || n == 0xa0 || n == 0x1680 ||
  inside n 0x2000 0x200a || n == 0x2028 || n == 0x2029 || n == 0x202f || n == 0x205f || n == 0x3000

private def word (u : Bool) (n : Nat) : Bool :=
  if n < 128 || !u then asciiAlpha n || asciiDigit n || n == 95
  else Srgn.RuneData.has "word" n

private def propKey (name : String) : Option String := do
  let norm := String.ofList (name.toList.filterMap fun c =>
    if c == '-' || c == '_' || asciiSpace c.toNat then none else some c.toLower)
  let parts := (norm.replace ":" "=").splitOn "="
  let (p,k) ← match parts with
    | [k] => some ("",k)
    | [p,k] => some (p,k)
    | _ => none
  let name := if k.startsWith "is" then (k.drop 2).toString else k
  Srgn.RuneData.resolve p name

private def propTest (key : String) (n : Nat) : Bool := match key with
  | "word" => word true n
  | "digit" => if n < 128 then asciiDigit n else Srgn.RuneData.has "gNd" n
  | "space" => space n
  | _ => Srgn.RuneData.has key n

private def posixNames := ["alnum","alpha","ascii","blank","cntrl","digit","graph","lower","print",
  "punct","space","upper","word","xdigit"]
private def posixTest (k : String) (n : Nat) : Bool := n < 128 && match k with
  | "alnum" => asciiAlpha n || asciiDigit n | "alpha" => asciiAlpha n | "ascii" => true
  | "blank" => n == 32 || n == 9 | "cntrl" => n < 32 || n == 127 | "digit" => asciiDigit n
  | "graph" => inside n 33 126 | "lower" => inside n 97 122 | "print" => inside n 32 126
  | "punct" => inside n 33 126 && !(asciiDigit n || asciiAlpha n) | "space" => asciiSpace n
  | "upper" => inside n 65 90 | "word" => word false n | "xdigit" => hexDigit n | _ => false

structure Flags where
  icase : Bool := false
  multi : Bool := false
  dotNL : Bool := false
  swapGreed : Bool := false
  verbose : Bool := false
  unicode : Bool := true
  crlf : Bool := false
  deriving Inhabited, Repr

inductive RuneSet where
  | single (c : Char)
  | range (lo hi : Char)
  | prop (key : String)
  | posix (key : String)
  | neg (a : RuneSet)
  | union (a b : RuneSet)
  | inter (a b : RuneSet)
  | diff (a b : RuneSet)
  | xor (a b : RuneSet)
  deriving Inhabited, Repr

private def foldedTest (f : Flags) (p : Nat → Bool) (n : Nat) : Bool :=
  p n || (f.icase && (if f.unicode then (Srgn.RuneData.equivalents n).any p
    else if inside n 65 90 then p (n+32) else inside n 97 122 && p (n-32)))

private def charEq (f : Flags) (a b : Char) :=
  a == b || (f.icase && foldedTest f (· == a.toNat) b.toNat)

private def inSet (f : Flags) (c : Char) : RuneSet → Bool
  | .single a => charEq f a c
  | .range a b => foldedTest f (fun n => inside n a.toNat b.toNat) c.toNat
  | .prop key => foldedTest f (propTest key) c.toNat
  | .posix key => foldedTest f (posixTest key) c.toNat
  | .neg a => !inSet f c a
  | .union a b => inSet f c a || inSet f c b
  | .inter a b => inSet f c a && inSet f c b
  | .diff a b => inSet f c a && !inSet f c b
  | .xor a b => inSet f c a != inSet f c b

inductive Assertion where
  | lineStart | lineEnd | textStart | textEnd | endFinalNL | previousEnd
  | boundary | nonBoundary | wordStart | wordEnd | leftHalf | rightHalf
  deriving Inhabited, Repr

inductive Expr where
  | empty
  | rune (f : Flags) (s : RuneSet)
  | dot (f : Flags)
  | anchor (f : Flags) (a : Assertion)
  | concat (a b : Expr)
  | alt (a b : Expr)
  | rep (a : Expr) (low : Nat) (high : Option Nat) (greedy : Bool)
  | cap (idx : Nat) (a : Expr)
  | refGroup (f : Flags) (key : String)
  | look (positive : Bool) (back : Option Nat) (a : Expr)
  | atomic (a : Expr)
  | keepOut
  | cond (key : String) (yes no : Expr)
  | ifTest (test yes no : Expr)
  deriving Inhabited, Repr

-- The local control-flow graph is used only when viability does not depend
-- on capture contents. Fancy expressions retain their ordered tree.
inductive Op where
  | accept
  | rune (f : Flags) (s : RuneSet) (next : Nat)
  | dot (f : Flags) (next : Nat)
  | anchor (f : Flags) (a : Assertion) (next : Nat)
  | fork (first second : Nat)
  | enterCap (idx next : Nat)
  | leaveCap (idx next : Nat)
  deriving Inhabited, Repr

structure Code where
  entry : Nat
  ops : Array Op
  deriving Inhabited, Repr

inductive Program where
  | regex (body : Expr) (keys : Array String)
  | regular (code : Code) (keys : Array String)
  | literal (needle : Array Char) (fail : Array Nat)
  deriving Inhabited, Repr

private def atC (p : Chars) (i : Nat) : Char := p[i]?.getD '\x00'

private def scan (p : Chars) (test : Char → Bool) (i : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0,j => j
    | k+1,j => if test (atC p j) then go k (j+1) else j
  go (p.size-i) i

private def skip (p : Chars) (f : Flags) (i : Nat) : Nat :=
  if !f.verbose then i else
    let rec go : Nat → Nat → Nat
      | 0,j => j
      | k+1,j => if j ≥ p.size then j else
        if space (atC p j).toNat then go k (j+1)
        else if atC p j == '#' then go k (scan p (· != '\n') (j+1))
        else j
    go (p.size-i) i

private def rxError (msg : String) : String :=
  "Error: Failed building regex\n\nCaused by:\n    Invalid regex: " ++ msg ++ "\n"

private def parseErr (p : Chars) (i : Nat) (msg : String) : String :=
  rxError ("Parsing error at position " ++ toString (substr p 0 i).utf8ByteSize ++ ": " ++ msg)

private def buildErr (msg : String) : String := rxError ("Error compiling regex: " ++ msg)

private def invalidClass (p : Chars) (i : Nat) := parseErr p i "Invalid character class"
private def openParen (p : Chars) (i : Nat) := parseErr p i "Opening parenthesis without closing parenthesis"
private def badRepeat (p : Chars) (i : Nat) := parseErr p i "Target of repeat operator is invalid"
private def badEscape (p : Chars) (i : Nat) :=
  parseErr p i ("Invalid escape: \\" ++ String.singleton (atC p (i+1)))

private def hexVal (c : Char) : Option Nat :=
  let n := c.toNat
  if asciiDigit n then some (n-48)
  else if inside n 65 70 then some (n-55)
  else if inside n 97 102 then some (n-87)
  else none

private def scalar (n : Nat) : Option Char :=
  if n > 0x10ffff || inside n 0xd800 0xdfff then none else some (Char.ofNat n)

-- Decode both fixed-width and braced hex scalars. Return the next source index.
private def hexEscape (p : Chars) (i width : Nat) : Option (Char × Nat) := do
  let braces := atC p i == '{'
  let lo := if braces then i+1 else i
  let hi := if braces then scan p (fun c => (hexVal c).isSome) lo else lo+width
  if lo == hi || hi > p.size || (braces && atC p hi != '}') then none else
    let n ← (p.extract lo hi).foldlM (m := Option) (fun n c => do
      let d ← hexVal c
      if n > 0x10ffff then none else some (16*n+d)) 0
    let c ← scalar n
    return (c, if braces then hi+1 else hi)

private def simpleEscape : Char → Option Char
  | 'n' => some '\n' | 'r' => some '\r' | 't' => some '\t' | 'f' => some '\x0c'
  | 'a' => some '\x07' | 'v' => some '\x0b' | 'e' => some '\x1b'
  | _ => none

private def perlSet (f : Flags) (t : Char) : RuneSet := Id.run do
  let k := match t.toLower with
    | 'w' => "word" | 's' => "space" | 'h' => "xdigit" | _ => "digit"
  let base := if f.unicode && k != "xdigit" then RuneSet.prop k else .posix k
  return if t.isUpper then .neg base else base

private def propEscape (p : Chars) (i : Nat) : Except String (RuneSet × Nat) := do
  let br := atC p (i+2) == '{'
  let lo := if br then i+3 else i+2
  let inv := br && atC p lo == '^'
  let beginName := if inv then lo+1 else lo
  let hi := if br then scan p (· != '}') beginName else beginName+1
  if br && atC p hi != '}' then throw (parseErr p i "Unicode escape not closed")
  if hi > p.size then throw (badEscape p i)
  let key := substr p beginName hi
  let some k := propKey key | throw (buildErr "Regex error: error parsing pattern 0")
  let c := RuneSet.prop k
  return (if (atC p (i+1) == 'P') != inv then .neg c else c, if br then hi+1 else hi)

private def decimalEnd (p : Chars) (i : Nat) := scan p (fun c => c.isDigit) i

private def escapeExpr (p : Chars) (f : Flags) (i : Nat) (inClass : Bool) :
    Except String (Expr × Nat) := do
  if i+1 ≥ p.size then throw (parseErr p i "Backslash without following character")
  let c := atC p (i+1)
  let j := i+2
  if "wWdDsShH".toList.contains c then return (.rune f (perlSet f c),j)
  if c == 'p' || c == 'P' then
    let (cls,n) ← propEscape p i
    return (.rune f cls,n)
  if c == 'x' || c == 'u' || c == 'U' then
    let some (r,n) := hexEscape p j (if c == 'x' then 2 else if c == 'u' then 4 else 8)
      | throw (parseErr p j "Invalid hex escape")
    return (.rune f (.single r),n)
  if let some t := simpleEscape c then return (.rune f (.single t),j)
  if c == '0' then return (.rune f (.single '\x00'),j)
  if !inClass then
    if c.isDigit then
      let endIdx := decimalEnd p j
      return (.refGroup f (substr p (i+1) endIdx),endIdx)
    if c == 'k' then
      let closeC := if atC p j == '<' then '>' else '\''
      if !(atC p j == '<' || atC p j == '\'') then throw (badEscape p i)
      let endIdx := scan p (· != closeC) (j+1)
      if endIdx >= p.size || endIdx == j+1 then throw (badEscape p i)
      return (.refGroup f (substr p (j+1) endIdx),endIdx+1)
    if c == 'K' then return (.keepOut,j)
    if c == 'b' && atC p j == '{' then
      let endIdx := scan p (· != '}') (j+1)
      if endIdx < p.size then
        let tag := substr p (j+1) endIdx
        let a : Option Assertion := match tag with
          | "start" => some .wordStart | "end" => some .wordEnd
          | "start-half" => some .leftHalf | "end-half" => some .rightHalf | _ => none
        if let some op := a then return (.anchor f op,endIdx+1)
    let anch : Option Assertion := match c with
      | 'A' => some .textStart | 'z' => some .textEnd | 'Z' => some .endFinalNL
      | 'b' => some .boundary | 'B' => some .nonBoundary | 'G' => some .previousEnd
      | '<' => some .wordStart | '>' => some .wordEnd | _ => none
    if let some a := anch then return (.anchor f a,j)
  if inClass && c == 'b' then return (.rune f (.single '\x08'),j)
  if c.isAlphanum then throw (badEscape p i)
  return (.rune f (.single c),j)

private inductive ClassOp where | inter | diff | xor

private def classJoin (left : Option (RuneSet × ClassOp)) (right : RuneSet) : RuneSet :=
  match left with
  | none => right | some (a,.inter) => .inter a right | some (a,.diff) => .diff a right
  | some (a,.xor) => .xor a right

private def classOpAt (p : Chars) (i : Nat) : Option ClassOp :=
  if atC p i != atC p (i+1) then none else match atC p i with
    | '&' => some .inter | '-' => some .diff | '~' => some .xor | _ => none

private def parseClass (p : Chars) (f : Flags) : Nat → Nat → Except String (RuneSet × Nat)
  | 0,i => .error (invalidClass p i)
  | depth+1,opening => do
    let start := skip p f (opening+1)
    let neg := atC p start == '^'
    let lo := if neg then skip p f (start+1) else start
    let unitAt (i : Nat) : Except String (RuneSet × Nat) := do
      if i ≥ p.size then throw (invalidClass p i)
      match atC p i with
      | '[' =>
        if atC p (i+1) == ':' then
          let inv := atC p (i+2) == '^'
          let a := if inv then i+3 else i+2
          let b := scan p (· != ':') a
          let name := substr p a b
          if atC p (b+1) == ']' && posixNames.contains name then
            let t := RuneSet.posix name
            return (if inv then .neg t else t,b+2)
        parseClass p f depth i
      | '\\' =>
        let (e,j) ← escapeExpr p f i true
        match e with
        | .rune _ s => return (s,j)
        | _ => throw (invalidClass p i)
      | t => return (.single t,i+1)
    let rec loop : Nat → Nat → Option (RuneSet × ClassOp) → Option RuneSet → Except String (RuneSet × Nat)
      | 0, i, _, _ => .error (invalidClass p i)
      | n+1, ix, left, acc => do
        let i := skip p f ix
        if i ≥ p.size then throw (invalidClass p i)
        if atC p i == ']' && i != lo then
          let some rhs := acc | throw (invalidClass p i)
          let s := classJoin left rhs
          return (if neg then .neg s else s,i+1)
        if let some a := acc then
          if let some op := classOpAt p i then
            return ← loop n (i+2) (some (classJoin left a,op)) none
        let (a,b) ← unitAt i
        let j := skip p f b
        let k := skip p f (j+1)
        let (s,nextIdx) ← (do
          if atC p j == '-' && atC p (j+1) != '-' && k < p.size && atC p k != ']' then
            let (z,endIdx) ← unitAt k
            match a,z with
            | .single l,.single h =>
              if l.toNat ≤ h.toNat then return (RuneSet.range l h,endIdx)
              throw (buildErr "Regex error: error parsing pattern 0")
            | _,_ => throw (invalidClass p j)
          return (a,j) : Except String (RuneSet × Nat))
        loop n nextIdx left (some (match acc with | none => s | some t => .union t s))
    loop (p.size-lo+1) lo none none

private def fixedWidth : Expr → Option Nat
  | .empty | .anchor .. | .keepOut | .look .. => some 0
  | .rune .. | .dot .. => some 1
  | .atomic e | .cap _ e => fixedWidth e
  | .refGroup .. => none
  | .concat a b => do return (← fixedWidth a) + (← fixedWidth b)
  | .alt a b | .cond _ a b | .ifTest _ a b => do
    let l ← fixedWidth a
    let r ← fixedWidth b
    if l == r then some l else none
  | .rep e lo hi _ => do
    let w ← fixedWidth e
    if w == 0 || some lo == hi then some (w*lo) else none

-- Different fixed-length alternatives are each tested at their own left boundary.
private def lookBehind (positive : Bool) : Expr → Except String Expr
  | .alt a b => do
    let a' ← lookBehind positive a
    let b' ← lookBehind positive b
    return if positive then .atomic (.alt a' b') else .concat a' b'
  | a => match fixedWidth a with
    | some n => .ok (.look positive (some n) a)
    | none => .error (buildErr "Look-behind assertion without constant size")

private structure Quant where
  lo : Nat
  hi : Option Nat
  nextIdx : Nat

private def quantAt (p : Chars) (f : Flags) (i : Nat) : Except String (Option Quant) := do
  match atC p i with
  | '?' => return some ⟨0,some 1,i+1⟩
  | '*' => return some ⟨0,none,i+1⟩
  | '+' => return some ⟨1,none,i+1⟩
  | '{' =>
    let a := skip p f (i+1)
    if !(atC p a).isDigit && atC p a != ',' then return none
    let b := decimalEnd p a
    let lo := (substr p a b).toNat?.getD 0
    let j := skip p f b
    if atC p j == '}' then return some ⟨lo,some lo,j+1⟩
    if atC p j != ',' then return none
    let a' := skip p f (j+1)
    let b' := decimalEnd p a'
    let hi := (substr p a' b').toNat?
    let endIdx := skip p f b'
    if atC p endIdx != '}' then return none
    if hi.any (· < lo) then throw (buildErr "Regex error: error parsing pattern 0")
    return some ⟨lo,hi,endIdx+1⟩
  | _ => return none

private def quantified (p : Chars) (f : Flags) (e : Expr) (nextIdx : Nat) : Except String (Expr × Nat) := do
  let i := skip p f nextIdx
  let some q ← quantAt p f i | return (e,i)
  if q.lo > 2000000 || q.hi.any (· > 2000000) then throw (buildErr "Regex error: error building NFA")
  let j := skip p f q.nextIdx
  let modif := atC p j
  let lazyQ := modif == '?'
  let possess := modif == '+'
  let r := Expr.rep e q.lo q.hi (f.swapGreed == lazyQ)
  return (if possess then .atomic r else r, if possess || lazyQ then j+1 else j)

private def changeFlag (f : Flags) (c : Char) (on : Bool) : Option Flags :=
  match c with
  | 'i' => some {f with icase := on} | 'm' => some {f with multi := on}
  | 's' => some {f with dotNL := on} | 'U' => some {f with swapGreed := on}
  | 'x' => some {f with verbose := on} | 'u' => some {f with unicode := on}
  | 'R' => some {f with crlf := on} | _ => none

private inductive Wrap where
  | plain | cap (idx : Nat) | ahead (pos : Bool) | behind (pos : Bool)
  | atomic | cond (key : String)
  | condTest (positive behind : Bool) | condArms (test : Expr)

private structure Branches where
  terms : List Expr := []
  alts : List Expr := []

private def seqOf : List Expr → Expr
  | [] => .empty
  | e::es => es.foldl (fun r l => .concat l r) e

private def altOf (b : Branches) :=
  b.alts.foldl (fun r l => Expr.alt l r) (seqOf b.terms)

private def wrapGroup (p : Chars) (i : Nat) (b : Branches) (w : Wrap) : Except String Expr := do
  match w with
  | .cond key => arms (.cond key)
  | .condArms t => arms (.ifTest t)
  | .condTest pos behind =>
    if behind then lookBehind pos (altOf b) else return .look pos none (altOf b)
  | .plain => return altOf b
  | .cap n => return .cap n (altOf b)
  | .ahead pos => return .look pos none (altOf b)
  | .behind pos => lookBehind pos (altOf b)
  | .atomic => return .atomic (altOf b)
where
  arms (joinArms : Expr → Expr → Expr) : Except String Expr :=
    match b.alts with
    | [] => .ok (joinArms (seqOf b.terms) .empty)
    | [yes] => .ok (joinArms yes (seqOf b.terms))
    | _ => .error (parseErr p i "Too many branches in conditional")

private structure Enclosing where
  flags : Flags
  wrap : Wrap
  branches : Branches

private inductive GroupHead where
  | beginBody (f : Flags) (w : Wrap) (i : Nat)
  | capture (name : Option String) (i : Nat)
  | setFlags (f : Flags) (i : Nat)
  | term (body : Expr) (i : Nat)

private def validName (s : String) : Bool := match s.toList with
  | [] => false
  | c::cs => (c == '_' || c.isDigit || Srgn.RuneData.has "gL" c.toNat) && cs.all fun d =>
    word true d.toNat || d == '.' || d == '[' || d == ']'

private def nameUntil (p : Chars) (i : Nat) (closeC : Char) : Except String (String × Nat) := do
  let j := scan p (· != closeC) i
  if j ≥ p.size then throw (parseErr p i "Invalid group name")
  let key := substr p i j
  if !validName key then throw (parseErr p i "Invalid group name")
  return (key,j+1)

private def flagsHead (p : Chars) (i : Nat) (f : Flags) : Except String GroupHead :=
  let rec go : Nat → Nat → Flags → Bool → Except String GroupHead
    | 0,j,_,_ => .error (openParen p j)
    | n+1,j,fs,on => do
      if j ≥ p.size then throw (openParen p j)
      let c := atC p j
      if c == ')' then return .setFlags fs (j+1)
      if c == ':' then return .beginBody fs .plain (j+1)
      if c == '-' && on then return ← go n (j+1) fs false
      if c == 'u' && !on then throw (parseErr p j "Disabling Unicode not supported")
      let some fs' := changeFlag fs c on | throw (parseErr p i ("Unknown group flag: " ++ substr p (i-2) (j+1)))
      go n (j+1) fs' on
  go (p.size-i+1) i f true

private def groupHead (p : Chars) (f : Flags) (i : Nat) : Except String GroupHead := do
  if atC p (i+1) != '?' then return .capture none (i+1)
  let j := i+2
  if j ≥ p.size then throw (openParen p j)
  let c := atC p j
  if c == '=' || c == '!' then return .beginBody f (.ahead (c == '=')) (j+1)
  if c == '<' then
    let t := atC p (j+1)
    if t == '=' || t == '!' then return .beginBody f (.behind (t == '=')) (j+2)
    let (name,n) ← nameUntil p (j+1) '>'
    return .capture (some name) n
  if c == '>' then return .beginBody f .atomic (j+1)
  if c == 'P' && atC p (j+1) == '<' then
    let (name,n) ← nameUntil p (j+2) '>'
    return .capture (some name) n
  if c == 'P' && atC p (j+1) == '=' then
    let (name,n) ← nameUntil p (j+2) ')'
    return .term (.refGroup f name) n
  if c == '\'' then
    let (name,n) ← nameUntil p (j+1) '\''
    return .capture (some name) n
  if c == '#' then
    let n := scan p (· != ')') (j+1)
    if n ≥ p.size then throw (openParen p n)
    return .setFlags f (n+1)
  if c == '(' then
    if atC p (j+1) == '?' then
      let behind := atC p (j+2) == '<'
      let ix := if behind then j+3 else j+2
      let sign := atC p ix
      if sign == '=' || sign == '!' then
        return .beginBody f (.condTest (sign == '=') behind) (ix+1)
    let a := j+1
    let b := scan p (· != ')') a
    if b ≥ p.size then throw (openParen p b)
    let bracket := (atC p a == '<' && atC p (b-1) == '>') || (atC p a == '\'' && atC p (b-1) == '\'')
    let key := if bracket then substr p (a+1) (b-1) else substr p a b
    if !validName key && key.toNat?.isNone then throw (parseErr p a "Invalid back reference")
    return .beginBody f (.cond key) (b+1)
  flagsHead p j f

private def checkRef (keys : Array String) (named : Bool) (k : String) : Except String Unit := do
  if named && k.toNat?.isSome then
    throw (buildErr "Numbered backref/call not allowed because named group was used, use a named backref instead")
  if !keys.contains k || k == "0" then throw (buildErr ("Invalid back reference to group " ++ k))

private def checkRefs (keys : Array String) (named : Bool) : Expr → Except String Unit
  | .refGroup _ k => checkRef keys named k
  | .ifTest t a b => do
    checkRefs keys named t
    checkRefs keys named a
    checkRefs keys named b
  | .cond k a b => do
    checkRef keys named k
    checkRefs keys named a
    checkRefs keys named b
  | .concat a b | .alt a b => do checkRefs keys named a; checkRefs keys named b
  | .cap _ e | .look _ _ e | .rep e .. | .atomic e => checkRefs keys named e
  | _ => .ok ()

private def mayBeEmpty : Expr → Bool
  | .rune .. | .dot .. => false
  | .alt a b => mayBeEmpty a || mayBeEmpty b
  | .concat a b => mayBeEmpty a && mayBeEmpty b
  | .rep e n _ _ => n == 0 || mayBeEmpty e
  | .cap _ e | .atomic e => mayBeEmpty e
  | _ => true

private def worthMemoizing (tailFollows : Bool) : Expr → Bool
  | .concat a b => worthMemoizing true a || worthMemoizing tailFollows b
  | .alt a b => tailFollows || worthMemoizing tailFollows a || worthMemoizing tailFollows b
  | .rep (.rune ..) lo hi _ | .rep (.dot ..) lo hi _ => tailFollows && hi != some lo
  | .rep .. => true
  | .cap _ e => worthMemoizing tailFollows e
  | _ => false

private abbrev Fragment := Nat × Array Op

private def emit (ops : Array Op) (op : Op) : Option Fragment :=
  if ops.size ≥ 4096 then none else some (ops.size,ops.push op)

private def choice (greedy : Bool) (takeIt skipIt : Nat) : Op :=
  if greedy then .fork takeIt skipIt else .fork skipIt takeIt

private def copies (body : Nat → Array Op → Option Fragment) (optional greedy : Bool) :
    Nat → Fragment → Option Fragment
  | 0, frag => some frag
  | n+1, (out,ops) => do
    let (entry,ops') ← body out ops
    let frag ← if optional then emit ops' (choice greedy entry out) else some (entry,ops')
    copies body optional greedy n frag

-- Assemble backwards, so concatenation needs no jump patching. A star is
-- the sole back edge. If an optimization is unsuitable, keep the original
-- expression instead; these size checks never reject a pattern.
private def assemble : Expr → Nat → Array Op → Option Fragment
  | .empty, out, ops => some (out,ops)
  | .rune f c, out, ops => emit ops (.rune f c out)
  | .dot f, out, ops => emit ops (.dot f out)
  | .anchor _ .previousEnd, _, _ => none
  | .anchor f a, out, ops => emit ops (.anchor f a out)
  | .cap i e, out, ops => do
    let (closePC,ops) ← emit ops (.leaveCap i out)
    let (bodyPC,ops) ← assemble e closePC ops
    emit ops (.enterCap i bodyPC)
  | .concat a b, out, ops => do
    let (next,ops) ← assemble b out ops
    assemble a next ops
  | .alt a b, out, ops => do
    let (r,ops) ← assemble b out ops
    let (l,ops) ← assemble a out ops
    emit ops (.fork l r)
  | .rep e lo hi greedy, out, ops => do
    if lo > 64 || hi.any (· > 64) || (mayBeEmpty e && hi.getD 2 > 1) then none else
      let frag ← match hi with
        | some n => copies (assemble e) true greedy (n-lo) (out,ops)
        | none => do
          let (loopPC,ops) ← emit ops .accept
          let (bodyPC,ops) ← assemble e loopPC ops
          pure (loopPC,ops.setIfInBounds loopPC (choice greedy bodyPC out))
      copies (assemble e) false greedy lo frag
  | _, _, _ => none

private def regexProgram (e : Expr) (keys : Array String) : Program := Id.run do
  if worthMemoizing false e then
    if let some (entry,ops) := assemble e 0 #[.accept] then
      return .regular ⟨entry,ops⟩ keys
  return .regex e keys

private def parse (p : Chars) : Except String Program :=
  let rec go : Nat → Nat → Flags → Branches → List Enclosing → Array String → Except String Program
    | 0, i, _, _, _, _ => .error (parseErr p i "General parsing error: end of string not reached")
    | fuel+1, ix, f, b, stk, keys => do
      let i := skip p f ix
      if i ≥ p.size then
        if !stk.isEmpty then throw (openParen p i)
        let e := altOf b
        if let .error msg := checkRefs keys (keys.any fun k => k.toNat?.isNone) e then
          for ix in [0:p.size] do
            if atC p ix != '\\' then continue
            let a := atC p (ix+1)
            if a.isDigit && a != '0' then
              let digits := substr p (ix+1) (decimalEnd p (ix+1))
              if (digits.toNat?.getD 0 + 1)*2 > (substr p 0 p.size).utf8ByteSize then
                throw (parseErr p (ix+1) "Invalid back reference")
            if a == 'k' then
              let j := ix+2
              let endIdx := scan p (· != (if atC p j == '<' then '>' else '\'')) (j+1)
              let key := substr p (j+1) endIdx
              if !keys.contains key then throw (parseErr p j ("Invalid group name in back reference: " ++ key))
          throw msg
        return regexProgram e keys
      let c := atC p i
      match c with
      | '|' => go fuel (i+1) f {terms := [], alts := seqOf b.terms :: b.alts} stk keys
      | ')' =>
        let top::more := stk | throw (parseErr p i "General parsing error: end of string not reached")
        let e ← wrapGroup p i b top.wrap
        if let .condTest .. := top.wrap then
          return ← go fuel (i+1) top.flags {} ({top with wrap := .condArms e} :: more) keys
        let (atom,n) ← quantified p top.flags e (i+1)
        go fuel n top.flags {top.branches with terms := atom :: top.branches.terms} more keys
      | '(' =>
        match ← groupHead p f i with
        | .setFlags flags n => go fuel n flags b stk keys
        | .capture name n =>
          let idx := keys.size
          let k := name.getD (toString idx)
          go fuel n f {} (⟨f,.cap idx,b⟩ :: stk) (keys.push k)
        | .beginBody flags w n => go fuel n flags {} (⟨f,w,b⟩ :: stk) keys
        | .term e j =>
          let (atom,n) ← quantified p f e j
          go fuel n f {b with terms := atom :: b.terms} stk keys
      | '*' | '+' | '?' => throw (badRepeat p i)
      | _ =>
        let (e,j) ← (do
          match c with
          | '[' =>
            let (s,j) ← parseClass p f (p.size-i) i
            return (.rune f s,j)
          | '\\' => escapeExpr p f i false
          | '.' => return (.dot f,i+1)
          | '^' => return (.anchor f .lineStart,i+1)
          | '$' => return (.anchor f .lineEnd,i+1)
          | '{' =>
            return (.rune f (.single c),i+1)
          | _ => return (.rune f (.single c),i+1) : Except String (Expr × Nat))
        let (atom,n) ← quantified p f e j
        go fuel n f {b with terms := atom :: b.terms} stk keys
  go (p.size+1) 0 {} {} [] #["0"]

-- Prefix automaton for literal mode. A failed comparison reuses the
-- longest prefix which is also a proper suffix of what already matched.
private def prefixStep (p : Chars) (fail : Array Nat) (c : Char) (q : Nat) : Nat :=
  let rec fallback : Nat → Nat → Nat
    | 0,_ => 0
    | n+1,k => if atC p k == c then k+1 else if k == 0 then 0 else
        fallback n (fail[k-1]?.getD 0)
  fallback (q+1) q

private def prefixTable (p : Chars) : Array Nat :=
  let rec build : Nat → Nat → Nat → Array Nat → Array Nat
    | 0,_,_,t => t
    | n+1,i,q,t =>
      let next := prefixStep p t (atC p i) q
      build n (i+1) next (t.push next)
  if p.isEmpty then #[] else build (p.size-1) 1 0 #[0]

def compile (pattern : String) (literal : Bool) : Except String Program := do
  let p := pattern.toList.toArray
  if literal then
    let needle := (← Srgn.Interpolation.escaped "literal" pattern).toList.toArray
    return .literal needle (prefixTable needle)
  parse p

private structure MatchState where
  pos : Nat
  start : Nat
  captures : Array (Option Span)

private abbrev Cont := MatchState → Option MatchState
private abbrev Matcher := Nat → MatchState → Cont → Option MatchState

private def checkAnchor (s : Chars) (f : Flags) (last i : Nat) : Assertion → Bool
  | .textStart => i == 0
  | .textEnd => i == s.size
  | .endFinalNL => i == s.size || (i+1 == s.size && atC s i == '\n')
  | .previousEnd => i == last
  | .lineStart => i == 0 || (f.multi && (atC s (i-1) == '\n' ||
    (f.crlf && atC s (i-1) == '\r' && atC s i != '\n')))
  | .lineEnd => i == s.size || (f.multi && ((atC s i == '\n' &&
    (!f.crlf || i == 0 || atC s (i-1) != '\r')) || (f.crlf && atC s i == '\r')))
  | a =>
    let l := i != 0 && word f.unicode (atC s (i-1)).toNat
    let r := i < s.size && word f.unicode (atC s i).toNat
    match a with
    | .boundary => l != r | .nonBoundary => l == r
    | .wordStart => !l && r | .wordEnd => l && !r | .leftHalf => !l | .rightHalf => !r
    | _ => false

private def dotOK (f : Flags) (c : Char) := f.dotNL || (c != '\n' && (!f.crlf || c != '\r'))

private def oneChar (s : Chars) (accept : Char → Bool) : Matcher := fun _ st k =>
  if st.pos < s.size && accept (atC s st.pos) then k {st with pos := st.pos+1} else none

private def singleTest : Expr → Option (Char → Bool)
  | .rune f set => some fun c => inSet f c set
  | .dot f => some (dotOK f)
  | _ => none

private def stretch (s : Chars) (accept : Char → Bool) : Nat → Nat → Nat
  | 0,i => i
  | n+1,i => if accept (atC s i) then stretch s accept n (i+1) else i

-- The common single-rune loop stores only its endpoints; yield shorter
-- (or, for lazy loops, longer) spans to the continuation on demand.
private def repeatChar (s : Chars) (accept : Char → Bool) (lo : Nat) (hi : Option Nat)
    (greedy : Bool) (st : MatchState) (k : Cont) : Option MatchState := Id.run do
  let room := min (hi.getD s.size) (s.size-st.pos)
  if room < lo then return none
  let stop := stretch s accept (if greedy then room else lo) st.pos
  if stop < st.pos + lo then return none
  let rec shorter : Nat → Nat → Option MatchState
    | 0, i => k {st with pos := i}
    | b+1, i => match k {st with pos := i} with
      | some x => some x | none => shorter b (i-1)
  let rec longer : Nat → Nat → Option MatchState
    | 0,i => k {st with pos := i}
    | b+1,i => match k {st with pos := i} with
      | some x => some x | none => if accept (atC s i) then longer b (i+1) else none
  return if greedy then shorter (stop-(st.pos+lo)) stop else longer (room-lo) stop

-- Only the iterations needed for the lower bound may be empty without
-- terminating the loop. Every other nonterminal iteration advances at least
-- one scalar. This gives a structural bound even for unbounded nullable loops.
private def repeatTree (s : Chars) (step : MatchState → Cont → Option MatchState) (lo : Nat)
    (hi : Option Nat) (greedy : Bool) (st : MatchState) (k : Cont) : Option MatchState :=
  let rec go : Nat → Nat → MatchState → Option MatchState
    | 0, needed, q => if needed == 0 then k q else none
    | b+1, needed, q => Id.run do
      if !greedy && needed == 0 then
        if let some result := k q then return some result
      let next := step q fun q' =>
        if q'.pos == q.pos && needed ≤ 1 then k q'
        else go b (needed-1) q'
      if let some result := next then return some result
      if greedy && needed == 0 then return k q
      return none
  let bound := (s.size-st.pos) + lo + 1
  go (min bound (hi.getD bound)) lo st

private def equalSlices (f : Flags) (a b : Chars) : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | n+1,i,j => if charEq f (atC a i) (atC b j) then equalSlices f a b n (i+1) (j+1) else false

-- A continuation is the rest of this search path, not just an acceptance
-- bit. Failure rolls back position and captures together. Assertions and
-- atomic groups commit to their first internal success before resuming it.
private def matcher (s : Chars) (keys : Array String) : Expr → Matcher
  | .empty => fun _ st k => k st
  | .rune f set => oneChar s fun c => inSet f c set
  | .dot f => oneChar s (dotOK f)
  | .anchor f a => fun last st k => if checkAnchor s f last st.pos a then k st else none
  | .keepOut => fun _ st k => k {st with start := st.pos}
  | .concat a b =>
    let ma := matcher s keys a
    let mb := matcher s keys b
    fun last st k => ma last st fun out => mb last out k
  | .alt a b =>
    let ma := matcher s keys a
    let mb := matcher s keys b
    fun last st k => match ma last st k with
      | some out => some out | none => mb last st k
  | .atomic e =>
    let m := matcher s keys e
    fun last st k => (m last st some).bind k
  | .rep e lo hi greedy =>
    match singleTest e with
    | some p => fun _ => repeatChar s p lo hi greedy
    | none =>
      let m := matcher s keys e
      fun last => repeatTree s (m last) lo hi greedy
  | .cap idx e =>
    let m := matcher s keys e
    fun last st k => m last st fun v =>
      k {v with captures := v.captures.setIfInBounds idx (some ⟨st.pos,v.pos⟩)}
  | .refGroup f key =>
    let idx := keys.toList.idxOf key
    fun _ st k => do
      let some cap ← st.captures[idx]? | none
      let len := cap.stop - cap.start
      if st.pos + len ≤ s.size && equalSlices f s s len cap.start st.pos then
        k {st with pos := st.pos+len}
      else none
  | .look pos back e =>
    let m := matcher s keys e
    fun last st k =>
      let width := back.getD 0
      let witness := if width > st.pos then none else
        m last {st with pos := st.pos-width} fun out =>
          if back.isNone || out.pos == st.pos then some out else none
      match pos,witness with
      | true,some out => k {st with captures := out.captures}
      | false,none => k st
      | _,_ => none
  | .ifTest test yes no =>
    let mt := matcher s keys test
    let my := matcher s keys yes
    let mn := matcher s keys no
    fun last st k => match mt last st some with
      | some q => my last q k | none => mn last st k
  | .cond key yes no =>
    let idx := keys.toList.idxOf key
    let my := matcher s keys yes
    let mn := matcher s keys no
    fun last st k => if (st.captures[idx]?.join).isSome then my last st k else mn last st k

private def makeHit (s : Chars) (keys : Array String) (st : MatchState) : Hit :=
  let rest := (keys.toList.zip st.captures.toList).filterMap fun (key,cap) =>
    cap.map fun v => (key, substr s v.start v.stop)
  {start := st.start, stop := st.pos, groups := ("0",substr s st.start st.pos) :: rest}

private def findRegex (e : Expr) (keys : Array String) (s : Chars) : List Hit :=
  let m := matcher s keys e
  let init := Array.replicate keys.size (none : Option Span)
  let rec scanHits : Nat → Nat → Nat → List Hit → List Hit
    | 0, _, _, out => out.reverse
    | b+1, i, last, out => Id.run do
      if i ≥ s.size then return out.reverse
      match m last ⟨i,i,init⟩ some with
      | none => return scanHits b (i+1) last out
      | some st =>
        let next := max (i+1) st.pos
        let out := if st.start < st.pos then makeHit s keys st :: out else out
        return scanHits b next st.pos out
  scanHits s.size 0 0 []

private inductive Work where
  | visit (pc : Nat) (st : MatchState)
  | exhausted (tag : Nat)

private abbrev Dead := Std.HashSet Nat

-- Memoize only exhausted alternatives. Success, including the capture
-- history of the winning path, is never memoized. The same failed suffix
-- can thus be skipped at later search starts. A tag combines a scalar
-- position with a program counter (the immutable input is implicit).
private def runCode (s : Chars) (c : Code) (init : MatchState) (dead : Dead) : Option MatchState × Dead :=
  let rec run : Nat → List Work → Dead → Option MatchState × Dead
    | 0, _, d => (none,d)
    | _+1, [], d => (none,d)
    | n+1, .exhausted tag :: todo, d => run n todo (d.insert tag)
    | n+1, .visit pc st :: todo, d =>
      let tag := st.pos*c.ops.size + pc
      if d.contains tag then run n todo d else
        let pending := Work.exhausted tag :: todo
        match c.ops[pc]? with
        | none => run n todo (d.insert tag)
        | some .accept => (some st,d)
        | some (.fork l r) => run n (.visit l st :: .visit r st :: pending) d
        | some (.rune f set q) =>
          if st.pos < s.size && inSet f (atC s st.pos) set then
            run n (.visit q {st with pos := st.pos+1} :: pending) d
          else run n todo (d.insert tag)
        | some (.dot f q) =>
          if st.pos < s.size && dotOK f (atC s st.pos) then
            run n (.visit q {st with pos := st.pos+1} :: pending) d
          else run n todo (d.insert tag)
        | some (.anchor f a q) =>
          if checkAnchor s f 0 st.pos a then run n (.visit q st :: pending) d
          else run n todo (d.insert tag)
        | some (.enterCap i q) =>
          let cs := st.captures.setIfInBounds i (some ⟨st.pos,st.pos⟩)
          run n (.visit q {st with captures := cs} :: pending) d
        | some (.leaveCap i q) =>
          let cap := (st.captures[i]?.join).map fun t => {t with stop := st.pos}
          run n (.visit q {st with captures := st.captures.setIfInBounds i cap} :: pending) d
  -- No epsilon cycles are assembled. Until success, each fresh tag is
  -- expanded at most once and schedules at most three more work items.
  run (2+3*(s.size+1)*c.ops.size) [.visit c.entry init] dead

private def findRegular (c : Code) (keys : Array String) (s : Chars) : List Hit :=
  let init := Array.replicate keys.size (none : Option Span)
  let rec go : Nat → Nat → Dead → List Hit → List Hit
    | 0,_,_,out => out.reverse
    | b+1,i,d,out => Id.run do
      if i ≥ s.size then return out.reverse
      let (v,d') := runCode s c ⟨i,i,init⟩ d
      match v with
      | none => return go b (i+1) d' out
      | some st =>
        let out := if st.start < st.pos then makeHit s keys st :: out else out
        return go b (max (i+1) st.pos) d' out
  go s.size 0 {} []

private def findLiteral (needle : Chars) (fail : Array Nat) (s : Chars) : List Hit :=
  if needle.isEmpty || needle.size > s.size then [] else
    let rec go : Nat → Nat → Nat → List Hit → List Hit
      | 0,_,_,out => out.reverse
      | b+1,i,q,out =>
        let next := prefixStep needle fail (atC s i) q
        let stop := i+1
        if next == needle.size then
          go b stop 0 ({start := stop-needle.size, stop := stop} :: out)
        else go b stop next out
    go s.size 0 0 []

def findAll (re : Program) (s : String) : List Hit :=
  let input := s.toList.toArray
  match re with
  | .literal n fail => findLiteral n fail input
  | .regular c keys => findRegular c keys input
  | .regex e keys => findRegex e keys input

-- Predicate queries also accept zero-width matches (including at EOF).
def isMatch (re : Program) (text : String) : Bool := Id.run do
  let s := text.toList.toArray
  match re with
  | .literal n fail => return n.isEmpty || !(findLiteral n fail s).isEmpty
  | .regular c keys =>
    let cs := Array.replicate keys.size (none : Option Span)
    let mut dead : Dead := {}
    for i in [0:s.size+1] do
      let (v,d) := runCode s c ⟨i,i,cs⟩ dead
      if v.isSome then return true
      dead := d
    return false
  | .regex e keys =>
    let f := matcher s keys e
    let cs := Array.replicate keys.size (none : Option Span)
    for i in [0:s.size+1] do
      if (f 0 ⟨i,i,cs⟩ some).isSome then return true
    return false

end Srgn.Regex
