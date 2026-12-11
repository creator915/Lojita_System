import Std.Data.HashSet.Basic
namespace Scc.WalkPattern

-- Each expression maps a set of starting offsets to a set of ending offsets.
-- In particular, a repeated nullable group never requires backtracking.
inductive Expr where
  | empty
  | char (accept : Char → Bool)
  | atPos (accept : Array Char → Nat → Bool)
  | cat (a b : Expr)
  | alt (a b : Expr)
  | rep (body : Expr) (lo : Nat) (hi : Option Nat)

private def iteratePos (step : List Nat → List Nat) : Nat → List Nat → List Nat
  | 0, ps => ps
  | _ + 1, [] => []
  | n + 1, ps =>
    let next := step ps
    if next == ps then ps else iteratePos step n next

private def closePos (step : List Nat → List Nat) :
    Nat → List Nat → Std.HashSet Nat → List Nat
  | 0, _, seen => seen.toList
  | _+1, [], seen => seen.toList
  | n+1, frontier, seen =>
    let next := (step frontier).filter (!seen.contains ·)
    closePos step n next (next.foldl (·.insert ·) seen)

private def endsAt (s : Array Char) : Expr → List Nat → List Nat
  | .empty, ps => ps
  | .char p, ps => ps.filterMap fun i => (s[i]?).bind fun c => if p c then some (i+1) else none
  | .atPos p, ps => ps.filter (p s)
  | .cat a b, ps => endsAt s b (endsAt s a ps)
  | .alt a b, ps => (Std.HashSet.ofList (endsAt s a ps ++ endsAt s b ps)).toList
  | .rep a lo hi, ps =>
    let step := endsAt s a
    let first := iteratePos step lo ps
    closePos step (min (s.size+1) ((hi.map (· - lo)).getD (s.size+1))) first (Std.HashSet.ofList first)

private def insensitive (ic : Bool) (p : Char → Bool) (c : Char) : Bool :=
  p c || ic && (p c.toLower || p c.toUpper)

private def literal (ic : Bool) (c : Char) := Expr.char (insensitive ic (· == c))

private def wordChar (c : Char) := c.isAlphanum || c == '_'

private def spaceChar (c : Char) := c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13)

private def wordBreak (s : Array Char) (i : Nat) : Bool :=
  (i > 0 && (s[i-1]?).any wordChar) != ((s[i]?).any wordChar)

private inductive UnitPat where
  | plain (c : Char)
  | pred (p : Char → Bool)

private def UnitPat.test : UnitPat → Char → Bool
  | .plain c => (· == c)
  | .pred p => p

private def escaped : Char → UnitPat
  | 'd' => .pred Char.isDigit
  | 'D' => .pred (!Char.isDigit ·)
  | 'w' => .pred wordChar
  | 'W' => .pred (!wordChar ·)
  | 's' => .pred spaceChar
  | 'S' => .pred (!spaceChar ·)
  | 'n' => .plain '\n'
  | 'r' => .plain '\r'
  | 't' => .plain '\t'
  | 'f' => .plain (Char.ofNat 12)
  | c => .plain c

private def namedClass : String → Option (Char → Bool)
  | "alpha" => some Char.isAlpha
  | "alnum" => some Char.isAlphanum
  | "lower" => some (fun c => 'a' ≤ c && c ≤ 'z')
  | "upper" => some (fun c => 'A' ≤ c && c ≤ 'Z')
  | "digit" => some Char.isDigit
  | "xdigit" => some (fun c => c.isDigit || 'a' ≤ c.toLower && c.toLower ≤ 'f')
  | "space" => some spaceChar
  | "blank" => some (fun c => c == ' ' || c == '\t')
  | "word" => some wordChar
  | "ascii" => some (fun c => c.toNat < 128)
  | "cntrl" => some (fun c => c.toNat < 32 || c.toNat == 127)
  | "print" => some (fun c => 32 ≤ c.toNat && c.toNat < 127)
  | "graph" => some (fun c => 32 < c.toNat && c.toNat < 127)
  | "punct" => some (fun c => 32 < c.toNat && c.toNat < 127 && !c.isAlphanum)
  | _ => none

private def classUnit (rx : Bool) : List Char → Option (UnitPat × List Char)
  | [] => none
  | '\\' :: c :: rest => some (if rx then escaped c else .plain c, rest)
  | '[' :: ':' :: tail => do
    let name := tail.takeWhile (· != ':')
    let ':' :: ']' :: rest := tail.drop name.length | none
    let p ← namedClass (String.ofList name)
    return (.pred p, rest)
  | c :: rest => some (.plain c, rest)

private def classBody (rx : Bool) : Nat → List Char → Bool →
    List (Char → Bool) → Option ((Char → Bool) × List Char)
  | 0, _, _, _ => none
  | fuel+1, xs, first, acc => do
    if !first && xs.head? == some ']' then
      return (fun c => acc.any (fun p => p c), xs.drop 1)
    let (a, tail) ← classUnit rx xs
    if let '-' :: c :: rest := tail then
      if c != ']' then
        let (.plain lo) := a | none
        let (.plain hi, rem) ← classUnit rx (c :: rest) | none
        if hi < lo then none else
          classBody rx fuel rem false ((fun x => lo ≤ x && x ≤ hi) :: acc)
      else classBody rx fuel tail false (a.test :: acc)
    else classBody rx fuel tail false (a.test :: acc)

private def charClass (rx ic : Bool) (xs : List Char) := do
  let neg := xs.head? == some '^' || !rx && xs.head? == some '!'
  let (p, tail) ← classBody rx (xs.length+1) (if neg then xs.drop 1 else xs) true []
  return (Expr.char (fun c => (rx || c != '/') && (neg != insensitive ic p c)), tail)

private def many (e : Expr) := Expr.rep e 0 none

private def nonSlash := Expr.char (· != '/')

private def globExpr : Nat → Bool → List Char → Expr
  | 0, _, _ | _, _, [] => .empty
  | n+1, start, '*' :: tl =>
    if start && tl == ['*'] then many (.char (fun _ => true))
    else if start && tl.take 2 == ['*', '/'] then
      .cat (many (.cat (many nonSlash) (literal false '/'))) (globExpr n true (tl.drop 2))
    else .cat (many nonSlash) (globExpr n false (tl.dropWhile (· == '*')))
  | n+1, _, '?' :: tl => .cat nonSlash (globExpr n false tl)
  | n+1, _, '[' :: tl =>
    match charClass false false tl with
    | some (a, rest) => .cat a (globExpr n false rest)
    | none => .cat (literal false '[') (globExpr n false tl)
  | n+1, _, '\\' :: c :: tl => .cat (literal false c) (globExpr n (c == '/') tl)
  | n+1, _, c :: tl => .cat (literal false c) (globExpr n (c == '/') tl)

inductive Glob where
  | plain (s : String)
  | suffix (s : String)
  | matcher (e : Expr)

def glob (s : String) : Glob :=
  let cs := s.toList
  let isMeta := fun c => c == '*' || c == '?' || c == '[' || c == '\\'
  if !cs.any isMeta then .plain s
  else if cs.head? == some '*' && !(cs.drop 1).any (fun c => c == '/' || isMeta c) then
    .suffix (String.ofList (cs.drop 1))
  else .matcher (globExpr cs.length true cs)

def Glob.matches : Glob → String → Bool
  | .plain s, x => x == s
  | .suffix s, x => !x.contains '/' && x.endsWith s
  | .matcher e, x =>
    let s := x.toList.toArray
    (endsAt s e [0]).contains s.size

private structure Frame where
  terms : List Expr := []
  alts : List Expr := []
  ic : Bool := false
  dotNL : Bool := false
  multi : Bool := false

private def Frame.push (f : Frame) (a : Expr) := {f with terms := a :: f.terms}

private def Frame.branch (f : Frame) :=
  match f.terms with
  | [] => Expr.empty
  | head :: tl => tl.foldl (fun e a => Expr.cat a e) head

private def Frame.finish (f : Frame) := f.alts.foldl Expr.alt f.branch

private def Frame.quant (f : Frame) (lo : Nat) (hi : Option Nat) : Option Frame :=
  match f.terms with
  | [] => none
  | a :: tl => some {f with terms := .rep a lo hi :: tl}

private def afterLazy (cs : List Char) := if cs.head? == some '?' then cs.drop 1 else cs

private def bounds (xs : List Char) : Option (Nat × Option Nat × List Char) := do
  let digs := xs.takeWhile Char.isDigit
  let lo ← (String.ofList digs).toNat?
  match xs.drop digs.length with
  | '}' :: tl => return (lo, some lo, tl)
  | ',' :: tl =>
    let ds := tl.takeWhile Char.isDigit
    let '}' :: rest := tl.drop ds.length | none
    return (lo, (String.ofList ds).toNat?, rest)
  | _ => none

private def flagChars (c : Char) := c == 'i' || c == 's' || c == 'm' || c == 'U' || c == '-'

private def setFlags (f : Frame) (fs : List Char) : Frame :=
  (fs.foldl (fun (st : Bool × Frame) c =>
    let (on, old) := st
    match c with
    | '-' => (false, old)
    | 'i' => (on, {old with ic := on})
    | 's' => (on, {old with dotNL := on})
    | 'm' => (on, {old with multi := on})
    | _ => st) (true, f)).2

private def parse : Nat → List Char → Frame → List Frame → Option Expr
  | _, [], f, [] => some f.finish
  | _, [], _, _ | 0, _, _, _ => none
  | n+1, c :: tl, f, stack => do
    match c with
    | '(' =>
      let sub : Frame := {ic := f.ic, dotNL := f.dotNL, multi := f.multi}
      if let '?' :: opts := tl then
        let fs := opts.takeWhile flagChars
        match opts.drop fs.length with
        | ':' :: tail => parse n tail (setFlags sub fs) (f :: stack)
        | ')' :: tail => parse n tail (setFlags f fs) stack
        | _ => none
      else parse n tl sub (f :: stack)
    | ')' =>
      let saved :: st := stack | none
      parse n tl (saved.push f.finish) st
    | '|' => parse n tl {f with terms := [], alts := f.branch :: f.alts} stack
    | '?' | '+' | '*' =>
      let q ← f.quant (if c == '+' then 1 else 0) (if c == '?' then some 1 else none)
      parse n (afterLazy tl) q stack
    | '{' =>
      if let some (lo, hi, rest) := bounds tl then
        if lo > 1000 || hi.any (fun m => m < lo || m > 1000) then none
        else parse n (afterLazy rest) (← f.quant lo hi) stack
      else parse n tl (f.push (literal f.ic c)) stack
    | '[' =>
      let (a, rest) ← charClass true f.ic tl
      parse n rest (f.push a) stack
    | '.' => parse n tl (f.push (.char (fun x => f.dotNL || x != '\n'))) stack
    | '^' =>
      parse n tl (f.push (.atPos (fun s i => i == 0 || f.multi && s[i-1]? == some '\n'))) stack
    | '$' =>
      parse n tl (f.push (.atPos (fun s i => i == s.size || f.multi && s[i]? == some '\n'))) stack
    | '\\' =>
      let x :: rest := tl | none
      let a : Expr := match x with
        | 'A' => .atPos (fun _ i => i == 0)
        | 'z' => .atPos (fun s i => i == s.size)
        | 'b' => .atPos wordBreak
        | 'B' => .atPos (fun s i => !wordBreak s i)
        | _ => .char (insensitive f.ic (escaped x).test)
      parse n rest (f.push a) stack
    | _ => parse n tl (f.push (literal f.ic c)) stack

def regex (s : String) : Option Expr := parse (s.length+1) s.toList {} []

def Expr.search (e : Expr) (text : String) : Bool :=
  let s := text.toList.toArray
  !(endsAt s e (List.range (s.size+1))).isEmpty

end Scc.WalkPattern

