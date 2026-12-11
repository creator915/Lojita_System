import Std
namespace Ag.RuleRegex

private def letter (c : Char) :=
  let u := c.toNat
  c.isAlpha || (u >= 0xc0 && u <= 0x2af && c != '×' && c != '÷') ||
    (u >= 0x370 && u <= 0x52f) || (u >= 0x590 && u <= 0x6ff) ||
    (u >= 0x904 && u <= 0x939) || (u >= 0x3040 && u <= 0x30ff) ||
    (u >= 0x3400 && u <= 0x9fff) || (u >= 0xac00 && u <= 0xd7af)
private def word (c : Char) := letter c || c.isDigit || c == '_'

inductive Expr where
  | empty
  | symbol (accept : Char → Bool)
  | anchor (okAt : Array Char → Nat → Bool)
  | cat (l r : Expr)
  | alt (l r : Expr)
  | rep (a : Expr) (least : Nat) (most : Option Nat) (greedy : Bool)
  | group (n : Nat) (name : String) (a : Expr)
  deriving Inhabited

structure Flags where
  insensitive : Bool := false
  multiline : Bool := false
  dotAll : Bool := false
  verbose : Bool := false
  shortFirst : Bool := false
  deriving Inhabited

private def lower (f : Flags) (c : Char) := if f.insensitive then c.toLower else c
private def sym (f : Flags) (c : Char) : Char → Bool := fun x => lower f x == lower f c
private def tabSpace (x : Char) := x.isWhitespace || x == '\x0c' || x == '\x0b'

structure PState where
  pos : Nat := 0
  ng : Nat := 0
  f : Flags := {}
  deriving Inhabited

private def issue (cs : Array Char) (i : Nat) (msg : String) (width := 1) :=
  "regex parse error:\n    " ++ String.ofList cs.toList ++ "\n    " ++
    String.ofList (List.replicate i ' ') ++ String.ofList (List.replicate width '^') ++ "\nerror: " ++ msg

private def escapePred (f : Flags) (c : Char) : Char → Bool :=
  match c with
  | 'w' => word | 'W' => fun x => !word x
  | 'd' => Char.isDigit | 'D' => fun x => !x.isDigit
  | 's' => tabSpace | 'S' => fun x => !tabSpace x
  | 'n' => sym f '\n' | 'r' => sym f '\r' | 't' => sym f '\t'
  | 'f' => sym f '\x0c' | 'v' => sym f '\x0b'
  | _ => sym f c

private def classGo (cs : Array Char) (f : Flags) (start : Nat) (neg : Bool) :
    Nat → Nat → List (Char → Bool) → Except String ((Char → Bool) × Nat)
  | 0, _, _ => .error (issue cs start "unclosed character class")
  | n+1, i, preds => do
    let some c := cs[i]? | throw (issue cs start "unclosed character class")
    if c == ']' && !preds.isEmpty then
      return (fun x => (preds.any (fun p => p x)) != neg, i+1)
    let escaped := c == '\\'
    let ch := if escaped then cs[i+1]?.getD c else c
    let j := i + (if escaped then 2 else 1)
    if cs[j]? == some '-' && cs[j+1]?.any (· != ']') then
      let d := cs[j+1]?.getD ch
      if ch.toNat > d.toNat then throw (issue cs i "invalid character class range, the start must be <= the end" 3)
      let p := fun x => lower f ch ≤ lower f x && lower f x ≤ lower f d
      classGo cs f start neg n (j+2) (p::preds)
    else
      classGo cs f start neg n j ((if escaped then escapePred f ch else sym f ch)::preds)

private def move (p : PState) (byN : Nat) : PState := {p with pos := p.pos+byN}

private def decimals (cs : Array Char) (i : Nat) :=
  let ds := ((cs.extract i cs.size).toList.takeWhile Char.isDigit)
  ((String.ofList ds).toNat?, i + ds.length)

private def quant (cs : Array Char) (a : Expr) (st : PState) : Except String (Expr × PState) := do
  let i := st.pos
  let (lo,hi,j) ← match cs[i]? with
    | some '+' => pure (1,none,i+1)
    | some '*' => pure (0,none,i+1)
    | some '?' => pure (0,some 1,i+1)
    | some '{' => do
      if i+1 >= cs.size then throw (issue cs i "unclosed counted repetition")
      let (num,k) := decimals cs (i+1)
      let some n := num | throw (issue cs k "repetition quantifier expects a valid decimal")
      if cs[k]? == some '}' then pure (n,some n,k+1)
      else if cs[k]? == some ',' then
        let (m,z) := decimals cs (k+1)
        if cs[z]? != some '}' then throw (issue cs i "unclosed counted repetition")
        if m.any (fun t => n > t) then throw (issue cs i "invalid repetition count range, the start must be <= the end" (z+1-i))
        pure (n,m,z+1)
      else throw (issue cs i "unclosed counted repetition" (k-i))
    | _ => return (a,st)
  let lazy := cs[j]? == some '?'
  return (.rep a lo hi (lazy == st.f.shortFirst), {st with pos := j + (if lazy then 1 else 0)})

private def charFlags (base : Flags) (cs : List Char) : Flags :=
  let ins := cs.takeWhile (· != '-')
  let del := (cs.dropWhile (· != '-')).drop 1
  ⟨(base.insensitive || ins.contains 'i') && !del.contains 'i',
   (base.multiline || ins.contains 'm') && !del.contains 'm',
   (base.dotAll || ins.contains 's') && !del.contains 's',
   (base.verbose || ins.contains 'x') && !del.contains 'x',
   (base.shortFirst || ins.contains 'U') && !del.contains 'U'⟩

private def newGroup (cs : Array Char) (st : PState) :
    Except String (PState × Option (Nat × String) × Bool) := do
  let i := st.pos
  if cs[i+1]? != some '?' then
    let n := st.ng+1
    return ({st with pos := i+1, ng := n}, some (n,""),false)
  let look := cs[i+2]? == some '=' || cs[i+2]? == some '!'
  let behind := cs[i+2]? == some '<' && (cs[i+3]? == some '=' || cs[i+3]? == some '!')
  if look || behind then throw (issue cs i "look-around, including look-ahead and look-behind, is not supported" (if look then 3 else 4))
  if cs[i+2]? == some ':' then return (move st 3,none,false)
  if cs[i+2]? == some 'P' && cs[i+3]? == some '<' || cs[i+2]? == some '<' then
    let k := i + (if cs[i+2]? == some 'P' then 4 else 3)
    let chars := (cs.extract k cs.size).toList.takeWhile (· != '>')
    let n := st.ng+1
    return ({st with pos := k+chars.length+1, ng := n},some (n,String.ofList chars),false)
  let flags := (cs.extract (i+2) cs.size).toList.takeWhile (fun c => "imsuU-x".toList.contains c)
  let j := i+2+flags.length
  if cs[j]? == some ')' || cs[j]? == some ':' then
    return ({st with pos := j+1, f := charFlags st.f flags},none,cs[j]? == some ')')
  throw (issue cs (i+2) "unrecognized flag")

private def skipLayout (cs : Array Char) (st : PState) : PState := Id.run do
  if !st.f.verbose then return st
  let mut pos := st.pos
  let mut comment := false
  for i in [st.pos:cs.size] do
    let c := cs[i]?.getD ' '
    if c == '#' then comment := true
    if c == '\n' then comment := false
    if !comment && !tabSpace c then break
    pos := i+1
  return {st with pos := pos}

private def quants (cs : Array Char) : Nat → Expr → PState → Except String (Expr × PState)
  | 0,a,st => .ok (a,st)
  | n+1,a,st => do
    let p := skipLayout cs st
    let (out,p') ← quant cs a p
    if p.pos == p'.pos then return (out,p')
    quants cs n out p'

private def hexd (c : Char) : Option Nat := if c.isDigit then some (c.toNat-48)
  else if c.toLower ≥ 'a' && c.toLower ≤ 'f' then some (c.toLower.toNat-87)
  else none

private def prop? (p : String) : Option (Char → Bool) :=
  match p.toLower with
  | "l" | "letter" | "alphabetic" | "alpha" | "xid_start" | "id_start" => some letter
  | "lu" | "upper" | "uppercase_letter" | "uppercase" => some Char.isUpper
  | "ll" | "lower" | "lowercase_letter" | "lowercase" => some Char.isLower
  | "n" | "nd" | "decimal_number" | "number" | "numeric" => some Char.isDigit
  | "space" | "whitespace" | "z" | "zs" | "white_space" => some tabSpace
  | "ascii" => some (fun c => c.toNat < 128)
  | "greek" => some (fun c => c.toNat ≥ 0x370 && c.toNat ≤ 0x3ff)
  | "latin" => some (fun c => c.isAlpha || c.toNat ≥ 0xc0 && c.toNat ≤ 0x24f)
  | "han" => some (fun c => c.toNat ≥ 0x3400 && c.toNat ≤ 0x9fff)
  | "xid_continue" | "id_continue" => some word
  | _ => none

private def escapedSymbol (cs : Array Char) (st : PState) (d : Char) : Except String (Expr × PState) := do
  let i := st.pos
  let start := i+2
  let braces := cs[start]? == some '{'
  let j := start + if braces then 1 else 0
  if d == 'u' || d == 'x' || d == 'U' then
    let want := if d == 'x' then 2 else if d == 'u' then 4 else 8
    let chars := if braces then (cs.extract j cs.size).toList.takeWhile (· != '}')
      else (cs.extract j (j+want)).toList
    let endPos := j + chars.length + if braces then 1 else 0
    let some ds := chars.mapM hexd | throw (issue cs i "invalid hexadecimal digit" (min (cs.size-i) (endPos-i)))
    if chars.isEmpty || !braces && chars.length != want then throw (issue cs i "incomplete escape sequence, reached end of pattern prematurely" (cs.size-i))
    let code := ds.foldl (fun a n => a*16+n) 0
    return (.symbol (sym st.f (Char.ofNat code)),{st with pos := endPos})
  if d == 'p' || d == 'P' then
    let chars := if braces then (cs.extract j cs.size).toList.takeWhile (· != '}') else cs[j]?.toList
    let endPos := j + chars.length + if braces then 1 else 0
    let some pr := prop? (String.ofList chars) | throw (issue cs i "Unicode property not found" (min (cs.size-i) (endPos-i)))
    return (.symbol (fun x => pr x == (d == 'p')), {st with pos := endPos})
  if d.isDigit then throw (issue cs i "backreferences are not supported" 2)
  if d.isAlpha && !"dDsSwWntrfvab".toList.contains d then throw (issue cs i "unrecognized escape sequence" 2)
  return (.symbol (escapePred st.f d),move st 2)

private def atBnd (cs : Array Char) (i : Nat) :=
  (i > 0 && cs[i-1]?.any word) != (cs[i]?.any word)

mutual
private def parseExpr (cs : Array Char) : Nat → PState → Except String (Expr × PState)
  | 0, st => .error (issue cs st.pos "expression too deep")
  | n+1, st => do
    let (l,st) ← parseCat cs n st .empty
    if cs[st.pos]? != some '|' then return (l,st)
    let (r,st) ← parseExpr cs n (move st 1)
    return (.alt l r,st)
private def parseCat (cs : Array Char) : Nat → PState → Expr → Except String (Expr × PState)
  | 0, st, _ => .error (issue cs st.pos "expression too deep")
  | n+1, st, acc => do
    let st := skipLayout cs st
    let i := st.pos
    let some c := cs[i]? | return (acc,st)
    if c == ')' || c == '|' then return (acc,st)
    let (atom,st) ← (show Except String (Expr × PState) from do
      match c with
      | '[' =>
        let neg := cs[i+1]? == some '^'
        let (p,j) ← classGo cs st.f i neg (cs.size+1) (i + (if neg then 2 else 1)) []
        return (.symbol p,{st with pos := j})
      | '(' =>
        let (inner,g,flagOnly) ← newGroup cs st
        if flagOnly then return (.empty,inner)
        let (e,st') ← parseExpr cs n inner
        if cs[st'.pos]? != some ')' then throw (issue cs i "unclosed group")
        return ((g.map (fun (num,name) => Expr.group num name e)).getD e, {st' with pos := st'.pos+1, f := st.f})
      | '^' => return (.anchor (fun xs pos => pos == 0 || st.f.multiline && xs[pos-1]? == some '\n'),move st 1)
      | '$' => return (.anchor (fun xs pos => pos == xs.size || st.f.multiline && xs[pos]? == some '\n'),move st 1)
      | '.' => return (.symbol (fun x => x != '\n' || st.f.dotAll),move st 1)
      | '\\' =>
        let some d := cs[i+1]? | throw (issue cs i "incomplete escape sequence, reached end of pattern prematurely")
        if d == 'b' || d == 'B' then return (.anchor (fun xs pos => atBnd xs pos == (d == 'b')),move st 2)
        if d == 'A' then return (.anchor (fun _ pos => pos == 0),move st 2)
        if d == 'z' then return (.anchor (fun xs pos => pos == xs.size),move st 2)
        escapedSymbol cs st d
      | '*' | '+' | '?' | '{' => throw (issue cs i "repetition operator missing expression")
      | _ => return (.symbol (sym st.f c),move st 1))
    let (term,st) ← quants cs (cs.size+1) atom st
    let next := match acc with | .empty => term | _ => .cat acc term
    parseCat cs n st next
end

def compile (s : String) : Except String Expr := do
  let cs := s.toList.toArray
  let (e,st) ← parseExpr cs (4 * cs.size+8) {}
  if st.pos != cs.size then throw (issue cs st.pos "unopened group")
  return e

structure Cursor where
  pos : Nat
  captured : List (String × (Nat × Nat)) := []
  deriving Inhabited

private def unique (xs : List Cursor) := xs.eraseDupsBy (fun a b => a.pos == b.pos)

private def repLoop (step : Cursor → List Cursor) (greedy : Bool) (least : Nat) :
    Nat → Nat → List Cursor → List Cursor → List Cursor
  | 0, count, cur, acc => unique (if count < least then acc else if greedy then cur++acc else acc++cur)
  | n+1, count, cur, acc =>
    if cur.isEmpty then acc
    else
      let acc' := if count < least then acc else unique (if greedy then cur++acc else acc++cur)
      let next := unique (cur.flatMap (fun c => (step c).filter (fun c' => c'.pos != c.pos || count < least)))
      repLoop step greedy least n (count+1) next acc'

def run (cs : Array Char) : Expr → Cursor → List Cursor
  | .empty, c => [c]
  | .symbol f, c => if cs[c.pos]?.any f then [{c with pos := c.pos+1}] else []
  | .anchor f,c => if f cs c.pos then [c] else []
  | .alt l r,c => unique (run cs l c ++ run cs r c)
  | .cat l r,c => unique ((run cs l c).flatMap (run cs r))
  | .group n name a,c => (run cs a c).map fun t =>
    let sp := (c.pos,t.pos)
    {t with captured := (toString n,sp) :: ((if name.isEmpty then [] else [(name,sp)]) ++ t.captured)}
  | .rep a least most greedy,c =>
    let bound := cs.size - c.pos + (min least 16) + 1
    repLoop (run cs a) greedy least (min (most.getD bound) bound) 0 [c] []

def accepts (e : Expr) (s : String) : Bool :=
  let cs := s.toList.toArray
  (List.range (cs.size+1)).any (fun p => !(run cs e ⟨p,[]⟩).isEmpty)

private def formatBy (cs : Array Char) (c : Cursor) : Nat → List Char → List Char
  | 0, _ => []
  | _, [] => []
  | n+1, '$' :: '$' :: rest => '$' :: formatBy cs c n rest
  | n+1, '$' :: rest =>
    let (name,tail) := match rest with
      | '{' :: rs =>
        let (nm,t) := rs.span (· != '}')
        (nm,t.drop 1)
      | _ => rest.span word
    if name.isEmpty then '$' :: formatBy cs c n rest
    else
      let s := (c.captured.lookup (String.ofList name)).map (fun (a,b) => (cs.extract a b).toList)
      s.getD [] ++ formatBy cs c n tail
  | n+1, ch :: rest => ch :: formatBy cs c n rest

private def replaceGo (cs : Array Char) (e : Expr) (byChars : List Char) :
    Nat → Nat → Option Nat → List Char
  | 0, _,_ => []
  | n+1,i,prev =>
    if i > cs.size then [] else
    match (run cs e ⟨i,[]⟩).head? with
    | none => cs[i]?.toList ++ replaceGo cs e byChars n (i+1) none
    | some c =>
      let t := {c with captured := ("0",(i,c.pos)) :: c.captured}
      let sub := if prev == some i && c.pos == i then [] else formatBy cs t (byChars.length+1) byChars
      if i == c.pos then sub ++ cs[i]?.toList ++ replaceGo cs e byChars n (i+1) (some i)
      else sub ++ replaceGo cs e byChars n c.pos (some c.pos)

def replace (e : Expr) (s byText : String) :=
  let cs := s.toList.toArray
  String.ofList (replaceGo cs e byText.toList (cs.size+2) 0 none)

end Ag.RuleRegex
