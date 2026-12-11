import LJ.Types
namespace LJ.Strings
open LJ.Types

def names : List String := ["string.byte", "string.char", "string.find", "string.format",
  "string.gmatch", "string.gsub", "string.len", "string.lower", "string.match",
  "string.rep", "string.reverse", "string.sub", "string.upper"]

-- Each array index is a byte offset, not a UTF-8 offset.
abbrev Subject := Array Char
def slice (s : Subject) (i j : Nat) := String.ofList (s.extract i j).toList

def cls (k c : Char) : Bool :=
  let n := c.toNat
  let yes := match k.toLower with
    | 'a' => c.isAlpha
    | 'c' => n < 32 || n == 127
    | 'd' => c.isDigit
    | 'g' => n > 32 && n < 127
    | 'l' => c.isLower
    | 'p' => n > 32 && n < 127 && !c.isAlphanum
    | 's' => n == 32 || (n >= 9 && n <= 13)
    | 'u' => c.isUpper
    | 'w' => c.isAlphanum
    | 'x' => c.isDigit || (c.toLower >= 'a' && c.toLower <= 'f')
    | 'z' => n == 0
    | _ => false
  if !"acdglpsuwxz".toList.contains k.toLower then k == c
  else if k.isUpper then !yes else yes

abbrev Pred := Char → Bool

def member (c : Char) : List Char → Bool
  | '%' :: k :: r => cls k c || member c r
  | a :: '-' :: b :: r => (a <= c && c <= b) || member c r
  | a :: r => a == c || member c r
  | [] => false

def bracket (rev : List Char) : List Char → Except String (List Char × List Char)
  | '%' :: k :: r => bracket (k :: '%' :: rev) r
  | ']' :: r => if rev.isEmpty then bracket [']'] r else .ok (rev.reverse, r)
  | k :: r => bracket (k :: rev) r
  | [] => .error "malformed pattern (missing ']')"

def charSet (xs : List Char) : Except String (Pred × List Char) := do
  let neg := xs.head? == some '^'
  let (ks, r) ← bracket [] (if neg then xs.drop 1 else xs)
  return (fun c => member c ks != neg, r)

def atom : List Char → Except String (Pred × List Char)
  | '[' :: r => charSet r
  | '%' :: k :: r => .ok (cls k, r)
  | ['%'] => .error "malformed pattern (ends with '%')"
  | '.' :: r => .ok (fun _ => true, r)
  | k :: r => .ok (fun c => c == k, r)
  | [] => .error "malformed pattern"

inductive Op where
  | test (f : Pred) (quant : Char)
  | frontier (f : Pred)
  | bal (a b : Char)
  | pos | start | finish (idx : Nat) | ref (idx : Nat) | eol

-- Resolve capture numbers once, including the indices of nested closing parens.
def compileAux : Nat → List Char → List Nat → Nat → List Op → Except String (List Op)
  | 0, _, _, _, _ => .error "pattern too complex"
  | fuel+1, xs, stk, n, acc => do
    match xs with
    | [] => return acc.reverse
    | ['$'] => return (Op.eol :: acc).reverse
    | '(' :: r =>
      if n >= 32 then throw "too many captures"
      if r.head? == some ')' then
        compileAux fuel (r.drop 1) stk (n+1) (.pos :: acc)
      else compileAux fuel r (n :: stk) (n+1) (.start :: acc)
    | ')' :: r =>
      let i :: is := stk | throw "invalid pattern capture"
      compileAux fuel r is n (.finish i :: acc)
    | '%' :: 'b' :: r =>
      let a :: b :: t := r | throw "malformed pattern (missing arguments to '%b')"
      compileAux fuel t stk n (.bal a b :: acc)
    | '%' :: 'f' :: r =>
      let '[' :: t := r | throw "missing '[' after '%f' in pattern"
      let (f, t') ← charSet t
      compileAux fuel t' stk n (.frontier f :: acc)
    | _ =>
      if let '%' :: c :: t := xs then
        if c.isDigit then
          if c == '0' then throw "invalid capture index"
          return ← compileAux fuel t stk n (.ref (c.toNat - 49) :: acc)
      let (f, r) ← atom xs
      let q := r.headD ' '
      if ['+', '*', '?', '-'].contains q then
        compileAux fuel (r.drop 1) stk n (.test f q :: acc)
      else compileAux fuel r stk n (.test f ' ' :: acc)

def compile (pat : String) (literal := false) : Except String (Bool × List Op) := do
  let xs := pat.toList
  if literal then return (false, xs.map fun c => .test (· == c) ' ')
  let anchor := xs.head? == some '^'
  let ops ← compileAux (xs.length + 1) (if anchor then xs.drop 1 else xs) [] 0 []
  return (anchor, ops)

inductive Capture where
  | start (i : Nat)
  | span (i j : Nat)
  | pos (i : Nat)
  deriving Inhabited

abbrev Caps := Array Capture
abbrev Hit := Option (Nat × Caps)

def balance (s : Subject) (i : Nat) (a b : Char) : Option Nat := Id.run do
  if s[i]? != some a then return none
  let mut depth := 1
  for j in [i+1:s.size] do
    let c := s[j]!
    if c == b then
      depth := depth - 1
      if depth == 0 then return some (j+1)
    else if c == a then depth := depth + 1
  return none

def sameBytes (s : Subject) (i l len : Nat) : Bool := Id.run do
  if i + len > s.size then return false
  for k in [:len] do
    if s[i+k]! != s[l+k]! then return false
  return true

def accepts (s : Subject) (i : Nat) (f : Pred) : Bool :=
  match s[i]? with
  | none => false
  | some c => f c

-- Backtracking visits alternative ends of the current atom in Lua order;
-- each continuation consumes a strictly shorter pattern and its own capture state.
def run (s : Subject) (i : Nat) (cs : Caps) : List Op → Except String Hit
  | [] => .ok (some (i, cs))
  | op :: rest => do
    match op with
    | .eol => if i == s.size then return some (i, cs) else return none
    | .start => run s i (cs.push (.start i)) rest
    | .pos => run s i (cs.push (.pos i)) rest
    | .finish k =>
      let some (.start l) := cs[k]? | throw "invalid pattern capture"
      run s i (cs.set! k (.span l i)) rest
    | .ref k =>
      match cs[k]? with
      | some (.span l h) =>
        if sameBytes s i l (h-l) then run s (i+h-l) cs rest else return none
      | some (.pos _) => return none
      | _ => throw "invalid capture index"
    | .bal a b =>
      let some j := balance s i a b | return none
      run s j cs rest
    | .frontier f =>
      let prev := if i == 0 then Char.ofNat 0 else s[i-1]!
      if f prev || !f (s[i]?.getD (Char.ofNat 0)) then return none
      run s i cs rest
    | .test f q =>
      if q == ' ' then
        if accepts s i f then return ← run s (i+1) cs rest
        return none
      if q == '-' then
        for j in [i:s.size+1] do
          if let some v ← run s j cs rest then return some v
          if !accepts s j f then break
        return none
      let mut hi := i
      for j in [i:s.size] do
        if !accepts s j f then break
        hi := j + 1
        if q == '?' then break
      let lo := if q == '+' then i+1 else i
      for k in [:hi+1-lo] do
        if let some v ← run s (hi-k) cs rest then return some v
      return none

def output (s : Subject) (cs : Caps) : Except String Vs :=
  cs.toList.mapM fun
    | .pos i => .ok (.nat (i+1))
    | .span l h => .ok (.str (slice s l h))
    | .start _ => .error "unfinished capture"

def scan (s : Subject) (pat : String) (init limit : Nat) (literal find : Bool) :
    Except String (List (Nat × Nat × Vs)) := do
  if limit == 0 || init > s.size then return []
  let (anchor, ops) ← compile pat literal
  let mut out := #[]
  let mut next := init
  for i in [init:s.size+1] do
    if i < next then continue
    if let some (j, cs) ← run s i #[] ops then
      let vs ← if cs.isEmpty && !find then pure [V.str (slice s i j)] else output s cs
      out := out.push (i, j, vs)
      if out.size >= limit then break
      next := max j (i+1)
    if anchor then break
  return out.toList

def «matches» (s pat : String) : Except String (List (Nat × Nat × Vs)) :=
  scan s.toList.toArray pat 0 (s.length+1) false false

-- gmatch alone treats a leading caret as a literal byte.
def gmatches (s pat : String) : Except String (List (Nat × Nat × Vs)) :=
  «matches» s (if pat.startsWith "^" then "%" ++ pat else pat)

def badArg (name : String) (k : Nat) (msg : String) : String :=
  "bad argument #" ++ toString (k+1) ++ " to '" ++ (name.drop 7).toString ++ "' (" ++ msg ++ ")"

def expected (name : String) (args : Vs) (k : Nat) (ty : String) : String :=
  badArg name k (ty ++ " expected, got " ++ (args[k]?.map V.ty).getD "no value")

def stringAt (showNum : Float → String) (name : String) (args : Vs) (k : Nat) :
    Except String String :=
  match arg args k with
  | .str s => .ok s
  | .num n => .ok (showNum n)
  | _ => .error (expected name args k "string")

-- Number-like strings work as indices and as numeric format arguments.
def signPart : List Char → Bool × List Char
  | '-' :: r => (true, r)
  | '+' :: r => (false, r)
  | r => (false, r)

def readNumber (s : String) : Option Float := do
  let (neg, xs) := signPart s.trimAscii.toString.toList
  let hex := (xs.take 2).map Char.toLower == ['0','x']
  let base : Nat := if hex then 16 else 10
  let xs := if hex then xs.drop 2 else xs
  let digit := if hex then cls 'x' else Char.isDigit
  let whole := xs.takeWhile digit
  let rest := xs.drop whole.length
  let dot := rest.head? == some '.'
  let frac := if dot then (rest.drop 1).takeWhile digit else []
  let tail := if dot then rest.drop (frac.length + 1) else rest
  if whole.isEmpty && frac.isEmpty then return ← none
  let mant := (whole ++ frac).foldl (fun a c =>
    a * base + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0
  let mut x := Float.ofNat mant / Float.ofNat (base ^ frac.length)
  if let e :: r := tail then
    if e.toLower != (if hex then 'p' else 'e') then return ← none
    let (eneg, ds) := signPart r
    let power ← (String.ofList ds).toNat?
    let scale := Float.ofNat ((if hex then 2 else 10 : Nat) ^ min power 1100)
    x := if eneg then x / scale else x * scale
  return if neg then -x else x

def numberAt (name : String) (args : Vs) (k : Nat) : Except String Float :=
  let err := Except.error (expected name args k "number")
  match arg args k with
  | .num n => .ok n
  | .str s => match readNumber s with
    | some n => .ok n
    | _ => err
  | _ => err

def truncInt (n : Float) : Int :=
  if n < 0 then -Int.ofNat (-n).toUInt64.toNat else Int.ofNat n.toUInt64.toNat

def intAt (name : String) (args : Vs) (k : Nat) (d : Option Int := none) :
    Except String Int := do
  if let some v := d then
    if arg args k == .nil then return v
  return truncInt (← numberAt name args k)

def relative (n : Nat) (i : Int) := if i < 0 then (n : Int) + i + 1 else i

def subst (showNum : Float → String) (full : String) (vs : Vs) (out : String) :
    List Char → Except String String
  | [] => .ok out
  | '%' :: c :: r => do
    if c == '0' then return ← subst showNum full vs (out ++ full) r
    if c.isDigit then
      let some v := vs[c.toNat - 49]? | throw "invalid capture index"
      let value := match v with
        | .str x => x
        | .num n => showNum n
        | _ => ""
      return ← subst showNum full vs (out ++ value) r
    subst showNum full vs (out.push c) r
  | ['%'] => .error "invalid use of '%' in replacement string"
  | c :: r => subst showNum full vs (out.push c) r

def gsub (showNum : Float → String) (s pat repl : String) (limit : Nat) : Result := do
  let a := s.toList.toArray
  let hits ← scan a pat 0 limit false false
  let mut out := ""
  let mut last := 0
  let template := repl.toList
  for (i,j,vs) in hits do
    out := out ++ slice a last i
    out ← subst showNum (slice a i j) vs out template
    last := j
  return [.str (out ++ slice a last a.size), .nat hits.length]

def fill (n : Nat) (c : Char) := String.ofList (List.replicate n c)

def quote (s : String) : String := Id.run do
  let a := s.toList.toArray
  let mut out := "\""
  for i in [:a.size] do
    let c := a[i]!
    if c == '"' || c == '\\' || c == '\n' then out := (out.push '\\').push c
    else if cls 'c' c then
      let digits := toString c.toNat
      let pad := if (a[i+1]?.getD ' ').isDigit then fill (3-digits.length) '0' else ""
      out := out.push '\\' ++ pad ++ digits
    else out := out.push c
  return out.push '"'

structure FormatSpec where
  raw : String
  conv : Char
  width : Nat
  prec : Option Nat
  left : Bool

def parseSpec (xs : List Char) : Except String (FormatSpec × List Char) := do
  let flags := xs.takeWhile fun c => ['-', '+', ' ', '#', '0'].contains c
  let r := xs.drop flags.length
  let w := r.takeWhile Char.isDigit
  let r := r.drop w.length
  let dot := r.head? == some '.'
  let p := if dot then (r.drop 1).takeWhile Char.isDigit else []
  let c :: rest := (if dot then r.drop (p.length+1) else r)
    | throw "invalid option '%' to 'format'"
  let raw := String.ofList ('%' :: flags ++ w ++ (if dot then '.' :: p else []) ++ [c])
  if w.length > 2 || p.length > 2 || !"diouxXeEfFgGaAscqp%".toList.contains c then
    throw ("invalid option '" ++ raw ++ "' to 'format'")
  let width := (String.ofList w).toNat?.getD 0
  let prec := if dot then some ((String.ofList p).toNat?.getD 0) else none
  return (⟨raw, c, width, prec, flags.contains '-'⟩, rest)

def pad (f : FormatSpec) (s : String) : String :=
  let gap := fill (f.width - s.length) ' '
  if f.left then s ++ gap else gap ++ s

-- VM values have no host addresses. Use a tagged identity for object display.
def objectId : V → Option Nat
  | .tbl i => some (8*i + 1)
  | .func i => some (8*i + 2)
  | .cdata i => some (8*i + 3)
  | .thread i => some (8*i + 4)
  | .builtin name => some (8*(hash name).toNat + 5)
  | .str s => some (8*(hash s).toNat + 6)
  | _ => none

def pointer (v : V) : String :=
  match objectId v with
  | none => "NULL"
  | some n => "0x" ++ String.ofList (Nat.toDigits 16 n)

def asText (showNum : Float → String) : V → String
  | .str s => s
  | .num n => showNum n
  | .nil => "nil"
  | .bool b => toString b
  | .int64 n u => toString n ++ (if u then "ULL" else "LL")
  | .builtin n => "function: builtin#" ++ n
  | v => v.ty ++ ": " ++ pointer v

def fmtLoop (showNum : Float → String) (formatNum : String → V → String) (args : Vs) :
    Nat → List Char → Nat → String → Except String String
  | 0, _, _, _ => .error "invalid format"
  | fuel+1, xs, k, out => do
    let name := "string.format"
    match xs with
    | [] => return out
    | '%' :: tail =>
      let (f, r) ← parseSpec tail
      if f.conv == '%' then
        return ← fmtLoop showNum formatNum args fuel r k (out.push '%')
      let some v := args[k]? | throw (badArg name k "value expected")
      let piece ← match f.conv with
        | 's' => do
          let s := asText showNum v
          let t := match f.prec with
            | none => s
            | some p => (s.take p).toString
          pure (pad f t)
        | 'q' => do pure (quote (← stringAt showNum name args k))
        | 'c' => do
          let n ← intAt name args k
          pure (pad f (String.singleton (Char.ofNat (n % 256).toNat)))
        | 'p' => pure (pad f (pointer v))
        | _ => do
          if let .int64 .. := v then pure (formatNum f.raw v)
          else pure (formatNum f.raw (.num (← numberAt name args k)))
      fmtLoop showNum formatNum args fuel r (k+1) (out ++ piece)
    | c :: tail => fmtLoop showNum formatNum args fuel tail k (out.push c)

def lib (showNum : Float → String) (formatNum : String → V → String)
    (name : String) (args : Vs) : Result := do
  if name == "string.char" then
    let mut out := ""
    for k in [:args.length] do
      let n ← intAt name args k
      if n < 0 || n > 255 then throw (badArg name k "invalid value")
      out := out.push (Char.ofNat n.toNat)
    return [.str out]
  let str := stringAt showNum name args
  let s ← str 0
  let n := s.length
  match name with
  | "string.len" => return [.nat n]
  | "string.lower" => return [.str (String.ofList (s.toList.map Char.toLower))]
  | "string.upper" => return [.str (String.ofList (s.toList.map Char.toUpper))]
  | "string.reverse" => return [.str (String.ofList s.toList.reverse)]
  | "string.byte" | "string.sub" =>
    let byte := name == "string.byte"
    let i ← intAt name args 1 (if byte then some 1 else none)
    let j ← intAt name args 2 (some (if byte then i else -1))
    let start := (relative n i - 1).toNat
    let stop := min (relative n j).toNat n
    let xs := (s.toList.drop start).take (stop - start)
    if byte then return xs.map fun c => V.nat c.toNat
    return [.str (String.ofList xs)]
  | "string.rep" =>
    let count := (← intAt name args 1).toNat
    let sep ← if arg args 2 == .nil then pure "" else str 2
    let len := n * count + sep.length * (count - 1)
    if len == 0 then return [.str ""]
    if len > 2147483392 then throw "string length overflow"
    let mut out := s
    for _ in [1:count] do out := out ++ sep ++ s
    return [.str out]
  | "string.find" | "string.match" =>
    let pat ← str 1
    let init := (relative n (← intAt name args 2 (some 1)) - 1).toNat
    let find := name == "string.find"
    let plain := find && ((arg args 3).truth ||
      !(pat.toList.any fun c => "^$*+?.([%-".toList.contains c))
    let hits ← scan s.toList.toArray pat init 1 plain find
    let (i,j,vs) :: _ := hits | return [.nil]
    if find then return .nat (i+1) :: .nat j :: vs
    return vs
  | "string.gsub" =>
    let pat ← str 1
    let repl ← str 2
    let limit ← intAt name args 3 (some (n+1))
    gsub showNum s pat repl limit.toNat
  | "string.format" =>
    let out ← fmtLoop showNum formatNum args (n+1) s.toList 1 ""
    return [.str out]
  | _ => throw ("unsupported string function: " ++ name)

end LJ.Strings
