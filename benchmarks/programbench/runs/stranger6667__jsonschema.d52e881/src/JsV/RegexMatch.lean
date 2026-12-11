import JsV.RegexSyntax
import JsV.Unicode
import Std.Data.HashSet.Basic
import Std.Data.HashMap.Basic
namespace JsV.RegexMatch

open JsV.RegexSyntax

def between (n a b : Nat) : Bool := a ≤ n && n ≤ b

def space (n : Nat) : Bool :=
  between n 9 13 || between n 0x2000 0x200a ||
    [32,160,0x1680,0x2028,0x2029,0x202f,0x205f,0x3000,0xfeff].contains n

def decimalStarts : List Nat :=
  [0x30,0x660,0x6f0,0x7c0,0x966,0x9e6,0xa66,0xae6,0xb66,0xbe6,0xc66,0xce6,0xd66,
   0xde6,0xe50,0xed0,0xf20,0x1040,0x1090,0x17e0,0x1810,0x1946,0x19d0,0x1a80,0x1a90,
   0x1b50,0x1bb0,0x1c40,0x1c50,0xa620,0xa8d0,0xa900,0xa9d0,0xa9f0,0xaa50,0xabf0,
   0xff10,0x104a0,0x10d30,0x11066,0x110f0,0x11136,0x111d0,0x112f0,0x11450,0x114d0,
   0x11650,0x116c0,0x11730,0x118e0,0x11950,0x11c50,0x11d50,0x11da0,0x11f50,0x16a60,
   0x16ac0,0x16b50,0x1d7ce,0x1d7d8,0x1d7e2,0x1d7ec,0x1d7f6,0x1e140,0x1e2f0,0x1e4f0,
   0x1e950,0x1fbf0]

def edgeWord (c : Char) : Bool :=
  let cat := JsV.Unicode.category c
  word c || cat.startsWith "L" || cat.startsWith "M" || cat == "Nd" || cat == "Pc" || [0x200c,0x200d].contains c.toNat

def asciiTest (c : Char) (name : String) : Bool :=
  let n := c.toNat
  match name with
  | "alnum" => dec c || letter c
  | "alpha" => letter c
  | "ascii" => n ≤ 127
  | "blank" => n == 9 || n == 32
  | "cntrl" => n ≤ 31 || n == 127
  | "digit" => dec c
  | "graph" => between n 33 126
  | "lower" => between n 97 122
  | "print" => between n 32 126
  | "punct" => between n 33 126 && !letter c && !dec c
  | "space" => n == 32 || between n 9 13
  | "upper" => between n 65 90
  | "word" => word c
  | _ => hex c

def pictographic (n : Nat) : Bool :=
  between n 0x1f300 0x1faff || between n 0x1f170 0x1f251 ||
  between n 0x2600 0x27bf || between n 0x2194 0x2199 || between n 0x231a 0x231b ||
  [0xa9,0xae,0x203c,0x2049,0x2122,0x2139,0x23f0,0x23f3,0x2b50,0x2b55,0x3030,0x3297,0x3299].contains n

def categoryTest (unicode : Bool) (c : Char) : Category → Bool
  | .digit => dec c || unicode && JsV.Unicode.category c == "Nd"
  | .wordChar => if unicode then edgeWord c else word c
  | .space => if unicode then (space c.toNat && c.toNat != 0xfeff) || c.toNat == 0x85 else [32,9,10,13,11,12,160,65279,8195,8233].contains c.toNat
  | .property name =>
    let n := c.toNat
    match name with
    | "Alphabetic" | "XID_Start" | "ID_Start" => (JsV.Unicode.category c).startsWith "L"
    | "XID_Continue" | "ID_Continue" => edgeWord c
    | "Uppercase" => JsV.Unicode.category c == "Lu"
    | "Lowercase" => JsV.Unicode.category c == "Ll"
    | "Emoji" => dec c || c == '#' || c == '*' || pictographic n
    | "Emoji_Presentation" => pictographic n && n ≥ 0x231a
    | "Extended_Pictographic" => pictographic n && !between n 0x1f1e6 0x1f1ff
    | "Any" => true
    | "ASCII" => n < 128
    | "ASCII_Hex_Digit" | "AHex" => hex c
    | "White_Space" | "space" => (space n && n != 0xfeff) || n == 0x85
    | "Join_Control" => n == 0x200c || n == 0x200d
    | "Noncharacter_Code_Point" => between n 0xfdd0 0xfdef || 0xfffe ≤ n % 0x10000
    | "Regional_Indicator" => between n 0x1f1e6 0x1f1ff
    | "Decimal_Number" | "Nd" | "digit" | "gc=Nd" | "gc=Decimal_Number"
    | "General_Category=Nd" | "General_Category=Decimal_Number" =>
      decimalStarts.any fun a => between n a (a+9)
    | _ => if name.startsWith "posix:" then asciiTest c (name.drop 6).toString else JsV.Unicode.test name c

def pieceTest (unicode : Bool) (c : Char) : Piece → Bool
  | .span a b => between c.toNat a b
  | .cat k pos => categoryTest unicode c k == pos
  | .neg p => !(pieceTest unicode c p)
  | .set op l r =>
    let a := pieceTest unicode c l
    let b := pieceTest unicode c r
    if op == '&' then a && b else if op == '-' then a && !b else if op == '~' then a != b else a || b

-- Simple letter pairs used by Unicode case-insensitive character classes.
def otherCase (c : Char) : Char :=
  let n := c.toNat
  if between n 0xc0 0xd6 || between n 0xd8 0xde || between n 0x391 0x3ab || between n 0x410 0x42f then Char.ofNat (n+32)
  else if between n 0xe0 0xf6 || between n 0xf8 0xfe || between n 0x3b1 0x3cb || between n 0x430 0x44f then Char.ofNat (n-32)
  else if between n 0x100 0x12f || between n 0x132 0x137 || between n 0x14a 0x177 then Char.ofNat (n ^^^ 1)
  else if n == 0x1e9e then 'ß' else if n == 0xdf then 'ẞ' else if n == 0x401 then 'ё' else if n == 0x451 then 'Ё'
  else if c.isUpper then c.toLower else c.toUpper

structure Cursor where
  p : Nat
  caps : List (Nat × (Nat × Nat)) := []
  deriving Inhabited, BEq, Hashable

abbrev Seen := Std.HashSet Cursor

-- Keep the leftmost occurrence when coalescing identical machine states.
def collect (xs : List Cursor) (seen : Seen) (acc : List Cursor) : Seen × List Cursor :=
  xs.foldl (fun (s,ys) x => if s.contains x then (s,ys) else (s.insert x,x::ys)) (seen,acc)
def unique (xs : List Cursor) : List Cursor := ((collect xs {} []).2).reverse

def consume (subj : Array Char) (back : Bool) (accept : Char → Bool) (s : Cursor) :
    Option Cursor := do
  if back && s.p == 0 then none else
    let c ← subj[if back then s.p-1 else s.p]?
    if accept c then some {s with p := if back then s.p-1 else s.p+1} else none

def assertion (multi : Bool) (subj : Array Char) (s : Cursor) : Assertion → Bool
  | .absoluteStart => s.p == 0
  | .absoluteEnd => s.p == subj.size
  | .beginText => s.p == 0 || (multi && subj[s.p-1]? == some '\n')
  | .endText => s.p == subj.size || (multi && subj[s.p]? == some '\n')
  | .wordEdge pos =>
    let left := s.p != 0 && subj[s.p-1]?.any edgeWord
    let right := subj[s.p]?.any edgeWord
    (left != right) == pos

def spanEqual (foldCase : Bool) (s : Array Char) (i j : Nat) : Nat → Bool
  | 0 => true
  | n+1 => (s[i+n]? == s[j+n]? || foldCase && s[i+n]?.map otherCase == s[j+n]?) && spanEqual foldCase s i j n

def backref (foldCase : Bool) (subj : Array Char) (n : Nat) (back : Bool) (s : Cursor) : Option Cursor :=
  match s.caps.lookup n with
  | none => none
  | some (a,b) =>
    let len := b-a
    let i := if back then s.p-len else s.p
    if (if back then len ≤ s.p else s.p+len ≤ subj.size) && spanEqual foldCase subj i a len then
      some {s with p := if back then i else s.p+len}
    else none

def groupIds : Rx → List Nat
  | .group n a => n :: groupIds a
  | .atomic a | .mods _ a | .look _ _ a | .rep a _ _ _ => groupIds a
  | .seq a b | .alt a b => groupIds a ++ groupIds b
  | _ => []

def clears (ids : List Nat) (s : Cursor) : Cursor :=
  {s with caps := s.caps.filter fun p => !(ids.contains p.1)}

-- A strictly consuming iteration cannot occur more times than there are
-- characters, even when the written repeat bound is much larger.
def mustMove : Rx → Bool
  | .cls .. | .dot => true
  | .atomic a | .mods _ a | .group _ a => mustMove a
  | .seq a b => mustMove a || mustMove b
  | .alt a b => mustMove a && mustMove b
  | .rep a n _ _ => n != 0 && mustMove a
  | _ => false

def required (step : List Cursor → List Cursor) : Nat → List Cursor → List Cursor
  | 0, xs => xs
  | n+1, xs =>
    if xs.isEmpty then [] else
      let ys := step xs
      if xs == ys then xs else required step n ys

-- Bounded transitive closure: the first visit has the largest remaining
-- allowance. Do not re-expand states reached by a longer path.
def closure (step : List Cursor → List Cursor) :
    Nat → List Cursor → Seen → List Cursor → List Cursor
  | 0, _, _, acc => acc.reverse
  | n+1, work, seen, acc =>
    if work.isEmpty then acc.reverse else
      let (seen', fresh) := collect (step work) seen []
      closure step n fresh.reverse seen' (fresh ++ acc)

abbrev Memo := Std.HashMap (Nat × Cursor) (List Cursor)

-- Only an atomic positive lookaround with backreferences can observe the
-- priority of successful paths. In that case preserve greedy/lazy order.
def orderedExtra (step : Cursor → List Cursor) (lazyOrder : Bool) :
    Nat → Cursor → Memo → List Cursor × Memo
  | 0, s, m => ([s],m)
  | n+1, s, m =>
    match m[(n+1,s)]? with
    | some xs => (xs,m)
    | none =>
      let (ys,m') := (step s).foldl (fun (acc,memo) t =>
        if t.p == s.p then (acc,memo) else
          let (res,memo') := orderedExtra step lazyOrder n t memo
          (res.reverse ++ acc,memo')) (([] : List Cursor),m)
      let xs := unique (if lazyOrder then s :: ys.reverse else (s :: ys).reverse)
      (xs,m'.insert (n+1,s) xs)

structure Input where
  chars : Array Char
  keep : Bool
  names : List (String × Nat)
  unicode : Bool := false
  foldCase : Bool := false
  multi : Bool := false
  dotAll : Bool := false

def flags (i : Input) (s : String) : Input := Id.run do
  let mut on := true
  let mut inp := i
  for c in s.toList do
    if c == '-' then on := false
    else if c == 'i' then inp := {inp with foldCase := on}
    else if c == 's' then inp := {inp with dotAll := on}
    else if c == 'm' then inp := {inp with multi := on}
  return inp

def run (i : Input) : Rx → Bool → Bool → List Cursor → List Cursor
  | .empty, _, _, xs => xs
  | .atomic a, b, _, xs => xs.filterMap fun x => (run i a b true [x]).head?
  | .mods ms a, b, ord, xs => run (flags i ms) a b ord xs
  | .dot, b, _, xs => xs.filterMap (consume i.chars b (fun c =>
      i.dotAll || c != '\n'))
  | .cls pos pieces, b, _, xs =>
    xs.filterMap (consume i.chars b (fun c => (pieces.any (pieceTest i.unicode c) || i.foldCase && pieces.any (pieceTest i.unicode (otherCase c))) == pos))
  | .check test, _, _, xs => xs.filter fun s => assertion i.multi i.chars s test
  | .refNum n, b, _, xs => unique (xs.filterMap (backref i.foldCase i.chars n b))
  | .refName nm, b, _, xs => unique (xs.filterMap (backref i.foldCase i.chars ((i.names.lookup nm).getD 0) b))
  | .seq a c, b, ord, xs =>
    if b then run i a b ord (run i c b ord xs) else run i c b ord (run i a b ord xs)
  | .alt a c, b, ord, xs =>
    if ord then unique (xs.flatMap fun x => run i a b ord [x] ++ run i c b ord [x])
    else unique (run i a b ord xs ++ run i c b ord xs)
  | .group n a, b, ord, xs =>
    if !i.keep then run i a b ord xs else
      unique (xs.flatMap fun x =>
        (run i a b ord [clears [n] x]).map fun y =>
          { y with caps := (n,(min x.p y.p,max x.p y.p)) :: y.caps })
  | .look behind pos a, _, _, xs =>
    xs.filterMap fun x =>
      match (run i a behind (pos && i.keep) [x]).head? with
      | some y => if pos then some {y with p := x.p} else none
      | none => if pos then none else some x
  | .rep a lo hi lazyOrder, b, ord, xs =>
    let moving := mustMove a
    if xs.isEmpty || (moving && lo > i.chars.size) then [] else
      let ids := if i.keep then groupIds a else []
      let step := fun ys => run i a b ord (if ids.isEmpty then ys else unique (ys.map (clears ids)))
      let limit := min i.chars.size ((hi.map (· - lo)).getD i.chars.size)
      if ord then
        unique (xs.flatMap fun x =>
          let mand := required (fun ys => unique (ys.flatMap fun s => step [s])) lo [x]
          let (out,_) := mand.foldl (fun (acc,m) s =>
            let (res,m') := orderedExtra (fun t => step [t]) lazyOrder limit s m
            (res.reverse ++ acc,m')) (([] : List Cursor),({} : Memo))
          out.reverse)
      else
        let mand := required step lo xs
        let extra := fun ys =>
          if !i.keep || moving then step ys else
            unique (ys.flatMap fun s => (step [s]).filter (fun t => t.p != s.p))
        let (seen,acc) := collect mand {} []
        closure extra limit mand seen acc

def accepts (rx : Parsed) (subject : String) : Bool :=
  let cs := subject.toList.toArray
  let starts := (List.range (cs.size+1)).map (fun n => ({p := n} : Cursor))
  !(run {chars := cs, keep := rx.hasRef, unicode := backtracking rx.root, names := rx.names} rx.root false false starts).isEmpty

end JsV.RegexMatch
