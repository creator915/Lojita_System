import Md.SelectorModel
import Md.SelectorLex
import LojitaCtx.CharClass
import Std.Data.HashSet
namespace Md.SelectorRegex
open Md.SelectorLex Md.SelectorModel

/-- A small pure recognizer: propagate the set of reachable input offsets.
    Repetition only revisits an offset when its repetition count is bounded. -/
inductive RE where
  | eps
  | one (ok : Char → Bool)
  | boundary (ok : Array Char → Nat → Bool)
  | cat (a b : RE)
  | alt (a b : RE)
  | repeat (a : RE) (least : Nat) (extra : Option Nat)

def times (f : List Nat → List Nat) : Nat → List Nat → List Nat
  | 0, xs => xs
  | n+1, xs =>
    if xs.isEmpty then [] else
    let ys := f xs
    if ys == xs then ys else times f n ys

def mark (xs : List Nat) (seen : Std.HashSet Nat := {}) : Std.HashSet Nat :=
  xs.foldl (fun h i => h.insert i) seen

def union (xs ys : List Nat) : List Nat :=
  let seen := mark xs
  (ys.filter (fun x => !seen.contains x)) ++ xs

def spread (f : List Nat → List Nat) : Nat → Std.HashSet Nat → List Nat → List Nat → List Nat
  | 0, _, seen, _ => seen
  | n+1, bits, seen, front =>
    let more := (f front).filter (fun x => !bits.contains x)
    if more.isEmpty then seen else spread f n (mark more bits) (more ++ seen) more

def reach (s : Array Char) : RE → List Nat → List Nat
  | .eps, xs => xs
  | .one ok, xs => xs.filterMap fun i =>
    if s[i]?.any ok then some (i+1) else none
  | .boundary ok, xs => xs.filter (ok s)
  | .cat a b, xs => reach s b (reach s a xs)
  | .alt a b, xs => union (reach s a xs) (reach s b xs)
  | .repeat a least extra, xs =>
    let first := times (reach s a) least xs
    spread (reach s a) (min (s.size+1) (extra.getD (s.size+1))) (mark first) first first

def accepts (r : RE) (s : String) : Bool :=
  let a := s.toList.toArray
  !(reach a r (List.range (a.size+1))).isEmpty

structure Mode where
  foldCase : Bool := false
  multi : Bool := false
  dotNL : Bool := false
  deriving Inhabited

def err (reason src : String) : String :=
  let q := String.singleton (Char.ofNat 96)
  "error parsing regexp: " ++ reason ++ ": " ++ q ++ src ++ q

def litEq (m : Mode) (c x : Char) : Bool :=
  c == x || (m.foldCase && foldRune c == foldRune x)

def word (c : Char) : Bool := c.isAlphanum || c == '_'
def perlSpace (c : Char) : Bool := [' ','\t','\n','\r',Char.ofNat 12].contains c
def perl? (c : Char) : Option (Char → Bool) :=
  match c with
  | 's' => some perlSpace | 'S' => some fun x => !perlSpace x
  | 'w' => some word | 'W' => some fun x => !word x
  | 'd' => some Char.isDigit | 'D' => some fun x => !x.isDigit
  | _ => none

def posixClass (name : String) : Option (Char → Bool) :=
  match name with
  | "alnum" => some Char.isAlphanum | "alpha" => some Char.isAlpha
  | "ascii" => some (fun x => x.toNat < 128)
  | "blank" => some (fun x => x == ' ' || x == '\t')
  | "cntrl" => some (fun x => x.toNat < 32 || x.toNat == 127)
  | "digit" => some Char.isDigit
  | "graph" => some (fun x => x.toNat >= 33 && x.toNat <= 126)
  | "lower" => some Char.isLower
  | "print" => some (fun x => x.toNat >= 32 && x.toNat <= 126)
  | "punct" => some (fun x => x.toNat >= 33 && x.toNat <= 126 && !x.isAlphanum)
  | "space" => some (fun x => perlSpace x || x.toNat == 11)
  | "upper" => some Char.isUpper | "word" => some word
  | "xdigit" => some (fun x => (hex x).isSome)
  | _ => none

def escChar (tail : Chars) : Except String (Char × Chars) := do
  let c :: xs := tail | throw (err "trailing backslash at end of expression" "")
  match c with
  | 'n' => return ('\n',xs)
  | 'r' => return ('\r',xs)
  | 't' => return ('\t',xs)
  | 'f' => return (Char.ofNat 12,xs)
  | 'a' => return (Char.ofNat 7,xs)
  | 'v' => return (Char.ofNat 11,xs)
  | 'x' =>
    match xs with
    | '{'::rest =>
      let (ds,r) := rest.span (fun a => (hex a).isSome)
      let value := ds.foldl (fun v h => v*16+(hex h).getD 0) 0
      if !ds.isEmpty && value <= 0x10ffff && r.head? == some '}' then
        return (Char.ofNat value,r.drop 1)
    | a::b::rest =>
      if let some u := hex a then
        if let some v := hex b then return (Char.ofNat (16*u+v),rest)
    | _ => pure ()
  | _ =>
    if c >= '0' && c <= '7' then
      let ds := (xs.take 2).takeWhile (fun a => a >= '0' && a <= '7')
      if c == '0' || !ds.isEmpty then
        let v := (c::ds).foldl (fun n d => n*8+(d.toNat-48)) 0
        return (Char.ofNat v,xs.drop ds.length)
    if !c.isAlphanum && c.toNat < 128 then return (c,xs)
  throw (err "invalid escape sequence" ("\\" ++ String.singleton c))

def between (n a b : Nat) : Bool := a <= n && n <= b

def block (lo hi : Nat) : Char → Bool := fun c => between c.toNat lo hi

def decimalDigit (c : Char) : Bool :=
  let n := c.toNat
  if n < 128 then c.isDigit else
  between n 0x1d7ce 0x1d7ff || [0x660,0x6f0,0x7c0,0x966,0x9e6,0xa66,0xae6,0xb66,0xbe6,0xc66,
    0xce6,0xd66,0xde6,0xe50,0xed0,0xf20,0x1040,0x1090,0x17e0,0x1810,0x1946,0x19d0,0x1a80,
    0x1a90,0x1b50,0x1bb0,0x1c40,0x1c50,0xa620,0xa8d0,0xa900,0xa9d0,0xa9f0,0xaa50,0xabf0,
    0xff10,0x104a0,0x10d30,0x11066,0x110f0,0x11136,0x111d0,0x112f0,0x11450,0x114d0,
    0x11650,0x116c0,0x11730,0x118e0,0x11950,0x11c50,0x11d50,0x11da0,0x11f50,0x16a60,
    0x16ac0,0x16b50,0x1e140,0x1e2f0,0x1e4f0,0x1e950,0x1fbf0].any (fun lo => between n lo (lo+9))

def sep (c : Char) : Bool := c == ' ' || (c.toNat >= 160 && wsUnicode c)
def currency (c : Char) : Bool :=
  c == '$' || block 0xa2 0xa5 c || block 0x20a0 0x20c0 c ||
  [0x58f,0x60b,0x9f2,0x9f3,0xaf1,0xbf9,0xe3f,0x17db,0xa838,0xff04,0xffe0,0xffe1,0xffe5,0xffe6].contains c.toNat

def property? (key : String) : Option (Char → Bool) :=
  let alpha := LojitaCtx.CharClass.alpha
  let lower := fun c => mapRune true c != c
  let upper := fun c => mapRune false c != c
  let latin := fun c => alpha c && (block 0 0x24f c || block 0x1e00 0x1eff c || block 0xff21 0xff5a c)
  let greek := fun c => block 0x370 0x3ff c || block 0x1f00 0x1fff c
  let cyrillic := fun c => block 0x400 0x52f c || block 0xa640 0xa69f c
  let han := fun c => block 0x3400 0x4dbf c || block 0x4e00 0x9fff c || block 0xf900 0xfaff c || block 0x20000 0x323af c
  let mark := fun c => block 0x300 0x36f c || block 0x1ab0 0x1aff c ||
    block 0x1dc0 0x1dff c || block 0x20d0 0x20ff c || block 0xfe00 0xfe0f c || block 0xfe20 0xfe2f c
  let otherNum := fun c => [178,179,185].contains c.toNat || block 188 190 c || block 0x2150 0x215f c || block 0x2460 0x249b c
  let punct := fun c => "!\"#%&'()*,-./:;?@[\\]_{}".toList.contains c ||
    block 0x2010 0x2027 c || block 0x2030 0x2043 c || [161,167,171,182,183,187,191].contains c.toNat
  match key with
  | "Any" => some fun _ => true
  | "L" => some alpha | "Lu" => some upper | "Ll" => some lower
  | "Lo" => some fun c => alpha c && !upper c && !lower c && !(block 0x2b0 0x2ff c)
  | "Lm" => some fun c => alpha c && block 0x2b0 0x2ff c
  | "Lt" => some fun c => [0x1c5,0x1c8,0x1cb,0x1f2].contains c.toNat || block 0x1f88 0x1f8f c
  | "Nd" => some decimalDigit | "No" => some otherNum | "Nl" => some (block 0x2160 0x2182)
  | "N" => some fun c => decimalDigit c || otherNum c || block 0x2160 0x2182 c
  | "Z" => some sep | "Zs" => some fun c => sep c && !(block 0x2028 0x2029 c)
  | "Zl" => some (·.toNat == 0x2028) | "Zp" => some (·.toNat == 0x2029)
  | "C" => some fun c => !LojitaCtx.CharClass.printable c && !sep c
  | "Cc" => some fun c => c.toNat < 32 || block 127 159 c
  | "Cs" => some fun _ => false
  | "Cf" => some fun c => block 0x200b 0x200f c || block 0x202a 0x202e c || [0xad,0x600,0xfeff].contains c.toNat
  | "Co" => some fun c => block 0xe000 0xf8ff c || block 0xf0000 0xffffd c || block 0x100000 0x10fffd c
  | "M" | "Mn" => some mark | "Me" => some (block 0x20dd 0x20e0)
  | "Mc" => some fun c => [0x903,0x93b,0x93e,0x93f,0x940].contains c.toNat
  | "P" => some punct
  | "Pc" => some fun c => c == '_' || block 0x203f 0x2040 c
  | "Pd" => some fun c => c == '-' || block 0x2010 0x2015 c
  | "Ps" => some fun c => "([{".toList.contains c || block 0x3008 0x3010 c && c.toNat%2 == 0
  | "Pe" => some fun c => ")]}".toList.contains c || block 0x3009 0x3011 c && c.toNat%2 == 1
  | "Pi" => some fun c => [171,0x2018,0x201b,0x201c,0x201f,0x2039].contains c.toNat
  | "Pf" => some fun c => [187,0x2019,0x201d,0x203a].contains c.toNat
  | "Po" => some fun c => "!\"#%&'*,./:;?@\\".toList.contains c || block 0x2020 0x2027 c
  | "Sc" => some currency | "Sm" => some fun c => "+<=>|~".toList.contains c || block 0x2200 0x22ff c
  | "Sk" => some fun c => c.toNat == 94 || c.toNat == 96 || block 0x2c2 0x2cf c
  | "So" => some fun c => block 0x2600 0x27bf c || block 0x1f000 0x1faff c || [169,174,176].contains c.toNat
  | "S" => some fun c => currency c || "+<=>^|~".toList.contains c || c.toNat == 96 || block 0x2190 0x2bff c || block 0x1f000 0x1faff c || [169,174,176].contains c.toNat
  | "Latin" => some latin | "Greek" => some greek | "Cyrillic" => some cyrillic | "Han" => some han
  | "Hangul" => some fun c => block 0x1100 0x11ff c || block 0x3130 0x318f c || block 0xac00 0xd7a3 c
  | "Hiragana" => some (block 0x3041 0x3096)
  | "Katakana" => some fun c => block 0x30a1 0x30fa c || block 0x31f0 0x31ff c
  | "Thai" => some (block 0xe01 0xe5b) | "Tibetan" => some (block 0xf00 0xfff)
  | "Armenian" => some (block 0x531 0x58f) | "Arabic" => some (block 0x600 0x6ff)
  | "Hebrew" => some (block 0x591 0x5f4) | "Bengali" => some (block 0x980 0x9ff)
  | "Devanagari" => some (block 0x901 0x97f) | "Georgian" => some (block 0x10a0 0x10ff)
  | "Common" => some fun c => !alpha c && !mark c && !greek c && !cyrillic c && !han c
  | "Inherited" => some mark
  | _ => none

def unicodeItem (m : Mode) (p : Char) (xs : Chars) : Except String ((Char → Bool) × Chars) := do
  let (key,r,valid) := match xs with
    | '{'::ds => let (name,r) := ds.span (· != '}'); (name,r.drop 1,r.head? == some '}')
    | d::r => ([d],r,true)
    | [] => ([],[],false)
  let caret := key.head? == some '^'
  let some f := if valid then property? (String.ofList (if caret then key.drop 1 else key)) else none |
    throw (err "invalid character class range" (String.ofList ('\\'::p::xs.take (xs.length-r.length))))
  return (fun c => ((p == 'P') != caret) != (f c || (m.foldCase && (f (mapRune true c) || f (mapRune false c)))),r)

structure CItem where
  test : Char → Bool
  exact : Option Char

def cItem (m : Mode) (xs : Chars) : Except String (CItem × Chars) := do
  match xs with
  | '['::':'::rest =>
    let (chars,after) := rest.span (· != ':')
    match after with
    | ':'::']'::tail =>
      let neg := chars.head? == some '^'
      let name := String.ofList (if neg then chars.drop 1 else chars)
      let some f := posixClass name | throw (err "invalid character class range" ("[:" ++ String.ofList chars ++ ":]"))
      return (⟨fun x => neg != (f x || (m.foldCase && (f x.toUpper || f x.toLower))), none⟩,tail)
    | _ => return (⟨litEq m '[', some '['⟩, ':'::rest)
  | '\\'::c::rest =>
    if c == 'P' || c == 'p' then
      let (f,r) ← unicodeItem m c rest
      return (⟨f,none⟩,r)
    if let some f := perl? c then return (⟨f,none⟩,rest)
    let (x,r) ← escChar (c::rest)
    return (⟨litEq m x,some x⟩,r)
  | c::rest => return (⟨litEq m c,some c⟩,rest)
  | [] => throw (err "missing closing ]" "[")

def classScan (m : Mode) (src : String) : Nat → Bool → (Char → Bool) → Chars → Except String ((Char → Bool) × Chars)
  | 0, _, _, _ | _+1, _, _, [] => .error (err "missing closing ]" src)
  | k+1, first, ok, xs => do
    if xs.head? == some ']' && !first then return (ok,xs.drop 1)
    let (a,rest) ← cItem m xs
    if let some lo := a.exact then
      if rest.head? == some '-' && rest[1]? != some ']' && rest[1]?.isSome then
        let (b,tail) ← cItem m (rest.drop 1)
        let some hi := b.exact | throw (err "invalid escape sequence" (String.ofList ((rest.drop 1).take 2)))
        if hi < lo then throw (err "invalid character class range" (String.ofList (xs.take (xs.length-tail.length))))
        let within := fun c => c >= lo && c <= hi
        return ← classScan m src k false (fun c => ok c || within c || (m.foldCase && (within (mapRune true c) || within (foldRune c)))) tail
    classScan m src k false (fun c => ok c || a.test c) rest

def classRE (m : Mode) (xs : Chars) : Except String (RE × Chars) := do
  let neg := xs.head? == some '^'
  let (ok,r) ← classScan m ("[" ++ String.ofList xs) (xs.length+1) true (fun _ => false) (if neg then xs.drop 1 else xs)
  return (.one (fun c => ok c != neg),r)

def quant? (xs : Chars) : Option (Nat × Option Nat × Chars) :=
  match xs with
  | '*'::r => some (0,none,r)
  | '+'::r => some (1,none,r)
  | '?'::r => some (0,some 1,r)
  | '{'::ds =>
    let (digits,t) := ds.span Char.isDigit
    let v := (String.ofList digits).toNat?.getD 0
    if digits.isEmpty || (digits.head? == some '0' && digits.length > 1) then none else
    match t with
    | '}'::r => some (v,some v,r)
    | ','::t =>
      let (digits,z) := t.span Char.isDigit
      if z.head? == some '}' && !(digits.head? == some '0' && digits.length > 1) then
        some (v,(String.ofList digits).toNat?,z.drop 1) else none
    | _ => none
  | _ => none

def withQuant (a : RE) (xs : Chars) : Except String (RE × Chars) := do
  let some (n,v,rest) := quant? xs | return (a,xs)
  if n > 1000 || v.any (fun k => k < n || k > 1000) then
    throw (err "invalid repeat count" (String.ofList (xs.take (xs.length-rest.length))))
  let rest := if rest.head? == some '?' then rest.drop 1 else rest
  if let some (_,_,r) := quant? rest then
    throw (err "invalid nested repetition operator" (String.ofList (xs.take (xs.length-r.length))))
  return (.repeat a n (v.map (· - n)), rest)

def flags (m : Mode) (off : Bool) : Chars → Mode × Chars
  | '-'::r => flags m true r
  | 'i'::r => flags {m with foldCase := !off} off r
  | 's'::r => flags {m with dotNL := !off} off r
  | 'm'::r => flags {m with multi := !off} off r
  | 'U'::r => flags m off r
  | xs => (m,xs)

def quoted : Chars → Chars × Chars
  | [] => ([],[])
  | '\\'::'E'::r => ([],r)
  | c::r => let (t,z) := quoted r; (c::t,z)

abbrev SubParser := Mode → Chars → Except String (RE × Chars)

def grouped (sub : SubParser) (m : Mode) (r : Chars) : Except String (RE × Chars) := do
  let (exp,tail) ← sub m r
  if tail.head? != some ')' then throw (err "missing closing )" ("(" ++ String.ofList r))
  return (exp,tail.drop 1)

def atom (sub : SubParser) (m : Mode) (xs : Chars) : Except String (RE × Mode × Chars) := do
  if let some (_,_,r) := quant? xs then
    throw (err "missing argument to repetition operator" (String.ofList (xs.take (xs.length-r.length))))
  match xs with
  | '(' :: '?' :: r =>
    let (newM,z) := flags m false r
    if z.head? == some ':' then
      let (e,t) ← grouped sub newM (z.drop 1)
      return (e,m,t)
    if z.head? == some ')' && z.length != r.length then return (.eps,newM,z.drop 1)
    let named := if r.head? == some '<' then some 1 else if r.take 2 == ['P','<'] then some 2 else none
    if let some off := named then
      let (ds,t) := (r.drop off).span word
      if t.head? == some '>' && !ds.isEmpty then
        let (e,z) ← grouped sub m (t.drop 1)
        return (e,m,z)
      throw (err "invalid named capture" ("(?" ++ String.ofList r))
    throw (err "invalid or unsupported Perl syntax" ("(?" ++ String.ofList (r.take (r.length-z.length+1))))
  | '('::r => let (e,t) ← grouped sub m r; return (e,m,t)
  | '['::r => let (e,t) ← classRE m r; return (e,m,t)
  | '.'::r => return (.one (fun c => m.dotNL || c != '\n'),m,r)
  | '^'::r => return (.boundary (fun s i => i == 0 || (m.multi && s[i-1]? == some '\n')),m,r)
  | '$'::r => return (.boundary (fun s i => i == s.size || (m.multi && s[i]? == some '\n')),m,r)
  | '\\'::r =>
    match r with
    | 'A'::t => return (.boundary (fun _ i => i == 0),m,t)
    | 'z'::t => return (.boundary (fun s i => i == s.size),m,t)
    | 'Q'::t =>
      let (cs,t) := quoted t
      return (cs.foldl (fun e c => .cat e (.one (litEq m c))) .eps,m,t)
    | c::t =>
      if c == 'P' || c == 'p' then
        let (f,r) ← unicodeItem m c t
        return (.one f,m,r)
      if c == 'b' || c == 'B' then
        return (.boundary (fun s i => ((i != 0 && s[i-1]?.any word) != s[i]?.any word) == (c == 'b')),m,t)
      if let some ok := perl? c then return (.one ok,m,t)
    | _ => pure ()
    let (x,t) ← escChar r
    return (.one (litEq m x),m,t)
  | x::r => return (.one (litEq m x),m,r)
  | [] => return (.eps,m,[])

def seqScan (sub : SubParser) : Nat → Mode → Option RE → RE → Chars → Except String (RE × Chars)
  | 0, _, _, _, _ => .error "EOF in regular expression"
  | k+1, m, alt, acc, xs => do
    let finish := fun u => match alt with | some e => RE.alt e u | none => u
    match xs with
    | [] | ')'::_ => return (finish acc,xs)
    | '|'::r => seqScan sub k m (some (finish acc)) .eps r
    | _ =>
      let (e,m,r) ← atom sub m xs
      let (e,r) ← withQuant e r
      seqScan sub k m alt (.cat acc e) r

def parseAux : Nat → SubParser
  | 0 => fun _ _ => .error "EOF in regular expression"
  | k+1 => fun m xs => seqScan (parseAux k) (xs.length+1) m none .eps xs

def compile (s : String) : Except String (String → Bool) := do
  let (e,t) ← parseAux (s.length+1) {} s.toList
  if !t.isEmpty then throw (err "unexpected )" s)
  return accepts e

end Md.SelectorRegex
