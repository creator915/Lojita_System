import Std
namespace Q.Regex

-- Positions are offsets into an array of characters, including in reverse runs.
structure Flags where
  ic : Bool
  multi : Bool
  dot : Bool
  uni : Bool

abbrev Chars := List Char
abbrev Names := List (String × Nat)
abbrev Span := Nat × Nat

def between (x a b : Nat) : Bool := a <= x && x <= b

def lineEnd (c : Char) : Bool :=
  c == '\n' || c == '\r' || c.toNat == 8232 || c.toNat == 8233

def space (c : Char) : Bool :=
  let n := c.toNat
  between n 9 13 || between n 8192 8202 ||
  [32,160,5760,8232,8233,8239,8287,12288,65279].contains n

def lower (c : Char) : Char :=
  let n := c.toNat
  if between n 192 214 || between n 216 222 || between n 913 929 ||
     between n 931 939 || between n 1040 1071 || between n 65313 65338 then
    Char.ofNat (n+32)
  else if between n 1024 1039 then Char.ofNat (n+80)
  else if n == 376 then 'ÿ'
  else if n == 962 then 'σ'
  else c.toLower

def canon (o : Flags) (c : Char) : Char :=
  if !o.ic then c
  else if o.uni && c == 'K' then 'k'
  else if o.uni && c == 'ſ' then 's'
  else if o.uni && c == 'ẞ' then 'ß'
  else lower c

def word (o : Flags) (c : Char) : Bool :=
  let d := canon o c
  d.isAlphanum || d == '_'

def inRange (o : Flags) (a b c : Char) : Bool :=
  let raw := fun (x : Nat) => between x a.toNat b.toNat
  if raw c.toNat then true
  else if !o.ic then false
  else
    let d := (canon o c).toNat
    raw d || (d >= 32 && raw (d-32) && (canon o (Char.ofNat (d-32))).toNat == d) ||
    (d >= 80 && raw (d-80) && (canon o (Char.ofNat (d-80))).toNat == d) ||
    (o.uni && ((d == 107 && raw 8490) || (d == 115 && raw 383)))

-- Common binary, script and general category escapes.
def propertyTest (key : String) (c : Char) : Bool :=
  let n := c.toNat
  let p := (key.splitOn "=").getLast?.getD ""
  let han := between n 0x3400 0x9fff || between n 0x20000 0x323af
  let greek := between n 0x370 0x3ff || between n 0x1f00 0x1fff
  let latin := c.isAlpha || between n 192 214 || between n 216 246 || between n 248 0x24f
  let cyr := between n 0x400 0x52f
  let digit := c.isDigit || between n 0x660 0x669 || between n 0x6f0 0x6f9 || between n 0xff10 0xff19
  let kana := between n 0x3041 0x3096 || between n 0x30a1 0x30fa
  let alpha := latin || greek || cyr || han || kana || between n 0xac00 0xd7a3 ||
    between n 0x5d0 0x5ea || between n 0x621 0x64a || between n 0x900 0x939
  let emoji := between n 0x1f000 0x1faff || between n 0x2600 0x27bf
  match p with
  | "Any" | "Assigned" => true
  | "ASCII" => n < 128
  | "ASCII_Hex_Digit" => c.isDigit || between c.toLower.toNat 97 102
  | "Letter" | "L" | "Alphabetic" | "ID_Start" => alpha
  | "Lowercase" | "Lowercase_Letter" | "Ll" => (latin || greek || cyr) && lower c == c
  | "Uppercase" | "Uppercase_Letter" | "Lu" => lower c != c
  | "Number" | "N" | "Nd" | "Decimal_Number" => digit
  | "ID_Continue" => alpha || digit || c == '_' || between n 768 879
  | "White_Space" => (space c && n != 65279) || n == 133
  | "Z" | "Separator" | "Zs" | "Space_Separator" => space c && n >= 32 && n != 65279
  | "Mark" | "M" | "Mn" => between n 768 879
  | "Greek" | "Grek" => greek
  | "Latin" | "Latn" => latin
  | "Cyrillic" | "Cyrl" => cyr
  | "Han" | "Hani" | "Ideographic" => han
  | "Hiragana" => between n 0x3040 0x309f
  | "Katakana" => between n 0x30a0 0x30ff
  | "Arabic" => between n 0x600 0x6ff
  | "Emoji" => emoji || c.isDigit || c == '#' || c == '*'
  | "Emoji_Presentation" | "Extended_Pictographic" | "So" => emoji
  | "P" | "Punctuation" => n < 128 && !space c && !c.isAlphanum && n >= 33
  | _ => false

def spanWhile (p : Char → Bool) (cs : Chars) : Chars × Chars :=
  (cs.takeWhile p, cs.dropWhile p)

def decimal (cs : Chars) : Nat :=
  cs.foldl (fun a c => a*10 + (c.toNat-48)) 0

def hexDigit (c : Char) : Bool := c.isDigit || between c.toLower.toNat 97 102

def hexVal (cs : Chars) : Nat :=
  cs.foldl (fun a c => a*16 + if c.isDigit then c.toNat-48 else c.toLower.toNat-87) 0

def hexEscape (x : Char) (cs : Chars) : Char × Chars :=
  let k := if x == 'x' then 2 else 4
  let ds := cs.take k
  if ds.length == k && ds.all hexDigit then (Char.ofNat (hexVal ds), cs.drop k)
  else (x,cs)

abbrev Pred := Char → Bool
inductive Atom where
  | one (c : Char)
  | many (p : Pred)

def Atom.test (o : Flags) : Atom → Pred
  | .one c => fun d => canon o c == canon o d
  | .many f => f

def escape (o : Flags) (cs : Chars) : Atom × Chars :=
  match cs with
  | [] => (.one '\\', [])
  | x::xs =>
    let lit := fun c => (Atom.one c, xs)
    let test := fun (p : Pred) => (Atom.many (fun c => p c == x.isLower), xs)
    match x with
    | 'd' | 'D' => test Char.isDigit
    | 's' | 'S' => test space
    | 'w' | 'W' => test (word o)
    | 't' => lit '\t'
    | 'r' => lit '\r'
    | 'n' => lit '\n'
    | 'v' => lit (Char.ofNat 11)
    | 'f' => lit (Char.ofNat 12)
    | 'b' => lit (Char.ofNat 8)
    | 'c' => match xs with
      | a::as => if a.isAlpha then (.one (Char.ofNat (a.toNat % 32)), as) else lit x
      | [] => lit x
    | 'p' | 'P' =>
      if o.uni then
        match xs with
        | '{'::ys =>
          let (key,tail) := spanWhile (· != '}') ys
          let p := propertyTest (String.ofList key)
          (.many (fun c => p c == (x == 'p')), tail.drop 1)
        | _ => lit x
      else lit x
    | 'u' | 'x' =>
      if x == 'u' && o.uni && xs.head? == some '{' then
        let (ds,tail) := spanWhile hexDigit (xs.drop 1)
        (.one (Char.ofNat (hexVal ds)),tail.drop 1)
      else
        let (c,tail) := hexEscape x xs
        let hi := hexVal (xs.take 4)
        if o.uni && x == 'u' && between hi 0xd800 0xdbff then
          match tail with
          | '\\'::'u'::ys =>
            let ds := ys.take 4
            let lo := hexVal ds
            if ds.all hexDigit && between lo 0xdc00 0xdfff then
              (.one (Char.ofNat (0x10000 + 1024*(hi-0xd800) + (lo-0xdc00))),ys.drop 4)
            else (.one c,tail)
          | _ => (.one c,tail)
        else (.one c,tail)
    | _ =>
      if between x.toNat 48 55 then
        let ds := (cs.take (if x <= '3' then 3 else 2)).takeWhile (fun d => between d.toNat 48 55)
        (.one (Char.ofNat (ds.foldl (fun a d => 8*a+(d.toNat-48)) 0)), cs.drop ds.length)
      else lit x

def classAtom (o : Flags) : Chars → Atom × Chars
  | '\\'::xs => escape o xs
  | x::xs => (.one x,xs)
  | [] => (.many (fun _ => false),[])

def classLoop (o : Flags) (neg : Bool) : Nat → Chars → List Pred → Pred × Chars
  | 0, _, _ | _, [], _ => (fun _ => false, [])
  | _+1, ']'::xs, ps => (fun c => ps.any (· c) != neg, xs)
  | k+1, cs, ps =>
    let (a,rest) := classAtom o cs
    match a,rest with
    | .one x, '-'::y::ys =>
      if y == ']' then classLoop o neg k rest (Atom.test o a :: ps)
      else
        let (b,tail) := classAtom o (y::ys)
        match b with
        | .one z => classLoop o neg k tail (inRange o x z :: ps)
        | .many _ => classLoop o neg k rest (Atom.test o a :: ps)
    | _, _ => classLoop o neg k rest (Atom.test o a :: ps)

structure Ctx where
  input : Array Char
  back : Bool := false

structure Hit where
  pos : Nat
  caps : Array (Option Span)

-- A successful continuation commits a path. Failure resumes the nearest choice
-- with its original immutable capture array.
abbrev Cont := Hit → Option Hit
abbrev Run := Ctx → Hit → Cont → Option Hit

def failR : Run := fun _ _ _ => none
def pass : Run := fun _ s k => k s
def alt (a b : Run) : Run := fun e s k => a e s k <|> b e s k
def chain (a b : Run) : Run := fun e s k =>
  if e.back then b e s (fun t => a e t k) else a e s (fun t => b e t k)

def before (e : Ctx) (i : Nat) (p : Pred) : Bool :=
  i != 0 && e.input[i-1]?.any p

def consume (p : Pred) : Run := fun e s k =>
  if e.back then
    if before e s.pos p then k {s with pos := s.pos-1} else none
  else if e.input[s.pos]?.any p then k {s with pos := s.pos+1} else none

def assertion (p : Ctx → Nat → Bool) : Run := fun e s k =>
  if p e s.pos then k s else none

def boundary (o : Flags) (yes : Bool) : Run :=
  assertion fun e i => (before e i (word o) != e.input[i]?.any (word o)) == yes

def look (back positive : Bool) (a : Run) : Run := fun e s k =>
  match a {e with back} s some with
  | some t => if positive then k {t with pos := s.pos} else none
  | none => if positive then none else k s

def capture (i : Nat) (a : Run) : Run := fun e s k =>
  a e s fun t =>
    let span := (min s.pos t.pos, max s.pos t.pos)
    k {t with caps := t.caps.setIfInBounds i (some span)}

def refR (o : Flags) (ids : List Nat) : Run := fun e s k =>
  match ids.findSome? (fun i => s.caps[i]?.join) with
  | none => k s
  | some (l,r) =>
    let n := r-l
    let i := if e.back then s.pos-n else s.pos
    if (e.back && s.pos < n) || i+n > e.input.size then none
    else if (List.range n).all (fun j =>
        e.input[l+j]?.map (canon o) == e.input[i+j]?.map (canon o)) then
      k {s with pos := if e.back then i else i+n}
    else none

structure Quant where
  lo : Nat
  hi : Option Nat
  greedy : Bool := true

def repeatLoop (a : Run) (clear : List Nat) (greedy : Bool) (e : Ctx) (k : Cont) :
    Nat → Nat → Hit → Option Hit
  | 0, n, s => if n == 0 then k s else none
  | fuel+1, n, s =>
    let more := fun (_ : Unit) =>
      let caps := clear.foldl (fun cs i => cs.setIfInBounds i none) s.caps
      a e {s with caps} fun t =>
        if n == 0 && t.pos == s.pos then none
        else repeatLoop a clear greedy e k fuel (n-1) t
    if n != 0 then more ()
    else if greedy then more () <|> k s
    else k s <|> more ()

def repeatR (a : Run) (q : Quant) (first count : Nat) : Run :=
  let clear := List.range' first count
  fun e s k =>
    -- After the minimum, every successful iteration must consume a character.
    let bound := q.lo + (if e.back then s.pos else e.input.size-s.pos)
    repeatLoop a clear q.greedy e k (min bound (q.hi.getD bound)) q.lo s

def quant? : Chars → Option (Quant × Chars)
  | '*'::xs => some (⟨0,none,true⟩,xs)
  | '+'::xs => some (⟨1,none,true⟩,xs)
  | '?'::xs => some (⟨0,some 1,true⟩,xs)
  | '{'::xs => do
    let (ds,tail) := spanWhile Char.isDigit xs
    if ds.isEmpty then none else
      let n := decimal ds
      match tail with
      | '}'::ys => some (⟨n,some n,true⟩,ys)
      | ','::ys =>
        let (es,rest) := spanWhile Char.isDigit ys
        match rest with
        | '}'::zs => some (⟨n,if es.isEmpty then none else some (decimal es),true⟩,zs)
        | _ => none
      | _ => none
  | _ => none

def quantify (a : Run) (cs : Chars) (first count : Nat) : Run × Chars :=
  match quant? cs with
  | none => (a,cs)
  | some (q,'?'::xs) => (repeatR a {q with greedy := false} first count,xs)
  | some (q,xs) => (repeatR a q first count,xs)

def namePart (cs : Chars) : String × Chars :=
  let (name,tail) := spanWhile (· != '>') cs
  (String.ofList name,tail.drop 1)

-- Count before compilation so forward references use the same numbering.
def scan : Chars → Bool → Nat → Names → Nat × Names
  | [], _, n, ns => (n,ns.reverse)
  | '\\'::_::xs, b, n, ns => scan xs b n ns
  | '['::xs, _, n, ns => scan xs true n ns
  | ']'::xs, _, n, ns => scan xs false n ns
  | '('::'?'::'<'::xs, false, n, ns =>
    if xs.head? == some '=' || xs.head? == some '!' then scan xs false n ns
    else scan xs false (n+1) (((namePart xs).1,n+1)::ns)
  | '('::'?'::xs, false, n, ns => scan xs false n ns
  | '('::xs, false, n, ns => scan xs false (n+1) ns
  | _::xs, b, n, ns => scan xs b n ns

def groupNames (pat : String) : List (String × Nat) :=
  (scan pat.toList false 0 []).2

def slashR (o : Flags) (total : Nat) (ns : Names) (cs : Chars) : Run × Chars :=
  let fallback := fun (_ : Unit) =>
    let (a,xs) := escape o cs
    (consume (Atom.test o a),xs)
  match cs with
  | 'b'::xs => (boundary o true,xs)
  | 'B'::xs => (boundary o false,xs)
  | 'k'::'<'::xs =>
    if ns.isEmpty then fallback ()
    else
      let (name,tail) := namePart xs
      let ids := ns.filterMap (fun (s,i) => if s == name then some i else none)
      (if ids.isEmpty then failR else refR o ids,tail)
  | x::_ =>
    if x.isDigit && x != '0' then
      let (ds,tail) := spanWhile Char.isDigit cs
      let id := decimal ds
      if id <= total then (refR o [id],tail) else fallback ()
    else fallback ()
  | [] => (failR,[])

def simple (o : Flags) (total : Nat) (ns : Names) (fuel : Nat) : Chars → Run × Chars
  | '^'::xs => (assertion (fun e i => i == 0 || (o.multi && before e i lineEnd)),xs)
  | '$'::xs => (assertion (fun e i => i == e.input.size || (o.multi && e.input[i]?.any lineEnd)),xs)
  | '.'::xs => (consume (fun c => o.dot || !lineEnd c),xs)
  | '\\'::xs => slashR o total ns xs
  | '['::xs =>
    let neg := xs.head? == some '^'
    let (p,tail) := classLoop o neg fuel (if neg then xs.drop 1 else xs) []
    (consume p,tail)
  | c::xs => (consume (fun x => canon o x == canon o c),xs)
  | [] => (failR,[])

structure Frame where
  opts : Flags
  first : Nat := 1
  wrap : Run → Run := id
  choices : Run := failR
  seqR : Run := pass

def Frame.finish (f : Frame) : Run := alt f.choices f.seqR

def modifyFlags (o : Flags) (on : Bool) : Chars → Flags × Chars
  | ':'::xs => (o,xs)
  | '-'::xs => modifyFlags o false xs
  | 'i'::xs => modifyFlags {o with ic := on} on xs
  | 's'::xs => modifyFlags {o with dot := on} on xs
  | 'm'::xs => modifyFlags {o with multi := on} on xs
  | xs => (o,xs)

def openGroup (o : Flags) (i : Nat) : Chars → Frame × Nat × Chars
  | '?'::'='::xs => ({opts := o, first := i, wrap := look false true},i,xs)
  | '?'::'!'::xs => ({opts := o, first := i, wrap := look false false},i,xs)
  | '?'::'<'::'='::xs => ({opts := o, first := i, wrap := look true true},i,xs)
  | '?'::'<'::'!'::xs => ({opts := o, first := i, wrap := look true false},i,xs)
  | '?'::'<'::xs => ({opts := o, first := i, wrap := capture i},i+1,(namePart xs).2)
  | '?'::xs =>
    let (flags,rest) := modifyFlags o true xs
    ({opts := flags, first := i},i,rest)
  | xs => ({opts := o, first := i, wrap := capture i},i+1,xs)

def compileLoop (total : Nat) (ns : Names) : Nat → Chars → Nat → Frame → List Frame → Run
  | _, [], _, f, [] => f.finish
  | _, [], _, _, _ | 0, _, _, _, _ => failR
  | k+1, '|'::xs, i, f, fs =>
    compileLoop total ns k xs i {f with choices := f.finish, seqR := pass} fs
  | k+1, '('::xs, i, f, fs =>
    let (g,j,tail) := openGroup f.opts i xs
    compileLoop total ns k tail j g (f::fs)
  | k+1, ')'::xs, i, f, g::fs =>
    let (r,rest) := quantify (f.wrap f.finish) xs f.first (i-f.first)
    compileLoop total ns k rest i {g with seqR := chain g.seqR r} fs
  | _, ')'::_, _, _, [] => failR
  | k+1, cs, i, f, fs =>
    let (a,xs) := simple f.opts total ns k cs
    let (r,tail) := quantify a xs i 0
    compileLoop total ns k tail i {f with seqR := chain f.seqR r} fs

abbrev Result := Nat × List (Option String)

def search (e : Ctx) (r : Run) (total : Nat) (sticky all : Bool) :
    Nat → Nat → List Result → List Result
  | 0, _, acc => acc.reverse
  | fuel+1, i, acc =>
    if i > e.input.size then acc.reverse else
    match r e ⟨i, Array.replicate (total+1) none⟩ some with
    | none => if sticky then acc.reverse else search e r total sticky all fuel (i+1) acc
    | some t =>
      let caps := t.caps.setIfInBounds 0 (some (i,t.pos))
      let values := caps.toList.map (fun x => x.map (fun (l,h) => String.ofList (e.input.extract l h).toList))
      let out := (i,values)::acc
      if all then search e r total sticky all fuel (max (i+1) t.pos) out else out.reverse

def «matches» (pat flags input : String) (start : Nat) (all : Bool) :
    List (Nat × List (Option String)) :=
  let cs := pat.toList
  let (n,ns) := scan cs false 0 []
  let o : Flags := ⟨flags.contains 'i', flags.contains 'm', flags.contains 's',
    flags.contains 'u' || flags.contains 'v'⟩
  let r := compileLoop n ns cs.length cs 1 {opts := o} []
  let e : Ctx := {input := input.toList.toArray}
  search e r n (flags.contains 'y') all (e.input.size + 1 - start) start []

end Q.Regex
