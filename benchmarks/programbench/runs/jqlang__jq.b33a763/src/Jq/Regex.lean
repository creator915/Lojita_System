import Jq.Types
namespace Jq.Regex
open Jq.Types

-- Character classes are compiled once; the VM indexes Unicode scalar values.
private def between (n a b : Nat) : Bool := a ≤ n && n ≤ b

private def lower (c : Char) : Char :=
  let n := c.toNat
  if between n 65 90 || between n 192 214 || between n 216 222 ||
     between n 913 929 || between n 931 939 || between n 1040 1071 ||
     between n 65313 65338 then Char.ofNat (n+32)
  else if between n 1024 1039 then Char.ofNat (n+80)
  else if between n 1329 1366 then Char.ofNat (n+48)
  else if (between n 256 303 || between n 306 311 || between n 330 375 ||
           between n 7680 7829) && n % 2 == 0 then Char.ofNat (n+1)
  else if (between n 313 328 || between n 377 382) && n % 2 == 1 then Char.ofNat (n+1)
  else if n == 376 then 'ÿ'
  else if n == 7838 then 'ß'
  else if n == 962 then 'σ'
  else c

private def space (c : Char) : Bool :=
  let n := c.toNat
  between n 9 13 || between n 8192 8202 || [32,133,160,5760,8232,8233,8239,8287,12288].contains n

private def digit (c : Char) : Bool :=
  c.isDigit || (c.toNat > 127 && [1632,1776,1984,2406,2534,2662,2790,2918,3046,3174,
    3302,3430,3664,3792,3872,4160,6112,65296].any (fun b => between c.toNat b (b+9)))

private def alpha (c : Char) : Bool :=
  let n := c.toNat
  c.isAlpha || (n > 127 && !space c && !digit c &&
    ((between n 192 687 && n != 215 && n != 247) || between n 880 1327 ||
     between n 1329 1524 || between n 1568 1610 || between n 1646 1791 ||
     between n 1792 8191 || between n 12353 12543 || between n 12549 12686 ||
     between n 13312 40959 || between n 44032 55203 || between n 63744 64255 ||
     between n 65313 65338 || between n 65345 65370 || between n 131072 205743))

private def word (c : Char) : Bool :=
  c == '_' || alpha c || digit c || between c.toNat 768 879

private def small (c : Char) : Bool :=
  let n := c.toNat
  c.isLower || between n 223 246 || between n 248 255 || between n 945 969 ||
    between n 1072 1119 || (between n 256 382 && lower c == c)

private def property (p : String) : Except String (Char → Bool) :=
  match p.toLower with
  | "l" | "letter" | "alpha" | "alphabetic" => pure alpha
  | "n" | "nd" | "number" | "digit" | "decimal_number" => pure digit
  | "lu" | "upper" | "uppercase_letter" => pure fun c => lower c != c
  | "ll" | "lower" | "lowercase_letter" => pure small
  | "alnum" => pure fun c => alpha c || digit c
  | "word" => pure word
  | "ascii" => pure fun c => c.toNat < 128
  | "space" | "white_space" => pure space
  | "blank" => pure fun c => c == '\t' || (space c && c.toNat ≥ 32)
  | "z" | "zs" | "separator" => pure fun c => space c && c.toNat ≥ 32
  | "xdigit" => pure fun c => c.isDigit || between c.toLower.toNat 97 102
  | "p" | "punct" | "punctuation" => pure fun c => !space c && !digit c && !alpha c && c.toNat > 31
  | "cntrl" | "cc" => pure fun c => c.toNat < 32 || between c.toNat 127 159
  | "graph" => pure fun c => c.toNat ≥ 32 && !space c
  | "print" => pure fun c => c.toNat ≥ 32 && c.toNat != 127
  | "m" | "mn" | "mark" => pure fun c => between c.toNat 768 879
  | "greek" => pure fun c => between c.toNat 880 1023
  | "cyrillic" => pure fun c => between c.toNat 1024 1327
  | "han" => pure fun c => between c.toNat 13312 40959 || between c.toNat 131072 205743
  | "emoji" => pure fun c => between c.toNat 127744 129791 || between c.toNat 9728 10175
  | "so" | "symbol" | "s" => pure fun c =>
    between c.toNat 127744 129791 || between c.toNat 8592 11263 ||
    (p.toLower != "so" && "$+<=>^|`~".contains c)
  | "hiragana" => pure fun c => between c.toNat 12353 12447
  | "katakana" => pure fun c => between c.toNat 12448 12543
  | "hangul" => pure fun c => between c.toNat 44032 55203
  | "latin" => pure fun c => alpha c && c.toNat < 688
  | "any" => pure fun _ => true
  | _ => throw "invalid character property name"

private abbrev Chars := List Char
private abbrev Pred := Char → Bool

private def eqChar (ic : Bool) (x y : Char) : Bool :=
  x == y || (ic && lower x == lower y)

private def hex (ds : Chars) (rest : Chars) : Except String (Char × Chars) := do
  let mut n := 0
  for c in ds do
    if c.isDigit then n := 16*n + (c.toNat - 48)
    else if between c.toLower.toNat 97 102 then n := 16*n + (c.toLower.toNat - 87)
    else throw "invalid code point value"
  if n > 1114111 then throw "invalid code point value"
  return (Char.ofNat n, rest)

private def escapedChar (c : Char) (cs : Chars) : Except String (Char × Chars) :=
  match c with
  | 'n' => pure ('\n',cs)
  | 'r' => pure ('\r',cs)
  | 't' => pure ('\t',cs)
  | 'b' => pure (Char.ofNat 8,cs)
  | 'e' => pure (Char.ofNat 27,cs)
  | 'a' => pure (Char.ofNat 7,cs)
  | 'v' => pure (Char.ofNat 11,cs)
  | 'f' => pure (Char.ofNat 12,cs)
  | '0' => pure (Char.ofNat 0,cs)
  | 'u' | 'x' =>
    if cs.head? == some '{' then
      let ds := cs.tail.takeWhile (· != '}')
      hex ds (cs.drop (ds.length+2))
    else
      let len := if c == 'x' then 2 else 4
      hex (cs.take len) (cs.drop len)
  | _ => pure (c,cs)

-- Keep singletons distinct so a hyphen can form a range only between endpoints.
private def classAtom (ic : Bool) (xs : Chars) : Except String (Pred × Option Char × Chars) := do
  match xs with
  | [] => throw "premature end of char-class"
  | ['\\'] => throw "end pattern at escape"
  | '\\' :: c :: cs =>
    if "dDwWsShH".contains c then
      let test ← property (match c.toLower with
        | 'd' => "digit" | 'w' => "word" | 's' => "space" | _ => "xdigit")
      return ((fun x => test x != c.isUpper),none,cs)
    if (c == 'p' || c == 'P') && cs.head? == some '{' then
      let nm := cs.tail.takeWhile (· != '}')
      let test ← property (String.ofList nm)
      return ((fun x => test x != (c == 'P')),none,cs.drop (nm.length+2))
    let (x,rs) ← escapedChar c cs
    return (eqChar ic x,some x,rs)
  | '[' :: ':' :: cs =>
    let nm := cs.takeWhile (· != ':')
    let neg := nm.head? == some '^'
    let test ← property (String.ofList (if neg then nm.tail else nm))
    return ((fun x => test x != neg),none,cs.drop (nm.length+2))
  | c :: cs => return (eqChar ic c,some c,cs)

private def readClass (ic neg : Bool) : Nat → Chars → List Pred → Except String (Pred × Chars)
  | 0, _, _ => throw "premature end of char-class"
  | n+1, xs, ps => do
    if xs.head? == some ']' && !ps.isEmpty then return ((fun x => ps.any (· x) != neg),xs.tail)
    let (p,ch,rs) ← classAtom ic xs
    if let (some a,'-' :: b :: rest) := (ch,rs) then
      if b != ']' then
        let (_,some z,tail) ← classAtom ic (b::rest) | throw "unmatched range specifier in char-class"
        if a > z then throw "empty range in char class"
        let inRange := fun (x : Char) => (a ≤ x && x ≤ z) ||
          (ic && lower a ≤ lower x && lower x ≤ lower z)
        return ← readClass ic neg n tail (inRange :: ps)
    readClass ic neg n rs (p :: ps)

-- Syntax and VM instructions. A repetition remembers its previous position,
-- preventing an unbounded loop when its body succeeds without advancing.
private inductive Rx where
  | eat (p : Pred)
  | anchor (kind : Char)
  | back (slots : List Nat) (ic : Bool)
  | seq (xs : List Rx)
  | alt (xs : List Rx)
  | rep (body : Rx) (lo : Nat) (hi : Option Nat) (greedy : Bool) (prev : Option Nat)
  | cap (slot : Nat) (body : Rx)
  | save (slot start : Nat)
  | look (kind : String) (body : Rx)
  | seek (limit : Nat) (body : Rx)
  | atPos (pos : Nat)

private structure Level where
  flags : String
  kind : String := ""
  slot : Nat := 0
  terms : List Rx := []
  choices : List Rx := []

private def pack : List Rx → Rx
  | [x] => x
  | xs => .seq xs.reverse

private def finish (l : Level) : Rx :=
  let last := pack l.terms
  let r := if l.choices.isEmpty then last else Rx.alt (last :: l.choices).reverse
  match l.kind with
  | "cap" => .cap l.slot r
  | "" => r
  | _ => .look l.kind r

private def inlineFlags (f : String) (cs : Chars) : String := Id.run do
  let mut fs := f.toList
  let mut on := true
  for c in cs do
    if c == '-' then on := false
    else
      let k := match c with | 's' => 'm' | 'm' => 's' | _ => c
      let b := if c == 'm' then !on else on
      fs := fs.filter (· != k)
      if b then fs := k :: fs
  return String.ofList fs

private def groupStart (flags : String) (cs : Chars) :
    Except String (String × String × String × Chars) := do
  match cs with
  | '?' :: '<' :: '=' :: rest => return ("<=","",flags,rest)
  | '?' :: '<' :: '!' :: rest => return ("<!","",flags,rest)
  | '?' :: c :: rest =>
    if c == '<' || c == '\'' then
      let stop := if c == '<' then '>' else '\''
      let ns := rest.takeWhile (· != stop)
      if ns.isEmpty then throw "group name is empty"
      let tail := rest.drop ns.length
      if tail.isEmpty || ns.head?.any Char.isDigit then throw "invalid group name"
      return ("cap",String.ofList ns,flags,tail.tail)
    if "=!>".contains c then return (String.singleton c,"",flags,rest)
    let mods := (c::rest).takeWhile (fun x => "imsx-".contains x)
    let fs := inlineFlags flags mods
    match (c::rest).drop mods.length with
    | ':' :: more => return ("","",fs,more)
    | ')' :: more => return ("flags","",fs,more)
    | _ => throw "undefined group option"
  | ['?'] => throw "end pattern in group"
  | _ => return ("cap","",flags,cs)

private def bounds : Chars → Option (Nat × Option Nat × Chars)
  | '*' :: cs => some (0,none,cs)
  | '+' :: cs => some (1,none,cs)
  | '?' :: cs => some (0,some 1,cs)
  | '{' :: cs => do
    let a := cs.takeWhile Char.isDigit
    let lo := (String.ofList a).toNat?.getD 0
    match cs.drop a.length with
    | '}' :: rs => if a.isEmpty then none else some (lo,some lo,rs)
    | ',' :: rs =>
      let b := rs.takeWhile Char.isDigit
      let '}' :: tail := rs.drop b.length | none
      if a.isEmpty && b.isEmpty then none else some (lo,(String.ofList b).toNat?,tail)
    | _ => none
  | _ => none

private def escape (ic : Bool) (names : Array String) (c : Char) (cs : Chars) :
    Except String (Rx × Chars) := do
  if "AzZGbBK".contains c then return (.anchor c,cs)
  if c == 'N' then return (.eat (· != '\n'),cs)
  if c == 'R' then
    return (.alt [.seq [.eat (· == '\r'),.eat (· == '\n')],
      .eat fun x => [10,11,12,13,133,8232,8233].contains x.toNat],cs)
  if c == 'X' then
    return (.seq [.eat (fun _ => true), .rep (.eat fun x => between x.toNat 768 879)
      0 none true none],cs)
  if c.isDigit && c != '0' then
    let ds := cs.takeWhile Char.isDigit
    let i := (String.ofList (c::ds)).toNat?.getD 0
    if i > names.size then throw "invalid backref number/name"
    return (.back [i-1] ic,cs.drop ds.length)
  if c == 'k' && (cs.head? == some '<' || cs.head? == some '\'') then
    let nm := cs.tail.takeWhile (fun x => x != '>' && x != '\'')
    let s := String.ofList nm
    let ids := (List.range names.size).reverse.filter (fun i =>
      names[i]? == some s || s.toNat? == some (i+1))
    if ids.isEmpty then throw ("undefined name <" ++ s ++ "> reference")
    return (.back ids ic,cs.drop (nm.length+2))
  let (p,_,rs) ← classAtom ic ('\\' :: c :: cs)
  return (.eat p,rs)

private def atom (f : String) (names : Array String) (fuel : Nat) (c : Char)
    (cs : Chars) : Except String (Rx × Chars) := do
  let ic := f.contains 'i'
  match c with
  | '[' =>
    let neg := cs.head? == some '^'
    let (p,rs) ← readClass ic neg fuel (if neg then cs.tail else cs) []
    return (.eat p,rs)
  | '\\' =>
    let x :: xs := cs | throw "end pattern at escape"
    escape ic names x xs
  | '.' =>
    let all := f.contains 'm'
    return (.eat (fun x => all || x != '\n'),cs)
  | '^' => return (.anchor (if f.contains 's' then 'A' else '^'),cs)
  | '$' => return (.anchor (if f.contains 's' then 'Z' else '$'),cs)
  | _ => return (.eat (eqChar ic c),cs)

private def quoted (ic : Bool) : Chars → List Rx → List Rx × Chars
  | [], acc => (acc,[])
  | '\\' :: 'E' :: cs, acc => (acc,cs)
  | c :: cs, acc => quoted ic cs (.eat (eqChar ic c) :: acc)

private def parse : Nat → Chars → Level → List Level → Array String →
    Except String (Rx × Array String)
  | 0, _, _, _, _ => throw "pattern too long"
  | _+1, [], l, stack, names =>
    if stack.isEmpty then pure (finish l,names)
    else throw "end pattern with unmatched parenthesis"
  | n+1, c::cs, l, stack, names => do
    if l.flags.contains 'x' then
      if space c then return ← parse n cs l stack names
      if c == '#' then return ← parse n (cs.dropWhile (· != '\n')) l stack names
    match c with
    | '(' =>
      if let '?' :: '#' :: rest := cs then
        let tail := rest.dropWhile (· != ')')
        if tail.isEmpty then throw "end pattern in group"
        return ← parse n tail.tail l stack names
      let (kind,name,flags,rs) ← groupStart l.flags cs
      if kind == "flags" then return ← parse n rs {l with flags} stack names
      let next := { flags,kind,slot := names.size : Level }
      parse n rs next (l::stack) (if kind == "cap" then names.push name else names)
    | ')' =>
      let outer :: rest := stack | throw "unmatched close parenthesis"
      parse n cs {outer with terms := finish l :: outer.terms} rest names
    | '|' =>
      parse n cs {l with terms := [], choices := pack l.terms :: l.choices} stack names
    | _ =>
      if c == '\\' && cs.head? == some 'Q' then
        let (terms,rs) := quoted (l.flags.contains 'i') cs.tail l.terms
        return ← parse n rs {l with terms} stack names
      if let some (lo,hi,rs) := bounds (c::cs) then
        let b :: bs := l.terms | throw "target of repeat operator is not specified"
        if hi.any (· < lo) then throw "upper is smaller than lower in repeat range"
        if lo > 100000 || hi.any (· > 100000) then throw "too big number for repeat range"
        let lazyQ := rs.head? == some '?'
        let poss := rs.head? == some '+'
        let r := Rx.rep b lo hi (!lazyQ) none
        let t := if poss then Rx.look ">" r else r
        return ← parse n (if lazyQ || poss then rs.tail else rs) {l with terms := t::bs} stack names
      let (r,rs) ← atom l.flags names n c cs
      parse n rs {l with terms := r :: l.terms} stack names

private abbrev Text := Array Char
private abbrev Span := Nat × Nat

private structure Thread where
  pos : Nat
  start : Nat
  todo : List Rx
  saved : List (Nat × Span) := []

private def checkAnchor (a : Text) (origin i : Nat) (c : Char) : Bool :=
  let before := i != 0 && a[i-1]?.any word
  let after := a[i]?.any word
  match c with
  | 'A' => i == 0
  | 'G' => i == origin
  | 'z' => i == a.size
  | 'Z' => i == a.size || (i+1 == a.size && a[i]? == some '\n')
  | '^' => i == 0 || (i < a.size && a[i-1]? == some '\n')
  | '$' => i == a.size || a[i]? == some '\n'
  | 'b' => before != after
  | 'B' => before == after
  | _ => false

private def sameSpan (a : Text) (ic : Bool) (i : Nat) (sp : Span) : Bool := Id.run do
  let len := sp.2 - sp.1
  if i + len > a.size then return false
  for k in [:len] do
    if !eqChar ic (a[sp.1+k]?.getD ' ') (a[i+k]?.getD ' ') then return false
  return true

-- The worklist is ordered by match priority. Every suspended path carries
-- its own persistent capture state, including across backtracking.
private def advance (a : Text) (origin : Nat)
    (probe : Thread → Except String (Option Thread)) (r : Rx) (t : Thread)
    (rest : List Thread) : Except String (List Thread) := do
  let i := t.pos
  let ks := t.todo
  match r with
  | .eat p =>
    if a[i]?.any p then return {t with pos := i+1} :: rest
    return rest
  | .anchor c =>
    if c == 'K' then return {t with start := i} :: rest
    if checkAnchor a origin i c then return t :: rest
    return rest
  | .atPos j => return if i == j then t :: rest else rest
  | .seq xs => return {t with todo := xs ++ ks} :: rest
  | .alt xs =>
    let x::ys := xs | return rest
    let tail := if ys.isEmpty then rest else {t with todo := .alt ys :: ks} :: rest
    return {t with todo := x :: ks} :: tail
  | .rep body lo hi greedy prev =>
    if hi == some 0 || (lo == 0 && prev == some i) then return t :: rest
    let again := Rx.rep body (lo-1) (hi.map (· - 1)) greedy (some i)
    let more := {t with todo := body :: again :: ks}
    if lo > 0 then return more :: rest
    if greedy then return more :: t :: rest
    return t :: more :: rest
  | .cap slot body => return {t with todo := body :: .save slot i :: ks} :: rest
  | .save slot j =>
    return {t with saved := (slot,(j,i)) :: t.saved.filter (·.1 != slot)} :: rest
  | .back slots ic =>
    let some sp := slots.findSome? (fun k => t.saved.lookup k) | return rest
    if sameSpan a ic i sp then return {t with pos := i + (sp.2-sp.1)} :: rest
    return rest
  | .seek lim body =>
    let tail := if i ≥ lim then rest else
      {t with start := i+1, pos := i+1, todo := r :: ks} :: rest
    return {t with todo := body :: ks} :: tail
  | .look kind body =>
    let sub := if kind.startsWith "<" then
      {t with pos := 0, todo := [.seek i body, .atPos i]}
      else {t with todo := [body]}
    let found ← probe sub
    if kind.endsWith "!" then return if found.isSome then rest else t :: rest
    let some subHit := found | return rest
    if kind == ">" then return {subHit with todo := ks} :: rest
    return {t with saved := subHit.saved} :: rest

private def run (a : Text) (origin : Nat) : Nat → Bool → Bool →
    List Thread → Option Thread → Except String (Option Thread)
  | _, _, _, [], best => .ok best
  | 0, _, _, _, _ => .error "retry-limit-in-match over"
  | n+1, nonempty, longest, t::rest, best =>
    match t.todo with
    | [] =>
      if nonempty && t.pos == t.start then run a origin n nonempty longest rest best
      else if !longest || t.pos == a.size then .ok (some t)
      else
        let b := if best.any (·.pos ≥ t.pos) then best else some t
        run a origin n nonempty longest rest b
    | r :: ks =>
      if best.isSome && (match r with | .seek .. => true | _ => false) then .ok best
      else
        match advance a origin (fun x => run a origin n false false [x] none)
            r {t with todo := ks} rest with
        | .error e => .error e
        | .ok next => run a origin n nonempty longest next best

private def collect (a : Text) (r : Rx) (steps : Nat) (global nonempty longest : Bool) :
    Nat → Nat → List Thread → Except String (List Thread)
  | 0, _, hits => pure hits.reverse
  | n+1, i, hits => do
    let init := {start := i, pos := i, todo := [.seek a.size r] : Thread}
    let some hit ← run a i steps nonempty longest [init] none | return hits.reverse
    let next := if hit.pos > hit.start then hit.pos else hit.pos+1
    if !global || next > a.size then return (hit::hits).reverse
    collect a r steps global nonempty longest n next (hit::hits)

private structure Results where
  a : Text
  names : Array String
  hits : List Thread

private def execute (s pat f : String) (global : Bool) : Except String Results := do
  let a := s.toList.toArray
  let fs := if f.contains 'p' then f ++ "ms" else f
  let (r,names) ← parse (pat.length+1) pat.toList {flags := fs} [] #[]
  let steps := 200000 + 16 * (a.size+1) * (pat.length+1)
  let hits ← collect a r steps global (fs.contains 'n') (fs.contains 'l') (a.size+1) 0 []
  return {a,names,hits}

private def slice (a : Text) (i j : Nat) : String :=
  String.ofList (a.extract i j).toList

private def hitFields (a : Text) (i j : Nat) : List (String × J) :=
  [("offset",jnat i), ("length",jnat (j-i)), ("string",.str (slice a i j))]

private def groupText (a : Text) (t : Thread) (i : Nat) : J :=
  match t.saved.lookup i with
  | none => .null
  | some (x,y) => .str (slice a x y)

private def captures (r : Results) (t : Thread) : J := Id.run do
  let mut obj := J.obj []
  for name in r.names, i in [:r.names.size] do
    if !name.isEmpty then obj := obj.put name (groupText r.a t i)
  return obj

private def matchObj (r : Results) (t : Thread) : J := Id.run do
  let mut groups := []
  for name in r.names, i in [:r.names.size] do
    let fs := match t.saved.lookup i with
      | none => [("offset",J.num "-1"),("string",J.null),("length",jnat 0)]
      | some (x,y) => hitFields r.a x y
    let label := if name.isEmpty then J.null else J.str name
    groups := J.obj (fs ++ [("name",label)]) :: groups
  return .obj (hitFields r.a t.start t.pos ++ [("captures",.arr groups.reverse)])

private def scanned (r : Results) (t : Thread) : J :=
  if r.names.isEmpty then .str (slice r.a t.start t.pos)
  else .arr ((List.range r.names.size).map (groupText r.a t))

private def pieces (r : Results) : List J := Id.run do
  let mut prev := 0
  let mut parts := []
  for t in r.hits do
    parts := J.str (slice r.a prev t.start) :: parts
    prev := t.pos
  return (J.str (slice r.a prev r.a.size) :: parts).reverse

private def brief : Nat → J → String
  | 0, _ => "..."
  | _+1, .null => "null"
  | _+1, .num v => v
  | _+1, .bool b => toString b
  | _+1, .str s => reprStr s
  | d+1, .arr xs => "[" ++ String.intercalate "," ((xs.take 16).map (brief d)) ++ "]"
  | d+1, .obj xs =>
    "{" ++ String.intercalate "," ((xs.take 16).map fun (k,v) => reprStr k ++ ":" ++ brief d v) ++ "}"

private def describe (v : J) : String :=
  let raw := brief 4 v
  let short := if raw.length > 14 then (raw.take 11).toString ++ "..." else raw
  v.kind ++ " (" ++ short ++ ")"

private def unpack (pattern flags : J) : J × J :=
  match pattern, flags with
  | .arr xs, .null => (xs[0]?.getD .null, xs[1]?.getD .null)
  | _, _ => (pattern,flags)

private def search (input pattern flags : J) (forceGlobal firstOnly : Bool) :
    Except String Results := do
  let .str s := input
    | throw (describe input ++ " cannot be matched, as it is not a string")
  let (pattern,flags) := unpack pattern flags
  let .str pat := pattern | throw (describe pattern ++ " is not a string")
  let f ← match flags with
    | .str f => pure f
    | .null => pure ""
    | _ => throw (describe flags ++ " is not a string")
  if f.toList.any (fun x => !("gixmspln".contains x)) then
    throw (f ++ " is not a valid modifier string")
  match execute s pat f (!firstOnly && (forceGlobal || f.contains 'g')) with
  | .ok r => return r
  | .error e => throw ("Regex failure: " ++ e)

def regex (name : String) (input : J) (args : List J) : Except String (List J) := do
  let pattern := args[0]?.getD .null
  let flags := args[1]?.getD .null
  let r ← search input pattern flags (["scan","split","splits"].contains name) (name == "test")
  match name with
  | "test" => return [.bool (!r.hits.isEmpty)]
  | "match" => return r.hits.map (matchObj r)
  | "capture" => return r.hits.map (captures r)
  | "scan" => return r.hits.map (scanned r)
  | "splits" => return pieces r
  | "split" => return [.arr (pieces r)]
  | _ => throw ("unknown regex function: " ++ name)

def substitute (global : Bool) (input pattern flags : J)
    (replaceFn : J → Except String (List J)) : Except String (List J) := do
  let r ← search input pattern flags global false
  let mut prev := 0
  let mut outputs := [""]
  for t in r.hits do
    let gap := slice r.a prev t.start
    let vals ← replaceFn (captures r t)
    let mut replacements := []
    for v in vals do
      match v with
      | .str s => replacements := s :: replacements
      | .null => replacements := "" :: replacements
      | _ => throw (describe (.str gap) ++ " and " ++ describe v ++ " cannot be added")
    let reps := replacements.reverse
    outputs := outputs.flatMap fun out => reps.map fun s => out ++ gap ++ s
    if outputs.isEmpty then return []
    prev := t.pos
  let tail := slice r.a prev r.a.size
  return outputs.map fun out => .str (out ++ tail)

end Jq.Regex
