import Ty.Types
namespace Ty.Strings
open Ty.Types
def part (s : String) (a b : Nat) := String.Pos.Raw.extract s ⟨a⟩ ⟨b⟩

def within (n a b : Nat) : Bool := a ≤ n && n ≤ b

def space (c : Char) : Bool :=
  let n := c.toNat
  within n 9 13 || within n 8192 8202 ||
    [32,133,160,5760,8232,8233,8239,8287,12288].contains n

def markChar (n : Nat) : Bool :=
  within n 768 879 || within n 0x1ab0 0x1aff || within n 0x1dc0 0x1dff ||
  within n 0x20d0 0x20ff || within n 0xfe00 0xfe0f || within n 0xfe20 0xfe2f ||
  within n 0x1f3fb 0x1f3ff || within n 0xe0020 0xe007f || within n 0xe0100 0xe01ef

def flagChar (n : Nat) := within n 0x1f1e6 0x1f1ff

-- Keep combining marks, paired regional indicators, and emoji sequences together.
def clusters (s : String) : List String := Id.run do
  let mut prev := 0
  let mut acc := []
  let mut buf := ""
  let mut flag := false
  for c in s.toList do
    let n := c.toNat
    let join := (n == 10 && prev == 13) || (prev >= 32 && n >= 32 &&
      (markChar n || n == 8205 || (prev == 8205 && n >= 0x2300) || (flag && flagChar n)))
    if !join && !buf.isEmpty then
      acc := buf :: acc
      buf := ""
    buf := buf.push c
    flag := !flag && flagChar n
    prev := n
  return (if buf.isEmpty then acc else buf :: acc).reverse

def change (up : Bool) (c : Char) : Char := Id.run do
  let n := c.toNat
  if n < 128 then return if up then c.toUpper else c.toLower
  if up then
    if c == 'ß' then return 'ẞ'
    if c == 'ς' then return 'Σ'
    if c == 'ı' then return 'I'
    if c == 'ÿ' then return 'Ÿ'
    if c == 'ſ' then return 'S'
  else
    if c == 'ẞ' then return 'ß'
    if c == 'İ' then return 'i'
    if c == 'Ÿ' then return 'ÿ'
  let m := if up then n - 32 else n
  if within m 192 214 || within m 216 222 || within m 913 929 ||
      within m 931 939 || within m 1040 1071 || within m 0xff21 0xff3a then
    return Char.ofNat (if up then m else m+32)
  if within (if up then n-80 else n) 1024 1039 then
    return Char.ofNat (if up then n-80 else n+80)
  if within n 256 303 || within n 306 311 || within n 313 328 ||
      within n 330 375 || within n 377 382 || within n 0x1e00 0x1e95 then
    let odd := within n 313 328 || within n 377 382
    if (n % 2 == 1) == (up != odd) then
      return Char.ofNat (if up then n-1 else n+1)
  return c

def caseString (up : Bool) (s : String) := s.toList.foldl (fun (r : String) c =>
  if up && c == 'ß' then r ++ "SS"
  else if !up && c == 'İ' then r ++ "i̇"
  else r.push (change up c)) ""

def digit (c : Char) : Bool :=
  c.isDigit || [0x660,0x6f0,0x966,0x9e6,0xe50,0xff10].any fun n => within c.toNat n (n+9)

def letter (c : Char) : Bool :=
  let n := c.toNat
  c.isAlpha || change true c != change false c ||
    within n 0x370 0x52f || within n 0x5d0 0x5ea || within n 0x620 0x64a ||
    within n 0x904 0x939 || within n 0x3041 0x30ff || within n 0x3400 0x9fff ||
    within n 0xac00 0xd7a3 || within n 0x20000 0x3134f

def word (c : Char) : Bool := c == '_' || digit c || letter c || markChar c.toNat

-- Regex combinators use continuations so alternatives and repetitions can
-- backtrack across a subsequent failure without mutating any captures.
structure Cursor where
  rest : List Char
  prev : Option Char := none
  pos : Nat := 0
  size : Nat
  caps : List (Nat × Nat × Nat) := []

def advance (x : Cursor) (c : Char) (cs : List Char) : Cursor :=
  { x with rest := cs, prev := some c, pos := x.pos + c.utf8Size }

abbrev Matcher := Cursor → (Cursor → Option Cursor) → Option Cursor
abbrev PredC := Char → Bool
def emptyM : Matcher := fun x k => k x
def catM (a b : Matcher) : Matcher := fun x k => a x (fun y => b y k)
def altM (a b : Matcher) : Matcher := fun x k => a x k <|> b x k
def testM (p : Cursor → Bool) : Matcher := fun x k => if p x then k x else none
def charM (p : PredC) : Matcher := fun x k =>
  match x.rest with
  | c :: cs => if p c then k (advance x c cs) else none
  | [] => none

def groupM (n : Nat) (m : Matcher) : Matcher := fun x k =>
  m x (fun y => k {y with caps := (n,x.pos,y.pos) :: y.caps})

def timesM (m : Matcher) (lazyQ : Bool) : Nat → Nat → Matcher
  | 0, lo => if lo == 0 then emptyM else fun _ _ => none
  | hi+1, lo => fun x k =>
    let more := fun _ : Unit => m x fun y =>
      if x.pos == y.pos && lo == 0 then k y
      else timesM m lazyQ hi (lo-1) y k
    if lo > 0 then more ()
    else if lazyQ then k x <|> more ()
    else more () <|> k x

structure Flags where
  i : Bool := false
  s : Bool := false
  m : Bool := false
  u : Bool := false

def literal (f : Flags) (c : Char) : PredC :=
  fun d => if f.i then change true c == change true d else c == d

abbrev Parse := Except String
abbrev Chars := List Char

def property (p : String) : Parse PredC :=
  match p with
  | "L" | "Letter" | "Alphabetic" | "alpha" => pure letter
  | "N" | "Nd" | "Number" | "digit" => pure digit
  | "Lu" | "Uppercase" | "upper" => pure fun c => change false c != c
  | "Ll" | "Lowercase" | "lower" => pure fun c => change true c != c
  | "White_Space" | "space" => pure space
  | "M" | "Mark" => pure fun c => markChar c.toNat
  | "Greek" => pure fun c => within c.toNat 0x370 0x3ff
  | "Han" => pure fun c => within c.toNat 0x3400 0x9fff
  | "ASCII" | "ascii" => pure fun c => c.toNat < 128
  | "alnum" => pure fun c => digit c || letter c
  | "word" => pure word
  | "P" | "Punctuation" | "punct" => pure fun c => !space c && !digit c && !letter c
  | _ => throw ("unknown Unicode property: " ++ p)

def throughC (c : Char) (cs : Chars) : Parse (String × Chars) := do
  let a := cs.takeWhile (· != c)
  let _ :: b := cs.drop a.length | throw "unclosed delimiter"
  return (String.ofList a,b)

def escapeC (f : Flags) (cs : Chars) : Parse (PredC × Chars) := do
  let c :: r := cs | throw "incomplete escape sequence"
  if "dDwWsS".toList.contains c then
    let p := if c.toLower == 'd' then digit else if c.toLower == 's' then space else word
    return (fun d => p d != c.isUpper, r)
  if c == 'p' || c == 'P' then
    let (key,tail) ← match r with
      | '{' :: t => throughC '}' t
      | a :: t => pure (String.singleton a,t)
      | [] => throw "missing Unicode property"
    let p ← property key
    return (fun d => p d != (c == 'P'), tail)
  if c == 'x' || c == 'u' || c == 'U' then
    let len := if c == 'x' then 2 else if c == 'u' then 4 else 8
    let (hex,tail) ← match r with
      | '{' :: t => throughC '}' t
      | _ => pure (String.ofList (r.take len), r.drop len)
    if hex.isEmpty || (r.head? != some '{' && hex.length != len) || hex.length > 8 then
      throw "invalid hexadecimal escape"
    let mut n := 0
    for a in hex.toList do
      let some d := "0123456789abcdef".toList.idxOf? a.toLower | throw "invalid hex digit"
      n := 16*n+d
    if n > 0x10ffff || within n 0xd800 0xdfff then throw "invalid Unicode code point"
    return (literal f (Char.ofNat n), tail)
  let d ← match c with
    | 'n' => pure '\n'
    | 't' => pure '\t'
    | 'r' => pure '\r'
    | 'f' => pure (Char.ofNat 12)
    | 'v' => pure (Char.ofNat 11)
    | _ => if c.isAlphanum then throw "unrecognized escape sequence" else pure c
  return (literal f d, r)

def classC (f : Flags) (cs : Chars) : Parse (Matcher × Chars) := do
  let neg := cs.head? == some '^'
  let mut rest := if neg then cs.drop 1 else cs
  let mut ps : List PredC := []
  for _ in [:cs.length] do
    match rest with
    | [] => break
    | ']' :: t =>
      if !ps.isEmpty then return (charM fun c => (ps.any fun p => p c) != neg, t)
      ps := literal f ']' :: ps
      rest := t
    | '[' :: ':' :: t =>
      let (key,tail) ← throughC ':' t
      ps := (← property key) :: ps
      rest := tail.drop 1
    | '\\' :: t =>
      let (p,tail) ← escapeC f t
      ps := p :: ps
      rest := tail
    | a :: '-' :: b :: t =>
      if b == ']' then
        ps := literal f a :: literal f '-' :: ps
        rest := b :: t
      else
        if a > b then throw "invalid character class range"
        let inside := fun c => a ≤ c && c ≤ b
        ps := (fun c => inside c || (f.i && (inside (change true c) || inside (change false c)))) :: ps
        rest := t
    | c :: t =>
      ps := literal f c :: ps
      rest := t
  throw "unclosed character class"

def atomC (f : Flags) (c : Char) (r : Chars) : Parse (Matcher × Chars) := do
  match c with
  | '[' => classC f r
  | '.' => return (charM fun d => f.s || d != '\n',r)
  | '^' => return (testM fun x => x.pos == 0 || (f.m && x.prev == some '\n'),r)
  | '$' => return (testM fun x => x.rest.isEmpty || (f.m && x.rest.head? == some '\n'),r)
  | '\\' =>
    match r with
    | 'A' :: t => return (testM fun x => x.pos == 0,t)
    | 'z' :: t => return (testM fun x => x.rest.isEmpty,t)
    | b :: t =>
      if b == 'b' || b == 'B' then
        return (testM fun x => (x.prev.any word == x.rest.head?.any word) == (b == 'B'), t)
      let (p,t') ← escapeC f r
      return (charM p,t')
    | [] => throw "incomplete escape sequence"
  | '+' | '*' | '?' | '{' => throw "repetition operator missing expression"
  | _ => return (charM (literal f c),r)

def quant (f : Flags) (m : Matcher) (cs : Chars) : Parse (Matcher × Chars) := do
  let mut lo := 0
  let mut hi : Option Nat := none
  let mut rest := cs.drop 1
  match cs with
  | '*' :: _ => pure ()
  | '+' :: _ => lo := 1
  | '?' :: _ => hi := some 1
  | '{' :: t =>
    let (nums,tail) ← throughC '}' t
    rest := tail
    let parts := nums.splitOn ","
    let some n := ((parts.head?).getD "").toNat? | throw "invalid repetition count"
    lo := n
    hi := if parts.length == 1 then some n else (parts[1]?.getD "").toNat?
    if (hi.isNone && parts[1]?.getD "" != "") || parts.length > 2 || hi.any (· < lo) || lo > 10000 then throw "invalid repetition count"
  | _ => return (m,cs)
  let lazyQ := rest.head? == some '?'
  return (fun x k =>
    let bound := x.size - x.pos + lo + 1
    timesM m (lazyQ != f.u) (min (hi.getD bound) bound) lo x k,
    if lazyQ then rest.drop 1 else rest)

def openGroup (f : Flags) (cs : Chars) : Parse (Flags × Bool × Bool × Chars) := do
  let '?' :: r := cs | return (f,true,false,cs)
  match r with
  | 'P' :: '<' :: t | '<' :: t =>
    let (_,tail) ← throughC '>' t
    return (f,true,false,tail)
  | _ =>
    let mut g := f
    let mut on := true
    let mut n := 0
    for c in r do
      n := n+1
      match c with
      | ':' | ')' => return (g,false,c == ')',r.drop n)
      | '-' => on := false
      | 'i' => g := {g with i := on}
      | 'm' => g := {g with m := on}
      | 's' => g := {g with s := on}
      | 'U' => g := {g with u := on}
      | _ => throw "unrecognized flag"
    throw "unclosed group"

-- Each descent consumes a token. Group numbers are allocated on opening.
def parseRE : Nat → Flags → Chars → Nat → Matcher → Parse (Matcher × Nat × Chars)
  | 0, _, _, _, _ => throw "invalid regular expression"
  | fuel+1, f, cs, n, acc => do
    match cs with
    | [] | ')' :: _ => return (acc,n,cs)
    | '|' :: r =>
      let (b,j,t) ← parseRE fuel f r n emptyM
      return (altM acc b,j,t)
    | '(' :: r =>
      let (g,cap,global,t) ← openGroup f r
      if global then return ← parseRE fuel g t n acc
      let (b,j,')' :: tail) ← parseRE fuel g t (if cap then n+1 else n) emptyM
        | throw "unclosed group"
      let (m,left) ← quant f (if cap then groupM n b else b) tail
      parseRE fuel f left j (catM acc m)
    | c :: r =>
      let (a,t) ← atomC f c r
      let (m,left) ← quant f a t
      parseRE fuel f left n (catM acc m)

def regex (p : String) : Parse (Matcher × Nat) := do
  let (m,n,[]) ← parseRE (p.length+1) {} p.toList 0 emptyM | throw "unopened group"
  return (m,n)

def compilePat : Val → Parse (Matcher × Nat)
  | .nil => pure (charM space,0)
  | .str p =>
    let chars := p.toList
    let last := chars.getLast?
    let len := chars.length
    pure (fun x k => if chars.isPrefixOf x.rest then
      k {x with rest := x.rest.drop len, prev := last <|> x.prev,
                pos := x.pos+p.utf8ByteSize}
      else none,0)
  | v@(.obj "regex" s _) => regex (v.get "pattern" (.str s)).string
  | v => throw ("expected str or regex, found " ++ v.kind)

structure Hit where
  start : Nat
  stop : Nat
  captures : List Val

def Hit.text (s : String) (h : Hit) := part s h.start h.stop
def Hit.value (s : String) (h : Hit) : Val :=
  .dict [("start",.int h.start), ("end",.int h.stop),
    ("text",.str (h.text s)), ("captures",.arr h.captures)]

-- Suppress a zero-width match directly following a non-empty one; otherwise
-- an empty hit advances by one scalar, not one byte.
def hits (s : String) (pat : Val) (limit : Nat) : Parse (List Hit) := do
  let (m,n) ← compilePat pat
  let mut x : Cursor := {rest := s.toList, size := s.utf8ByteSize}
  let mut last := s.utf8ByteSize+1
  let mut out := []
  let mut count := 0
  for _ in [:(s.length+1)*2] do
    if count >= limit then break
    if let some y := m x some then
      if y.pos != last then
        let caps := (List.range n).map fun i =>
          match y.caps.lookup i with
          | some (a,b) => Val.str (part s a b)
          | none => Val.nil
        out := (⟨x.pos,y.pos,caps⟩ : Hit) :: out
        last := y.pos
        count := count+1
        if y.pos > x.pos then
          x := {y with caps := []}
          continue
    let c :: cs := x.rest | break
    x := advance x c cs
  return out.reverse

def contains (s : String) (pat : Val) : Bool :=
  pat.kind != "none" && (hits s pat 1).toOption.any (!·.isEmpty)

def splitParts (s : String) (hs : List Hit) (skipEmpty : Bool) : Val := Id.run do
  let mut a := 0
  let mut out := []
  for h in hs do
    if !skipEmpty || h.start > a then
      out := Val.str (part s a h.start) :: out
    a := h.stop
  if !skipEmpty || a < s.utf8ByteSize then
    out := Val.str (part s a s.utf8ByteSize) :: out
  return .arr out.reverse

def trimHits (s : String) (hs : List Hit) (named : Fields) : Result := do
  let side := ((named.lookup "at").getD .nil).string
  let many := ((named.lookup "repeat").getD (.bool true)).string != "false"
  let mut a := 0
  let mut b := s.utf8ByteSize
  if side != "end" then
    for h in hs do
      if h.start != a then break
      a := h.stop
      if !many then break
  if side != "start" then
    for h in hs.reverse do
      if h.stop != b || h.start < a then break
      b := h.start
      if !many then break
  return .str (part s a b)

def replaceHits (s : String) (hs : List Hit) (v : Val)
    (call : Val → List Val → Result) : Result := do
  if v.kind != "str" && v.kind != "function" then
    throw ("expected str or function, found " ++ v.kind)
  let mut out := ""
  let mut a := 0
  for h in hs do
    let w ← if v.kind == "str" then pure v else call v [h.value s]
    let .str r := w | throw ("expected str, found " ++ w.kind)
    out := out ++ part s a h.start ++ r
    a := h.stop
  return .str (out ++ part s a s.utf8ByteSize)

def index (s : String) (i : Int) (allowEnd : Bool) : Parse Nat := do
  let n := s.utf8ByteSize
  let j := if i < 0 then i+n else i
  if j < 0 || j.toNat > n || (!allowEnd && j.toNat == n) then
    throw s!"string index out of bounds (index: {i}, len: {n})"
  if let some c := s.toUTF8[j.toNat]? then
    if within c.toNat 128 191 then throw s!"byte index {j} is not a character boundary"
  return j.toNat

def slice (s : String) (args : List Val) (named : Fields) : Result := do
  let some (.int i) := args.head? | throw "expected integer start index"
  let a ← index s i true
  let b ← match args[1]?.getD .nil, named.lookup "count" with
    | .nil, none => pure s.utf8ByteSize
    | .int j, none => index s j true
    | .nil, some (.int k) =>
      if k < 0 then throw "count must be non-negative"
      index s (a+k) true
    | _, some _ => throw "cannot specify both end and count"
    | _, _ => throw "expected integer end index"
  return .str (part s a (max a b))

def toUnicode (s : String) : Result :=
  match s.toList with
  | [c] => .ok (.int c.toNat)
  | _ => .error "expected exactly one character"

-- Common canonical Latin compositions, with corresponding decompositions.
def accents : List (Char × String × String) :=
  [('́',"ACEILNORSUYZaceilnorsuyz","ÁĆÉÍĹŃÓŔŚÚÝŹáćéíĺńóŕśúýź"),
   ('̀',"AEIOUaeiou","ÀÈÌÒÙàèìòù"), ('̈',"AEIOUYaeiouy","ÄËÏÖÜŸäëïöüÿ"),
   ('̂',"AEIOUaeiou","ÂÊÎÔÛâêîôû"), ('̃',"ANOano","ÃÑÕãñõ"),
   ('̧',"CScs","ÇŞçş"), ('̊',"Aa","Åå"), ('̌',"CDELRSTZcdelrstz","ČĎĚĽŘŠŤŽčďěľřšťž")]

def normalize (s form : String) : Result := do
  if !["nfc","nfd","nfkc","nfkd"].contains form then throw "invalid normalization form"
  let mut r := s
  if form.startsWith "nfk" then
    r := (((r.replace "ſ" "s").replace "ﬁ" "fi").replace "ﬂ" "fl").replace "ﬀ" "ff"
  for (c,plain,joined) in accents do
    for a in plain.toList, b in joined.toList do
      let x := (String.singleton a).push c
      let y := String.singleton b
      r := if form.endsWith "d" then r.replace y x else r.replace x y
  return .str r

def patternMethod (s name : String) (args : List Val) (named : Fields)
    (call : Val → List Val → Result) : Result := do
  let p := args.head?.getD .nil
  if p.kind == "none" && name != "split" && name != "trim" then
    throw "expected str or regex"
  let mut limit := if ["find","position","match","contains","starts-with"].contains name then
    1 else s.length+1
  if name == "replace" then
    if let some v := named.lookup "count" then
      let .int i := v | throw "expected integer"
      if i < 0 then throw "count must be non-negative"
      limit := i.toNat
  let hs ← hits s p limit
  match name with
  | "contains" => return .bool (!hs.isEmpty)
  | "starts-with" => return .bool (hs.head?.any (·.start == 0))
  | "ends-with" =>
    if let .str t := p then return .bool (s.endsWith t)
    return .bool (hs.getLast?.any (·.stop == s.utf8ByteSize))
  | "find" => return (hs.head?.map fun h => Val.str (h.text s)).getD .nil
  | "position" => return (hs.head?.map fun h => Val.int h.start).getD .nil
  | "match" => return (hs.head?.map (Hit.value s)).getD .nil
  | "matches" => return .arr (hs.map (Hit.value s))
  | "trim" => trimHits s hs named
  | "split" => return splitParts s hs (p.kind == "none")
  | "replace" =>
    let some v := args[1]? | throw "missing argument: replacement"
    replaceHits s hs v call
  | _ => throw ("type str has no method " ++ name)

def fallback (named : Fields) (e : String) : Result :=
  match named.lookup "default" with
  | none => .error e
  | some d => .ok d

def method (s : String) (name : String) (args : List Val) (named : Fields)
    (call : Val → List Val → Result) : Result := do
  match name with
  | "len" => return .int s.utf8ByteSize
  | "first" | "last" =>
    let gs := clusters s
    let some g := (if name == "first" then gs.head? else gs.getLast?)
      | return ← fallback named "string is empty"
    return .str g
  | "at" =>
    let some (.int i) := args.head? | throw "expected integer index"
    match index s i false with
    | .ok a =>
      return .str (((clusters (part s a s.utf8ByteSize)).head?).getD "")
    | .error e => return ← fallback named (if e.startsWith "string index out" then "no default value was specified and " ++ e else e)
  | "slice" => slice s args named
  | "to-unicode" => toUnicode s
  | "codepoints" => return .arr (s.toList.map fun c => .str (String.singleton c))
  | "clusters" => return .arr ((clusters s).map Val.str)
  | "rev" => return .str (String.join (clusters s).reverse)
  | "normalize" => normalize s ((named.lookup "form").getD (.str "nfc")).string
  | "contains" | "starts-with" | "ends-with" | "find" | "position" | "match" | "matches" | "trim" | "split" | "replace" => patternMethod s name args named call
  | _ => throw ("type string has no method \x60" ++ name ++ "\x60")

def makeRegex (s : String) : Result := do
  if let .error e := regex s then
    let i := if e.contains "class" then ((s.splitOn "[").headD "").length else 0
    throw ("regex parse error:\n    " ++ s ++ "\n    " ++ String.ofList (List.replicate i ' ') ++ "^\nerror: " ++ e)
  let q := (((s.replace "\\" "\\\\").replace "\"" "\\\"").replace "\n" "\\n").replace "\t" "\\t"
  return .obj "regex" ("regex(\"" ++ q ++ "\")") [("pattern",.str s)]

def fromUnicode (i : Int) : Result :=
  if i < 0 || i > 0x10ffff || within i.toNat 0xd800 0xdfff then
    .error "invalid Unicode code point"
  else .ok (.str (String.singleton (Char.ofNat i.toNat)))

def builtin (name : String) (args : List Val) (named : Fields) : Option Result :=
  let v := args.head?.getD .nil
  match name with
  | "regex" => some (match v with
    | .str s => makeRegex s
    | _ => .error ("expected str, found " ++ v.kind))
  | "lower" | "upper" => some (match v with
    | .str s => .ok (.str (caseString (name == "upper") s))
    | .obj "content" .. => .ok (content name [("body",v)])
    | _ => .error ("expected str or content, found " ++ v.kind))
  | "str.from-unicode" => some (match v with
    | .int i => fromUnicode i
    | _ => .error ("expected integer, found " ++ v.kind))
  | _ =>
    if name.startsWith "str." then
      match v with
      | .str s => some (method s (name.drop 4).toString (args.drop 1) named
          (fun _ _ => .error "callback unavailable"))
      | _ => some (.error ("expected str, found " ++ v.kind))
    else none

end Ty.Strings

