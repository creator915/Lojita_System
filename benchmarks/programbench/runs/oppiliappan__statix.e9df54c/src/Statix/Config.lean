import Statix.Types
namespace Statix.Config

structure ConfigData where
  disabled : List String := []
  ignore : List String := []
  deriving Inhabited, Repr, BEq

private inductive Atom where
  | char (c : Char)
  | one
  | star
  | deep
  | dirs
  | cls (neg : Bool) (ranges : List (Nat × Nat))
  deriving Inhabited

private inductive GTok where
  | atom (a : Atom)
  | lbrace | rbrace | comma

private def errClass : String := "unclosed character class; missing ']'"
private def errGroup : String := "unclosed alternate group; missing '}' (maybe escape '{' with '[{]'?)"

-- The first ']' in a class is an element, not a delimiter.
private def classEnd (first : Bool) (acc : List Char) :
    List Char → List Char × Option (List Char)
  | [] => (acc.reverse,none)
  | c :: cs =>
    if c == ']' && !first then (acc.reverse,some cs)
    else classEnd false (c :: acc) cs

private def classRanges (acc : List (Nat × Nat)) : List Char → Except String (List (Nat × Nat))
  | '-' :: b :: cs => do
    match acc with
    | [] => classRanges [('-'.toNat,'-'.toNat)] (b::cs)
    | (a,_) :: rest =>
      if a > b.toNat then throw ("invalid range; '" ++ String.singleton (Char.ofNat a) ++ "' > '" ++ String.singleton b ++ "'")
      classRanges ((a,b.toNat) :: rest) cs
  | c :: cs => classRanges ((c.toNat,c.toNat) :: acc) cs
  | [] => return acc

-- In a byte glob, UTF-8 endpoints contribute their encoded bytes to the
-- bracket expression. The dash spans the last byte on the left and the first
-- byte on the right.
private def byteRanges (r : Nat × Nat) : List (Nat × Nat) :=
  let enc := fun n => ((String.singleton (Char.ofNat n)).toUTF8.data.toList.map UInt8.toNat)
  let a := enc r.1
  let b := enc r.2
  if r.1 == r.2 then a.map (fun v => (v,v))
  else a.dropLast.map (fun v => (v,v)) ++ [(a.getLast?.getD 0,b.headD 0)] ++
    (b.drop 1).map (fun v => (v,v))

private def tokens : Nat → Bool → Bool → List Char → Except String (List GTok)
  | 0, _, _, _ => .error errGroup
  | _+1, _, group, [] => if group then .error errGroup else .ok []
  | n+1, prev, group, c :: cs => do
    match c, cs with
    | '\\', [] => throw "dangling '\\'"
    | '\\', d :: ds => return (.atom (.char d)) :: (← tokens n (d == '/') group ds)
    | '*', '*' :: '/' :: ds =>
      if prev then return (.atom .dirs) :: (← tokens n true group ds)
      return (.atom .star) :: (.atom (.char '/')) :: (← tokens n true group ds)
    | '*', ['*'] =>
      return (.atom (if prev then .deep else .star)) :: (← tokens n false group [])
    | '*', ds => return (.atom .star) :: (← tokens n false group ds)
    | '?', ds => return (.atom .one) :: (← tokens n false group ds)
    | '[', ds =>
      let neg := ds.head? == some '!' || ds.head? == some '^'
      let (members, rest?) := classEnd true [] (if neg then ds.drop 1 else ds)
      let ranges ← classRanges [] members
      let some rest := rest? | throw errClass
      return (.atom (.cls neg (ranges.flatMap byteRanges))) :: (← tokens n false group rest)
    | '{', ds =>
      if group then throw "nested alternate groups are not allowed"
      return .lbrace :: (← tokens n true true ds)
    | '}', ds => return (if group then [.rbrace] else []) ++ (← tokens n false false ds)
    | ',', ds =>
      return (if group then .comma else .atom (.char ',')) :: (← tokens n group group ds)
    | d, ds => return (.atom (.char d)) :: (← tokens n (c == '/') group ds)

private inductive Piece where
  | single (a : Atom)
  | choice (as : List (List Atom))

private structure Pieces where
  parts : List Piece := []
  inside : Bool := false
  branch : List Atom := []
  alts : List (List Atom) := []

private def gather (s : Pieces) : GTok → Pieces
  | .lbrace => {s with inside := true, branch := [], alts := []}
  | .rbrace => {s with inside := false, parts := .choice ((s.branch.reverse :: s.alts).filter (!·.isEmpty)) :: s.parts}
  | .comma => {s with branch := [], alts := s.branch.reverse :: s.alts}
  | .atom a => if s.inside then {s with branch := a :: s.branch}
               else {s with parts := .single a :: s.parts}

private structure Rule where
  parts : List Piece
  neg : Bool
  skipDot : Bool
  dirOnly : Bool

private def trailingBlank (c : Char) : Bool :=
  let u := c.toNat
  (u >= 9 && u <= 13) || u == 32 || u == 133 || u == 160 || u == 5760 ||
    (u >= 8192 && u <= 8202) || u == 8232 || u == 8233 || u == 8239 || u == 8287 || u == 12288

private def cleanPat (p : String) : String :=
  if p.endsWith "\\ " then p else String.ofList ((p.toList.reverse.dropWhile trailingBlank).reverse)

private def compileRule (s : String) : Except String (Option Rule) := do
  let p := cleanPat s
  if p == "" || p.startsWith "#" then return none
  let neg := p.startsWith "!"
  let p := if neg then (p.drop 1).toString else p
  let anchored := p.startsWith "/"
  let p := if anchored then (p.drop 1).toString else p
  let dirOnly := p.endsWith "/"
  let p := if dirOnly then (p.dropEnd 1).toString else p
  if p == "" then return none
  let ts ← tokens (p.length+1) true false p.toList
  let parts := (ts.foldl gather {}).parts.reverse
  let below := !anchored && !p.contains '/'
  let dotPat := if p.startsWith "**/" then (p.drop 3).toString else p
  let dotLit := dotPat == "." || dotPat == "\\." || dotPat == "*."
  let skipDot := dotLit && (below || p.startsWith "**/")
  return some ⟨(if below then [Piece.single .dirs] else []) ++ parts, neg, skipDot, dirOnly⟩

/-- Return the complete diagnostic, including the final newline. -/
def validateGlobs : List String → Option String
  | [] => none
  | p :: ps => match compileRule p with
    | .error e => some ("config error: error parsing ignore list " ++ "\x60error parsing glob '" ++ cleanPat p ++ "': " ++ e ++ "\x60\n")
    | .ok _ => validateGlobs ps

-- A boolean at index i means the first i path bytes are reachable. Group
-- branches join pointwise; stars compute a closure in one left-to-right pass.
private abbrev States := Array Bool

private def move (bs : Array UInt8) (dp : States) (accept : Nat → Bool) : States := Id.run do
  let mut out := #[false]
  for i in [:bs.size] do
    out := out.push (dp[i]! && accept bs[i]!.toNat)
  return out

private def starMove (bs : Array UInt8) (dp : States) (any slashEnd : Bool) : States := Id.run do
  let mut reach := dp[0]!
  let mut out := #[reach]
  for i in [:bs.size] do
    let slash := bs[i]! == 47
    let next := dp[i+1]! || (reach && (any || !slash))
    out := out.push (next && (!slashEnd || slash || dp[i+1]!))
    reach := next
  return out

private def stepAtom (bs : Array UInt8) (dp : States) : Atom → States
  | .char c => (String.singleton c).toUTF8.data.foldl
      (fun acc b => move bs acc (· == b.toNat)) dp
  | .one => move bs dp (· != 47)
  | .cls n rs => move bs dp fun b => (rs.any fun (lo,hi) => lo ≤ b && b ≤ hi) != n
  | .star => starMove bs dp false false
  | .deep => starMove bs dp true false
  | .dirs => starMove bs dp true true

private def stepPiece (bs : Array UInt8) (dp : States) : Piece → States
  | .single a => stepAtom bs dp a
  | .choice [] => dp
  | .choice (b :: rest) => rest.foldl (fun acc branch =>
      let rhs := branch.foldl (stepAtom bs) dp
      acc.zipWith (· || ·) rhs) (b.foldl (stepAtom bs) dp)

private def Rule.matches (r : Rule) (p : String) (isDir : Bool) : Bool := Id.run do
  if r.dirOnly && !isDir then return false
  let path := if p.startsWith "./" then (p.drop 2).toString else p
  if r.skipDot && (path == "." || path.endsWith "/.") then return false
  let bs := path.toUTF8.data
  let dp := #[true] ++ Array.replicate bs.size false
  return (r.parts.foldl (stepPiece bs) dp)[bs.size]!

/-- Test ordered ignore/negation patterns on *one walk entry*. Prune ignored
    directories in the walker (do not filter leaves after a full traversal). -/
def ignored (pats : List String) (path : String) (isDir : Bool := false) : Bool :=
  pats.foldl (fun skip p => match compileRule p with
    | .ok (some r) => if r.matches path isDir then !r.neg else skip
    | _ => skip) false

def globMatch (pattern path : String) : Bool := ignored [pattern] path (path.endsWith "/")

/-- CLI rules precede config rules: the config is the last word. -/
def mergeIgnore (gitLines cli : List String) (cfg : ConfigData) (unrestricted : Bool := false) : List String :=
  (if unrestricted then [] else gitLines ++ [".git"]) ++ cli ++ cfg.ignore




-- A token retains its scalar position. Diagnostics count bytes, not scalars;
-- CRLF is one newline, and an initial UTF-8 BOM is skipped but occupies columns.
private structure Fault where
  pos : Nat
  why : String
  deriving Inhabited

private abbrev P (α : Type) := Except Fault α

private def failAt {α : Type} (pos : Nat) (why : String) : P α := .error ⟨pos,why⟩

private def formatFault (source : String) (f : Fault) : String :=
  let (line,col) := (source.toList.take f.pos).foldl (fun (l,k) c =>
    if c == '\n' then (l+1,1) else (l,k+c.utf8Size)) (1,1)
  "config error: unable to parse config file: " ++ f.why ++
    " at line " ++ toString line ++ " column " ++ toString col ++ "\n"

private def qt (s : String) := "\x60" ++ s ++ "\x60"
private def hexEsc (c : Char) : String :=
  "\\u{" ++ (String.ofList (Nat.toDigits 16 c.toNat)).toLower ++ "}"
private def debugHidden (c : Char) : Bool :=
  let n := c.toNat
  (n >= 0x7f && n <= 0x9f) || (n > 32 && trailingBlank c) || n == 0xad ||
    (n >= 0x300 && n <= 0x36f) || (n >= 0x200b && n <= 0x200f) ||
    (n >= 0x202a && n <= 0x202e) || (n >= 0x2060 && n <= 0x206f) ||
    (n >= 0xe000 && n <= 0xf8ff) || (n >= 0xfdd0 && n <= 0xfdef) ||
    (n >= 0xfe00 && n <= 0xfe0f) || n == 0xfeff || n % 0x10000 >= 0xfffe ||
    (n >= 0xe0100 && n <= 0xe01ef) || n >= 0xf0000

private def showChar (c : Char) (debugString := false) : String :=
  if c == '\\' then "\\\\" else if c == '"' then "\\\"" else
  if c == '\'' && !debugString then "\\'" else
  if c == '\t' then "\\t" else if c == '\r' then "\\r" else if c == '\n' then "\\n" else
  if c.toNat == 0 && debugString then "\\0" else
  if c.toNat < 32 || debugHidden c || (!debugString && c.toNat > 126) then hexEsc c
  else String.singleton c

private def dbgString (s : String) : String := "\"" ++ String.join (s.toList.map (fun c => showChar c true)) ++ "\""
private def spc (c : Char) := c == ' ' || c == '\t'
private def wordChar (c : Char) := c.isAlphanum || c == '_' || c == '-'
private def validChar (c : Char) := c == '\t' || (c.toNat >= 32 && c.toNat != 127)

private inductive Kind where
  | white | nl | comment | eof | bad | word | str | multi
  | eqs | dot | comma | lsq | rsq | lcur | rcur | plus | colon
  deriving BEq, Inhabited

private def Kind.desc : Kind → String
  | .white => "whitespace"
  | .nl => "a newline"
  | .eof => "eof"
  | .comment => "a comment"
  | .bad => "an invalid token"
  | .word => "an identifier"
  | .str | .multi => "a string"
  | .eqs => "an equals"
  | .lsq => "a left bracket"
  | .rsq => "a right bracket"
  | .lcur => "a left brace"
  | .rcur => "a right brace"
  | .dot => "a period"
  | .comma => "a comma"
  | .plus => "a plus"
  | .colon => "a colon"

private structure Tok where
  k : Kind := .eof
  pos : Nat := 0
  s : String := ""
  deriving Inhabited

private abbrev Toks := List Tok
private def head (ts : Toks) := ts.headD {}
private def spaces (ts : Toks) := ts.dropWhile (fun t => t.k == .white)
private def trivia (ts : Toks) := ts.dropWhile (fun t => t.k == .white || t.k == .nl || t.k == .comment)
private def expected {α : Type} (t : Tok) (what : String) : P α :=
  failAt t.pos (if t.k == .bad then t.s else "expected " ++ what ++ ", found " ++ t.k.desc)
private def demand (ts : Toks) (k : Kind) : P Toks :=
  if (head ts).k == k then .ok (ts.drop 1) else expected (head ts) k.desc

private def digitOf (c : Char) : Nat :=
  if c >= '0' && c ≤ '9' then c.toNat - '0'.toNat
  else if c >= 'a' && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if c >= 'A' && c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 16

private def hexPart (start pos : Nat) (n : Nat) (cs : List Char) : P Nat := do
  let mut acc := 0
  for i in [:n] do
    let some c := cs[i]? | failAt start "unterminated string"
    let d := digitOf c
    if d == 16 then return ← failAt (pos+i) ("invalid hex escape character in string: " ++ qt (showChar (if c == '\r' && cs[i+1]? == some '\n' then '\n' else c)))
    acc := acc*16+d
  return acc

private def oneEsc : Char → Option Char
  | '\\' => some '\\' | '"' => some '"'
  | 'r' => some '\r' | 'n' => some '\n' | 't' => some '\t'
  | 'b' => some (Char.ofNat 8) | 'f' => some (Char.ofNat 12)
  | _ => none

private def leadingNl : List Char → Nat
  | '\n' :: _ => 1 | '\r' :: '\n' :: _ => 2 | _ => 0

private def contWs : List Char → Nat
  | '\r' :: '\n' :: cs => 2 + contWs cs
  | c :: cs => if c == '\n' || spc c then 1 + contWs cs else 0
  | [] => 0

private def continuation (cs : List Char) : Nat :=
  let (h,rest) := cs.span spc
  let nl := leadingNl rest
  if nl == 0 then 0 else
    h.length + nl + contWs (rest.drop nl)

private structure Quoted where
  value : String
  rest : List Char
  pos : Nat

private def stringBody (q : Char) (multi : Bool) (start : Nat) :
    Nat → Nat → List Char → List Char → P Quoted
  | 0, _, _, _ => failAt start "unterminated string"
  | _+1, _, [], _ => failAt start "unterminated string"
  | n+1, p, c :: cs, acc => do
    if c == q then
      if !multi then return ⟨String.ofList acc.reverse,cs,p+1⟩
      if cs[0]? == some q && cs[1]? == some q then
        let tail := cs.drop 2
        let extra := ((tail.take 2).takeWhile (· == q)).length
        return ⟨String.ofList ((List.replicate extra q ++ acc).reverse),tail.drop extra,p+3+extra⟩
      return ← stringBody q multi start n (p+1) cs (c::acc)
    if c == '\\' && q == '"' then
      let d::ds := cs | failAt start "unterminated string"
      if multi && (spc d || d == '\n' || d == '\r') then
        let k := continuation cs
        if k > 0 then return ← stringBody q multi start n (p+1+k) (cs.drop k) acc
      if d == 'u' || d == 'U' then
        let k := if d == 'u' then 4 else 8
        let cp ← hexPart start (p+2) k ds
        if cp > 0x10ffff || (cp >= 0xd800 && cp <= 0xdfff) then
          return ← failAt (p+1) ("invalid escape value: " ++ qt (toString cp))
        return ← stringBody q multi start n (p+2+k) (ds.drop k) (Char.ofNat cp :: acc)
      let some v := oneEsc d | failAt (p+1) ("invalid escape character in string: " ++ qt (showChar (if d == '\r' && ds.head? == some '\n' then '\n' else d)))
      return ← stringBody q multi start n (p+2) ds (v :: acc)
    let k := leadingNl (c::cs)
    if k != 0 then
      if multi then return ← stringBody q multi start n (p+k) (cs.drop (k-1)) ('\n'::acc)
      return ← failAt p "newline in string found"
    if !validChar c then return ← failAt p ("invalid character in string: " ++ qt (showChar c))
    return ← stringBody q multi start n (p+1) cs (c::acc)

private def punct : Char → Option Kind
  | '=' => some .eqs | ',' => some .comma | '.' => some .dot
  | '+' => some .plus | ':' => some .colon | '[' => some .lsq
  | ']' => some .rsq | '{' => some .lcur | '}' => some .rcur | _ => none

private def lexAux : Nat → Nat → List Char → Toks → Toks
  | 0, p, _, acc | _+1, p, [], acc => (⟨.eof,p,""⟩ :: acc).reverse
  | n+1, p, c::cs, acc =>
    if c == '"' || c == '\'' then
      let multi := cs[0]? == some c && cs[1]? == some c
      let k := if multi then 2 + leadingNl (cs.drop 2) else 0
      match stringBody c multi p (n+1) (p+1+k) (cs.drop k) [] with
      | .error f => (⟨.bad,f.pos,f.why⟩ :: acc).reverse
      | .ok s => lexAux n s.pos s.rest (⟨if multi then .multi else .str,p,s.value⟩ :: acc)
    else if wordChar c then
      let (tail,rest) := cs.span wordChar
      lexAux n (p+1+tail.length) rest (⟨.word,p,String.ofList (c::tail)⟩ :: acc)
    else if spc c then
      let (tail,rest) := cs.span spc
      lexAux n (p+1+tail.length) rest (⟨.white,p,String.ofList (c::tail)⟩ :: acc)
    else if leadingNl (c::cs) != 0 then
      let k := leadingNl (c::cs)
      lexAux n (p+k) (cs.drop (k-1)) (⟨.nl,p,""⟩ :: acc)
    else if c == '#' then
      let (tail,rest) := cs.span (fun d => d == '\t' || d.toNat >= 32)
      lexAux n (p+1+tail.length) rest (⟨.comment,p,""⟩ :: acc)
    else match punct c with
      | some k => lexAux n (p+1) cs (⟨k,p,""⟩ :: acc)
      | none => (⟨.bad,p,"unexpected character found: " ++ qt (showChar c)⟩ :: acc).reverse

private def lex (s : String) : Toks :=
  let cs := s.toList
  let bom := if cs.head? == some (Char.ofNat 0xfeff) then 1 else 0
  lexAux (cs.length+1) bom (cs.drop bom) []


private inductive Val where
  | str (pos : Nat) (s : String)
  | scalar (pos : Nat) (desc : String)
  | obj (pos : Nat)
  | arr (pos : Nat) (items : List Val)
  deriving Inhabited

private def Val.pos : Val → Nat
  | .str p _ | .scalar p _ | .obj p | .arr p _ => p

private def Val.desc : Val → String
  | .str _ s => "string " ++ dbgString s
  | .scalar _ d => d
  | .obj _ => "map"
  | .arr .. => "sequence"

private def dateWord (start : Nat) (ts : Toks) : P Toks :=
  if (head ts).k == .word then return ts.drop 1
  else if (head ts).k == .bad then failAt (head ts).pos (head ts).s
  else failAt start "invalid date"

private def dateTail (ts : Toks) (start : Nat) : P (Val × Toks) := do
  let mut rest := ts
  if (head rest).k == .white && (head rest).s == " " && (head (rest.drop 1)).k == .word then
    rest := rest.drop 2
  if (head rest).k == .colon then
    rest ← dateWord start (rest.drop 1)
    rest ← demand rest .colon
    rest ← dateWord start rest
    if (head rest).k == .dot then rest ← dateWord start (rest.drop 1)
    if (head rest).k == .plus then
      rest ← dateWord start (rest.drop 1)
      rest ← demand rest .colon
      rest ← dateWord start rest
    else if (head rest).k == .colon then rest ← dateWord start (rest.drop 1)
  return (.obj start, rest)

private def numFail {α : Type} (pos : Nat) : P α := failAt pos "invalid number"

private def digits (s : String) (radix pos : Nat) : P String := do
  if s.isEmpty || s.startsWith "_" || s.endsWith "_" || s.contains "__" then return ← numFail pos
  let ds := s.replace "_" ""
  if !ds.toList.all (fun c => digitOf c < radix) then return ← numFail pos
  return ds

private def intVal (s : String) (radix : Nat) : Nat :=
  s.toList.foldl (fun acc d => acc*radix + digitOf d) 0

private def zeros (n : Nat) : String := String.ofList (List.replicate n '0')

-- Round the exact parsed rational to binary64, then choose its shortest
-- round-tripping decimal for type errors. No floating-point I/O is needed.
private def scaled (n d base : Nat) (pow : Int) : Nat × Nat :=
  if pow >= 0 then (n * base^pow.natAbs,d) else (n,d * base^pow.natAbs)

private def nearest (n d : Nat) (even : Bool) : Nat :=
  let q := n / d
  let r2 := n % d * 2
  if r2 > d || (r2 == d && (!even || q % 2 == 1)) then q+1 else q

private def scaleOrder (n d base : Nat) (trial : Int) : Int :=
  let (a,b) := scaled n d base (-trial)
  if a < b then trial-1 else trial

private def binaryPair (n d : Nat) : Nat × Int :=
  if n == 0 then (0,-1074)
  else
    let e := scaleOrder n d 2 ((n.log2 : Int) - d.log2)
    let qpow := max (-1074 : Int) (e-52)
    let (a,b) := scaled n d 2 (-qpow)
    let m := nearest a b true
    if m >= 9007199254740992 then (m/2,qpow+1) else (m,qpow)

private def decimalText (m : Nat) (pow : Int) : String :=
  let digits := toString m
  if pow >= 0 then digits ++ zeros pow.natAbs else
    let k := pow.natAbs
    let (a,b) := if k >= digits.length then ("0", zeros (k-digits.length) ++ digits)
                 else ((digits.take (digits.length-k)).toString, (digits.drop (digits.length-k)).toString)
    let b := String.ofList ((b.toList.reverse.dropWhile (· == '0')).reverse)
    a ++ (if b.isEmpty then "" else "." ++ b)

private def shortest (target : Nat × Int) : String := Id.run do
  let (n,d) := scaled target.1 1 2 target.2
  let order := scaleOrder n d 10 (((toString n).length : Int) - (toString d).length)
  for k in [:17] do
    let pow := order - k
    let (a,b) := scaled n d 10 (-pow)
    let m := nearest a b false
    let other := if m*b <= a then m+1 else m-1
    for candidate in [m,other] do
      let (u,v) := scaled candidate 1 10 pow
      if binaryPair u v == target then return decimalText candidate pow
  return "0"

private def renderDecimal (neg : Bool) (whole frac : String) (exp : Int) (pos : Nat) : P String := do
  let sign := if neg then "-" else ""
  let sig := String.ofList ((whole ++ frac).toList.dropWhile (· == '0'))
  if sig.isEmpty then return sign ++ "0"
  let pow := exp - frac.length
  let order : Int := (sig.length : Int) + pow - 1
  if order > 308 then return ← numFail pos
  if order < -324 then return sign ++ "0"
  let (a,b) := scaled (intVal sig 10) 1 10 pow
  let binary := binaryPair a b
  if binary.2 > 971 then return ← numFail pos
  return sign ++ (if binary.1 == 0 then "0" else shortest binary)

private def componentDigits (s : String) (partPos wholePos : Nat) : P String := do
  let (pref,rest) := s.toList.span (fun c => c.isDigit || c == '_')
  let ds ← digits (String.ofList pref) 10 partPos
  if !rest.isEmpty then return ← numFail wholePos
  return ds

private def splitE (s : String) : String × Option String :=
  let (a,b) := s.toList.span (fun c => c != 'e' && c != 'E')
  (String.ofList a, if b.isEmpty then none else some (String.ofList (b.drop 1)))

private def parseNumber (ts : Toks) (start : Nat) : P (Val × Toks) := do
  let t := head ts
  if t.k == .bad then return ← failAt t.pos t.s
  if t.k != .word then return ← numFail t.pos
  let neg := t.s.startsWith "-"
  let body := if neg then (t.s.drop 1).toString else t.s
  let intBound := if neg then 9223372036854775808 else 9223372036854775807
  let mut rest := ts.drop 1
  if body == "inf" || body == "nan" then
    return (.scalar start ("floating point " ++ qt (if body == "inf" then t.s else "NaN")),rest)
  let radix := if t.s.startsWith "0x" then 16 else if t.s.startsWith "0o" then 8
               else if t.s.startsWith "0b" then 2 else 10
  if radix != 10 then
    let ds ← digits (t.s.drop 2).toString radix (t.pos+2)
    let u := intVal ds radix
    if u > intBound then return ← numFail (t.pos+2)
    return (.scalar start ("integer " ++ qt (toString u)),rest)
  if (body.contains '-' && !(body.contains "e-" || body.contains "E-")) || (head rest).k == .colon then
    return ← dateTail rest start
  let (intPart,e0) := splitE body
  if intPart.startsWith "0" then
    let tail := intPart.toList.drop 1
    let gap := if tail.head? == some '_' then 1 else 0
    if (tail.drop gap).head?.any Char.isDigit then
      return ← numFail (t.pos + (if neg then 1 else 0) + 1 + gap)
  let iDigits ← digits intPart 10 t.pos
  let mut exponent := e0
  let mut expPos := t.pos + (if neg then 1 else 0) + intPart.length + 1
  let mut frac := ""
  let mut showPos := start
  let mut hadDot := false
  if exponent.isNone && (head rest).k == .dot then
    hadDot := true
    let f := head (rest.drop 1)
    if f.k == .bad then return ← failAt f.pos f.s
    if f.k != .word then return ← numFail f.pos
    showPos := f.pos
    let (fPart,e) := splitE f.s
    frac ← componentDigits fPart f.pos t.pos
    expPos := f.pos + fPart.length + 1
    exponent := e
    rest := rest.drop 2
  if !hadDot && exponent.isNone then
    let u := intVal iDigits 10
    if u > intBound then return ← numFail t.pos
    let sign := if neg && u != 0 then "-" else ""
    return (.scalar start ("integer " ++ qt (sign ++ toString u)),rest)
  let mut pow : Int := 0
  if let some e := exponent then
    let mut es := e
    let mut hadPlus := false
    if e.isEmpty && (head rest).k == .plus then
      let f := head (rest.drop 1)
      if f.k == .bad then return ← failAt f.pos f.s
      if f.k != .word then return ← numFail t.pos
      es := f.s
      expPos := f.pos
      hadPlus := true
      rest := rest.drop 2
    let negExp := es.startsWith "-"
    if es.isEmpty then return ← numFail t.pos
    if hadPlus && negExp then return ← numFail expPos
    let ed ← componentDigits (if negExp then (es.drop 1).toString else es) expPos t.pos
    let mag : Int := (intVal ed 10 : Int)
    pow := if negExp then -mag else mag
  let display ← renderDecimal neg iDigits frac pow t.pos
  return (.scalar showPos ("floating point " ++ qt display),rest)

private def scalarValue (ts : Toks) : P (Val × Toks) :=
  let t := head ts
  if t.k == .plus then parseNumber (ts.drop 1) t.pos
  else if t.s == "true" || t.s == "false" then
    .ok (.scalar t.pos ("boolean " ++ qt t.s), ts.drop 1)
  else if t.s == "nan" || t.s == "inf" || (t.s.toList.head?.any (fun c => c.isDigit || c == '-')) then
    parseNumber ts t.pos
  else failAt t.pos "invalid TOML value, did you mean to use a quoted string?"


private def keyPath : Nat → Toks → List String → P (List String × Toks)
  | 0, ts, _ => expected (head ts) "a table key"
  | n+1, ts, acc => do
    let t := head ts
    if t.k == .multi then return ← failAt t.pos "multiline strings are not allowed for key"
    if t.k != .str && t.k != .word then return ← expected t "a table key"
    let rest := spaces (ts.drop 1)
    if (head rest).k == .dot then return ← keyPath n (spaces (rest.drop 1)) (t.s :: acc)
    return ((t.s :: acc).reverse,rest)

-- First declaration of each dotted prefix fixes whether it can be extended.
-- Duplicates need not be errors for unrecognized fields.
private abbrev KeyIndex := List (List String × Option Nat)

private def addKeys (pos : Nat) (ks : List String) (seen : KeyIndex) :
    List String → P KeyIndex
  | [] => .ok seen
  | k :: more => do
    let ks := k :: ks
    let found := seen.lookup ks
    if !more.isEmpty then
      if let some (some bad) := found then
        return ← failAt bad "dotted key attempted to extend non-table type"
    let index := if found.isSome then seen else
      (ks,if more.isEmpty then some pos else none) :: seen
    return ← addKeys pos ks index more

mutual
private def value : Nat → Toks → P (Val × Toks)
  | 0, ts => failAt (head ts).pos "unexpected eof encountered"
  | n+1, ts => do
    let t := head ts
    match t.k with
    | .str | .multi => return (.str t.pos t.s,ts.drop 1)
    | .eof => failAt t.pos "unexpected eof encountered"
    | .word | .plus => scalarValue ts
    | .lsq => arrayBody n t.pos (trivia (ts.drop 1)) []
    | .lcur =>
        let next := spaces (ts.drop 1)
        if (head next).k == .rcur then return (.obj t.pos,next.drop 1)
        tableBody n t.pos next []
    | _ => expected t "a value"

private def arrayBody : Nat → Nat → Toks → List Val → P (Val × Toks)
  | 0, _, ts, _ => failAt (head ts).pos "unexpected eof encountered"
  | n+1, start, ts, acc => do
    if (head ts).k == .rsq then return (.arr start acc.reverse,ts.drop 1)
    let (v,rest) ← value n ts
    let rest := trivia rest
    if (head rest).k == .comma then return ← arrayBody n start (trivia (rest.drop 1)) (v::acc)
    return (.arr start (v::acc).reverse,← demand rest .rsq)

private def tableBody : Nat → Nat → Toks → KeyIndex → P (Val × Toks)
  | 0, _, ts, _ => failAt (head ts).pos "unexpected eof encountered"
  | n+1, start, ts, index => do
    let (keys,rest) ← keyPath (n+1) ts []
    let vs ← demand rest .eqs
    let (v,rest) ← value n (spaces vs)
    let rest := spaces rest
    let index ← addKeys v.pos [] index keys
    if (head rest).k == .rcur then return (.obj start,rest.drop 1)
    let more ← demand rest .comma
    tableBody n start (spaces more) index
end

private inductive Entry where
  | kv (key : List String) (v : Val)
  | hdr (key : List String) (pos : Nat) (isArray : Bool)

private def lineEnd (ts : Toks) : P Toks :=
  let rest := spaces ts
  let rest := if (head rest).k == .comment then rest.drop 1 else rest
  match (head rest).k with
  | .nl => .ok (rest.drop 1)
  | .eof => .ok rest
  | _ => expected (head rest) "newline"

private def entries : Nat → Toks → List Entry → KeyIndex → P (List Entry)
  | 0, ts, _, _ => failAt (head ts).pos "unexpected eof encountered"
  | n+1, ts, acc, index => do
    let rest := trivia ts
    let t := head rest
    if t.k == .eof then return acc.reverse
    if t.k == .lsq then
      let next := rest.drop 1
      let arr := (head next).k == .lsq
      let (keys,rest) ← keyPath (n+1) (spaces (if arr then next.drop 1 else next)) []
      let rest ← demand rest .rsq
      let rest ← if arr then demand rest .rsq else pure rest
      let rest ← lineEnd rest
      return ← entries n rest (.hdr keys t.pos arr :: acc) []
    else
      let (keys,rest) ← keyPath (n+1) rest []
      let rest ← demand rest .eqs
      let (v,rest) ← value (n+1) (spaces rest)
      let rest ← lineEnd rest
      let index ← addKeys v.pos [] index keys
      return ← entries n rest (.kv keys v :: acc) index

private structure CfgFields where
  disabled : Option (List String) := none
  ignore : Option (List String) := none

private def wrong {α : Type} (k : String) (v : Val) (wanted : String) (fallback : Nat) : P α :=
  let p := match v with | .arr .. => fallback | _ => v.pos
  failAt p ("invalid type: " ++ v.desc ++ ", expected " ++ wanted ++ " for key " ++ qt k)

private def readField (st : CfgFields) (k : String) (v : Val) (fallback : Nat) : P CfgFields := do
  if k != "disabled" && k != "ignore" then return st
  let prev := if k == "disabled" then st.disabled else st.ignore
  if prev.isSome then return ← failAt fallback ("duplicate field " ++ qt k)
  let .arr _ vs := v | wrong k v "a sequence" fallback
  let names ← vs.mapM fun
    | .str _ s => pure s
    | other => wrong k other "a string" fallback
  if k == "disabled" then return {st with disabled := some names}
  return {st with ignore := some names}

private structure Header where
  key : List String
  pos : Nat
  arr : Bool

private def subHeaders (child : String) (hs : List Header) : List Header :=
  hs.filterMap fun h => match h.key with
    | k :: rest => if k == child then some {h with key := rest} else none
    | [] => none

private def redefined (path : List String) : String :=
  let name := qt (String.intercalate "." path)
  "redefinition of table " ++ name ++ " for key " ++ name

private def plainHeaders (path : List String) (group : List Header)
    (visit : List String → List Header → P Unit) : P Unit := do
  let mut declared := false
  let mut children : List String := []
  for h in group do
    match h.key with
    | [] =>
      if declared then return ← failAt h.pos (redefined path)
      if h.arr then
        return ← failAt h.pos ("table redefined as array for key " ++ qt (String.intercalate "." path))
      declared := true
    | k :: _ =>
      if !children.contains k then
        visit (path ++ [k]) (subHeaders k group)
        children := k :: children

-- Deserialization visits an entire table subtree before the next sibling.
-- An array-of-tables header starts a fresh subtree for each element.
private def headerGroup : Nat → List String → List Header → P Unit
  | 0, _, _ => failAt 0 "unexpected eof encountered"
  | _+1, _, [] => .ok ()
  | n+1, path, h :: hs => do
    if h.key.isEmpty && h.arr then
      let mut block : List Header := []
      for entry in hs do
        if entry.key.isEmpty then
          plainHeaders path block.reverse (headerGroup n)
          if !entry.arr then return ← failAt entry.pos (redefined path)
          block := []
        else block := entry :: block
      plainHeaders path block.reverse (headerGroup n)
    else plainHeaders path (h :: hs) (headerGroup n)

private def parseDoc (s : String) : P ConfigData := do
  let ts := lex s
  let doc ← entries (4*ts.length+8) ts [] []
  let headers := doc.filterMap fun e => match e with
    | .hdr ks pos arr => some (Header.mk ks pos arr)
    | .kv .. => none
  let fallback := headers.getLast?.map Header.pos |>.getD 0
  let mut st : CfgFields := {}
  for e in doc do
    match e with
    | .hdr .. => break
    | .kv keys v =>
      st ← readField st (keys.headD "") (if keys.length > 1 then .obj v.pos else v) fallback
  let depth := headers.foldl (fun n h => max n h.key.length) 0
  let mut seen : List String := []
  for h in headers do
    let k := h.key.headD ""
    if !seen.contains k then
      let v : Val := if h.arr && h.key.length == 1 then .arr h.pos [.obj fallback] else .obj fallback
      st ← readField st k v fallback
      headerGroup (depth+1) [k] (subHeaders k headers)
      seen := k :: seen
  return ⟨st.disabled.getD [], st.ignore.getD []⟩

/-- Parse one statix.toml. Errors are the entire stderr text, ready to emit. -/
def parse (s : String) : Except String ConfigData :=
  (parseDoc s).mapError (formatFault s)


end Statix.Config
