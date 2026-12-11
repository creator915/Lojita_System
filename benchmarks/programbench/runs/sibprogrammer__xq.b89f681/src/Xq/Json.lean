import Std
import Std.Data.TreeMap.Basic
import Xq.Types
namespace Xq.Json
open Xq.Types

inductive Value where
  | null
  | bool (b : Bool)
  | num (digits : String)
  | str (s : String)
  | arr (xs : List Value)
  | obj (xs : List (String × Value))
  deriving Inhabited

private def copies (n : Nat) (c : Char) : String := String.ofList (List.replicate n c)

-- All arithmetic in the decimal/binary conversion is exact. A pair (a,b)
-- denotes a/b; binary64 is m * 2^e, including subnormals at e = -1074.
private def scaled (base : Nat) (k : Int) (a b : Nat) : Nat × Nat :=
  if k < 0 then (a, b * base ^ (-k).toNat) else (a * base ^ k.toNat, b)

private def nearest (a b : Nat) : Nat :=
  let q := a / b
  let r := 2 * (a % b)
  if r > b || (r == b && q % 2 == 1) then q + 1 else q

private def binary64? (a b : Nat) : Option (Nat × Int) :=
  let h := (a.log2 : Int) - (b.log2 : Int)
  let (x,y) := scaled 2 (-h) a b
  let e := max (-1074) (h - (if x < y then 1 else 0) - 52)
  let (u,v) := scaled 2 (-e) a b
  let m := nearest u v
  let (m,e) := if m == 2^53 then (m / 2, e + 1) else (m,e)
  if e > 971 then none else some (m,e)

-- Compare a decimal grid point to both midpoints of the rounding interval.
-- The predecessor of a normal power of two can have half the spacing.
private def sameFloat (m : Nat) (e : Int) (q : Nat) (k : Int) : Bool :=
  let (a,b) := scaled 10 k q 1
  let (x,y) := scaled 2 (2-e) a b
  let lo := y * (4*m - (if m == 2^52 && e > -1074 then 1 else 2))
  let hi := y * (4*m + 2)
  if m % 2 == 0 then lo ≤ x && x ≤ hi else lo < x && x < hi

private def shortest (m : Nat) (e : Int) : Nat × Int := Id.run do
  let (a,b) := scaled 2 e m 1
  let h := ((toString a).length : Int) - ((toString b).length : Int)
  let (x,y) := scaled 10 (-h) a b
  let order := if x < y then h-1 else h
  for p in [:17] do
    let k := order - (p : Int)
    let (u,v) := scaled 10 (-k) a b
    let q := nearest u v
    if sameFloat m e q k then return (q,k)
    let floorQ := u / v
    let alt := if q == floorQ then q+1 else floorQ
    if sameFloat m e alt k then return (alt,k)
  -- Seventeen significant decimal digits suffice for every binary64.
  let k := order-16
  let (u,v) := scaled 10 (-k) a b
  return (nearest u v,k)

private def formatDigits (q : Nat) (k : Int) : String :=
  let allDigits := (toString q).toList
  let digits := (allDigits.reverse.dropWhile (· == '0')).reverse
  let exp := (allDigits.length : Int) - 1 + k
  let rest := digits.drop 1
  if exp < -6 || exp ≥ 21 then
    let expStr := toString exp.natAbs
    String.ofList (digits.take 1) ++ (if rest.isEmpty then "" else "." ++ String.ofList rest)
      ++ (if exp < 0 then "e-" else "e+") ++ expStr
  else if exp < 0 then "0." ++ copies ((-exp-1).toNat) '0' ++ String.ofList digits
  else
    let pos := exp.toNat + 1
    if pos ≥ digits.length then String.ofList digits ++ copies (pos - digits.length) '0'
    else String.ofList (digits.take pos) ++ "." ++ String.ofList (digits.drop pos)

private def signPart : List Char → Bool × List Char
  | '-' :: cs => (true,cs)
  | '+' :: cs => (false,cs)
  | cs => (false,cs)

private def decimalNat (cs : List Char) :=
  cs.foldl (fun n c => n*10 + (c.toNat - 48)) 0

-- Called on validated JSON number lexemes. Restrict the length of the exact
-- rational even for gigantic lexemes: binary64 midpoints terminate in at
-- most 1075 fractional decimal places and have < 1100 significant digits.
def numberText? (raw : String) : Option String := do
  let (neg,cs) := signPart raw.toList
  let mant := cs.takeWhile (fun c => c != 'e' && c != 'E')
  let (eneg,ed) := signPart (cs.drop (mant.length+1))
  let whole := mant.takeWhile (· != '.')
  let frac := mant.drop (whole.length+1)
  let ds := (whole ++ frac).dropWhile (· == '0')
  let sign := if neg then "-" else ""
  if ds.isEmpty then return sign ++ "0"
  let cap := cs.length + 1024
  let en := ed.foldl (fun n c => min cap (10*n + (c.toNat-48))) 0
  let exp := (if eneg then -(en : Int) else (en : Int)) - (frac.length : Int) + (ds.length : Int) - 1
  if exp > 308 then none
  else if exp < -324 then return sign ++ "0"
  else
    let head := ds.take 1100
    let sticky := (ds.drop 1100).any (· != '0')
    let digits := if sticky then head ++ ['1'] else head
    let (a,b) := scaled 10 (exp+1-(digits.length : Int)) (decimalNat digits) 1
    let (m,e) ← binary64? a b
    if m == 0 then return sign ++ "0"
    let (q,k) := shortest m e
    return sign ++ formatDigits q k

-- Quote nonprintable Unicode like Go %q. Beyond ASCII the printable classes
-- are Letter, Mark, Number, Punctuation and Symbol. This table delta-encodes
-- the successive class boundaries in base 32 (bit 5 = another digit).
private def printBoundaries : Array Nat := Id.run do
  let data := "lBMB2KCGEHBBBUBsNBhGChSCDBhXIbEGRWBmABhQChbCjFOhbChRCPBcCBBLFhAHiLBlBBICCCWBHBBDECJCCCEIBECBFCZCDBGE" ++
    "CCWBHBCBCBCCBBFECCDDBHEBBHRKDBJBDBWBHBCBFCKBDBDCBPECMHHBDBICCCWBHBCBFCJCCCDHDECBFCSKCBGDDBEDCBBBCDCD" ++
    "DDMEFDDBECBGBOVFNBDBXBQCJBDBEHCBDBCCECKHWBDBXBKBFCJBDBEHCFDBECKBDMNBDBhTBDBGEQCaBDBSDYBJBBCHDBEGBBBI" ++
    "GKCDMhaEdhFCBBBFBYBBBXCFBBBHBKCEhAiIBhEEhHBhEBPBNhFmGBBFBCrZBECHBBBEChJBEChBBECHBBBECPBhZBECiDChADaG" ++
    "iWCGC0ABcDiZHWJYJUMNBDBCMieCKGKGOBLGiZHhLFiGKfBMEMEBDhKCFLhMEaGLDheCiBBdCLGKGOChOCMUiNBlGIhcDPDheFhL" ++
    "CLIhLFwWCGChGCGCIBBBBBBBfChVBPBOCGBTCDBJRYIhPRCCbBNDhCOhBPkME0aWLVh4UCreFhNBBFBChYHCOYJHBHBHBHBHBHBH" ++
    "BHBjehCaBiZMmWaQBhfBiWCjHFhLBieBiWJhQB8zNDhXJqcUlYImdUhcDKGhYIiGIMGjULeDiOBLEhBBhXJOCKCjHYcKGCGCGJHB" ++
    "HBhcEjeCKGq9EMXEhRooErOCjKhGHMFFaBFBBBCBCB0KhAhKGhTBTBEEFBkHEleDGCGCGCDDHBHNCCMBaBTBCBPCOhCjbFDEhNDi" ++
    "YBNDBhPhOkCdDhRPcEhEJeFhLFeBhFEOhKkeCKGhEEhEEhIIhULMBPBHBCBLBPBHBCDhUMpXJWKIYGBhKBJiFGCBBhMBCDBCXBiI" ++
    "IJhQTBCFhBDbFbhGhYEUChSBCFIBDBdCDEKHJHiAhAhHEMJhWDdCbFaHEMHiQiJhXhTNhTHhOIKGhGDdICmQfBhKBDCCQGIJhBhO" ++
    "IhKWahGcUXJiOEhEJheBFNZHKGhVBSIhHJjABULSBhPheHBBBEBPBLGhbFKGEBICCCWBHBCBFBKCCCDCBGBFHCHDFLKBBCBBhGBK" ++
    "BBCBBEBKBCICdicBFeiIIKlGhWChGhCiFLKGNThaGKGUcbCPEXlZhcjEiTMICBCIBCBeBCCMJKiGIChOCLbiIIiTNiJHKiWIiYhC" ++
    "OKGJBhNBOKdDhACWBOiJHBCBhMDBBCBJIKGGBCBhFBCBGHKGhMEKnWZHRBhJDdiVBPhSN8bjGjPBFLmEiyMjDNhhQQWKj8bFyHm1" ++
    "Zhah2GxZHfBKEiRBKGeCGKiGKKBHBVFTtQhamGibFZCZhMiLEhZHRiAFLHJnmWhJhAjBjTovdEBHBCBpDPBdDCBOEIsMioEjLFND" ++
    "JHKCEj7AndDtUGXPRPhOCXJjUhcnWKhHCiKIjQViGjaUMUMiXJZkHiVBiHBCCBCCCEBMBBBHBiBBECIBHBcBEBFBBDHBqUCpEC1e" ++
    "PFBPhiQfGGmVHBRCHBCBFFhehBBjQhNDOCKECqAfRhaFBuQhKmWhLEBmAfBWICnAHBEBCBPBmFCQhJiMEKEC4RiEiMhdmCEBbBCB" ++
    "BCBBKBEBBBBGBEBBBBBBDBCBBCBBBBBBBBBBCBBCEBHBEBEBBBKBRFDBFBRhUCoOhMEjEMPCPBPBhFKlOhYdNhMEJHCOGka+ZDRD" ++
    "NDmaGMEBPMEhYIKGhIIeCMECOJhHqYIOCNDLDhZBBEQCMEKHkTBjHhgFhp3AhAkoeCl0OCnpRPzOitCwehvCk6LFopK1zkGnQ"
  let mut bounds := #[]
  let mut last := 0
  let mut delta := 0
  for c in data.toList do
    let n := c.toNat
    let d := if n ≥ 97 then n-97+26 else if n ≥ 65 then n-65 else
      if n ≥ 48 then n-48+52 else if c == '+' then 62 else 63
    delta := delta*32 + d%32
    if d < 32 then
      last := last + delta
      bounds := bounds.push last
      delta := 0
  return bounds

private def printable (n : Nat) : Bool := Id.run do
  if n < 128 then return 32 ≤ n && n < 127
  let cuts := printBoundaries
  let mut lo := 0
  let mut hi := cuts.size
  for _ in [:cuts.size.log2+1] do
    if lo ≥ hi then break
    let mid := (lo+hi)/2
    if cuts[mid]?.getD 0 ≤ n then lo := mid+1 else hi := mid
  return lo % 2 == 1

private def hexDigit (n : Nat) : Char := Char.ofNat (if n < 10 then 48+n else 87+n)
private def hexFixed (n width : Nat) : String :=
  String.ofList (((List.range width).reverse).map (fun i => hexDigit ((n / (16^i)) % 16)))

private def escapeChar (s : String) (c : Char) : String :=
  match c with
  | '"' => s ++ "\\\""
  | '\\' => s ++ "\\\\"
  | '\t' => s ++ "\\t"
  | '\n' => s ++ "\\n"
  | '\r' => s ++ "\\r"
  | _ =>
    let n := c.toNat
    if printable n then s.push c
    else if n == 7 then s ++ "\\a" else if n == 8 then s ++ "\\b"
    else if n == 11 then s ++ "\\v" else if n == 12 then s ++ "\\f"
    else if n < 128 then s ++ "\\x" ++ hexFixed n 2
    else if n < 65536 then s ++ "\\u" ++ hexFixed n 4
    else s ++ "\\U" ++ hexFixed n 8

def quote (s : String) : String := (s.toList.foldl escapeChar "\"").push '"'

private def paint (o : Opts) (code s : String) :=
  if o.color && !o.noColor then
    "\x1b[" ++ code ++ "m" ++ s ++ "\x1b[0m"
  else s

private def block (o : Opts) (n : Nat) (l r : String) (body : List String) :=
  let openS := paint o "33" l
  let closeS := paint o "33" r
  if o.compact then openS ++ String.intercalate "," body ++ closeS
  else
    let pad := copies ((n+1)*2) ' '
    let lines := body.map (pad ++ ·)
    openS ++ "\n" ++ String.intercalate ",\n" lines ++ "\n" ++ copies (n*2) ' ' ++ closeS

mutual
private def renderAt (o : Opts) (n : Nat) : Value → String
  | .null => paint o "32" "null"
  | .bool b => paint o "32" (if b then "true" else "false")
  | .num s => paint o "32" s
  | .str s => paint o "32" (quote s)
  | .arr xs => block o n "[" "]" (renderItems o (n+1) xs)
  | .obj xs =>
    let fs := (renderFields o (n+1) xs).mergeSort (fun x y => x.1 ≤ y.1)
    block o n "{" "}" (fs.map Prod.snd)
private def renderItems (o : Opts) (n : Nat) : List Value → List String
  | [] => []
  | x :: xs => renderAt o n x :: renderItems o n xs
private def renderFields (o : Opts) (n : Nat) : List (String × Value) → List (String × String)
  | [] => []
  | (k,v) :: xs => (k, paint o "94" (quote k) ++ ": " ++ renderAt o n v) :: renderFields o n xs
end

def format (o : Opts) (v : Value) : String := renderAt o 0 v

private def unicodeSpace (c : Char) : Bool :=
  let n := c.toNat
  n == 32 || (9 ≤ n && n ≤ 13) || n == 0x85 || n == 0xa0 || n == 0x1680 ||
    (0x2000 ≤ n && n ≤ 0x200a) || n == 0x2028 || n == 0x2029 || n == 0x202f ||
    n == 0x205f || n == 0x3000

private def stripSpace (s : String) : String :=
  String.ofList (((s.toList.dropWhile unicodeSpace).reverse.dropWhile unicodeSpace).reverse)

-- At the cutoff keep one slot even for a child element with no content.
-- In contrast, comments, PI, and whitespace-only text have no slots.
mutual
private def flatText : Node → String
  | .mk _ cs => String.intercalate "\n" (flatParts cs)
private def flatParts : List Node → List String
  | [] => []
  | n :: ns =>
    if n.kind == .start then flatText n :: flatParts ns
    else if n.kind == .txt || n.kind == .cdata then
      let s := stripSpace n.value
      if s.isEmpty then flatParts ns else s :: flatParts ns
    else flatParts ns
end

private structure Children where
  textRev : List String := []
  groups : Std.TreeMap String (List Value) := ∅

private def finishElement (attrs : Attrs) (c : Children) : Value :=
  let txt := String.intercalate "\n" c.textRev.reverse
  if attrs.isEmpty && c.groups.isEmpty && !txt.isEmpty then .str txt
  else
    let ats := attrs.foldl (fun (m : Std.TreeMap String Value) (k,v) =>
      m.insert ("@" ++ localName k) (.str v)) ∅
    let fields := c.groups.toList.map (fun (k,xs) =>
      (k, match xs with | [x] => x | _ => .arr xs.reverse))
    let rest := ats.toList ++ fields
    .obj (if txt.isEmpty then rest else ("#text", .str txt) :: rest)

mutual
def ofElement (depth : Int) : Node → Value
  | .mk t cs =>
    if depth == 0 then .str (String.intercalate "\n" (flatParts cs))
    else finishElement t.attrs (collect (depth-1) {} cs)
private def collect (depth : Int) (acc : Children) : List Node → Children
  | [] => acc
  | n :: ns =>
    let acc' :=
      if n.kind == .start then
        let k := localName n.name
        let vs := (acc.groups[k]?).getD []
        {acc with groups := acc.groups.insert k (ofElement depth n :: vs)}
      else if n.kind == .txt || n.kind == .cdata then
        let s := stripSpace n.value
        if s.isEmpty then acc else {acc with textRev := s :: acc.textRev}
      else acc
    collect depth acc' ns
end

private def output (o : Opts) (v : Value) : Result := ok (format o v ++ "\n")

-- XPath, extract and CSS selections take precedence in the caller. This is
-- the conversion path only, with indentation fixed at two spaces.
def run (o : Opts) (doc : Node) : Result :=
  let root := if doc.kind == .doc then doc.kids.find? (fun n => n.kind == .start)
    else if doc.kind == .start then some doc else none
  match root with
  | some n => if doc.kind == .doc then
      let state := collect o.depth {} doc.kids
      let finalState := {state with groups := state.groups.map (fun _ vs => vs.take 1)}
      output o (finishElement [] finalState)
    else output o (.obj [(localName n.name, ofElement o.depth n)])
  | none =>
    if doc.kind == .doc && doc.kids.isEmpty then output o (.obj [("text", .str "")])
    else fail "error while parsing XML: xmlquery: invalid XML document"

private abbrev Chars := List Char
private abbrev Parsed (α : Type) := Except String (α × Chars)

private def ws (cs : Chars) := cs.dropWhile (fun c => c == ' ' || c == '\t' || c == '\r' || c == '\n')
private def eof := "unexpected EOF"

private def badChar (c : Char) (context : String) :=
  let n := c.toNat
  let b := if n < 128 then n else if n < 2048 then 192+n/64 else
    if n < 65536 then 224+n/4096 else 240+n/262144
  let s := if b == 39 then "\\'" else if b == 34 then "\"" else escapeChar "" (Char.ofNat b)
  "invalid character '" ++ s ++ "' " ++ context

private def unexpected (cs : Chars) (context : String) :=
  match cs with | [] => eof | c :: _ => badChar c context

private def hexValue? (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then some (n-48)
  else if 65 ≤ n && n ≤ 70 then some (n-55)
  else if 97 ≤ n && n ≤ 102 then some (n-87)
  else none

private inductive StringStep where
  | plain | escaped | hex (left acc : Nat)

private def flushSurrogate (s : String) (hi : Option Nat) :=
  if hi.isSome then s.push (Char.ofNat 0xfffd) else s

private def appendUnit (s : String) (hi : Option Nat) (u : Nat) : String × Option Nat :=
  if 0xdc00 ≤ u && u ≤ 0xdfff then
    let n := match hi with
      | none => 0xfffd
      | some h => 0x10000 + 1024*(h-0xd800) + (u-0xdc00)
    ((s.push (Char.ofNat n)),none)
  else if 0xd800 ≤ u && u ≤ 0xdbff then (flushSurrogate s hi, some u)
  else ((flushSurrogate s hi).push (Char.ofNat u),none)

private def simpleEscape : Char → Option Char
  | '"' => some '"' | '\\' => some '\\' | '/' => some '/'
  | 'b' => some (Char.ofNat 8) | 'f' => some (Char.ofNat 12)
  | 'n' => some '\n' | 'r' => some '\r' | 't' => some '\t' | _ => none

private def scanString (s : String) (hi : Option Nat) (step : StringStep) : Chars → Parsed String
  | [] => .error (match step with | .plain => eof | .escaped => badChar ' ' "in string escape code"
                                  | .hex .. => badChar ' ' "in \\u hexadecimal character escape")
  | c :: cs =>
    match step with
    | .plain =>
      if c == '"' then .ok (flushSurrogate s hi, cs)
      else if c == '\\' then scanString s hi .escaped cs
      else if c.toNat < 32 then .error (badChar c "in string literal")
      else scanString ((flushSurrogate s hi).push c) none .plain cs
    | .escaped =>
      if c == 'u' then scanString s hi (.hex 4 0) cs
      else match simpleEscape c with
        | some v => scanString ((flushSurrogate s hi).push v) none .plain cs
        | none => .error (badChar c "in string escape code")
    | .hex left a =>
      match hexValue? c with
      | none => .error (badChar c "in \\u hexadecimal character escape")
      | some d =>
        let u := a*16+d
        if left > 1 then scanString s hi (.hex (left-1) u) cs
        else
          let (s,hi) := appendUnit s hi u
          scanString s hi .plain cs

private def literalTail (lit : String) : Chars → Chars → Except String Chars
  | [], cs => .ok cs
  | c :: pat, cs =>
    let expected := "in literal " ++ lit ++ " (expecting '" ++ String.singleton c ++ "')"
    match cs with
    | d :: ds => if d == c then literalTail lit pat ds else .error (badChar d expected)
    | [] => .error (badChar ' ' expected)

private def literal (lit : String) (v : Value) (cs : Chars) : Except String (Value × Chars) := do
  let tail ← literalTail lit lit.toList cs
  return (v,tail)

private def digits1 (cs : Chars) (context : String) : Except String (Chars × Chars) := do
  let ds := cs.takeWhile Char.isDigit
  if ds.isEmpty then throw (badChar (cs.headD ' ') context)
  return (ds, cs.drop ds.length)

private def parseNumber (cs : Chars) : Except String (Value × Chars) := do
  let (neg,afterSign) := signPart cs
  let (whole,afterWhole) ← match afterSign with
    | '0' :: tail => pure (['0'],tail)
    | tail => digits1 tail "in numeric literal"
  let (frac,afterFrac) ← match afterWhole with
    | '.' :: tail => do
      let (ds,more) ← digits1 tail "after decimal point in numeric literal"
      pure ('.' :: ds,more)
    | tail => pure ([],tail)
  let (ex,tail) ← match afterFrac with
    | ('e' :: rem) | ('E' :: rem) => do
      let (sg,ds) := match rem with
        | '+' :: z => (['+'],z) | '-' :: z => (['-'],z) | z => ([],z)
      let (ds,rest) ← digits1 ds "in exponent of numeric literal"
      pure (afterFrac.headD 'e' :: sg ++ ds, rest)
    | rem => pure ([],rem)
  let digits := String.ofList ((if neg then ['-'] else []) ++ whole ++ frac ++ ex)
  match numberText? digits with
  | some s => return (.num s,tail)
  | none => throw ("json: cannot unmarshal number " ++ digits ++ " into Go value of type float64")

-- Each recursive descent consumes a delimiter or starts a value after a
-- delimiter. Two steps per input character plus the final EOF step suffice;
-- this structural budget is independent of the user-visible XML depth.
mutual
private def valueP (level : Nat) : Nat → Chars → Except String (Value × Chars)
  | 0, _ => .error eof
  | fuel+1, cs =>
    match ws cs with
    | [] => .error eof
    | '"' :: tail => do
      let (s,rest) ← scanString "" none .plain tail
      return (.str s,rest)
    | '[' :: tail =>
      if level ≥ 10000 then .error (badChar '[' "exceeded max depth")
      else match ws tail with
        | ']' :: rest => .ok (.arr [],rest)
        | rest => arrayP (level+1) fuel [] rest
    | '{' :: tail =>
      if level ≥ 10000 then .error (badChar '{' "exceeded max depth")
      else match ws tail with
        | '}' :: rest => .ok (.obj [],rest)
        | rest => objectP (level+1) fuel ∅ rest
    | c :: tail =>
      if c == 't' then literal "true" (.bool true) (c :: tail)
      else if c == 'f' then literal "false" (.bool false) (c :: tail)
      else if c == 'n' then literal "null" .null (c :: tail)
      else if c == '-' || c.isDigit then parseNumber (c :: tail)
      else .error (badChar c "looking for beginning of value")
private def arrayP (level : Nat) : Nat → List Value → Chars → Except String (Value × Chars)
  | 0, _, _ => .error eof
  | fuel+1, rev, cs => do
    let (v,tail) ← valueP level fuel cs
    let rev := v :: rev
    match ws tail with
    | ']' :: rest => return (.arr rev.reverse,rest)
    | ',' :: rest => arrayP level fuel rev rest
    | rest => throw (unexpected rest "after array element")
private def objectP (level : Nat) : Nat → Std.TreeMap String Value → Chars → Except String (Value × Chars)
  | 0, _, _ => .error eof
  | fuel+1, m, cs => do
    let tail ← match ws cs with
      | '"' :: rest => pure rest
      | rest => throw (unexpected rest "looking for beginning of object key string")
    let (key,tail) ← scanString "" none .plain tail
    let tail ← match ws tail with
      | ':' :: rest => pure rest
      | rest => throw (unexpected rest "after object key")
    let (v,tail) ← valueP level fuel tail
    let m := m.insert key v
    match ws tail with
    | '}' :: rest => return (.obj m.toList,rest)
    | ',' :: rest => objectP level fuel m rest
    | rest => throw (unexpected rest "after object key:value pair")
end

def parse (input : String) : Except String Value := do
  let cs := input.toList
  let (v,_) ← valueP 0 (2*cs.length+2) cs
  return v

-- This is the conversion-mode sniff, not a general JSON validator.
def isJsonInput (input : String) : Bool :=
  ((input.toUTF8.extract 0 10).data.toList).any (fun b => b == 91 || b == 123)

def fromJson (o : Opts) (input : String) : Result :=
  match parse input with
  | .ok v => output o v
  | .error msg => fail ("error while parsing JSON: " ++ msg)

end Xq.Json
