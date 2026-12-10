import LojitaCtx.Posix.Types
namespace Repeat.Builtins

-- Work in bytes until the API boundary: printf widths count bytes, and a
-- sequence of octal escapes can produce a single multibyte character.
private def pushChar (out : ByteArray) (c : Char) : ByteArray :=
  if c.toNat < 128 then out.push c.toNat.toUInt8 else out ++ (String.singleton c).toUTF8

private def digit (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - 48
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 87
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 55
  else 16

private def octal : Nat → List Char → Nat → UInt8 × List Char
  | k+1, c::cs, n =>
    if digit c < 8 then octal k cs (n*8 + digit c) else (n.toUInt8, c::cs)
  | _, cs, n => (n.toUInt8, cs)

private def namedEscape : Char → Option UInt8
  | 'a' => some 7 | 'b' => some 8 | 't' => some 9 | 'n' => some 10
  | 'v' => some 11 | 'f' => some 12 | 'r' => some 13 | 'e' => some 27
  | '\\' => some 92 | _ => none

-- In an operand a leading 0 introduces up to three *further* octal
-- digits. In the format it counts as one of the three digits.
private def escapeByte (operand : Bool) : List Char → UInt8 × List Char
  | [] => (92, [])
  | c::cs =>
    if operand && c == '0' then octal 3 cs 0
    else if digit c < 8 then octal 2 cs (digit c)
    else match namedEscape c with
      | some b => (b, cs)
      | none => (92, c::cs)

private def expandAux : Nat → List Char → ByteArray → ByteArray × Bool
  | _+1, '\\'::'c'::_, out => (out, true)
  | k+1, '\\'::cs, out =>
    let (b, rest) := escapeByte true cs
    expandAux k rest (out.push b)
  | k+1, c::cs, out => expandAux k cs (pushChar out c)
  | _, _, out => (out, false)

private def expand (s : String) (out : ByteArray) : ByteArray × Bool :=
  if !s.contains '\\' then (out ++ s.toUTF8, false)
  else let cs := s.toList; expandAux cs.length cs out

private def echoArgs (nl : Bool) : List String → ByteArray → ByteArray
  | [], out => if nl then out.push 10 else out
  | s::ss, out =>
    let (out, stop) := expand s out
    if stop then out else echoArgs nl ss (if ss.isEmpty then out else out.push 32)

private inductive Amount where
  | num (n : Nat)
  | star

private structure Field where
  flags : List Char
  width : Amount
  prec : Option Amount
  conv : Option Char
  spelling : String

private inductive Token where
  | literal (bs : ByteArray)
  | field (f : Field)

private def digitsValue (base : Nat) (cs : List Char) : Nat :=
  cs.foldl (fun n c => n * base + digit c) 0

private def boundedDigits (base limit : Nat) (cs : List Char) : Nat :=
  cs.foldl (fun n c => min limit (n * base + digit c)) 0

private def takeAmount : List Char → List Char × List Char
  | '*'::cs => (['*'], cs)
  | cs => cs.span Char.isDigit

private def amount (cs : List Char) : Amount :=
  if cs == ['*'] then .star else .num (boundedDigits 10 (2^31) cs)

private def readField (cs : List Char) : Field × List Char := Id.run do
  let (fl, cs) := cs.span (fun c => "#-+ 0".contains c)
  let (w, cs) := takeAmount cs
  let (p, cs) := match cs with
    | '.'::rest => let (ds, rest) := takeAmount rest; (some ds, rest)
    | _ => (none, cs)
  let raw := String.ofList ('%' :: (fl ++ w ++ p.elim [] ('.' :: ·) ++ cs.take 1))
  return (⟨fl, amount w, p.map amount, cs.head?, raw⟩, cs.drop 1)

private def flush (chunk : ByteArray) (rev : List Token) : List Token :=
  if chunk.size == 0 then rev else .literal chunk :: rev

-- Each step consumes at least one format character. Compile once so
-- successive argument groups replay tokens (including literal escapes).
private def tokenize : Nat → List Char → ByteArray → List Token → List Token
  | k+1, '%'::'%'::cs, chunk, rev => tokenize k cs (chunk.push 37) rev
  | k+1, '%'::cs, chunk, rev =>
    let (f, rest) := readField cs
    tokenize k rest .empty (.field f :: flush chunk rev)
  | k+1, '\\'::cs, chunk, rev =>
    let (b, rest) := escapeByte false cs
    tokenize k rest (chunk.push b) rev
  | k+1, c::cs, chunk, rev => tokenize k cs (pushChar chunk c) rev
  | _, _, chunk, rev => (flush chunk rev).reverse

private def cSpace (c : Char) : Bool := c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13)

private def signPart : List Char → Bool × List Char
  | '-'::cs => (true, cs)
  | '+'::cs => (false, cs)
  | cs => (false, cs)

private def quoteValue (s : String) : Option Nat :=
  let b := s.toUTF8
  if b[0]?.any (fun c => c == 39 || c == 34) then some ((b[1]?.getD 0).toNat)
  else none

-- strto* gives precedence to trailing junk over range diagnostics.
private def numIssue (s : String) (used : Bool) (rest : List Char) (range : Bool) : Option String :=
  if !s.isEmpty && !used then some (s ++ ": expected numeric value")
  else if !rest.isEmpty then some (s ++ ": not completely converted")
  else if range then some (s ++ ": Numerical result out of range")
  else none

private def hexStart : List Char → Bool
  | '0'::x::d::_ => (x == 'x' || x == 'X') && digit d < 16
  | _ => false

private def integer (s : String) (signed : Bool) : Int × Option String := Id.run do
  if let some n := quoteValue s then return (Int.ofNat n, none)
  let (neg, cs) := signPart (s.toList.dropWhile cSpace)
  let (base, cs) := if hexStart cs then (16, cs.drop 2)
    else (if cs.head? == some '0' then 8 else 10, cs)
  let (ds, rest) := cs.span (fun c => digit c < base)
  let cap : Nat := if signed then (2^63 - (if neg then 0 else 1)) else 2^64 - 1
  let n := boundedDigits base (cap+1) ds
  let x : Int := Int.ofNat (min n cap)
  let x := if neg && (signed || n ≤ cap) then -x else x
  return (if signed then x else x % (2^64 : Int), numIssue s (!ds.isEmpty) rest (n > cap))

private structure State where
  args : List String
  out : ByteArray := .empty
  err : String := ""
  status : Nat := 0
  stop : Bool := false

private def diagnostic (msg : String) : String := "sh: 1: printf: " ++ msg ++ "\n"

private def fatal (s : State) (msg : String) : State :=
  { s with err := s.err ++ diagnostic msg, status := 2, stop := true }

private def note (s : State) : Option String → State
  | none => s
  | some msg => { s with err := s.err ++ diagnostic msg, status := 1 }

private def popArg (s : State) : String × State :=
  match s.args with
  | [] => ("", s)
  | a::args => (a, { s with args })

private def resolve (a : Amount) (s : State) : Int × State :=
  match a with
  | .num n => (Int.ofNat n, s)
  | .star =>
    let (arg, s) := popArg s
    let (n, msg) := integer arg true
    -- libc takes an int, not an intmax_t, for a star.
    ((n + 2^31) % (2^32) - 2^31, note s msg)

private structure Style where
  width : Nat
  prec : Option Nat
  left : Bool
  zero : Bool
  alt : Bool
  positive : String

private def getStyle (f : Field) (s : State) : Style × State := Id.run do
  let (w, s) := resolve f.width s
  let (p, s) := match f.prec with
    | none => (none, s)
    | some a => let (n, s) := resolve a s; (if n < 0 then none else some n.toNat, s)
  let has := f.flags.contains
  return (⟨w.natAbs, p, w < 0 || has '-', has '0', has '#',
    if has '+' then "+" else if has ' ' then " " else ""⟩, s)

private def fill (b : UInt8) : Nat → ByteArray → ByteArray
  | 0, out => out
  | n+1, out => fill b n (out.push b)

private def place (st : Style) (zero : Bool) (tag : String) (body out : ByteArray) : ByteArray :=
  let tag := tag.toUTF8
  let n := st.width - (tag.size + body.size)
  if st.left then fill 32 n (out ++ tag ++ body)
  else if zero && st.zero then fill 48 n (out ++ tag) ++ body
  else fill 32 n out ++ tag ++ body

private def inBase (base n : Nat) (upper : Bool := false) : String :=
  let s := String.ofList (Nat.toDigits base n)
  if upper then s.toUpper else s.toLower

private def printInt (c : Char) (st : Style) (arg : String) (s : State) : State := Id.run do
  let signed := c == 'd' || c == 'i'
  let (x, msg) := integer arg signed
  let n := x.natAbs
  let base := if c == 'o' then 8 else if c == 'X' || c == 'x' then 16 else 10
  let tag := if signed then (if x < 0 then "-" else st.positive)
    else if st.alt && base == 16 && n != 0 then (if c == 'x' then "0x" else "0X") else ""
  let ds := (if n == 0 && st.prec == some 0 then "" else inBase base n (c == 'X')).toUTF8
  let z := st.prec.getD 0 - ds.size
  let z := if st.alt && base == 8 && ds[0]? != some 48 then max 1 z else z
  let body := fill 48 z .empty ++ ds
  let s := note s msg
  return { s with out := place st st.prec.isNone tag body s.out }

private def printText (c : Char) (st : Style) (arg : String) (s : State) : State :=
  let (body, stop) := if c == 'b' then expand arg .empty
    else if c == 'c' then (ByteArray.empty.push (arg.toUTF8[0]?.getD 0), false)
    else (arg.toUTF8, false)
  let body := if c == 'c' then body else st.prec.elim body (fun n => body.extract 0 (min n body.size))
  { s with out := place st false "" body s.out, stop }

-- Parse and format binary64 values with integer arithmetic. Rounding the
-- input once to binary64 before printing matters (e.g. %.2f of 2.675).
private inductive Magnitude where
  | finite (mant : Nat) (scale : Int)  -- mant * 2^scale
  | inf
  | nan

private def scaled (n d base : Nat) (e : Int) : Nat × Nat :=
  if e < 0 then (n, d * base^e.natAbs) else (n * base^e.toNat, d)

private def nearest (n d : Nat) : Nat :=
  let q := n/d
  let r := (n % d) * 2
  if r > d || (r == d && q % 2 == 1) then q+1 else q

private def binary64 (n d : Nat) : Magnitude × Bool := Id.run do
  if n == 0 then return (.finite 0 0, false)
  let guess := Int.ofNat n.log2 - Int.ofNat d.log2
  let (a, b) := scaled n d 2 (-guess)
  let e := if a < b then guess - 1 else guess
  if e > 1023 then return (.inf, true)
  let scale := max (e - 52) (-1074)
  let (a, b) := scaled n d 2 (-scale)
  let m := nearest a b
  if m == 2^53 then
    if e == 1023 then return (.inf, true) else return (.finite (2^52) (scale+1), false)
  return (.finite m (if m == 0 then 0 else scale), e < -1022 && a % b != 0)

private def exponentPart (marker : Char) (limit : Nat) (cs : List Char) : Int × List Char := Id.run do
  let c::rest := cs | return (0, cs)
  if c.toLower != marker then return (0, cs)
  let (neg, rest) := signPart rest
  let (es, rest) := rest.span Char.isDigit
  if es.isEmpty then return (0, cs)
  let e := Int.ofNat (boundedDigits 10 limit es)
  return (if neg then -e else e, rest)

private def readMagnitude (cs : List Char) : Magnitude × Bool × Bool × List Char := Id.run do
  -- (magnitude, converted any characters?, range error?, suffix)
  let pre := (String.ofList (cs.take 8)).toLower
  if pre.startsWith "inf" then
    return (.inf, true, false, cs.drop (if pre == "infinity" then 8 else 3))
  if pre.startsWith "nan" then
    let rest := cs.drop 3
    if let '('::rs := rest then
      if let ')'::rs := rs.dropWhile (fun c => c.isAlphanum || c == '_') then
        return (.nan, true, false, rs)
    return (.nan, true, false, rest)
  let hex := hexStart cs || match cs with
    | '0'::x::'.'::d::_ => x.toLower == 'x' && digit d < 16
    | _ => false
  let base := if hex then 16 else 10
  let (whole, rs) := (if hex then cs.drop 2 else cs).span (fun c => digit c < base)
  let (frac, rs) := match rs with
    | '.'::rest => rest.span (fun c => digit c < base)
    | _ => ([], rs)
  if whole.isEmpty && frac.isEmpty then return (.finite 0 0, false, false, cs)
  -- No significand of this length can cancel an exponent beyond this bound
  -- enough to bring it back into binary64 range.
  let limit := 2048 + 4 * (whole.length + frac.length)
  let (e, rs) := exponentPart (if hex then 'p' else 'e') limit rs
  let ds := (whole ++ frac).dropWhile (· == '0')
  if ds.isEmpty then return (.finite 0 0, true, false, rs)
  let unit : Int := if hex then 4 else 1
  let e := e - unit * Int.ofNat frac.length
  let order := e + unit * Int.ofNat (ds.length - 1)
  if order > (if hex then 1023 else 308) then return (.inf, true, true, rs)
  if order < (if hex then -1078 else -324) then return (.finite 0 0, true, true, rs)
  let (a, b) := scaled (digitsValue base ds) 1 (if hex then 2 else 10) e
  let (m, range) := binary64 a b
  return (m, true, range, rs)

private def readFloat (s : String) : Bool × Magnitude × Option String := Id.run do
  if let some n := quoteValue s then return (false, (binary64 n 1).1, none)
  let (neg, cs) := signPart (s.toList.dropWhile cSpace)
  let (m, used, range, rest) := readMagnitude cs
  return (neg && used, m, numIssue s used rest range)

/-- Insert a radix point after 'point' digits, extending either side with zeros. -/
private def layout (ds : List Char) (point : Int) (places : Nat) (alt : Bool) : ByteArray :=
  let i := point.toNat
  let lhs := if i == 0 then "0".toUTF8 else
    fill 48 (i - ds.length) (String.ofList (ds.take i)).toUTF8
  if places == 0 && !alt then lhs else
    let lead := min places (-point).toNat
    let frac := (ds.drop i).take (places - lead)
    fill 48 (places - lead - frac.length) (fill 48 lead (lhs.push 46) ++ (String.ofList frac).toUTF8)

private def exponentText (c : Char) (e : Int) (w : Nat) : ByteArray :=
  let ds := (toString e.natAbs).toUTF8
  let tag := (String.singleton c ++ (if e < 0 then "-" else "+")).toUTF8
  fill 48 (w - ds.size) tag ++ ds

private def trimZeros (cs : List Char) : List Char :=
  let ds := (cs.reverse.dropWhile (· == '0')).reverse
  if ds.isEmpty then ['0'] else ds

private def hexFloat (c : Char) (st : Style) (m : Nat) (scale : Int) : ByteArray :=
  let k := min 13 (st.prec.getD 13)
  let ds := (inBase 16 (nearest m (16^(13-k))) (c == 'A')).toList
  let ds := List.replicate (k+1-ds.length) '0' ++ ds
  let ds := if st.prec.isNone then trimZeros ds else ds
  layout ds 1 (st.prec.getD (ds.length-1)) st.alt ++
    exponentText (if c == 'A' then 'P' else 'p') (if m == 0 then 0 else scale+52) 1

private def decimalFloat (c : Char) (st : Style) (m : Nat) (scale : Int) : ByteArray := Id.run do
  -- Exact finite decimal coefficient v and its number k of fraction digits.
  let k := (-scale).toNat
  let v := if scale < 0 then m * 5^k else m * 2^scale.toNat
  let p := st.prec.getD 6
  if c.toLower == 'f' then
    let kept := min p k
    let ds := (toString (nearest v (10^(k-kept)))).toList
    return layout ds (Int.ofNat ds.length - Int.ofNat kept) p st.alt
  let g := c.toLower == 'g'
  let sig := if g then max 1 p else p+1
  let ds := (toString v).toList
  let e := Int.ofNat ds.length - Int.ofNat k - 1
  let (ds, e) := if sig ≥ ds.length then (ds, e) else
    let rs := (toString (nearest v (10^(ds.length-sig)))).toList
    (rs.take sig, if rs.length > sig then e+1 else e)
  let sci := !g || e < -4 || e ≥ Int.ofNat sig
  let point := if sci then 1 else e+1
  let ds := if g && !st.alt then trimZeros ds else ds
  let count := if g && !st.alt then ds.length else sig
  let body := layout ds point (Int.ofNat count - point).toNat st.alt
  if !sci then return body
  return body ++ exponentText (if c.isUpper then 'E' else 'e') e 2

private def printFloat (c : Char) (st : Style) (arg : String) (s : State) : State :=
  let (neg, m, msg) := readFloat arg
  let s := note s msg
  let sign := if neg then "-" else st.positive
  let out := match m with
    | .nan => place st false sign (if c.isUpper then "NAN" else "nan").toUTF8 s.out
    | .inf => place st false sign (if c.isUpper then "INF" else "inf").toUTF8 s.out
    | .finite n scale =>
      if c.toLower == 'a' then
        place st true (sign ++ (if c == 'A' then "0X" else "0x")) (hexFloat c st n scale) s.out
      else place st true sign (decimalFloat c st n scale) s.out
  { s with out }

-- Extremely wide fields can't safely be materialized in the repeat runner.
-- Decline rather than silently truncate. String precisions only slice input.
private def maxField : Nat := 16*1024*1024

private def renderField (f : Field) (s : State) : Option State := do
  let (st, s) := getStyle f s
  let some c := f.conv | return fatal s "missing format character"
  let txt := "bsc".contains c
  let int := "diouxX".contains c
  if !txt && !int && !"aAeEfFgG".contains c then
    if c.toNat > 127 then none else return fatal s (f.spelling ++ ": invalid directive")
  else if st.width > maxField || st.prec.getD 0 > (if txt then 2^31-1 else maxField) then none
  else
    let (arg, s) := popArg s
    return if txt then printText c st arg s
      else if int then printInt c st arg s else printFloat c st arg s

private def render : List Token → State → Option State
  | [], s => some s
  | .literal bs :: ts, s => render ts { s with out := s.out ++ bs }
  | .field f :: ts, s => do
    let s ← renderField f s
    if s.stop then return s else render ts s

private def passes (ts : List Token) (usesArgs : Bool) : Nat → State → Option State
  | 0, s => some s
  | k+1, s => do
    let s ← render ts s
    if s.stop || s.args.isEmpty || !usesArgs then return s
    else passes ts usesArgs k s

private def printf (args : List String) : Option State := do
  let opts := args.head?.getD ""
  let s : State := ⟨[], .empty, "", 0, false⟩
  if opts.startsWith "-" && opts != "-" && opts != "--" then
    let optionChar := (opts.toList.drop 1).headD '-'
    if optionChar.toNat > 127 then none
    else return fatal s ("Illegal option -" ++ String.singleton optionChar)
  let args := if opts == "--" then args.drop 1 else args
  let fmt :: args := args | return fatal s "usage: printf format [arg ...]"
  let cs := fmt.toList
  let ts := tokenize cs.length cs .empty []
  let fields := ts.any fun | .literal _ => false | .field _ => true
  -- A pass with a field consumes at least one operand or exits.
  passes ts fields (args.length + 1) { s with args }

private abbrev Reply := Nat × String × String

private def truth (b : Bool) : Reply := (if b then 0 else 1, "", "")

private def testNumber (arg : String) : Option Int :=
  let (neg, cs) := signPart (arg.toList.dropWhile cSpace)
  let (ds, rest) := cs.span Char.isDigit
  let n := boundedDigits 10 (2^63+1) ds
  if ds.isEmpty || !rest.all cSpace || n > 2^63 - (if neg then 0 else 1) then none
  else some (if neg then -(Int.ofNat n) else Int.ofNat n)

-- Recognize only self-contained tests. In particular, never guess at inode
-- attributes or try to resolve relative paths in this pure layer.
private def testAtom (name : String) : List String → Option Reply
  | [] => some (truth false)
  | [s] | ["-n", s] => some (truth (!s.isEmpty))
  | ["-z", s] | ["!", s] => some (truth s.isEmpty)
  | [a, "=", b] => some (truth (a == b))
  | [a, "!=", b] => some (truth (a != b))
  | [a, "<", b] => some (truth (a < b))
  | [a, ">", b] => some (truth (a > b))
  | [a, op, b] => do
    if !["-eq","-ne","-lt","-le","-gt","-ge"].contains op then none else
    let bad := fun s => (2, "", "sh: 1: " ++ name ++ ": Illegal number: " ++ s ++ "\n")
    let some x := testNumber a | return bad a
    let some y := testNumber b | return bad b
    return truth (match op with
      | "-eq" => x == y | "-ne" => x != y | "-lt" => x < y
      | "-le" => x ≤ y | "-gt" => x > y | _ => x ≥ y)
  | _ => none

private def testCmd (name : String) (args : List String) : Option Reply := do
  let mut xs := args
  if name == "[" then
    let close::rs := args.reverse | return (2, "", "sh: 1: [: missing ]\n")
    if !close.startsWith "]" then return (2, "", "sh: 1: [: missing ]\n")
    xs := rs.reverse
  (testAtom name xs).orElse fun _ => do
    let "!"::rs := xs | none
    let (code, out, err) ← testAtom name rs
    return (if code < 2 then 1-code else code, out, err)

/-- Interpret a shell builtin after word splitting/quoting and before redirection.
    Targets a single-line `sh -c` on 64-bit Linux in the C locale. Returns
    none for unsupported commands/tests, excessive field expansions, and
    output that cannot be represented as UTF-8 in the String interface. -/
def run (argv : List String) : Option (Nat × String × String) := do
  match argv with
  | "echo" :: args =>
    let nl := args.head? != some "-n"
    let out := echoArgs nl (if nl then args else args.drop 1) .empty
    return (0, ← String.fromUTF8? out, "")
  | "printf" :: args =>
    let s ← printf args
    return (s.status, ← String.fromUTF8? s.out, s.err)
  | "true" :: _ | ":" :: _ => return (0, "", "")
  | "false" :: _ => return (1, "", "")
  | "test" :: xs => testCmd "test" xs
  | "[" :: xs => testCmd "[" xs
  | _ => none

def packed (argv : List String) : Option (Nat × ByteArray × String) := do
  match argv with
  | "echo" :: args =>
    let nl := args.head? != some "-n"
    return (0,echoArgs nl (if nl then args else args.drop 1) .empty,"")
  | "printf" :: args =>
    let s ← printf args
    return (s.status,s.out,s.err)
  | _ =>
    let (code,out,err) ← run argv
    return (code,out.toUTF8,err)

end Repeat.Builtins
