import Hush.Raw
import Hush.Types
namespace Hush.Lex
open Hush.Types

-- Each element in cs is a single source octet lifted to a Char (0..255),
-- so grammar tests stay readable. n and columns both count bytes.
private structure Cur where
  cs : List Char
  p : Pos
  n : Nat

private def advance (p : Pos) (c : Char) : Pos :=
  if c == '\n' then ⟨p.line + 1, 0⟩ else ⟨p.line, p.col + 1⟩

private def next (s : Cur) : Cur :=
  match s.cs with
  | [] => s
  | c :: t => ⟨t, advance s.p c, s.n - 1⟩

-- Valid UTF-8 slices form strings. If recovery splits a scalar, retain
-- the individual byte values in the diagnostic or recovered fragment.
private def decode (bs : List Char) : String :=
  if bs.all (fun c => c.toNat < 128) then String.ofList bs else
    (String.fromUTF8? (bs.map (fun c => c.toNat.toUInt8)).toByteArray).getD (String.ofList bs)

private def spelling (b e : Cur) : String := decode (b.cs.take (b.n - e.n))

private def spanLoop (f : Char → Bool) : Nat → Cur → Cur
  | 0, s => s
  | k + 1, s => match s.cs with
    | c :: _ => if f c then spanLoop f k (next s) else s
    | [] => s

private def span (s : Cur) (f : Char → Bool) : Cur := spanLoop f s.n s

private def white (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0C'

private def nameHead (c : Char) := c.isAlpha || c == '_'
private def nameTail (c : Char) := nameHead c || c.isDigit

private def escaped (c : Char) : String :=
  match c with
  | '\x00' => "\\0"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\t' => "\\t"
  | '\\' => "\\\\"
  | '"' => "\\\""
  | '\'' => "\\'"
  | x => String.singleton x

private def escapeText := Hush.Raw.escape

private def escapeVal : Char → Option Char
  | '0' => some '\x00'
  | 'n' => some '\n'
  | 't' => some '\t'
  | '\\' => some '\\'
  | '"' => some '"'
  | '\'' => some '\''
  | _ => none

private def token (k t : String) (b e : Cur) (d : String) (ps : List Node := []) : Tok :=
  ⟨k, t, b.p, d, spelling b e, ps⟩

private def plain (k : String) (b e : Cur) : Tok :=
  let raw := spelling b e
  ⟨k, raw, b.p, raw, raw, []⟩

private def err (b e : Cur) (m : String) : Tok := token "err" m b e m

private def hexDigit (n : Nat) : Char := Char.ofNat (if n < 10 then n + 48 else n + 87)

private def debugByte (c : Char) : String := Id.run do
  let n := c.toNat
  if c == '"' then return "\""
  if ['\t','\r','\n','\x00'].contains c then return escaped c
  if n < 32 || (n >= 127 && n <= 160) || n == 173 then
    let digits := if n < 16 then [hexDigit n] else [hexDigit (n / 16), hexDigit (n % 16)]
    return "\\u{" ++ String.ofList digits ++ "}"
  return escaped c

private def found : List Char → String
  | [] => "unexpected end of file."
  | c :: _ => "unexpected '" ++ debugByte c ++ "'."

private def badEscape (b e : Cur) (c : Char) : Tok :=
  err b e ("invalid escape sequence '\\" ++ String.singleton c ++ "'.")

-- A batch carries a forward continuation and *reverse*-ordered tokens.
-- In particular, quoted literal diagnostics precede the recovered literal.
private structure Batch where
  stop : Cur
  rev : List Tok

private def quotedLoop (b : Cur) (q : Char) :
    Nat → Cur → List Char → List Tok → Batch
  | 0, s, _, ds => ⟨s, err s s (found []) :: ds⟩
  | fuel+1, s, buf, ds => Id.run do
    let x := next s
    let byte := q == '\''
    match s.cs with
    | [] => return ⟨s, err s s (found []) :: ds⟩
    | c :: _ =>
      if c == q then
        if byte && buf.isEmpty then return ⟨x, err b x "empty char literal." :: ds⟩
        let v := if byte then String.ofList buf.reverse else Hush.Raw.decode (buf.reverse.map (fun c => c.toNat.toUInt8))
        let delim := String.singleton q
        let t := token (if byte then "byte" else "str") v b x (delim ++ escapeText v ++ delim)
        return ⟨x, t :: ds⟩
      if byte && !buf.isEmpty then
        return quotedLoop b q fuel x buf (err s x (found s.cs) :: ds)
      if c == '\\' then
        match x.cs with
        | [] => return ⟨x, err x x (found []) :: ds⟩
        | d :: _ =>
          let e := next x
          match escapeVal d with
          | some v => return quotedLoop b q fuel e (v :: buf) ds
          | none => return quotedLoop b q fuel e (if byte then ['\x00'] else buf)
                      (badEscape s e d :: ds)
      return quotedLoop b q fuel x (c :: buf) ds

private def quoted (b : Cur) (q : Char) : Batch :=
  quotedLoop b q b.n (next b) [] []

private def zeros (n : Nat) : String := String.ofList (List.replicate n '0')

-- Place a decimal point without ever printing an exponent or a trailing
-- fractional zero. The mantissa/exponent obtained from a float are small.
private def decimalText (m : Nat) (e : Int) : String := Id.run do
  if m == 0 then return "0"
  let cs := (toString m).toList
  let sig := (cs.reverse.dropWhile (· == '0')).reverse
  let z := e + Int.ofNat (cs.length - sig.length)
  if z >= 0 then return String.ofList sig ++ zeros z.toNat
  let places := z.natAbs
  if sig.length ≤ places then
    return "0." ++ zeros (places - sig.length) ++ String.ofList sig
  let i := sig.length - places
  return String.ofList (sig.take i) ++ "." ++ String.ofList (sig.drop i)

-- Multiply an unsigned rational by base^k. All rounding below is integer
-- arithmetic: no dependence on a native printf, locale or FP instruction.
private def scaleRat (base : Nat) (k : Int) (n d : Nat) : Nat × Nat :=
  if k < 0 then (n, d * base ^ k.natAbs) else (n * base ^ k.toNat, d)

private def logRatio (base : Nat) (guess : Int) (n d : Nat) : Int :=
  let (a,b) := scaleRat base (-guess) n d
  if a < b then guess - 1 else guess

private def nearest (n d : Nat) : Nat :=
  let q := n / d
  let r := 2 * (n % d)
  if r > d || (r == d && q % 2 == 1) then q+1 else q

-- In units of 2^(binary exponent - 2), c is the rounded value, and
-- lo and hi are its two midpoints. Try coarser decimal grids first.
private def shortest (tn td lo c hi : Nat) (closed : Bool) : Nat → Int → String
  | 0, p =>
    let (n,d) := scaleRat 10 (-p) tn td
    decimalText (nearest (c*n) d) p
  | k+1, p => Id.run do
    let (n,d) := scaleRat 10 (-p) tn td
    let a := nearest (c*n) d
    let floorA := (c*n) / d
    let other := if a == floorA then floorA + 1 else floorA
    let valid (i : Nat) := (lo*n < i*d || (closed && lo*n == i*d)) &&
                             (i*d < hi*n || (closed && i*d == hi*n))
    if valid a then return decimalText a p
    if valid other then return decimalText other p
    return shortest tn td lo c hi closed k (p-1)

private def floatText (m : Nat) (z : Int) : String := Id.run do
  if m == 0 then return "0"
  let digits := (toString m).length
  let mag := Int.ofNat digits - 1 + z
  if mag > 308 then return "inf"
  if mag < -324 then return "0"
  -- Short decimal inputs in the normal range already round-trip as written.
  if digits ≤ 15 && mag >= -307 && mag ≤ 307 then return decimalText m z
  let (n,d) := scaleRat 10 z m 1
  let logB := logRatio 2 (Int.ofNat n.log2 - Int.ofNat d.log2) n d
  let unit := max (logB - 52) (-1074)
  let (a,b) := scaleRat 2 (-unit) n d
  let mant := nearest a b
  let carry := mant == 2^53
  let m' := if carry then mant / 2 else mant
  let e' := if carry then unit+1 else unit
  if e' > 971 then return "inf"
  if m' == 0 then return "0"
  let c := 4*m'
  let leftWidth := if m' == 2^52 && e' > -1074 then 1 else 2
  let (tn,td) := scaleRat 2 (e'-2) 1 1
  let cn := c*tn
  let logD := logRatio 10 (Int.ofNat (toString cn).length - Int.ofNat (toString td).length) cn td
  return shortest tn td (c-leftWidth) c (c+2) (m' % 2 == 0) 17 logD

private def numeric (b : Cur) : Batch := Id.run do
  let i := span b Char.isDigit
  let whole := spelling b i
  let dot := i.cs.head? == some '.'
  let f := if dot then next i else i
  let v := if dot then span f Char.isDigit else i
  if dot && f.n == v.n then return ⟨next v, [err b (next v) (found v.cs)]⟩
  let expn := v.cs.head? == some 'e' || v.cs.head? == some 'E'
  if !dot && !expn then
    let n := whole.toNat?.getD 0
    if n > 9223372036854775807 then return ⟨i, [err b i ("invalid number '" ++ whole ++ "'.")]⟩
    let t := toString n
    return ⟨i, [token "int" t b i t]⟩
  let ex := if expn then next v else v
  let e := if expn then span ex Char.isDigit else ex
  if expn && e.n == ex.n then return ⟨next e, [err b (next e) (found e.cs)]⟩
  let mant := ((whole ++ spelling f v).toNat?).getD 0
  let pow := Int.ofNat ((spelling ex e).toNat?.getD 0)
  let z := pow - Int.ofNat (f.n - v.n)
  let t := floatText mant z
  return ⟨e, [token "float" t b e t]⟩

private def cmdSep (c : Char) : Bool :=
  white c || [';', '?', '<', '>', '}', '#'].contains c

private structure WordAcc where
  frags : List Node := []
  buf : List Char := []
  bp : Pos := {}
  shown : List String := []
  errors : List Tok := []
  delim : Option Char := none
  qp : Pos := {}
  fresh : Bool := false

private def flush (a : WordAcc) : WordAcc :=
  if a.buf.isEmpty then a else
    let v := decode a.buf.reverse
    { a with buf := [], frags := leaf "lit" v a.bp :: a.frags, shown := escapeText v :: a.shown }

private def addLit (a : WordAcc) (c : Char) (p : Pos) : WordAcc :=
  { a with
    bp := if a.buf.isEmpty then (if a.fresh then a.qp else p) else a.bp
    buf := c :: a.buf, fresh := false }

private def addPart (a : WordAcc) (k v d : String) (p : Pos) : WordAcc :=
  let a := flush a
  { a with frags := leaf k v p :: a.frags, fresh := false, shown := d :: a.shown }

private def enterQ (a : WordAcc) (c : Char) (p : Pos) : WordAcc :=
  let a := flush a
  { a with delim := some c, qp := p, fresh := true, shown := String.singleton c :: a.shown }

private def leaveQ (a : WordAcc) (c : Char) : WordAcc :=
  let a := flush a
  { a with delim := none, fresh := false, shown := String.singleton c :: a.shown
           frags := if a.fresh then leaf "lit" "" a.qp :: a.frags else a.frags }

private def keyword (s : String) : Bool :=
  ["let", "function", "return", "break", "if", "then", "else", "elseif",
   "while", "do", "for", "in", "end", "nil", "true", "false", "self",
   "and", "or", "not"].contains s

private def validName (v : String) : Bool :=
  match v.toList with
  | c :: cs => nameHead c && cs.all nameTail && !keyword v
  | [] => false

private inductive VarRead where
  | ok (v : String) (stop : Cur)
  | bad (v : String) (lexemeEnd resumeAt : Cur)
  | eof (atEnd : Cur)

private def checkName (b e resumeAt : Cur) : VarRead :=
  let v := spelling b e
  if validName v then .ok v resumeAt else .bad v resumeAt resumeAt

private def readVar (s : Cur) : VarRead :=
  let t := next s
  match t.cs with
  | [] => .eof t
  | '{' :: _ =>
    let b := next t
    let e := span b (· != '}')
    if e.cs.isEmpty then .eof e else checkName b e (next e)
  | c :: _ =>
    if nameHead c then
      let e := span (next t) nameTail
      checkName t e e
    else
      let e := next t
      -- A bad initial byte in the short form discards the next input
      -- byte too. A complete but invalid name (e.g. a keyword) does not.
      .bad (String.singleton c) e (next e)

private def shellEscape (delim : Option Char) (c : Char) : Option Char :=
  match escapeVal c with
  | some x => some x
  | none =>
    if (c == '$' && delim != some '\'') ||
       (delim.isNone && (white c || [';', '?', '<', '>', '=', '#'].contains c))
    then some c else none

private def redirChar (c : Char) : Bool := c == '>' || c == '<'

private def finishWord (b e : Cur) (acc : WordAcc) : Batch := Id.run do
  let a := flush acc
  let ps := if a.frags.isEmpty then [leaf "lit" "" b.p] else a.frags.reverse
  let v := String.join (ps.map fun n => if n.tag == "var" then "$" ++ n.val else n.val)
  let t := token "word" v b e (String.join a.shown.reverse) ps
  return ⟨e, t :: a.errors⟩

private def wordEOF (b e : Cur) (a : WordAcc) : Batch :=
  if a.delim.isSome then ⟨e, a.errors⟩ else
    let w := finishWord b e a
    ⟨e, err e e (found []) :: w.rev⟩

private def expansionPanic (s : Cur) (c : Char) : Tok :=
  let line := if c == '[' then "87" else "91"
  let msg := "src/syntax/lexer/automata/expansion.rs:" ++ line ++ ":17:\nnot yet implemented"
  token "fatal" msg s (next s) msg

private def wordLoop (b : Cur) : Nat → Cur → WordAcc → Batch
  | 0, s, a => wordEOF b s a
  | k+1, s, a => Id.run do
    let u := next s
    match s.cs with
    | [] => return wordEOF b s a
    | c :: _ =>
      if a.delim.isNone && cmdSep c then return finishWord b s a
      if a.delim == some c then return wordLoop b k u (leaveQ a c)
      if a.delim.isNone then
        if c == '\'' || c == '"' then return wordLoop b k u (enterQ a c s.p)
        if c == '[' || c == '{' then return ⟨u, [expansionPanic s c]⟩
      if c == '\\' then
        match u.cs with
        | [] => return ⟨u, err u u (found []) :: a.errors⟩
        | d :: _ =>
          let e := next u
          match shellEscape a.delim d with
          | some ch => return wordLoop b k e (addLit a ch s.p)
          | none =>
            let a := { a with errors := badEscape s e d :: a.errors }
            -- Recovery resumes by taking a literal byte, even if it is
            -- normally a delimiter, whitespace, or another backslash.
            match e.cs with
            | [] => return wordEOF b e a
            | d' :: _ => return wordLoop b k (next e) (addLit a d' e.p)
      if c == '$' && a.delim != some '\'' then
        match readVar s with
        | .ok v e => return wordLoop b k e (addPart a "var" v ("${{" ++ v ++ "}}") s.p)
        | .bad v e r =>
          let t := err s e ("invalid identifier '" ++ v ++ "'.")
          return wordLoop b k r { a with errors := t :: a.errors }
        | .eof e => return ⟨e, err e e (found []) :: a.errors⟩
      if a.delim.isNone then
        let special := match c with
          | '*' => some "star"
          | '%' => some "one"
          | '~' => if b.n == s.n && u.cs.head? == some '/' then some "home" else none
          | '=' => some "eq"
          | _ => none
        if let some kind := special then
          let v := String.singleton c
          return wordLoop b k u (addPart a kind v v s.p)
      return wordLoop b k u (addLit a c s.p)

private inductive Mode where
  | script
  | cmd

private def emitSym (b e : Cur) (m : Mode) : Batch × Mode := (⟨e, [plain "sym" b e]⟩, m)

private def lexStep (s : Cur) (m : Mode) : Batch × Mode := Id.run do
  let c :: _ := s.cs | return (⟨s, []⟩, m)
  let t := next s
  if white c then return (⟨span s white, []⟩, m)
  if c == '#' then return (⟨span s (· != '\n'), []⟩, m)
  match m with
  | .script =>
    if nameHead c then
      let e := span s nameTail
      let raw := spelling s e
      return (⟨e, [plain (if keyword raw then "kw" else "id") s e]⟩, m)
    if c.isDigit then return (numeric s, m)
    if c == '\'' || c == '"' then return (quoted s c, m)
    if c == '{' then return emitSym s t .cmd
    let d := t.cs.head?
    if (c == '$' || c == '&') && d == some '{' then
      return emitSym s (next t) .cmd
    if (['=', '!', '<', '>'].contains c && d == some '=') ||
       (c == '+' && d == some '+') || (c == '@' && d == some '[') then
      return emitSym s (next t) m
    if ['=', '<', '>', '+', '-', '*', '/', '%', '(', ')', '[', ']', ',', ':', '.', '?'].contains c then
      return emitSym s t m
    return (⟨t, [err s t (found s.cs)]⟩, m)
  | .cmd =>
    if c == '}' then return emitSym s t .script
    if redirChar c then
      let e := if t.cs.head? == some c then next t else t
      return emitSym s e .cmd
    if [';', '|', '?'].contains c then return emitSym s t .cmd
    return (wordLoop s (s.n+1) s {}, .cmd)

private def isRedir (t : Tok) : Bool :=
  t.kind == "sym" && ["<", ">", "<<", ">>"].contains t.text

-- Redirection roles are assigned in token order, not by byte adjacency.
-- This also works across whitespace and comments without extra source scans.
private def finishTokens : List Tok → List Tok → List Tok
  | [], out => out
  | t :: rem, out =>
    let fd := t.kind == "word" && (out.head?.any isRedir || rem.head?.any isRedir) &&
              !t.raw.isEmpty && t.raw.toList.all Char.isDigit
    let u := if fd then { t with kind := "fd", text := t.raw, parts := [] } else t
    finishTokens rem (u :: out)

-- In both modes every step from a nonempty suffix consumes at least one
-- character. A source-sized structural bound therefore suffices at top
-- level, independently of quoting, interpolation and recovery.
private def scan : Nat → Cur → Mode → List Tok → List Tok
  | 0, _, _, ts => finishTokens ts []
  | k+1, s, m, ts =>
    match s.cs with
    | [] => finishTokens ts []
    | _ :: _ =>
      let (r,m') := lexStep s m
      match r.rev with
      | f :: more =>
        if f.kind == "fatal" then [f] else scan k r.stop m' (f :: (more ++ ts))
      | [] => scan k r.stop m' ts

/-- Tokenize script and embedded command blocks, preserving source spelling.
Lexical errors are tokens in emission order. No sentinel is appended. -/
def lex (source : String) : List Tok :=
  let cs := (Hush.Raw.encode source).map fun b => Char.ofNat b.toNat
  let n := cs.length
  scan n ⟨cs, ⟨1,0⟩, n⟩ .script []

end Hush.Lex
