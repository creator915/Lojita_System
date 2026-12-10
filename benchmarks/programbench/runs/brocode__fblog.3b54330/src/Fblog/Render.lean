import Fblog.Types
namespace Fblog.Render
open Fblog.Types

/-- A one-based position in the template, before consuming the opening brace. -/
structure Site where
  line : Nat := 1
  col : Nat := 1
  deriving Inhabited

private def stepPos (p : Site) (c : Char) : Site :=
  if c == '\n' then ⟨p.line + 1, 1⟩ else ⟨p.line, p.col + 1⟩

private def advance (p : Site) (cs : List Char) := cs.foldl stepPos p

private def errAt (name : String) (p : Site) (msg : String) : String :=
  "Error rendering " ++ quote name ++ " line " ++ toString p.line ++ ", col " ++
    toString p.col ++ ": " ++ msg

private abbrev Chars := List Char

private def strip? : Chars → Chars → Option Chars
  | [], xs => some xs
  | _ :: _, [] => none
  | c :: cs, d :: ds => if c == d then strip? cs ds else none

private def revStr (cs : Chars) := String.ofList cs.reverse
private def trim (s : String) := s.trimAscii.toString

private inductive Piece where
  | text (s : String)
  | tag (p : Site) (body indent : String)

-- Delimiters inside quoted literals, bracketed keys, or JSON object
-- arguments do not end an expression. Comment bodies need no balancing.
private structure TagEnd where
  bodyRev : Chars
  rest : Chars
  rightTrim : Bool
  next : Site

private def startsQuote (acc : Chars) (brackets : Nat) (c : Char) : Bool :=
  (c == '"' || c == '\'') &&
    (brackets == 0 || ((acc.dropWhile Char.isWhitespace).head?).any fun p =>
      p == '[' || p == ',' || p == ':' || p == '{')

private def escapedHead (acc : Chars) := (acc.takeWhile (· == '\\')).length % 2 == 1

private def readTag (closing : Chars) (comment : Bool)
    (cs : Chars) (p : Site) (acc : Chars := [])
    (q : Option Char := none) (escaped : Bool := false)
    (braces brackets : Nat := 0) : Option TagEnd :=
  match cs with
  | [] => none
  | c :: tail => Id.run do
    if q.isNone && braces == 0 && brackets == 0 then
      if let some rest := strip? closing cs then
        return some ⟨acc, rest, false, advance p closing⟩
      if let some rest := strip? ('~' :: closing) cs then
        return some ⟨acc, rest, true, advance p ('~' :: closing)⟩
      if comment && closing.head? == some '-' then
        if let some rest := strip? "--~}}".toList cs then
          return some ⟨acc, rest, true, advance p "--~}}".toList⟩
    let p' := stepPos p c
    if comment then return readTag closing comment tail p' (c :: acc)
    if let some qc := q then
      let q' := if !escaped && c == qc then none else q
      return readTag closing comment tail p' (c :: acc) q' (!escaped && c == '\\') braces brackets
    let q' := if startsQuote acc brackets c then some c else none
    let ob := if c == '{' && brackets == 0 then braces + 1 else
              if c == '}' && brackets == 0 then braces - 1 else braces
    let sb := if c == '[' then brackets + 1 else if c == ']' && !escapedHead acc then brackets - 1 else brackets
    return readTag closing comment tail p' (c :: acc) q' false ob sb

private def emitText (buf : Chars) (out : List Piece) : List Piece :=
  if buf.isEmpty then out else .text (revStr buf) :: out

private def indentChar (c : Char) := c == ' ' || c == '\t'
private def startsKeyword (s kw : String) :=
  match strip? kw.toList s.toList with
  | some [] => true
  | some (c :: _) => c.isWhitespace
  | none => false

private def standaloneTag (s : String) : Bool :=
  s.startsWith "#" || s.startsWith "/" || s.startsWith "^" || s.startsWith "!" ||
  s.startsWith ">" || s.startsWith "*" || startsKeyword s "else"

private def standaloneRest? (cs : Chars) : Option (Chars × Chars) :=
  let spaces := cs.takeWhile indentChar
  match cs.dropWhile indentChar with
  | [] => some (spaces, [])
  | '\n' :: rest => some (spaces ++ ['\n'], rest)
  | '\r' :: '\n' :: rest => some (spaces ++ ['\r', '\n'], rest)
  | _ => none

private structure AfterTag where
  rest : Chars
  next : Site
  atIndent : Bool
  pieces : List Piece

private def afterTag (p : Site) (hit : TagEnd) (body : String) (comment trimLeft bol : Bool)
    (buf : Chars) (out : List Piece) : AfterTag :=
  let stand := if bol && standaloneTag body then standaloneRest? hit.rest else none
  let trimmed := if trimLeft then buf.dropWhile Char.isWhitespace
                 else if stand.isSome then buf.dropWhile indentChar else buf
  let prior := emitText trimmed out
  let indent := if stand.isSome && !trimLeft then revStr (buf.takeWhile indentChar) else ""
  let pieces := if comment then prior else .tag p body indent :: prior
  let (spaces, rest) := if hit.rightTrim then
                          (hit.rest.takeWhile Char.isWhitespace, hit.rest.dropWhile Char.isWhitespace)
                        else stand.getD ([], hit.rest)
  let next := advance hit.next spaces
  ⟨rest, next, next.line > hit.next.line, pieces⟩

-- Raw block text is not rescanned for interpolation or helper calls.
private def rawEnd (cs : Chars) (p : Site) (bol : Bool) (buf : Chars) (out : List Piece) :
    Option AfterTag :=
  match cs with
  | '{' :: '{' :: '{' :: '{' :: '/' :: tail => do
    let hit ← readTag "}}}}".toList false tail {p with col := p.col + 5}
    return afterTag p hit ("/" ++ trim (revStr hit.bodyRev)) false false bol buf out
  | '{' :: '{' :: '{' :: '{' :: '~' :: '/' :: tail => do
    let hit ← readTag "}}}}".toList false tail {p with col := p.col + 6}
    return afterTag p hit ("/" ++ trim (revStr hit.bodyRev)) false true bol buf out
  | c :: rest => rawEnd rest (stepPos p c) (c == '\n' || (bol && indentChar c)) (c :: buf) out
  | [] => none

private def scan (name : String) : Nat → Chars → Site → Bool → Chars → List Piece →
    Except String (List Piece)
  | 0, _, p, _, _, _ => .error (errAt name p "Invalid template")
  | _ + 1, [], _, _, buf, out => .ok (emitText buf out).reverse
  | n + 1, '{' :: '{' :: tail, p, bol, buf, out => do
    -- One backslash quotes a delimiter; a doubled backslash is literal.
    let slashes := (buf.takeWhile (· == '\\')).length
    let buf := List.replicate (slashes / 2) '\\' ++ buf.drop slashes
    if slashes % 2 == 1 then
      return ← scan name n tail (advance p ['{','{']) false ('{' :: '{' :: buf) out
    if let some raw := strip? ['{','{'] tail then
      let lt := raw.head? == some '~'
      let some hit := readTag "}}}}".toList false (if lt then raw.drop 1 else raw)
                        {p with col := p.col + 4 + lt.toNat}
        | .error (errAt name p "Unclosed raw block")
      let a := afterTag p hit ("#" ++ trim (revStr hit.bodyRev)) false lt bol buf out
      let some endTag := rawEnd a.rest a.next a.atIndent [] a.pieces
        | .error (errAt name p "Unclosed raw block")
      return ← scan name n endTag.rest endTag.next endTag.atIndent [] endTag.pieces
    let ltrim := tail.head? == some '~'
    let r := if ltrim then tail.drop 1 else tail
    let isLong := "!--".toList.isPrefixOf r
    let triple := r.head? == some '{'
    let inner := if isLong then r.drop 3 else if triple then r.drop 1 else r
    let ltrim' := triple && inner.head? == some '~'
    let start := if ltrim' then inner.drop 1 else inner
    let openLen := 2 + ltrim.toNat + (if isLong then 3 else triple.toNat) + ltrim'.toNat
    let bodyStart : Site := {p with col := p.col + openLen}
    let close := if isLong then "--}}" else if triple then "}}}" else "}}"
    let comment := isLong || r.head? == some '!'
    let some hit := readTag close.toList comment start bodyStart
      | .error (errAt name p "Unclosed template expression")
    let body := if comment then "!" else trim (revStr hit.bodyRev)
    let a := afterTag p hit body comment (ltrim || ltrim') bol buf out
    return ← scan name n a.rest a.next a.atIndent [] a.pieces
  | n + 1, c :: tail, p, bol, buf, out =>
    scan name n tail (stepPos p c) (c == '\n' || (bol && indentChar c)) (c :: buf) out

private structure Decimal where
  neg : Bool
  point : Int
  digits : String

-- Normalized base-ten comparison; exponent size does not determine allocation.
private def decimal? (s : String) : Option Decimal := do
  let cs := s.toList
  let neg := cs.head? == some '-'
  let cs := if neg then cs.drop 1 else cs
  let whole := cs.takeWhile Char.isDigit
  guard (!whole.isEmpty && (whole.length == 1 || whole.head? != some '0'))
  let rest := cs.dropWhile Char.isDigit
  let (frac, rest) ← match rest with
    | '.' :: ds => do
      let frac := ds.takeWhile Char.isDigit
      guard (!frac.isEmpty)
      pure (frac, ds.dropWhile Char.isDigit)
    | _ => pure ([], rest)
  let exp : Int ← match rest with
    | [] => pure 0
    | e :: ds => do
      guard (e == 'e' || e == 'E')
      let minus := ds.head? == some '-'
      let ds := if minus || ds.head? == some '+' then ds.drop 1 else ds
      let e ← (String.ofList ds).toNat?
      pure (if minus then -(Int.ofNat e) else Int.ofNat e)
  let all := whole ++ frac
  let leading := (all.takeWhile (· == '0')).length
  let ds := (((all.drop leading).reverse.dropWhile (· == '0')).reverse)
  if ds.isEmpty then pure ⟨false, 0, ""⟩
  else pure ⟨neg, Int.ofNat whole.length - Int.ofNat leading + exp, String.ofList ds⟩

private def hexVal? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48)
  else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then some (c.toLower.toNat - 87)
  else none

private def fourHex? : Chars → Option (Nat × Chars)
  | a :: b :: c :: d :: rest => do
    let av ← hexVal? a
    let bv ← hexVal? b
    let cv ← hexVal? c
    let dv ← hexVal? d
    pure (((av * 16 + bv) * 16 + cv) * 16 + dv, rest)
  | _ => none

private def readQuoted (q : Char) : Nat → Chars → Chars → Option (String × Chars)
  | 0, _, _ | _ + 1, [], _ => none
  | n + 1, '\\' :: 'u' :: ds, acc => do
    let (v, tail) ← fourHex? ds
    if 0xd800 ≤ v && v ≤ 0xdbff then
      let rest ← strip? ['\\','u'] tail
      let (low, after) ← fourHex? rest
      guard (0xdc00 ≤ low && low ≤ 0xdfff)
      readQuoted q n after (Char.ofNat (0x10000 + (v - 0xd800) * 1024 + (low - 0xdc00)) :: acc)
    else
      guard (!(0xdc00 ≤ v && v ≤ 0xdfff))
      readQuoted q n tail (Char.ofNat v :: acc)
  | n + 1, '\\' :: c :: ds, acc =>
    let mapped := match c with
      | 'n' => '\n' | 'r' => '\r' | 't' => '\t'
      | 'b' => Char.ofNat 8 | 'f' => Char.ofNat 12 | _ => c
    readQuoted q n ds (mapped :: acc)
  | n + 1, c :: ds, acc => if c == q then some (revStr acc, ds)
                             else readQuoted q n ds (c :: acc)

mutual
  private def litVal : Nat → Chars → Option (J × Chars)
    | 0, _ => none
    | n + 1, cs => do
      let cs := cs.dropWhile Char.isWhitespace
      let c :: rest := cs | none
      if c == '"' || c == '\'' then
        let (s, ds) ← readQuoted c (rest.length + 1) rest []
        return (.str s, ds)
      if c == '[' then
        let ds := rest.dropWhile Char.isWhitespace
        if let ']' :: ds := ds then return (.arr [], ds)
        return ← litArray n ds []
      if c == '{' then
        let ds := rest.dropWhile Char.isWhitespace
        if let '}' :: ds := ds then return (.obj [], ds)
        return ← litObject n ds []
      let atomChar := fun d : Char => !(d.isWhitespace || d == ',' || d == ']' || d == '}')
      let w := String.ofList (cs.takeWhile atomChar)
      let rest := cs.dropWhile atomChar
      match w with
      | "true" => return (.bool true, rest)
      | "false" => return (.bool false, rest)
      | "null" => return (.null, rest)
      | _ => if (decimal? w).isSome then return (.num w, rest) else none

  private def litArray : Nat → Chars → List J → Option (J × Chars)
    | 0, _, _ => none
    | n + 1, cs, acc => do
      let (v, ds) ← litVal n cs
      match ds.dropWhile Char.isWhitespace with
      | ']' :: rs => pure (.arr (v :: acc).reverse, rs)
      | ',' :: rs => litArray n rs (v :: acc)
      | _ => none

  private def litObject : Nat → Chars → List (String × J) → Option (J × Chars)
    | 0, _, _ => none
    | n + 1, cs, acc => do
      let q :: rest := cs.dropWhile Char.isWhitespace | none
      guard (q == '"' || q == '\'')
      let (key, ds) ← readQuoted q (rest.length + 1) rest []
      let ':' :: tail := ds.dropWhile Char.isWhitespace | none
      let (v, ds) ← litVal n tail
      let acc := (key,v) :: acc
      match ds.dropWhile Char.isWhitespace with
      | '}' :: rs => pure (.obj acc.reverse, rs)
      | ',' :: rs => litObject n rs acc
      | _ => none
end

private def literal? (s : String) : Option J := do
  let cs := s.toList
  let (v, []) ← litVal (cs.length * 2 + 3) cs | none
  return v

private inductive Lex where
  | word (s : String)
  | group (xs : List Lex)
  deriving Inhabited

private def flushWord (buf : Chars) (xs : List Lex) : List Lex :=
  if buf.isEmpty then xs else .word (revStr buf) :: xs

-- Group subexpressions while lexing. Spaces, dots, pipes and '=' may be
-- literal characters inside a quoted string or a bracket-delimited key.
private def wordsAux (cs : Chars) (buf : Chars) (cur : List Lex) (stack : List (List Lex))
    (quoteC : Option Char := none) (escape : Bool := false) (brackets braces : Nat := 0) :
    Except String (List Lex) :=
  match cs with
  | [] =>
    if quoteC.isSome || brackets != 0 || braces != 0 || !stack.isEmpty then
      .error "Unclosed helper argument"
    else .ok (flushWord buf cur).reverse
  | c :: rest => Id.run do
    if let some qc := quoteC then
      return wordsAux rest (c :: buf) cur stack (if !escape && qc == c then none else quoteC)
        (!escape && c == '\\') brackets braces
    if startsQuote buf brackets c && (buf.isEmpty || braces != 0 || brackets != 0) then
      return wordsAux rest (c :: buf) cur stack (some c) false brackets braces
    if c == '[' || c == ']' || c == '{' || c == '}' then
      if (c == ']' && brackets == 0) || (c == '}' && braces == 0 && brackets == 0) then
        return .error "Unexpected delimiter"
      let sq := if c == '[' then brackets + 1 else if c == ']' && !escapedHead buf then brackets - 1 else brackets
      let br := if c == '{' && brackets == 0 then braces + 1
                else if c == '}' && brackets == 0 then braces - 1 else braces
      return wordsAux rest (c :: buf) cur stack none false sq br
    if brackets != 0 || braces != 0 then
      return wordsAux rest (c :: buf) cur stack none false brackets braces
    if c.isWhitespace then return wordsAux rest [] (flushWord buf cur) stack
    if c == '(' then return wordsAux rest [] [] (flushWord buf cur :: stack)
    if c == ')' then
      match stack with
      | [] => return .error "Unexpected ')'"
      | outer :: stack =>
        return wordsAux rest [] (.group (flushWord buf cur).reverse :: outer) stack
    if c == '=' || c == '|' then
      return wordsAux rest [] (.word (String.singleton c) :: flushWord buf cur) stack
    return wordsAux rest (c :: buf) cur stack

inductive Term where
  | path (s : String)
  | val (v : J)
  | sub (name : String) (args : List Term) (hash : List (String × Term))
  deriving Inhabited

structure Call where
  name : String
  args : List Term := []
  hash : List (String × Term) := []
  deriving Inhabited

private def splitArgs : List Lex → Except String (List Lex × List (String × Lex))
  | [] => .ok ([], [])
  | .word key :: .word "=" :: value :: rest => do
    let (xs, kvs) ← splitArgs rest
    return (xs, (key, value) :: kvs)
  | .word "=" :: _ | .word "|" :: _ => .error "Invalid helper argument"
  | x :: rest => do
    let (xs, kvs) ← splitArgs rest
    return (x :: xs, kvs)

private def readCall : Nat → List Lex → Except String Call
  | 0, _ => .error "Invalid subexpression"
  | n + 1, [.group body] => readCall n body
  | n + 1, .word nm :: xs => do
    if nm == "=" || nm == "|" then throw "Expected a helper or path"
    let conv : Lex → Except String Term := fun
      | .word w => match literal? w with
        | some v => .ok (.val v)
        | none => .ok (.path w)
      | .group body => do
        let c ← readCall n body
        return .sub c.name c.args c.hash
    let (args, kvs) ← splitArgs xs
    return ⟨nm, ← args.mapM conv, ← kvs.mapM fun (k,v) => return (k, ← conv v)⟩
  | _, _ => .error "Expected a helper or path"

private def takeAliases : List Lex → Except String (List Lex × List String)
  | [] => .ok ([], [])
  | .word "as" :: .word "|" :: xs => do
    let .word "|" :: rev := xs.reverse | throw "Invalid block parameters"
    if rev.isEmpty || rev.length > 2 then throw "Invalid block parameters"
    let keys ← rev.reverse.mapM fun
      | .word key => if key == "|" || key == "=" then .error "Invalid block parameter" else .ok key
      | _ => .error "Invalid block parameter"
    return ([], keys)
  | x :: xs => do
    let (ws, keys) ← takeAliases xs
    return (x :: ws, keys)

private def parseCall (name : String) (p : Site) (s : String) (block : Bool) :
    Except String (Call × List String) :=
  (do
    let words ← wordsAux s.toList [] [] []
    let (ws, aliases) ← if block then takeAliases words else .ok (words, [])
    return (← readCall (s.length + 2) ws, aliases)).mapError (errAt name p)

-- A bare partial name is static; a parenthesized selector is evaluated.
private def parseInclude (name : String) (p : Site) (s : String) : Except String (Call × String) :=
  (do
    let ws ← wordsAux s.toList [] [] []
    let k :: _ := ws | throw "Expected a partial name"
    let c ← readCall (s.length + 2) (.word ">" :: ws)
    let key :: args := c.args | throw "Expected a partial name"
    let target := match k, key with
      | .word _, .val (.str v) => Term.val (.str v)
      | .word w, _ => Term.val (.str w)
      | .group _, _ => key
    let close := match target with | .val (.str v) => v | _ => ""
    return ({c with args := target :: args}, close)).mapError (errAt name p)

structure Opening where
  pos : Site
  call : Call
  aliases : List String := []
  flipped : Bool := false
  indent : String := ""

inductive Node where
  | text (s : String)
  | output (pos : Site) (call : Call)
  | block (o : Opening) (body inv : List Node)
  | partialTag (p : Site) (call : Call) (indent : String)
  | decor (p : Site) (call : Call)

private structure Frame where
  rootName : String
  start : Site
  above : List Node
  active : Option Opening
  doneBranches : List (Opening × List Node) := []

private def suffix (s : String) (i : Nat) := trim (s.drop i).toString

private def compilePieces (name : String) :
    List Piece → List Node → List Frame → Except String (List Node)
  | [], cur, [] => .ok cur.reverse
  | [], _, f :: _ => .error (errAt name f.start ("Unclosed block " ++ f.rootName))
  | .text s :: rest, cur, fs => compilePieces name rest (.text s :: cur) fs
  | .tag p s indent :: rest, cur, fs => do
    if startsKeyword s "else" || s == "^" then
      let f :: tail := fs | throw (errAt name p "Unexpected else")
      let some active := f.active | throw (errAt name p "Duplicate else")
      let next ← if s == "else" || s == "^" then pure none else do
        let (call, aliases) ← parseCall name p (suffix s 4) true
        pure (some ⟨p, call, aliases, false, ""⟩)
      let f' := {f with active := next, doneBranches := (active, cur.reverse) :: f.doneBranches}
      return ← compilePieces name rest [] (f' :: tail)
    if s.startsWith "#>" then
      let (call, close) ← parseInclude name p (suffix s 2)
      let o : Opening := ⟨p, call, [], false, indent⟩
      return ← compilePieces name rest [] (⟨close, p, cur, some o, []⟩ :: fs)
    if s.startsWith "#" || s.startsWith "^" then
      let (call, aliases) ← parseCall name p (suffix s 1) true
      let o : Opening := ⟨p, call, aliases, s.startsWith "^", indent⟩
      let close := if call.name.startsWith "*" then suffix call.name 1 else call.name
      let f : Frame := ⟨close, p, cur, some o, []⟩
      return ← compilePieces name rest [] (f :: fs)
    if s.startsWith "/" then
      let f :: tail := fs | throw (errAt name p "Unexpected block end")
      let close := suffix s 1
      if close != f.rootName then
        throw (errAt name p ("Mismatching block: " ++ f.rootName ++ " and " ++ close))
      let (branches, inv) := match f.active with
        | none => (f.doneBranches, cur.reverse)
        | some a => ((a, cur.reverse) :: f.doneBranches, [])
      let nodes := branches.foldl (fun body (o,yes) => [Node.block o yes body]) inv
      return ← compilePieces name rest (nodes ++ f.above) tail
    if s.startsWith ">" then
      let (call, _) ← parseInclude name p (suffix s 1)
      return ← compilePieces name rest (.partialTag p call indent :: cur) fs
    if s.startsWith "*" then
      let (call, _) ← parseCall name p (suffix s 1) false
      return ← compilePieces name rest (.decor p call :: cur) fs
    let (call, _) ← parseCall name p (if s.startsWith "&" then suffix s 1 else s) false
    return ← compilePieces name rest (.output p call :: cur) fs

structure Template where
  name : String
  nodes : List Node
  depthBound : Nat

/-- Compile once when rendering many contexts with the same template. -/
def compile (name fmt : String) : Except String Template := do
  let cs := fmt.toList
  let pieces ← scan name (cs.length + 1) cs {} true [] []
  return ⟨name, ← compilePieces name pieces [] [], cs.length + 2⟩

/-- Syntax only: unknown helpers are diagnosed only if their tag is rendered. -/
def validate (name fmt : String) : Except String Unit := (compile name fmt).map fun _ => ()

/-- Handlebars value rendering is neither HTML escaping nor JSON encoding. -/
def display : J → String
  | .null => ""
  | .str s | .num s => s
  | .bool b => if b then "true" else "false"
  | .obj _ => "[object]"
  | .arr xs => "[" ++ String.intercalate ", " (xs.map display) ++ "]"

private def truthy (x : J) (includeZero := false) : Bool :=
  match x with
  | .null => false
  | .bool b => b
  | .num s => includeZero || !((decimal? s).any fun d => d.digits.isEmpty)
  | .str s => !s.isEmpty
  | .arr xs => !xs.isEmpty
  | .obj ps => !ps.isEmpty

private def reverseOrd : Ordering → Ordering
  | .lt => .gt | .gt => .lt | .eq => .eq

private def compareDec (a b : Decimal) : Ordering :=
  if a.neg != b.neg then if a.neg then .lt else .gt
  else
    let o := if a.digits.isEmpty || b.digits.isEmpty then compare a.digits b.digits
             else match compare a.point b.point with
                  | .eq => compare a.digits b.digits
                  | x => x
    if a.neg then reverseOrd o else o

private def numberCmp? (a b : String) : Option Ordering := do
  return compareDec (← decimal? a) (← decimal? b)

private def numericFloat (s : String) := s.toList.any (fun c => c == '.' || c == 'e' || c == 'E')

private def jsonEq (a b : J) : Bool :=
  match a, b with
  | .null, .null => true
  | .bool x, .bool y => x == y
  | .str x, .str y => x == y
  | .num x, .num y =>
    x == y || (numericFloat x == numericFloat y && numberCmp? x y == some .eq)
  | .arr xs, .arr ys =>
    xs.length == ys.length && ((xs.map (fun x => jsonEq x)).zip ys).all (fun (eq, y) => eq y)
  | .obj ps, .obj qs =>
    ps.length == qs.length &&
    (ps.map fun kv => (kv.1, jsonEq kv.2)).all fun (k, test) =>
      (qs.find? fun kv => kv.1 == k).any fun q => test q.2
  | _, _ => false

termination_by sizeOf a
decreasing_by
  all_goals simp_wf
  all_goals first | decreasing_tactic | (have h := List.sizeOf_lt_of_mem (by assumption); cases kv; simp +arith at *; omega)

private def jsonCmp? : J → J → Option Ordering
  | .num a, .num b | .num a, .str b | .str a, .num b => numberCmp? a b
  | .str a, .str b => some (compare a b)
  | .bool a, .bool b => some (compare a.toNat b.toNat)
  | _, _ => none

private structure Scope where
  value : J
  dataVars : List (String × J) := []
  aliases : List (String × J) := []

private structure Env where
  root : J
  scopes : List Scope

private def keyParts : Chars → Bool → Chars → List String → List String
  | [], _, buf, acc => (if buf.isEmpty then acc else revStr buf :: acc).reverse
  | '\\' :: ']' :: ds, true, buf, acc => keyParts ds true (']' :: buf) acc
  | ']' :: ds, true, buf, acc => keyParts ds false [] (revStr buf :: acc)
  | c :: ds, true, buf, acc => keyParts ds true (c :: buf) acc
  | '[' :: ds, false, buf, acc =>
    keyParts ds true [] (if buf.isEmpty then acc else revStr buf :: acc)
  | c :: ds, false, buf, acc =>
    if c == '/' || c == '.' then
      keyParts ds false [] (if buf.isEmpty then acc else revStr buf :: acc)
    else keyParts ds false (c :: buf) acc

private def upPath : Chars → Nat → Nat × Chars
  | '.' :: '.' :: '/' :: rest, n => upPath rest (n + 1)
  | ['.', '.'], n => (n + 1, [])
  | rest, n => (n, rest)

private def inPairs (ps : List (String × J)) (k : String) : Option J :=
  (ps.find? (fun p => p.1 == k)).map Prod.snd

private def navigate (v : J) (key : String) : Except String J :=
  match v with
  | .arr xs =>
    match (if key.startsWith "+" then (key.drop 1).toString else key).toNat? with
    | some i => if i ≤ 18446744073709551615 then .ok (xs[i]?.getD .null)
      else .error ("Cannot access array/vector with string index, " ++ key)
    | none => .error ("Cannot access array/vector with string index, " ++ key)
  | _ => .ok (v.get key)

private def resolve (env : Env) (path : String) : Except String J := do
  let cs := path.toList
  let atStart := cs.head? == some '@'
  let (depth, rest) := upPath (if atStart then cs.drop 1 else cs) 0
  let isData := atStart || rest.head? == some '@'
  let raw := if !atStart && isData then rest.drop 1 else rest
  let keys := keyParts raw false [] []
  let scopes := env.scopes.drop depth
  if isData then
    match keys with
    | [] => return .null
    | k :: ks =>
      let v := if k == "root" then env.root
               else (scopes.findSome? (fun b => inPairs b.dataVars k)).getD .null
      return ← ks.foldlM navigate v
  let some top := scopes.head? | return .null
  let thisPath := raw == "this".toList || "this.".toList.isPrefixOf raw ||
                  "this/".toList.isPrefixOf raw
  if thisPath then return ← (keys.drop 1).foldlM navigate top.value
  if "./".toList.isPrefixOf raw then return ← keys.foldlM navigate top.value
  match keys with
  | [] => return top.value
  | k :: ks =>
    let found := scopes.findSome? (fun f => inPairs f.aliases k)
    let rootKey ← match found with | some v => pure v | none => navigate top.value k
    ks.foldlM navigate rootKey

-- Default Unicode uppercase mappings compressed into constant-offset runs.
-- (first, last, stride, uppercase-of-first); expansions are kept separately.
private def upperRuns : Array (Nat × Nat × Nat × Nat) := #[
  (97,122,1,65), (181,181,1,924), (224,246,1,192), (248,254,1,216),
  (255,255,1,376), (257,303,2,256), (305,305,1,73), (307,311,2,306),
  (314,328,2,313), (331,375,2,330), (378,382,2,377), (383,383,1,83),
  (384,384,1,579), (387,389,2,386), (392,396,4,391), (402,402,1,401),
  (405,405,1,502), (409,409,1,408), (410,410,1,573), (411,411,1,42972),
  (414,414,1,544), (417,421,2,416), (424,429,5,423), (432,436,4,431),
  (438,441,3,437), (445,445,1,444), (447,447,1,503), (453,453,1,452),
  (454,454,1,452), (456,456,1,455), (457,457,1,455), (459,459,1,458),
  (460,460,1,458), (462,476,2,461), (477,477,1,398), (479,495,2,478),
  (498,498,1,497), (499,499,1,497), (501,505,4,500), (507,543,2,506),
  (547,563,2,546), (572,572,1,571), (575,576,1,11390), (578,583,5,577),
  (585,591,2,584), (592,592,1,11375), (593,593,1,11373), (594,594,1,11376),
  (595,595,1,385), (596,596,1,390), (598,599,1,393), (601,601,1,399),
  (603,603,1,400), (604,604,1,42923), (608,608,1,403), (609,609,1,42924),
  (611,611,1,404), (612,612,1,42955), (613,613,1,42893), (614,614,1,42922),
  (616,616,1,407), (617,617,1,406), (618,618,1,42926), (619,619,1,11362),
  (620,620,1,42925), (623,623,1,412), (625,625,1,11374), (626,626,1,413),
  (629,629,1,415), (637,637,1,11364), (640,640,1,422), (642,642,1,42949),
  (643,643,1,425), (647,647,1,42929), (648,648,1,430), (649,649,1,580),
  (650,651,1,433), (652,652,1,581), (658,658,1,439), (669,669,1,42930),
  (670,670,1,42928), (837,837,1,921), (881,883,2,880), (887,887,1,886),
  (891,893,1,1021), (940,940,1,902), (941,943,1,904), (945,961,1,913),
  (962,962,1,931), (963,971,1,931), (972,972,1,908), (973,974,1,910),
  (976,976,1,914), (977,977,1,920), (981,981,1,934), (982,982,1,928),
  (983,983,1,975), (985,1007,2,984), (1008,1008,1,922), (1009,1009,1,929),
  (1010,1010,1,1017), (1011,1011,1,895), (1013,1013,1,917), (1016,1019,3,1015),
  (1072,1103,1,1040), (1104,1119,1,1024), (1121,1153,2,1120), (1163,1215,2,1162),
  (1218,1230,2,1217), (1231,1231,1,1216), (1233,1327,2,1232), (1377,1414,1,1329),
  (4304,4346,1,7312), (4349,4351,1,7357), (5112,5117,1,5104), (7296,7296,1,1042),
  (7297,7297,1,1044), (7298,7298,1,1054), (7299,7300,1,1057), (7301,7301,1,1058),
  (7302,7302,1,1066), (7303,7303,1,1122), (7304,7304,1,42570), (7306,7306,1,7305),
  (7545,7545,1,42877), (7549,7549,1,11363), (7566,7566,1,42950), (7681,7829,2,7680),
  (7835,7835,1,7776), (7841,7935,2,7840), (7936,7943,1,7944), (7952,7957,1,7960),
  (7968,7975,1,7976), (7984,7991,1,7992), (8000,8005,1,8008), (8017,8023,2,8025),
  (8032,8039,1,8040), (8048,8049,1,8122), (8050,8053,1,8136), (8054,8055,1,8154),
  (8056,8057,1,8184), (8058,8059,1,8170), (8060,8061,1,8186), (8112,8113,1,8120),
  (8126,8126,1,921), (8144,8145,1,8152), (8160,8161,1,8168), (8165,8165,1,8172),
  (8526,8526,1,8498), (8560,8575,1,8544), (8580,8580,1,8579), (9424,9449,1,9398),
  (11312,11359,1,11264), (11361,11361,1,11360), (11365,11365,1,570), (11366,11366,1,574),
  (11368,11372,2,11367), (11379,11382,3,11378), (11393,11491,2,11392), (11500,11502,2,11499),
  (11507,11507,1,11506), (11520,11557,1,4256), (11559,11565,6,4295), (42561,42605,2,42560),
  (42625,42651,2,42624), (42787,42799,2,42786), (42803,42863,2,42802), (42874,42876,2,42873),
  (42879,42887,2,42878), (42892,42897,5,42891), (42899,42899,1,42898), (42900,42900,1,42948),
  (42903,42921,2,42902), (42933,42947,2,42932), (42952,42954,2,42951), (42957,42971,2,42956),
  (42998,42998,1,42997), (43859,43859,1,42931), (43888,43967,1,5024), (65345,65370,1,65313),
  (66600,66639,1,66560), (66776,66811,1,66736), (66967,66977,1,66928), (66979,66993,1,66940),
  (66995,67001,1,66956), (67003,67004,1,66964), (68800,68850,1,68736), (68976,68997,1,68944),
  (71872,71903,1,71840), (93792,93823,1,93760), (93883,93907,1,93856), (125218,125251,1,125184)]

private def upperExpansions : Array (Nat × String) := #[
  (223,"SS"), (329,"ʼN"), (496,"J̌"), (912,"Ϊ́"), (944,"Ϋ́"),
  (1415,"ԵՒ"), (7830,"H̱"), (7831,"T̈"), (7832,"W̊"), (7833,"Y̊"),
  (7834,"Aʾ"), (8016,"Υ̓"), (8018,"Υ̓̀"), (8020,"Υ̓́"), (8022,"Υ̓͂"),
  (8064,"ἈΙ"), (8065,"ἉΙ"), (8066,"ἊΙ"), (8067,"ἋΙ"), (8068,"ἌΙ"),
  (8069,"ἍΙ"), (8070,"ἎΙ"), (8071,"ἏΙ"), (8072,"ἈΙ"), (8073,"ἉΙ"),
  (8074,"ἊΙ"), (8075,"ἋΙ"), (8076,"ἌΙ"), (8077,"ἍΙ"), (8078,"ἎΙ"),
  (8079,"ἏΙ"), (8080,"ἨΙ"), (8081,"ἩΙ"), (8082,"ἪΙ"), (8083,"ἫΙ"),
  (8084,"ἬΙ"), (8085,"ἭΙ"), (8086,"ἮΙ"), (8087,"ἯΙ"), (8088,"ἨΙ"),
  (8089,"ἩΙ"), (8090,"ἪΙ"), (8091,"ἫΙ"), (8092,"ἬΙ"), (8093,"ἭΙ"),
  (8094,"ἮΙ"), (8095,"ἯΙ"), (8096,"ὨΙ"), (8097,"ὩΙ"), (8098,"ὪΙ"),
  (8099,"ὫΙ"), (8100,"ὬΙ"), (8101,"ὭΙ"), (8102,"ὮΙ"), (8103,"ὯΙ"),
  (8104,"ὨΙ"), (8105,"ὩΙ"), (8106,"ὪΙ"), (8107,"ὫΙ"), (8108,"ὬΙ"),
  (8109,"ὭΙ"), (8110,"ὮΙ"), (8111,"ὯΙ"), (8114,"ᾺΙ"), (8115,"ΑΙ"),
  (8116,"ΆΙ"), (8118,"Α͂"), (8119,"Α͂Ι"), (8124,"ΑΙ"), (8130,"ῊΙ"),
  (8131,"ΗΙ"), (8132,"ΉΙ"), (8134,"Η͂"), (8135,"Η͂Ι"), (8140,"ΗΙ"),
  (8146,"Ϊ̀"), (8147,"Ϊ́"), (8150,"Ι͂"), (8151,"Ϊ͂"), (8162,"Ϋ̀"),
  (8163,"Ϋ́"), (8164,"Ρ̓"), (8166,"Υ͂"), (8167,"Ϋ͂"), (8178,"ῺΙ"),
  (8179,"ΩΙ"), (8180,"ΏΙ"), (8182,"Ω͂"), (8183,"Ω͂Ι"), (8188,"ΩΙ"),
  (64256,"FF"), (64257,"FI"), (64258,"FL"), (64259,"FFI"), (64260,"FFL"),
  (64261,"ST"), (64262,"ST"), (64275,"ՄՆ"), (64276,"ՄԵ"), (64277,"ՄԻ"),
  (64278,"ՎՆ"), (64279,"ՄԽ")]

private def upperChar (c : Char) : String := Id.run do
  let n := c.toNat
  if n < 128 then return String.singleton c.toUpper
  for (a,b,step,target) in upperRuns do
    if n < a then break
    if n ≤ b && (n - a) % step == 0 then return String.singleton (Char.ofNat (target + (n - a)))
  for (a,s) in upperExpansions do
    if a == n then return s
    if n < a then break
  return String.singleton c

private def indexedArg (helper : String) (args : List J) (i : Nat) : Except String J :=
  match args[i]? with
  | some x => .ok x
  | none => .error ("Helper/Decorator " ++ helper ++ " param at index " ++ toString i ++
                    " required but not found")

private def namedArg (helper : String) (args : List J) (i : Nat) (param : String) :
    Except String J :=
  match args[i]? with
  | some x => .ok x
  | none => .error ("Helper/Decorator " ++ helper ++ " param with name " ++ param ++
                    " required but not found")

private def mismatch (h p t : String) :=
  "Helper/Decorator " ++ h ++ " param with name " ++ p ++ " type mismatch for " ++ t

private def strArg (h : String) (args : List J) (i : Nat) (p : String) : Except String String := do
  let .str t ← namedArg h args i p | throw (mismatch h p "str")
  return t

private def natArg (h : String) (args : List J) (i : Nat) (p : String) : Except String Nat := do
  let .num s ← namedArg h args i p | throw (mismatch h p "u64")
  let some n := s.toNat? | throw (mismatch h p "u64")
  if n > 18446744073709551615 then throw (mismatch h p "u64")
  return n

private def ansi (code s : String) : String :=
  let esc := String.singleton (Char.ofNat 27)
  esc ++ "[" ++ code ++ "m" ++ s ++ esc ++ "[0m"

private def whiteSpace (c : Char) : Bool :=
  let n := c.toNat
  9 ≤ n && n ≤ 13 || n == 32 || n == 133 || n == 160 || n == 5760 ||
  8192 ≤ n && n ≤ 8202 || n == 8232 || n == 8233 || n == 8239 || n == 8287 || n == 12288

private def levelCode (s : String) : String :=
  let name := String.ofList ((s.toList.dropWhile whiteSpace).reverse.dropWhile whiteSpace).reverse
  match name.toLower with
  | "trace" => "1;36"
  | "debug" => "1;34"
  | "info" => "1;32"
  | "warn" | "warning" => "1;33"
  | "err" | "error" => "1;31"
  | _ => "1;35"

private def textSized (s : String) (width : Nat) (fixed : Bool) : Except String String := do
  let len := s.utf8ByteSize
  if width > 16777216 then throw "formatted field is too large"
  if len < width then return String.ofList (List.replicate (width - len) ' ') ++ s
  if fixed && width < len then
    match String.fromUTF8? (s.toUTF8.extract 0 width) with
    | some t => return t
    | none => throw "assertion failed: self.is_char_boundary(new_len)"
  return s

private def applyHelper (env : Env) (name : String) (args : List J) (hash : List (String × J))
    (requireHelper : Bool) : Except String J := do
  match name with
  | "fixed_size" | "min_size" =>
    let width ← natArg name args 0 "isize"
    let s ← strArg name args 1 "t"
    return .str (← textSized s width (name == "fixed_size"))
  | "color_rgb" =>
    let r ← natArg name args 0 "r"
    let g ← natArg name args 1 "g"
    let b ← natArg name args 2 "b"
    let s ← strArg name args 3 "t"
    if r > 255 then throw "@fblog-rgb-r"
    if g > 255 then throw "@fblog-rgb-g"
    if b > 255 then throw "@fblog-rgb-b"
    return .str (ansi ("38;2;" ++ toString r ++ ";" ++ toString g ++ ";" ++ toString b) s)
  | "uppercase" => return .str (String.join ((← strArg name args 0 "t").toList.map upperChar))
  | "level_style" =>
    let s ← strArg name args 0 "t"
    return .str (ansi (levelCode s) s)
  | "bold" | "red" | "green" | "yellow" | "blue" | "purple" | "cyan" =>
    let s ← strArg name args 0 "t"
    let code := match name with
      | "bold" => "1" | "red" => "31" | "green" => "32" | "yellow" => "33"
      | "blue" => "34" | "purple" => "35" | _ => "36"
    return .str (ansi code s)
  | "eq" | "ne" =>
    let a ← indexedArg name args 0
    let b ← indexedArg name args 1
    let same := jsonEq a b
    return .bool (if name == "eq" then same else !same)
  | "gt" | "gte" | "lt" | "lte" =>
    let a ← indexedArg name args 0
    let b ← indexedArg name args 1
    let cmp := jsonCmp? a b
    return .bool (match name with
      | "gt" => cmp == some .gt | "lt" => cmp == some .lt
      | "gte" => cmp == some .gt || cmp == some .eq | _ => cmp == some .lt || cmp == some .eq)
  | "and" | "or" =>
    return .bool (if name == "and" then args.all (truthy ·) else args.any (truthy ·))
  | "not" => return .bool (!truthy (← indexedArg name args 0))
  | "len" =>
    let v ← indexedArg name args 0
    let sz := match v with
      | .str s => s.utf8ByteSize | .obj ps => ps.length | .arr xs => xs.length | _ => 0
    return .num (toString sz)
  | "lookup" =>
    let base ← indexedArg name args 0
    let key ← indexedArg name args 1
    match base, key with
    | .obj _, .str s | .arr _, .num s => return base.get s
    | _, _ => return .null
  | "log" | "raw" => return .str ""
  | "if" | "unless" | "with" | "each" =>
    let _ ← indexedArg name args 0
    return .str ""
  | _ =>
    if !requireHelper && args.isEmpty && hash.isEmpty then return ← resolve env name
    throw ("Helper not found " ++ name)

private def evalTerm (env : Env) : Nat → Term → Except String J
  | 0, _ => .error "Invalid subexpression"
  | _ + 1, .val v => .ok v
  | _ + 1, .path p => resolve env p
  | n + 1, .sub name args hash => do
    let values ← args.mapM (evalTerm env n)
    let named ← hash.mapM fun (k,t) => return (k, ← evalTerm env n t)
    applyHelper env name values named true

private def evalArgs (env : Env) (fuel : Nat) (c : Call) :
    Except String (List J × List (String × J)) := do
  let args ← c.args.mapM (evalTerm env fuel)
  let kvs ← c.hash.mapM fun (k,t) => return (k, ← evalTerm env fuel t)
  return (args, kvs)

private def enter (env : Env) (v : J) (vars : List (String × J)) (names : List String)
    (aliases : List J) : Env := {env with scopes := ⟨v, vars, names.zip aliases⟩ :: env.scopes}

private def enterEach (env : Env) (v indexKey : J) (isObject : Bool) (index size : Nat)
    (aliases : List String) : Env :=
  let vars : List (String × J) := [("index", .num (toString index)),
    ("first", .bool (index == 0)), ("last", .bool (index + 1 == size))]
  let vars := if isObject then ("key", indexKey) :: vars else vars
  enter env v vars aliases [v, indexKey]

private abbrev Partials := List (String × List Node)

private def localDefs (name : String) (bound : Nat) (env : Env) (nodes : List Node)
    (inherited : Partials) : Except String Partials :=
  nodes.foldlM (fun defs node => do
    if let .block o body _ := node then
      if o.call.name == "*inline" then
        let (args, _) ← (evalArgs env bound o.call).mapError (errAt name o.pos)
        let k ← (strArg "inline" args 0 "name").mapError (errAt name o.pos)
        return (k, body) :: defs
    return defs) inherited

private def overlay (env : Env) (hash : List (String × J)) : Env :=
  if hash.isEmpty then env else match env.scopes with
    | [] => env
    | b :: bs =>
      let fields := b.value.pairs.filter fun kv => !(hash.any (fun p => p.1 == kv.1))
      {env with scopes := {b with value := .obj (fields ++ hash)} :: bs}

private def applyIndent (pad s : String) : String :=
  if pad.isEmpty || s.isEmpty then s else
    let t := pad ++ s.replace "\n" ("\n" ++ pad)
    if s.endsWith "\n" then (t.dropEnd pad.length).toString else t

private def includeNodes (run : Env → Partials → List Node → Except String String)
    (name : String) (pos : Site) (bound : Nat) (env : Env) (defs : Partials)
    (args : List J) (hash : List (String × J)) (fallback : Option (List Node)) (indent : String) :
    Except String String := do
  let .str key :: xs := args | throw (errAt name pos "Expected a partial name")
  let defs ← match fallback with
    | none => pure defs
    | some block => localDefs name bound env block defs
  let target := (defs.find? fun kv => kv.1 == key).map Prod.snd
  let some body := target <|> fallback | throw (errAt name pos ("Partial not found " ++ key))
  let defs := match target, fallback with
    | some _, some block => ("@partial-block", block) :: defs | _, _ => defs
  let ctx := match xs with
    | [] => env | v :: _ => enter env v [] [] []
  return applyIndent indent (← run (overlay ctx hash) defs body)

private def outputNodes (name : String) (exprBound : Nat) :
    Nat → Env → Partials → List Node → Except String String
  | 0, _, _, _ => .error (errAt name {} "Template nesting limit")
  | n + 1, env, inherited, nodes => do
    let run := outputNodes name exprBound n
    let defs ← localDefs name exprBound env nodes inherited
    let child := fun ctx body => run ctx defs body
    let chunks ← nodes.mapM fun
      | .text s => pure s
      | .partialTag p c indent => do
        let (args, hash) ← (evalArgs env exprBound c).mapError (errAt name p)
        includeNodes run name p exprBound env defs args hash none indent
      | .decor p c => .error (errAt name p ("Decorator not found " ++ c.name))
      | .output p c => do
        let (args, hash) ← (evalArgs env exprBound c).mapError (errAt name p)
        let v ← (applyHelper env c.name args hash false).mapError (errAt name p)
        pure (display v)
      | .block o primary alternate => do
        let c := o.call
        if c.name == "*inline" then return ""
        if c.name.startsWith "*" then throw (errAt name o.pos ("Decorator not found " ++ suffix c.name 1))
        let (args, hash) ← (evalArgs env exprBound c).mapError (errAt name o.pos)
        let a := (indexedArg c.name args 0).mapError (errAt name o.pos)
        let (yes, no) := if o.flipped then (alternate, primary) else (primary, alternate)
        match c.name with
        | ">" => includeNodes run name o.pos exprBound env defs args hash (some yes) o.indent
        | "raw" => child env yes
        | "if" | "unless" =>
          let v ← a
          let keepZero := (inPairs hash "includeZero").any (fun | .bool b => b | _ => false)
          let cond := truthy v keepZero
          child env (if cond == (c.name == "if") then yes else no)
        | "with" =>
          let v ← a
          if truthy v then child (enter env v [] o.aliases [v]) yes else child env no
        | "each" =>
          let v ← a
          match v with
          | .arr (x :: xs) => do
            let all := x :: xs
            let len := all.length
            let parts ← all.zipIdx.mapM fun (item, i) =>
              child (enterEach env item (.num (toString i)) false i len o.aliases) yes
            pure (String.join parts)
          | .obj (p :: ps) => do
            let all := p :: ps
            let len := all.length
            let parts ← all.zipIdx.mapM fun ((key,item), i) =>
              child (enterEach env item (.str key) true i len o.aliases) yes
            pure (String.join parts)
          | _ => child env no
        | _ => do
          let v ← (applyHelper env c.name args hash true).mapError (errAt name o.pos)
          pure (display v)
    return String.join chunks

def renderCompiled (tmpl : Template) (ctx : J) : Except String String :=
  outputNodes tmpl.name tmpl.depthBound tmpl.depthBound ⟨ctx, [⟨ctx, [], []⟩]⟩ [] tmpl.nodes

private def mainPlan := compile "main_line" defaultMain
private def additionalPlan := compile "additional_value" defaultAdditional

/-- Render without HTML escaping. Helper failures are annotated at their template tag. -/
def render (name fmt : String) (ctx : J) : Except String String := do
  let plan := if name == "main_line" && fmt == defaultMain then mainPlan
              else if name == "additional_value" && fmt == defaultAdditional then additionalPlan
              else compile name fmt
  renderCompiled (← plan) ctx

end Fblog.Render
