import Rich.Types
namespace Rich.Prefs

open Rich.Types

private inductive Sym where
  | plain | quoted | colon | dash | comma | openMap | closeMap | openSeq | closeSeq | anchor | alias
  deriving BEq, Inhabited

private structure Tok where
  sym : Sym
  line : Nat
  col : Nat
  val : String := ""

private inductive Node where
  | atom (line : Nat) (val : String) (quoted : Bool)
  | obj (line : Nat) (fields : List (String × Node))
  | seq (line : Nat) (elems : List Node)
  | named (line : Nat) (name : String) (child : Node)
  | ref (line : Nat) (name : String)
  deriving Inhabited

private abbrev Res := Except String
private def syn (line : Nat) (msg : String) := "yaml: line " ++ toString line ++ ": " ++ msg
private def scannerError (line : Nat) (msg : String) :=
  if line ≤ 1 then "yaml: " ++ msg else syn line msg
private def parserError (line : Nat) (msg : String) :=
  if line ≤ 1 then "yaml: " ++ msg else syn (line-1) msg
private def space (c : Char) := c == ' ' || c == '\t'
private def sep (c : Char) := space c || c == '\n'
private def delim (c : Char) := c == '[' || c == ']' || c == '{' || c == '}' || c == ','
private def separated (flow : Bool) : List Char → Bool
  | [] => true
  | c :: _ => sep c || (flow && delim c)

private def digitVal (c : Char) : Nat :=
  if c >= '0' && c <= '9' then c.toNat - '0'.toNat
  else if c >= 'a' && c <= 'f' then 10 + c.toNat - 'a'.toNat
  else if c >= 'A' && c <= 'F' then 10 + c.toNat - 'A'.toNat
  else 16

private def digits (radix : Nat) (cs : List Char) : Option Nat :=
  if cs.isEmpty then none else
    cs.foldlM (init := 0) fun n c =>
      let d := digitVal c
      if d < radix then some (n * radix + d) else none

private structure Scan where
  xs : List Char
  line : Nat
  col : Nat

private def lineBreaks : List Char → Nat → Nat → Nat → Scan × Nat
  | '\n' :: cs, l, _, n => lineBreaks cs (l+1) 0 (n+1)
  | c :: cs, l, k, n =>
    if space c then lineBreaks cs l (k+1) n else (⟨c::cs, l, k⟩, n)
  | [], l, k, n => (⟨[], l, k⟩, n)

private def escapeVal : Char → Option Char
  | '0' => some (Char.ofNat 0)
  | 'a' => some (Char.ofNat 7)
  | 'b' => some (Char.ofNat 8)
  | 't' | '\t' => some '\t'
  | 'n' => some '\n'
  | 'v' => some (Char.ofNat 11)
  | 'f' => some (Char.ofNat 12)
  | 'r' => some '\r'
  | 'e' => some (Char.ofNat 27)
  | ' ' => some ' '
  | '"' => some '"'
  | '/' => some '/'
  | '\\' => some '\\'
  | 'N' => some (Char.ofNat 133)
  | '_' => some (Char.ofNat 160)
  | 'L' => some (Char.ofNat 0x2028)
  | 'P' => some (Char.ofNat 0x2029)
  | _ => none

private def readQuote (q : Char) : Nat → Scan → List Char → Res (String × Scan)
  | 0, p, _ => .error (syn p.line "found unexpected end of stream")
  | f+1, p, acc => do
    match p.xs with
    | [] => throw (scannerError p.line "found unexpected end of stream")
    | '\'' :: '\'' :: cs =>
      if q == '\'' then readQuote q f ⟨cs, p.line, p.col+2⟩ ('\''::acc)
      else readQuote q f ⟨cs, p.line, p.col+2⟩ ('\''::'\''::acc)
    | '\n' :: cs =>
      let (p', n) := lineBreaks cs (p.line+1) 0 1
      let fill := if n == 1 then [' '] else List.replicate (n-1) '\n'
      readQuote q f p' (fill ++ acc.dropWhile space)
    | '\\' :: c :: cs =>
      if q != '"' then readQuote q f ⟨c::cs, p.line, p.col+1⟩ ('\\'::acc)
      else if c == '\n' then
        let (p', n) := lineBreaks cs (p.line+1) 0 1
        readQuote q f p' (List.replicate (n-1) '\n' ++ acc)
      else if c == 'x' || c == 'u' || c == 'U' then
        let k := if c == 'x' then 2 else if c == 'u' then 4 else 8
        let some cp := digits 16 (cs.take k)
          | throw (syn p.line "did not find expected hexadecimal number")
        if (cs.take k).length != k || cp > 0x10ffff || (0xd800 ≤ cp && cp ≤ 0xdfff) then
          throw (syn p.line "did not find expected hexadecimal number")
        readQuote q f ⟨cs.drop k, p.line, p.col+2+k⟩ (Char.ofNat cp :: acc)
      else
        let some v := escapeVal c | throw (scannerError p.line "found unknown escape character")
        readQuote q f ⟨cs, p.line, p.col+2⟩ (v::acc)
    | c :: cs =>
      let p' : Scan := ⟨cs, p.line, p.col+1⟩
      if c == q then return (String.ofList acc.reverse, p')
      else readQuote q f p' (c::acc)

private def readPlain (flow : Bool) : List Char → Bool → List Char → Nat → String × List Char × Nat
  | [], _, acc, k => ((String.ofList acc.reverse).trimAsciiEnd.toString, [], k)
  | c :: cs, gap, acc, k =>
    if c == '\n' || (c == '#' && gap) || (flow && delim c) || (c == ':' && separated flow cs) then
      ((String.ofList acc.reverse).trimAsciiEnd.toString, c::cs, k)
    else readPlain flow cs (space c) (c::acc) (k+1)

private def lineParts (cs : List Char) : List Char × List Char :=
  (cs.takeWhile (· != '\n'), cs.dropWhile (· != '\n'))

private structure BlockLine where
  text : List Char
  lb : Bool

private def literalLines (base : Nat) : Nat → Option Nat → Scan → List BlockLine →
    List BlockLine × Scan
  | 0, _, p, a => (a.reverse, p)
  | f+1, ind, p, a =>
    if p.xs.isEmpty then (a.reverse, p) else
    let (ln, nl) := lineParts p.xs
    let k := (ln.takeWhile (· == ' ')).length
    let blank := k == ln.length
    let i := ind.getD (if blank then base+1 else k)
    if !blank && (k < i || k ≤ base) then (a.reverse, p) else
      let row : BlockLine := ⟨ln.drop i, !nl.isEmpty⟩
      literalLines base f (if blank then ind else some i) ⟨nl.drop 1, p.line+1, 0⟩ (row::a)

private def literalText (folded : Bool) : List BlockLine → List Char
  | [] => []
  | r :: rs =>
    let joiner := if !r.lb then [] else if !folded then ['\n'] else
      match rs with
      | [] => ['\n']
      | t::_ =>
        if r.text.isEmpty || (r.text.head?.any space) || (t.text.head?.any space) then ['\n']
        else if t.text.isEmpty then [] else [' ']
    r.text ++ joiner ++ literalText folded rs

private def lex (limit : Nat) : Nat → Scan → Nat → Option Nat → Bool → List Tok → Res (List Tok)
  | 0, p, _, _, _, _ => .error (syn p.line "unexpected end of stream")
  | f+1, p, depth, ind, started, acc => do
    let c :: cs := p.xs | return acc.reverse
    let flow := depth != 0
    let push := fun (s : Sym) (v : String) => Tok.mk s p.line p.col v :: acc
    let step := fun (s : Sym) (d : Nat) =>
      lex limit f ⟨cs, p.line, p.col+1⟩ d (some (ind.getD p.col)) true (push s "")
    if c == '\n' then lex limit f ⟨cs,p.line+1,0⟩ depth none started acc
    else if space c then
      if c == '\t' && ind.isNone && !flow then
        throw (scannerError p.line (if started then "found a tab character that violates indentation" else "found character that cannot start any token"))
      lex limit f ⟨cs,p.line,p.col+1⟩ depth ind started acc
    else if c == '#' then lex limit f ⟨cs.dropWhile (· != '\n'),p.line,p.col⟩ depth ind started acc
    else if !flow && p.col == 0 && (p.xs.take 3 == ['-','-','-'] || p.xs.take 3 == ['.','.','.']) &&
        separated false (p.xs.drop 3) then
      if started || c == '.' then return acc.reverse
      else lex limit f ⟨p.xs.drop 3,p.line,3⟩ depth none true acc
    else if c == '%' && p.col == 0 && !started then
      let directive := String.ofList (p.xs.takeWhile (· != '\n'))
      let rem := p.xs.dropWhile (· != '\n')
      if directive.trimAscii.toString == "%YAML 1.1" then
        let next := (String.ofList rem).trimAsciiStart
        if !next.startsWith "---" then throw (syn p.line "did not find expected <document start>")
        lex limit f ⟨rem,p.line,p.col⟩ depth ind false acc
      else if directive.startsWith "%YAML " then throw (scannerError p.line "found incompatible YAML document")
      else throw (scannerError p.line "found unknown directive name")
    else if c == '@' || c == '`' then throw (scannerError p.line "found character that cannot start any token")
    else if c == '[' then step .openSeq (depth+1)
    else if c == '{' then step .openMap (depth+1)
    else if c == ']' then step .closeSeq (depth-1)
    else if c == '}' then step .closeMap (depth-1)
    else if c == ',' && flow then step .comma depth
    else if c == ':' && (separated flow cs || flow) then step .colon depth
    else if c == '-' && !flow && separated false cs then step .dash depth
    else if c == '"' || c == '\'' then
      let (v, p') ← readQuote c limit ⟨cs,p.line,p.col+1⟩ []
      lex limit f p' depth (some (ind.getD p.col)) true (push .quoted v)
    else if c == '*' || c == '&' then
      let part := cs.takeWhile (fun x => !sep x && !delim x)
      if part.isEmpty then throw (syn p.line "did not find expected alphabetic or numeric character")
      lex limit f ⟨cs.drop part.length,p.line,p.col+1+part.length⟩ depth (some (ind.getD p.col)) true
        (push (if c == '*' then .alias else .anchor) (String.ofList part))
    else if !flow && (c == '|' || c == '>') then
      let (hdr, nl) := lineParts cs
      let opts := hdr.takeWhile (fun ch => !space ch)
      let rest := (hdr.drop opts.length).dropWhile space
      if !(rest.isEmpty || rest.head? == some '#') ||
          !(opts.all (fun x => x == '+' || x == '-' || (x >= '1' && x <= '9'))) then
        throw (syn p.line "did not find expected comment or line break")
      let base := ind.getD p.col
      let n := (opts.find? Char.isDigit).map (fun x => base + digitVal x)
      let (ls, p') := literalLines base limit n ⟨nl.drop 1,p.line+1,0⟩ []
      let raw := literalText (c == '>') ls
      let cut := (raw.reverse.dropWhile (· == '\n')).reverse
      let v := if opts.contains '+' then raw else if opts.contains '-' || cut == raw then cut else cut ++ ['\n']
      lex limit f p' depth none true (push .quoted (String.ofList v))
    else
      let (v, rest, k) := readPlain flow p.xs true [] 0
      if k == 0 then throw (syn p.line "found character that cannot start any token")
      lex limit f ⟨rest,p.line,p.col+k⟩ depth (some (ind.getD p.col)) true (push .plain v)


private def atomTok (t : Tok) := t.sym == .plain || t.sym == .quoted
private def nullAt (n : Nat) := Node.atom n "" false
private def headPair : List Tok → Bool
  | k :: d :: _ => atomTok k && d.sym == .colon && k.line == d.line
  | _ => false

private def fieldKey (k : Tok) :=
  if k.sym == .plain && k.val == "<<" then "\x00merge" else k.val

private def plainTail (minCol : Option Nat) : Nat → List Tok → List String → String × List Tok
  | _, [], a => (String.join a.reverse, [])
  | l, t::ts, a =>
    if t.sym == .plain && t.line > l && minCol.all (· < t.col) && !headPair (t::ts) then
      let n := t.line-l-1
      let br := if n == 0 then " " else String.ofList (List.replicate n '\n')
      plainTail minCol t.line ts (t.val :: br :: a)
    else (String.join a.reverse, t::ts)

private abbrev Parsed := Res (Node × List Tok)
private def flowStop : List Tok → Bool
  | [] => true
  | t::_ => t.sym == .closeMap || t.sym == .closeSeq || t.sym == .comma

mutual
  private def flowNode : Nat → List Tok → Parsed
    | 0, _ | _, [] => .error "yaml: did not find expected node content"
    | f+1, t::ts => do
      match t.sym with
      | .plain =>
        let (v, rest) := plainTail none t.line ts [t.val]
        return (.atom t.line v false, rest)
      | .quoted => return (.atom t.line t.val true, ts)
      | .alias => return (.ref t.line t.val, ts)
      | .anchor =>
        let (v, rest) ← if flowStop ts then pure (nullAt t.line, ts) else flowNode f ts
        return (.named t.line t.val v, rest)
      | .openMap => flowMap f t.line ts []
      | .openSeq => flowSeq f t.line ts []
      | _ => throw (parserError t.line "did not find expected node content")

  termination_by structural f => f
  private def flowMap : Nat → Nat → List Tok → List (String × Node) → Parsed
    | 0, l, _, _ | _, l, [], _ => .error (syn l "did not find expected node content")
    | f+1, l, k::ts, a => do
      if k.sym == .closeMap then return (.obj l a.reverse, ts)
      if !atomTok k then throw (syn k.line "did not find expected node content")
      let (v, rest) ← match ts with
        | d::more =>
          if d.sym == .colon then
            if flowStop more then pure (nullAt d.line, more) else flowNode f more
          else pure (nullAt k.line, ts)
        | [] => pure (nullAt k.line, [])
      match rest with
      | d::more =>
        let acc := (fieldKey k, v) :: a
        if d.sym == .closeMap then return (.obj l acc.reverse, more)
        else if d.sym == .comma then flowMap f l more acc
        else throw (syn l "did not find expected ',' or '}'")
      | [] => throw (syn l "did not find expected ',' or '}'")

  termination_by structural f => f
  private def flowSeq : Nat → Nat → List Tok → List Node → Parsed
    | 0, l, _, _ | _, l, [], _ => .error (syn l "did not find expected node content")
    | f+1, l, k::ts, a => do
      if k.sym == .closeSeq then return (.seq l a.reverse, ts)
      let (v, rest) ← if headPair (k::ts) then do
          let more := ts.drop 1
          let (x, r) ← if flowStop more then pure (nullAt k.line, more) else flowNode f more
          pure (Node.obj k.line [(fieldKey k, x)], r)
        else flowNode f (k::ts)
      match rest with
      | d::more =>
        if d.sym == .closeSeq then return (.seq l (v::a).reverse, more)
        else if d.sym == .comma then flowSeq f l more (v::a)
        else throw (syn l "did not find expected ',' or ']'")
      | [] => throw (syn l "did not find expected ',' or ']'")
  termination_by structural f => f
end

mutual
  private def blockNode : Nat → Option Nat → List Tok → Parsed
    | 0, _, _ => .error "yaml: did not find expected node content"
    | _, _, [] => .ok (nullAt 1, [])
    | f+1, parent, t::ts => do
      if headPair (t::ts) then blockMap f t.line t.col (t::ts) []
      else match t.sym with
        | .dash => blockSeq f t.line t.col (t::ts) []
        | .anchor =>
          let (v, rest) ← blockNode f parent ts
          return (.named t.line t.val v, rest)
        | .plain =>
          let (v, rest) := plainTail parent t.line ts [t.val]
          return (.atom t.line v false, rest)
        | _ => flowNode f (t::ts)

  termination_by structural f => f
  private def slot (isField : Bool) : Nat → Nat → Nat → List Tok → Parsed
    | 0, line, _, _ => .error (syn line "did not find expected node content")
    | _, line, _, [] => .ok (nullAt line, [])
    | f+1, line, col, t::ts => do
      if line != t.line && !(col < t.col || (col == t.col && isField && t.sym == .dash)) then
        return (nullAt line, t::ts)
      if t.sym == .anchor then
        let (v, rest) ← slot isField f t.line col ts
        return (.named t.line t.val v, rest)
      if isField && line == t.line && (headPair (t::ts) || t.sym == .dash) then
        throw (scannerError line "mapping values are not allowed in this context")
      blockNode f (some col) (t::ts)

  termination_by structural f => f
  private def blockMap : Nat → Nat → Nat → List Tok → List (String × Node) → Parsed
    | 0, l, _, _, _ => .error (syn l "did not find expected key")
    | f+1, l, col, ts, acc => do
      let k::ds := ts | return (.obj l acc.reverse, [])
      if k.col < col then return (.obj l acc.reverse, ts)
      if k.col > col then throw (if k.sym == .dash then parserError k.line "did not find expected key" else scannerError k.line "mapping values are not allowed in this context")
      if !headPair ts then throw (syn (k.line+1) "could not find expected ':'")
      let (v, rest) ← slot true f k.line col (ds.drop 1)
      blockMap f l col rest ((fieldKey k, v)::acc)

  termination_by structural f => f
  private def blockSeq : Nat → Nat → Nat → List Tok → List Node → Parsed
    | 0, l, _, _, _ => .error (syn l "did not find expected '-' indicator")
    | f+1, l, col, ts, acc => do
      let t::more := ts | return (.seq l acc.reverse, [])
      if t.col < col || (t.col == col && t.sym != .dash) then return (.seq l acc.reverse, ts)
      if t.sym != .dash || t.col != col then throw (syn l "did not find expected '-' indicator")
      let (v, rest) ← slot false f t.line col more
      blockSeq f l col rest (v::acc)
  termination_by structural f => f
end

private abbrev Fields := List (String × Node)
private def mergeMaps (base : Fields) : Node → Res Fields
  | .obj _ kvs => .ok (base ++ kvs.filter (fun kv => !(base.any (fun p => p.1 == kv.1))))
  | _ => .error "yaml: map merge requires map or sequence of maps as the value"

private def applyMerges (xs : Fields) : Res Fields := do
  if !xs.any (fun p => p.1 == "\x00merge") then return xs
  let direct := xs.filter (fun p => p.1 != "\x00merge")
  let mut out := direct
  for (k, v) in xs do
    if k == "\x00merge" then
      match v with
      | .seq _ vs => out ← vs.foldlM mergeMaps out
      | _ => out ← mergeMaps out v
  return out

private def resolve : Nat → List String → Fields → Node → Res (Node × Fields)
  | 0, _, _, _ => .error "yaml: did not find expected node content"
  | f+1, active, env, n => do
    match n with
    | .atom .. => return (n, env)
    | .ref _ k =>
      if active.contains k then throw ("yaml: anchor '" ++ k ++ "' value contains itself")
      let some (_, v) := env.find? (fun p => p.1 == k)
        | throw ("yaml: unknown anchor '" ++ k ++ "' referenced")
      return (v, env)
    | .named _ k x =>
      let (v, e) ← resolve f (k::active) env x
      return (v, (k,v)::e)
    | .obj l kvs =>
      let (a, e) ← kvs.foldlM (init := (([] : Fields), env)) fun (a, e) (k, v) => do
        let (v', e') ← resolve f active e v
        pure ((k,v')::a, e')
      return (.obj l (← applyMerges a.reverse), e)
    | .seq l vs =>
      let (a, e) ← vs.foldlM (init := (([] : List Node), env)) fun (a, e) v => do
        let (v', e') ← resolve f active e v
        pure (v'::a, e')
      return (.seq l a.reverse, e)

private def readDoc (text : String) : Res Node := do
  let norm := (text.replace "\r\n" "\n").replace "\r" "\n"
  let norm := ((norm.replace "\u0085" "\n").replace "\u2028" "\n").replace "\u2029" "\n"
  let cs := norm.toList
  let cs := if cs.head? == some (Char.ofNat 0xfeff) then cs.drop 1 else cs
  let lim := cs.length + 4
  let tokens ← lex lim lim ⟨cs,1,0⟩ 0 none false []
  let budget := 4*tokens.length + 8
  let (v, rest) ← blockNode budget none tokens
  if let t::_ := rest then throw (syn t.line "did not find expected key")
  return (← resolve budget [] [] v).1


private def asBool : String → Option Bool
  | "true" | "True" | "TRUE" | "yes" | "Yes" | "YES" | "y" | "Y" | "on" | "On" | "ON" => some true
  | "false" | "False" | "FALSE" | "no" | "No" | "NO" | "n" | "N" | "off" | "Off" | "OFF" => some false
  | _ => none

private def isNull : Node → Bool
  | .atom _ s false => s == "" || s == "~" || s == "null" || s == "Null" || s == "NULL"
  | _ => false

private def signed (neg : Bool) (n : Nat) : Int :=
  if neg then -(Int.ofNat n) else Int.ofNat n

private def signChars : List Char → Bool × List Char
  | '-'::cs => (true, cs)
  | '+'::cs => (false, cs)
  | cs => (false, cs)

private def readIntChars (cs : List Char) : Option Nat :=
  match cs with
  | '0'::x::rs =>
    if x == 'x' || x == 'X' then digits 16 rs
    else if x == 'o' || x == 'O' then digits 8 rs
    else if x == 'b' || x == 'B' then digits 2 rs
    else digits 8 (x::rs)
  | _ => digits 10 cs

private inductive YNum where
  | whole (n : Int)
  | decimal (trunc : Option Int)

private def readDecimal (neg : Bool) (cs : List Char) : Option YNum := do
  let mant := cs.takeWhile (fun x => x != 'e' && x != 'E')
  let et := cs.drop mant.length
  let exp ← if et.isEmpty then some (0 : Int) else do
    let (m, rest) := signChars (et.drop 1)
    pure (signed m (← digits 10 rest))
  let pre := mant.takeWhile (· != '.')
  let frac := (mant.drop pre.length).drop 1
  let ds := pre ++ frac
  if ds.isEmpty || !ds.all Char.isDigit then none else
    let k := ((Int.ofNat pre.length) + exp).toNat
    let used := ((ds.take k).dropWhile (· == '0'))
    let pad := k - ds.length
    if used.isEmpty then some (.decimal (some 0))
    else if used.length + pad > 19 then some (.decimal none)
    else pure (.decimal (some (signed neg ((← digits 10 used) * 10^pad))))

private def number (s : String) : Option YNum := Id.run do
  let cs := s.toList
  let (neg, raw) := signChars cs
  if raw == ['.','i','n','f'] || raw == ['.','I','n','f'] || raw == ['.','I','N','F'] ||
      raw == ['.','n','a','n'] || raw == ['.','N','a','N'] || raw == ['.','N','A','N'] then
    return some (.decimal none)
  if !raw.head?.any (fun c => c.isDigit || c == '.') then return none
  let ds := raw.filter (· != '_')
  if let some n := readIntChars ds then
    if n ≤ 18446744073709551615 then return some (.whole (signed neg n))
  return readDecimal neg ds

private def nodeType : Node → String
  | .seq .. => "!!seq"
  | .obj .. => "!!map"
  | .atom _ _ true => "!!str"
  | n@(.atom _ s false) => if isNull n then "!!null" else if (asBool s).isSome then "!!bool"
    else match number s with
      | some (.whole _) => "!!int"
      | some (.decimal _) => "!!float"
      | none => "!!str"
  | _ => "!!null"

private def nodeLine : Node → Nat
  | .atom l .. | .obj l .. | .seq l .. | .named l .. | .ref l .. => l

private def errorTitle := "yaml: unmarshal errors:"
private def typeError (n : Node) (target : String) :=
  let v := match n with
    | .atom _ s _ => " " ++ String.singleton (Char.ofNat 96) ++
      (if s.length > 10 then String.ofList (s.toList.take 7) ++ "..." else s) ++ String.singleton (Char.ofNat 96)
    | _ => ""
  errorTitle ++ "\n  line " ++ toString (nodeLine n) ++ ": cannot unmarshal " ++ nodeType n ++ v ++ " into " ++ target

private def fieldsM {α β : Type} (xs : List α) (init : β) (upd : β → α → Res β) : Res β := do
  let mut v := init
  let mut msgs := []
  for x in xs do
    match upd v x with
    | .ok v' => v := v'
    | .error e =>
      if e.startsWith errorTitle then msgs := (e.drop errorTitle.length).toString :: msgs
      else throw e
  if msgs.isEmpty then return v
  else throw (errorTitle ++ String.join msgs.reverse)

private def readBool (n : Node) : Res Bool := do
  if let .atom _ s false := n then
    if let some b := asBool s then return b
  throw (typeError n "bool")

private def readThreshold (n : Node) : Res Float := do
  if let .atom _ s false := n then
    let i? := match number s with
      | some (.whole i) | some (.decimal (some i)) => some i
      | _ => none
    if let some i := i? then
      if i ≥ -9223372036854775808 && i ≤ 9223372036854775807 then
        let f := i.natAbs.toFloat
        return (if i < 0 then -f else f)
  throw (typeError n "int")

private def readRemovals (n : Node) : Res (List String) := do
  let .seq _ vs := n | throw (typeError n "[]string")
  let rs ← fieldsM vs ([] : List String) fun a x =>
    if isNull x then pure a else match x with
    | .atom _ v _ => pure (v::a)
    | _ => throw (typeError x "string")
  return rs.reverse

private def palette := ["black", "red", "green", "yellow", "blue", "magenta", "cyan", "white"]
private def lightPalette :=
  ["lightBlack", "lightRed", "lightGreen", "lightYellow", "lightBlue", "lightMagenta", "lightCyan", "lightWhite"]

private def colorByte (p : String) (rgb : Bool) : Option Nat := do
  let cs := p.toList
  let hex := p.toLower.startsWith "0x"
  let s := if hex then cs.drop 2 else cs
  if hex then guard ((if rgb then s.length == 2 else s.length ≤ 2) && !s.isEmpty)
  else guard (s.length ≤ 3)
  let n ← digits (if hex then 16 else 10) s
  guard (n ≤ 255)
  return n

private def rgbParts (s : String) : Option (Nat × Nat × Nat) := do
  if s.startsWith "#" then
    let cs := s.toList.drop 1
    if cs.length != 6 then none else
      pure (← digits 16 (cs.take 2), ← digits 16 ((cs.drop 2).take 2), ← digits 16 (cs.drop 4))
  else if s.toLower.startsWith "rgb(" && s.endsWith ")" then
    let inner := String.ofList ((s.toList.drop 4).take (s.length-5))
    let [r,g,b] := inner.splitOn "," | none
    let ltrim := fun (t : String) => (t.dropWhile (· == ' ')).toString
    pure (← colorByte r true, ← colorByte (ltrim g) true, ← colorByte (ltrim b) true)
  else none

private def readColor (bg : Bool) (n : Node) : Res String := do
  let .atom _ s _ := n | throw (typeError n "string")
  if s == "" || s == "default" then return ""
  if let some k := palette.idxOf? s then return sgr ((if bg then 40 else 30) + k)
  if let some k := lightPalette.idxOf? s then return sgr ((if bg then 100 else 90) + k)
  let firstCode := if bg then "\x1b[48" else "\x1b[38"
  if let some k := colorByte s false then return firstCode ++ ";5;" ++ toString k ++ "m"
  let some (r,g,b) := rgbParts s | throw "invalid format"
  return firstCode ++ ";2;" ++ toString r ++ ";" ++ toString g ++ ";" ++ toString b ++ "m"

private def attrCode : String → Option Nat
  | "bold" => some 1
  | "faint" => some 2
  | "italic" => some 3
  | "underline" => some 4
  | "blinkSlow" => some 5
  | "blinkRapid" => some 6
  | "inverse" => some 7
  | "conceal" => some 8
  | "crossOut" => some 9
  | "frame" => some 51
  | "encircle" => some 52
  | "overline" => some 53
  | _ => none

private def styleField (base s : Style) (kv : String × Node) : Res Style := do
  let (k, n) := kv
  match k with
  | "hide" => return { s with hide := ← if isNull n then pure base.hide else readBool n }
  | "background" => return { s with bg := ← if isNull n then pure base.bg else readColor true n }
  | "foreground" => return { s with fg := ← if isNull n then pure base.fg else readColor false n }
  | _ =>
    let some i := attrCode k | return s
    let b ← if isNull n then pure (base.attrs.contains i) else readBool n
    let rest := s.attrs.filter (· != i)
    let attrs := if b then (rest.takeWhile (· < i)) ++ (i :: rest.dropWhile (· < i)) else rest
    return { s with attrs }

private def styleKind : String → Option Kind
  | "buildStyle" => some .build
  | "startStyle" => some .start
  | "passStyle" => some .pass
  | "failStyle" => some .fail
  | "skipStyle" => some .skip
  | "passPackageStyle" => some .passPackage
  | "failPackageStyle" => some .failPackage
  | "coveredStyle" => some .covered
  | "uncoveredStyle" => some .uncovered
  | "fileStyle" => some .file
  | "lineStyle" => some .line
  | _ => none

private def configField (base cfg : Config) (kv : String × Node) : Res Config := do
  let (key, n) := kv
  if isNull n then
    match key with
    | "labelType" => return { cfg with labelType := base.labelType }
    | "removals" => return { cfg with removals := base.removals }
    | "leaveTestPrefix" => return { cfg with leaveTestPrefix := base.leaveTestPrefix }
    | "coverThreshold" => return { cfg with coverThreshold := base.coverThreshold }
    | _ =>
      let some k := styleKind key | return cfg
      return { cfg with style := fun other => if other == k then base.style k else cfg.style other }
  if key == "labelType" then
    let .atom _ v _ := n | throw (typeError n "config.LabelType")
    return { cfg with labelType := v }
  match key with
  | "leaveTestPrefix" => return { cfg with leaveTestPrefix := ← readBool n }
  | "coverThreshold" => return { cfg with coverThreshold := ← readThreshold n }
  | "removals" => return { cfg with removals := (← readRemovals n) ++ base.removals }
  | _ =>
    let some k := styleKind key | return cfg
    let .obj _ fs := n | throw (typeError n "config.Style")
    let s ← fieldsM fs (cfg.style k) (styleField (base.style k))
    return { cfg with style := fun other => if other == k then s else cfg.style other }

/-- Decode the first YAML document, overriding only the supplied fields of the base preferences. -/
def parse (base : Config) (yamlText : String) : Except String Config := do
  let root ← readDoc yamlText
  if isNull root then return base
  let .obj _ fields := root | throw (typeError root "config.Config")
  fieldsM fields base (configField base)

end Rich.Prefs
