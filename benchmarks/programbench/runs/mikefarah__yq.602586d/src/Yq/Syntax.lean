import Yq.Types
import Yq.Expr
namespace Yq.Syntax

open Yq.Types Yq.Expr

private structure Pos where
  line : Nat := 1
  col : Nat := 1
  deriving Inhabited

private def cols (p : Pos) (n : Nat) : Pos := {p with col := p.col + n}

private def advance (p : Pos) (c : Char) : Pos :=
  if c == '\n' then ⟨p.line + 1, 1⟩ else cols p 1

private def err (p : Pos) (s : String) : String :=
  toString p.line ++ ":" ++ toString p.col ++ ": " ++ s

private inductive K where
  | sym | field | word | quoted | number | eof
  deriving BEq, Inhabited

private structure Tok where
  k : K
  s : String
  p : Pos
  deriving Inhabited

private def symbol (p : Pos) (s : String) : Tok := ⟨.sym, s, p⟩

private def isTok (t : Tok) (s : String) : Bool := t.k == .sym && t.s == s

private def dropSym (s : String) : List Tok → Option (List Tok)
  | t :: ts => if isTok t s then some ts else none
  | [] => none

private def hexVal (c : Char) : Option Nat :=
  if c >= '0' && c <= '9' then some (c.toNat - '0'.toNat)
  else if c >= 'a' && c <= 'f' then some (c.toNat - 'a'.toNat + 10)
  else if c >= 'A' && c <= 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def fourHex (a b c d : Char) : Option Nat := do
  let w ← hexVal a
  let x ← hexVal b
  let y ← hexVal c
  let z ← hexVal d
  return ((w * 16 + x) * 16 + y) * 16 + z

private structure Chunk where
  value : String
  rest : List Char
  pos : Pos
  more : Bool

-- Stop at either the closing quote or an unescaped interpolation opener.
private def quoteChars (interpolate : Bool) (start : Pos) : List Char → Pos → List Char → Except String Chunk
  | [], _, _ => .error (err start "unterminated string")
  | '"' :: cs, p, acc => .ok ⟨String.ofList acc.reverse, cs, cols p 1, false⟩
  | '\\' :: '(' :: cs, p, acc =>
    if interpolate then .ok ⟨String.ofList acc.reverse, cs, cols p 2, true⟩
    else quoteChars interpolate start cs (cols p 2) ('(' :: '\\' :: acc)
  | '\\' :: c :: cs, p, acc =>
    let decoded := match c with
      | 'n' => ['\n'] | 'r' => ['\r'] | 't' => ['\t']
      | 'b' => [Char.ofNat 8] | 'f' => [Char.ofNat 12]
      | 'a' => [Char.ofNat 7] | 'v' => [Char.ofNat 11]
      | '"' | '\\' => [c]
      | _ => [c, '\\']
    quoteChars interpolate start cs (advance (cols p 1) c) (decoded ++ acc)
  | c :: cs, p, acc => quoteChars interpolate start cs (advance p c) (c :: acc)

private structure Hole where
  depth : Nat
  field : Bool
  start : Pos

private def pushTokens (acc ts : List Tok) : List Tok :=
  ts.foldl (fun xs t => t :: xs) acc

-- Lower interpolation to ordinary string concatenation. Parentheses inside the
-- hole belong to the expression; only its own matching ')' resumes the string.
private def readQuote (interpolate : Bool) (start p : Pos) (field resume : Bool) (cs : List Char)
    (holes : List Hole) (acc : List Tok) :
    Except String (List Char × Pos × List Hole × List Tok) := do
  let q ← quoteChars interpolate start cs p []
  let st := symbol start
  let t : Tok := ⟨.quoted, q.value, start⟩
  if !q.more && !resume then
    return (q.rest, q.pos, holes, (if field then {t with k := .field} else t) :: acc)
  let front :=
    if resume then [st ")", st "|", ⟨.word, "to_string", start⟩, st ")", st "+"]
    else (if field then [st ".", st "["] else []) ++ [st "("]
  let back :=
    if q.more then [st "+", st "(", st "("]
    else [st ")"] ++ (if field then [st "]"] else [])
  let stack := if q.more then ⟨0, field, start⟩ :: holes else holes
  return (q.rest, q.pos, stack, pushTokens acc (front ++ [t] ++ back))

private def isId (c : Char) : Bool := c.isAlphanum || c == '_'

private def chunks (p : Char → Bool) (cs : List Char) : List Char × List Char :=
  (cs.takeWhile p, cs.dropWhile p)


-- yq's lexer recognizes operation spellings, not arbitrary identifiers.
-- Some names prefix others (key/keys, sort/sort_keys, load/load_props).
-- Keep the surface spelling on the token: hooks can distinguish aliases.
private def argOps : List String :=
  ["select", "has", "map", "map_values", "filter", "with", "del", "pick", "omit", "all_c",
   "any_c", "contains", "explode", "with_entries", "sort_keys", "sort_by", "group_by", "unique_by",
   "match", "capture", "test", "sub", "split", "join", "system", "collect", "env", "strenv",
   "eval", "load", "strload", "load_str", "load_xml", "loadxml", "loadstr", "load_props",
   "loadprops", "load_base64", "loadbase64", "setpath", "delpaths", "format_datetime", "tz",
   "with_dtf", "sortKeys"]

private def wordOps : List String :=
  ["as", "ref", "ireduce", "and", "or", "not", "any", "all", "key", "keys", "is_key", "length",
   "path", "parent", "parents", "tag", "type", "kind", "style", "anchor", "alias", "line",
   "column", "head_comment", "line_comment", "foot_comment", "headComment", "lineComment",
   "footComment", "filename", "fileIndex", "file_index", "fi", "documentIndex", "document_index",
   "di", "first", "reverse", "sort", "shuffle", "unique", "flatten", "pivot", "min", "max",
   "to_entries", "from_entries", "array_to_map", "split_doc", "splitDoc", "tonumber", "to_number",
   "tostring", "to_string", "upcase", "downcase", "trim", "envsubst", "error", "now", "from_unix",
   "to_unix", "headcomment", "linecomment", "footcomment", "fileindex", "documentindex"]

private def codecs : List String :=
  ["to_yaml", "from_yaml", "toyaml", "fromyaml", "@yaml", "@yamld", "to_json", "from_json",
   "tojson", "fromjson", "@json", "@jsond", "to_props", "from_props", "@props", "@propsd",
   "to_xml", "from_xml", "@xml", "@xmld", "to_csv", "from_csv", "@csv", "@csvd", "to_tsv",
   "from_tsv", "@tsv", "@tsvd", "@base64", "@base64d", "@uri", "@urid", "@sh", "toxml", "fromxml",
   "toprops", "fromprops", "tocsv", "fromcsv", "totsv", "fromtsv"]

private def wordTable : List (String × List Char) :=
  (argOps ++ wordOps ++ codecs).map fun s => (s, s.toList)

private def wordPrefix (cs : List Char) : Option (String × Nat) := Id.run do
  let mut best := ("", 0)
  for (s, letters) in wordTable do
    if best.2 < letters.length && letters.isPrefixOf cs then best := (s, letters.length)
  for lit in ["true", "false", "null"] do
    let raw := String.ofList (cs.take lit.length)
    if best.2 < lit.length && raw.toLower == lit then best := (raw, lit.length)
  return if best.2 == 0 then none else some best

private def invalidText (p : Pos) (cs : List Char) : String :=
  let excerpt := String.ofList (cs.take 16) ++ (if (cs.drop 16).isEmpty then "" else "...")
  err p ("lexer: invalid input text " ++ reprStr excerpt)

-- In env(NAME) and strenv(NAME), NAME is data, even if it is not an
-- operation (or if 'keys' or another operation happens to prefix it).
private def rawEnv (p : Pos) (cs : List Char) : Option (List Char × Pos × List Tok) := do
  let (name, rest) := chunks (fun c => c != ')' && c != '\n') cs
  let ')' :: tail := rest | none
  if name.isEmpty then none else
    let endPos := cols p (name.length + 1)
    return (tail, cols endPos 1,
      [symbol p "(", ⟨.word, String.ofList name, cols p 1⟩, symbol endPos ")"])

private def paramOwner : List Tok → String
  | t :: op :: ts =>
    if isTok t "(" && op.k == .word then op.s
    else if (isTok t "," || isTok t ";") && op.k == .word then paramOwner ts
    else ""
  | _ => ""

private def paramPrefix (cs : List Char) (acc : List Tok) : Option (String × Nat) := Id.run do
  for s in ["nu", "ne", "ff", "i", "indent"] do
    if s.toList.isPrefixOf cs && !(cs.drop s.length).head?.any isId then
      let owner := paramOwner acc
      if (owner == "envsubst" && ["nu", "ne", "ff"].contains s) ||
          (codecs.contains owner && (s == "i" || s == "indent")) then
        return some (s, s.length)
  return none

private def expPart (cs : List Char) : List Char × List Char :=
  match cs with
  | e :: rest =>
    if e != 'e' && e != 'E' then ([], cs) else
    let (sign, ds) := match rest with
      | c :: xs => if c == '-' || c == '+' then ([c], xs) else ([], rest)
      | [] => ([], [])
    let (digits, tail) := chunks Char.isDigit ds
    if digits.isEmpty then ([], cs) else (e :: sign ++ digits, tail)
  | [] => ([], [])

private def numberChars (first : Char) (rest : List Char) : List Char × List Char := Id.run do
  if first == '0' then
    if let c :: cs := rest then
      let digit : Char → Bool := match c with
        | 'x' | 'X' => fun x => (hexVal x).isSome
        | 'o' | 'O' => fun x => x >= '0' && x <= '7'
        | 'b' | 'B' => fun x => x == '0' || x == '1'
        | _ => fun _ => false
      let (ds, tail) := chunks digit cs
      if !ds.isEmpty then return (first :: c :: ds, tail)
  let (whole, tail) := chunks Char.isDigit rest
  let (frac, tail) := match tail with
    | '.' :: d :: ds =>
      if !d.isDigit then ([], tail) else
      let (more, xs) := chunks Char.isDigit ds
      ('.' :: d :: more, xs)
    | _ => ([], tail)
  let (expo, tail) := expPart tail
  return (first :: whole ++ frac ++ expo, tail)

private def stopsField (c : Char) : Bool :=
  c.isWhitespace || ".[]{}(),:;|\"'=!?".toList.contains c

private def fieldChars : List Char → List Char → List Char × List Char
  | [], rev => (rev.reverse, [])
  | c :: cs, rev =>
    if stopsField c then
      (rev.reverse, c :: cs)
    else fieldChars cs (c :: rev)

private def mergeFlags (cs : List Char) : List Char × List Char :=
  let (flags, rest) := chunks (fun c => "+?dnc".toList.contains c) cs
  if rest.head?.any isId then ([], cs) else (flags, rest)

private def lexSymbols (c : Char) (cs : List Char) : Option (String × List Char) := Id.run do
  if c == '*' then
    if let '=' :: xs := cs then
      let (flags, tail) := mergeFlags xs
      return some (String.ofList ('*' :: '=' :: flags), tail)
    let (flags, rest) := mergeFlags cs
    if let '=' :: xs := rest then
      return some (String.ofList ('*' :: flags ++ ['=']), xs)
    return some (String.ofList ('*' :: flags), rest)
  if c == '/' then
    if let '/' :: xs := cs then
      if let '=' :: tail := xs then return some ("//=", tail)
      return some ("//", xs)
  if "|+-/=!<>%".toList.contains c then
    if let '=' :: xs := cs then return some (String.ofList [c, '='], xs)
  if "[]{}:;,|+-/=?<>%".toList.contains c then return some (String.singleton c, cs)
  return none

-- A lexer step consumes at least one character. The counter is computed from
-- the input, not a limit on accepted program size.
private def lexLoop (interpolate : Bool) : Nat → List Char → Pos → List Hole → List Tok → Except String (List Tok)
  | 0, _, p, _, _ => .error (err p "incomplete expression")
  | _+1, [], p, [], acc => .ok ((⟨.eof, "", p⟩ :: acc).reverse)
  | _+1, [], _, h :: _, _ => .error (err h.start "unterminated string interpolation")
  | n+1, '.' :: '.' :: '.' :: cs, p, hs, acc =>
    lexLoop interpolate n cs (cols p 3) hs (⟨.word, "...", p⟩ :: acc)
  | n+1, '.' :: '.' :: cs, p, hs, acc =>
    lexLoop interpolate n cs (cols p 2) hs (⟨.word, "..", p⟩ :: acc)
  | n+1, '.' :: '"' :: cs, p, hs, acc => do
    let (tail, q, hs, acc) ← readQuote interpolate p (cols p 2) true false cs hs acc
    lexLoop interpolate n tail q hs acc
  | n+1, '.' :: cs, p, hs, acc =>
    let (key, tail) := fieldChars cs []
    let t : Tok := if key.isEmpty then symbol p "." else ⟨.field, String.ofList key, p⟩
    lexLoop interpolate n tail (cols p (key.length + 1)) hs (t :: acc)
  | n+1, '"' :: cs, p, hs, acc => do
    let (tail, q, hs, acc) ← readQuote interpolate p (cols p 1) false false cs hs acc
    lexLoop interpolate n tail q hs acc
  | n+1, '(' :: cs, p, hs, acc => do
    if let f :: _ := acc then
      if f.k == .word && (f.s == "env" || f.s == "strenv") then
        if let some (tail, q, ts) := rawEnv p cs then
          return ← lexLoop interpolate n tail q hs (pushTokens acc ts)
    let hs := match hs with
      | h :: tail => {h with depth := h.depth + 1} :: tail
      | [] => []
    lexLoop interpolate n cs (cols p 1) hs (symbol p "(" :: acc)
  | n+1, ')' :: cs, p, h :: hs, acc => do
    if h.depth == 0 then
      let (tail, q, hs, acc) ← readQuote interpolate h.start (cols p 1) h.field true cs hs acc
      lexLoop interpolate n tail q hs acc
    else lexLoop interpolate n cs (cols p 1) ({h with depth := h.depth - 1} :: hs) (symbol p ")" :: acc)
  | n+1, ')' :: cs, p, [], acc => lexLoop interpolate n cs (cols p 1) [] (symbol p ")" :: acc)
  | n+1, '#' :: cs, p, hs, acc =>
    let (comment, tail) := chunks (· != '\n') cs
    lexLoop interpolate n tail (cols p (comment.length + 1)) hs acc
  | n+1, c :: cs, p, hs, acc => do
    if c.isWhitespace then lexLoop interpolate n cs (advance p c) hs acc
    else if c.isDigit then
      let (ds, tail) := numberChars c cs
      lexLoop interpolate n tail (cols p ds.length) hs (⟨.number, String.ofList ds, p⟩ :: acc)
    else if c == '$' then
      let (name, tail) := chunks isId cs
      if name.isEmpty then throw (invalidText p (c :: cs))
      lexLoop interpolate n tail (cols p (name.length + 1)) hs (⟨.word, String.ofList (c :: name), p⟩ :: acc)
    else if c.isAlpha || c == '_' || c == '@' then
      let input := c :: cs
      let some (s, len) := paramPrefix input acc <|> wordPrefix input
        | throw (invalidText p input)
      if s == "env" || s == "strenv" then
        let '(' :: chars := input.drop len | throw (invalidText p input)
        let some (tail,q,ts) := rawEnv (cols p len) chars | throw (invalidText p input)
        return ← lexLoop interpolate n tail q hs (pushTokens (⟨.word,s,p⟩ :: acc) ts)
      lexLoop interpolate n (input.drop len) (cols p len) hs (⟨.word, s, p⟩ :: acc)
    else if c == '~' then lexLoop interpolate n cs (cols p 1) hs (⟨.word, "~", p⟩ :: acc)
    else if let some (s, xs) := lexSymbols c cs then
      lexLoop interpolate n xs (cols p s.length) hs (symbol p s :: acc)
    else throw (invalidText p (c :: cs))

private def lex (interpolate : Bool) (s : String) : Except String (List Tok) :=
  let cs := s.toList
  lexLoop interpolate (cs.length + 1) cs {} [] []


private abbrev WithRest (α : Type) := α × List Tok

private def badSyntax := "bad expression, please check expression syntax"

private def missingClose (s : String) := "bad expression, could not find matching `" ++ s ++ "`"

private inductive Opener where
  | square | brace | paren (label : String)

private def groupLabel : Option Tok → String
  | some t =>
    match t.k with
    | .word => t.s.toUpper
    | .field | .number | .quoted => t.s
    | _ => "("
  | none => "("

private def matchesClose (o : Opener) (s : String) : Bool :=
  match o with
  | .square => s == "]"
  | .brace => s == "}"
  | .paren _ => s == ")"

-- Diagnose unbalanced input before expression/arity analysis. The source
-- syntax has three openers; yq reports a stray close as an unmatched ')'.
private def delimiters : List Tok → List Opener → Option Tok → Except String Unit
  | [], [], _ => .ok ()
  | [], .square :: _, _ => .error (missingClose "]")
  | [], .brace :: _, _ => .error (missingClose "}")
  | [], .paren label :: _, _ => .error ("bad expression - probably missing close bracket on " ++ label)
  | t :: ts, stack, prev => do
    if prev.any (fun u => u.k == .quoted) && t.k == .field then throw badSyntax
    if isTok t "(" then return ← delimiters ts (.paren (groupLabel prev) :: stack) (some t)
    if isTok t "[" then return ← delimiters ts (.square :: stack) (some t)
    if isTok t "{" then return ← delimiters ts (.brace :: stack) (some t)
    if t.k == .sym && [")", "]", "}"].contains t.s then
      if let o :: rest := stack then
        if matchesClose o t.s then return ← delimiters ts rest (some t)
      throw (missingClose ")")
    delimiters ts stack (some t)

private def infixWord (s : String) := ["as", "ref", "ireduce", "and", "or", "xor"].contains s

private def startsArg : List Tok → Bool
  | t :: _ =>
    match t.k with
    | .eof => false
    | .word => !infixWord t.s
    | .sym => [".", "(", "[", "{", "-", "+"].contains t.s
    | _ => true
  | [] => false

private def unaryMissing (op : String) := "'" ++ op ++ "' expects 1 arg but received none"

private def binaryMissing (op : String) (one : Bool) :=
  "'" ++ op ++ "' expects 2 args but " ++ (if one then "there is 1" else "received none")

private def requireRhs (op : String) (ts : List Tok) : Except String Unit :=
  if startsArg ts then .ok () else .error (binaryMissing op true)

private def requireSym (s : String) (ts : List Tok) : Except String (List Tok) :=
  match dropSym s ts with
  | some rest => .ok rest
  | none => .error badSyntax

private def variableName (ts : List Tok) : Except String (WithRest String) :=
  match ts with
  | t :: rest =>
    if t.k == .word && t.s.startsWith "$" then .ok (t.s, rest)
    else .error badSyntax
  | [] => .error badSyntax

private def stringLit (s : String) : E := .lit (str s)

private def numberLit (s : String) : E :=
  let lower := s.toLower
  let integerBase := lower.startsWith "0x" || lower.startsWith "0o" || lower.startsWith "0b"
  let tag := if !integerBase && (s.contains '.' || lower.contains 'e') then "!!float" else "!!int"
  .lit (.scalar s {tag := tag})

private def minus (x : E) : E :=
  match x with
  | .lit (.scalar s m) =>
    if m.tag == "!!int" || m.tag == "!!float" then
      let value := if s.startsWith "-" then String.ofList (s.toList.drop 1) else "-" ++ s
      .lit (.scalar value m)
    else .bin "-" (.lit (num 0)) x
  | _ => .bin "-" (.lit (num 0)) x

private def bare (s : String) : E :=
  if ["null", "true", "false", "~"].contains s.toLower then .lit (plain s)
  else .name s

private def metaPostfix (s : String) : Bool :=
  ["style", "tag", "anchor", "alias", "head_comment", "line_comment", "foot_comment",
   "headComment", "lineComment", "footComment", "comments", "comment", "key"].contains s

private def bindPower := 3

-- (left binding power, minimum binding power on the right).
-- Comma constructs a stream, except when delimiting object entries. Pipes
-- associate to the right so a bound variable scopes over the rest of a pipe.
private def powers (commaOK : Bool) (t : Tok) : Option (Nat × Nat) := Id.run do
  if t.k == .word then
    return match t.s with
    | "or" | "xor" => some (6, 7)
    | "and" => some (7, 8)
    | _ => none
  if t.k != .sym then return none
  return match t.s with
    | "|" => some (1, 1)
    | "," => if commaOK then some (2, 3) else none
    | "=" | "|=" | "+=" | "-=" | "/=" | "%=" | "//=" => some (4, 4)
    | "//" => some (5, 6)
    | "==" | "!=" | "<" | "<=" | ">" | ">=" => some (8, 9)
    | "+" | "-" => some (9, 10)
    | "/" | "%" => some (10, 11)
    | s => if !s.startsWith "*" then none else if s.contains '=' then some (4, 4) else some (10, 11)

private def shorthand (k : E) : Option (E × E) :=
  match k with
  | .lit (.scalar s a) =>
    if a.tag == "" || a.tag == "!!str" then some (k, .get .here (stringLit s)) else none
  | .name s =>
    if s.startsWith "$" then some (stringLit (String.ofList (s.toList.drop 1)), k)
    else some (stringLit s, .get .here (stringLit s))
  | .get _ key => some (key, k)
  | _ => none

private def optionToken (s : String) : E → E
  | .name v => if s == "envsubst" && ["nu", "ne", "ff"].contains v then stringLit v else .name v
  | e => e

private def optionArg (s : String) : E → E
  | .bin "," x y => .bin "," (optionArg s x) (optionArg s y)
  | e => optionToken s e

mutual
  private def pExpr : Nat → Bool → Nat → List Tok → Except String (WithRest E)
    | 0, _, _, ts => .error badSyntax
    | n+1, commaOK, bp, ts => do
      let (head, ts) ← pAtom n ts
      pTail n commaOK bp head ts

  private def pAtom : Nat → List Tok → Except String (WithRest E)
    | 0, ts => .error badSyntax
    | _+1, [] => .error badSyntax
    | n+1, t :: ts => do
      match t.k with
      | .field => return (.get .here (stringLit t.s), ts)
      | .number => return (numberLit t.s, ts)
      | .quoted => return (stringLit t.s, ts)
      | .eof => throw badSyntax
      | .word =>
        if t.s == "reduce" then
          let (src, rest) ← pExpr n true (bindPower + 1) ts
          let kw :: vars := rest | throw badSyntax
          if kw.k != .word || kw.s != "as" then throw badSyntax
          let (v, rest) ← variableName vars
          return ← pReduction n src v rest
        if infixWord t.s then throw (binaryMissing t.s (startsArg ts))
        if !t.s.startsWith "$" then
          if let some rest := dropSym "(" ts then
            if let arg :: close :: afterArg := rest then
              if (t.s == "env" || t.s == "strenv") && arg.k == .word && isTok close ")" then
                return (.call t.s [stringLit arg.s], afterArg)
            if let some xs := dropSym ")" rest then
              if argOps.contains t.s then throw (unaryMissing t.s)
              return (.call t.s [], xs)
            let (args, xs) ← pArguments n [] rest
            return (.call t.s (if t.s == "envsubst" then args.map (optionArg t.s) else args), xs)
        if argOps.contains t.s then
          if !startsArg ts then throw (unaryMissing t.s)
          let (arg, rest) ← pExpr n true 11 ts
          return (.call t.s [arg], rest)
        return (bare t.s, ts)
      | .sym =>
        match t.s with
        | "." => return (.here, ts)
        | "(" =>
          let (e, xs) ← pExpr n true 0 ts
          let xs ← requireSym ")" xs
          return (e, xs)
        | "[" =>
          if let some xs := dropSym "]" ts then return (.array none, xs)
          let (e, xs) ← pExpr n true 0 ts
          let xs ← requireSym "]" xs
          return (.array (some e), xs)
        | "{" =>
          if let some xs := dropSym "}" ts then return (.object [], xs)
          let (entries, xs) ← pEntries n [] ts
          return (.object entries, xs)
        | "-" | "+" =>
          if !startsArg ts then throw (binaryMissing t.s false)
          let (e, xs) ← pExpr n true 11 ts
          return (if t.s == "-" then minus e else e, xs)
        | _ =>
          if (powers true t).isSome || t.s == ":" || t.s == ";" then
            throw (binaryMissing t.s (startsArg ts))
          throw badSyntax

  private def pTail : Nat → Bool → Nat → E → List Tok → Except String (WithRest E)
    | 0, _, _, _, ts => .error badSyntax
    | _+1, _, _, lhs, [] => .ok (lhs, [])
    | n+1, commaOK, bp, lhs, t :: ts => do
      if t.k == .field then
        return ← pTail n commaOK bp (.get lhs (stringLit t.s)) ts
      if isTok t "?" then
        return ← pTail n commaOK bp (.optional lhs) ts
      if isTok t "[" then
        let (e, rest) ← pSubscript n lhs ts
        return ← pTail n commaOK bp e rest
      if isTok t "." then
        if let some xs := dropSym "[" ts then
          let (e, rest) ← pSubscript n lhs xs
          return ← pTail n commaOK bp e rest
      if t.k == .word && metaPostfix t.s then
        return ← pTail n commaOK bp (.bin "|" lhs (.name t.s)) ts
      if bp ≤ bindPower && t.k == .word && (t.s == "as" || t.s == "ref") then
        requireRhs t.s ts
        let (v, rest) ← variableName ts
        if let kw :: more := rest then
          if t.s == "as" && kw.k == .word && kw.s == "ireduce" then
            let (e, rest) ← pReduction n lhs v more
            return ← pTail n commaOK bp e rest
        return ← pTail n commaOK bp (.bin t.s lhs (.name v)) rest
      if let some (lbp, rbp) := powers commaOK t then
        if bp ≤ lbp then
          requireRhs t.s ts
          if t.s == "|" then
            if let x :: more := ts then
              if x.k == .word && x.s == "first" && (dropSym "(" more).isNone then throw (binaryMissing "|" true)
          let (rhs, rest) ← pExpr n commaOK rbp ts
          return ← pTail n commaOK bp (.bin t.s lhs rhs) rest
      return (lhs, t :: ts)

  private def pSubscript : Nat → E → List Tok → Except String (WithRest E)
    | 0, _, ts => .error badSyntax
    | n+1, base, ts => do
      if let some xs := dropSym "]" ts then return (.iter base, xs)
      let (lo, rest) ← match dropSym ":" ts with
        | some xs => pure (none, xs)
        | none => do
          let (e, xs) ← pExpr n true 0 ts
          pure (some e, xs)
      if let some e := lo then
        if let some xs := dropSym "]" rest then return (.get base e, xs)
      let rest ← if lo.isSome then requireSym ":" rest else pure rest
      if let some xs := dropSym "]" rest then return (.slice base lo none, xs)
      let (hi, xs) ← pExpr n true 0 rest
      let xs ← requireSym "]" xs
      return (.slice base lo (some hi), xs)

  private def pArguments : Nat → List E → List Tok → Except String (WithRest (List E))
    | 0, _, ts => .error badSyntax
    | n+1, acc, ts => do
      let (e, xs) ← pExpr n true 0 ts
      if let some rest := dropSym ")" xs then return ((e :: acc).reverse, rest)
      let rest ← requireSym ";" xs
      requireRhs ";" rest
      pArguments n (e :: acc) rest

  private def pEntries : Nat → List (E × E) → List Tok → Except String (WithRest (List (E × E)))
    | 0, _, ts => .error badSyntax
    | n+1, acc, ts => do
      let (k, afterKey) ← pExpr n false 0 ts
      let (pair, rest) ← match dropSym ":" afterKey with
        | some xs => do
          requireRhs ":" xs
          let (v, rest) ← pExpr n false 0 xs
          pure ((k, v), rest)
        | none =>
          match shorthand k with
          | some pair => pure (pair, afterKey)
          | none => throw badSyntax
      if let some xs := dropSym "}" rest then return ((pair :: acc).reverse, xs)
      let xs ← requireSym "," rest
      pEntries n (pair :: acc) xs

  private def pReduction : Nat → E → String → List Tok → Except String (WithRest E)
    | 0, _, _, ts => .error badSyntax
    | n+1, src, v, ts => do
      let xs ← requireSym "(" ts
      let (initial, xs) ← pExpr n true 0 xs
      let xs ← requireSym ";" xs
      let (step, xs) ← pExpr n true 0 xs
      let xs ← requireSym ")" xs
      return (.reduce src v initial step, xs)
end

/-- Parse a complete yq expression. A blank expression is the identity filter. -/
def parseWith (interpolate : Bool) (source : String) : Except String E := do
  let ts ← lex interpolate source
  delimiters ts [] none
  if let [t] := ts then
    if t.k == .eof then return .here
  let (e, rest) ← pExpr (ts.length * 4 + 8) true 0 ts
  match rest with
  | [t] => if t.k == .eof then return e else throw badSyntax
  | _ => throw badSyntax

def parse (source : String) : Except String E := parseWith true source

end Yq.Syntax
