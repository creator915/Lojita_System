import Tparse.JsonLex
namespace Tparse.Diagnostic

open Tparse.JsonLex

private abbrev Bytes := List UInt8

private inductive TimeError where
  | expected (remaining : Bytes) (element : String)
  | range (field : String)
  | extra (remaining : Bytes)

private def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 87 + n)

-- The time package quotes non-ASCII and control bytes as lowercase \xhh.
private def timeQuote (bs : Bytes) : String :=
  let body := bs.foldl (fun (s : String) b =>
    let n := b.toNat
    if n < 32 || n ≥ 128 then ((s ++ "\\x").push (hexDigit (n / 16))).push (hexDigit (n % 16))
    else if n == 34 || n == 92 then (s.push '\\').push (Char.ofNat n)
    else s.push (Char.ofNat n)) "\""
  body.push '"'

private def TimeError.render (input : Bytes) (err : TimeError) : String :=
  let start := "parsing time " ++ timeQuote input
  match err with
  | .expected rest layout =>
    start ++ " as \"2006-01-02T15:04:05Z07:00\": cannot parse " ++ timeQuote rest ++
      " as \"" ++ layout ++ "\""
  | .range part => start ++ ": " ++ part ++ " out of range"
  | .extra rest => start ++ ": extra text: " ++ timeQuote rest

private def digitByte (b : UInt8) : Bool := 48 ≤ b && b ≤ 57

private def digits? : Nat → Bytes → Nat → Option (Nat × Bytes)
  | 0, bytes, n => some (n, bytes)
  | w+1, b :: bs, n =>
    if digitByte b then digits? w bs (n * 10 + (b.toNat - 48)) else none
  | _+1, [], _ => none

private def readDigits (bs : Bytes) (width : Nat) (layout : String) : Except TimeError (Nat × Bytes) :=
  match digits? width bs 0 with
  | some r => .ok r
  | none => .error (.expected bs layout)

private def literal (bs : Bytes) (c : Char) : Except TimeError Bytes :=
  match bs with
  | b :: more => if b.toNat == c.toNat then .ok more else .error (.expected bs (String.singleton c))
  | [] => .error (.expected [] (String.singleton c))

private def fractionTail (bs : Bytes) : Bytes :=
  match bs with
  | sep :: d :: rest =>
    if (sep == 46 || sep == 44) && digitByte d then rest.dropWhile digitByte else bs
  | _ => bs

private def pairVal? (a b : UInt8) : Option Nat :=
  if digitByte a && digitByte b then some (10 * (a.toNat - 48) + (b.toNat - 48)) else none

private def zoneTail (bs : Bytes) : Except TimeError Bytes :=
  let bad := Except.error (ε := TimeError) (α := Bytes) (.expected bs "Z07:00")
  match bs with
  | 90 :: tail => .ok tail
  | sign :: h₁ :: h₂ :: colon :: m₁ :: m₂ :: tail =>
    if colon != 58 then bad else
    match pairVal? h₁ h₂ with
    | none => bad
    | some h =>
      let m := pairVal? m₁ m₂
      -- Range failures have priority over a bad sign; the minute is
      -- checked last and wins if both numbers are too large.
      if m.any (· > 60) then .error (.range "time zone offset minute")
      else if h > 24 then .error (.range "time zone offset hour")
      else if m.isNone || (sign != 43 && sign != 45) then bad
      else .ok tail
  | _ => bad

private def daysIn (year month : Nat) : Nat :=
  if month == 2 then
    if year % 4 == 0 && (year % 100 != 0 || year % 400 == 0) then 29 else 28
  else if month == 4 || month == 6 || month == 9 || month == 11 then 30 else 31

-- Specialize the layout parser to the one layout used by Time.UnmarshalJSON.
-- Keep the suffix at each failure: a mismatch names the *remaining* input.
private def checkTime (bs : Bytes) : Except TimeError Unit := do
  let (year, xs) ← readDigits bs 4 "2006"
  let xs ← literal xs '-'
  let (month, xs) ← readDigits xs 2 "01"
  if month == 0 || month > 12 then throw (.range "month")
  let xs ← literal xs '-'
  let (day, xs) ← readDigits xs 2 "02"
  let xs ← literal xs 'T'
  let (first, xs) ← readDigits xs 1 "15"
  let (hour, xs) := (digits? 1 xs first).getD (first, xs)
  if hour ≥ 24 then throw (.range "hour")
  let xs ← literal xs ':'
  let (minute, xs) ← readDigits xs 2 "04"
  if minute ≥ 60 then throw (.range "minute")
  let xs ← literal xs ':'
  let (second, xs) ← readDigits xs 2 "05"
  if second ≥ 60 then throw (.range "second")
  let tail ← zoneTail (fractionTail xs)
  if !tail.isEmpty then throw (.extra tail)
  -- Go validates the calendar date only after consuming the entire layout.
  if day == 0 || day > daysIn year month then throw (.range "day")
  return ()

private def timeError? (spelling : String) : Option String :=
  let bytes := spelling.toUTF8.data.toList
  match checkTime bytes with
  | .ok () => none
  | .error e => some (e.render bytes)

-- A destination only has meaning at the root or directly inside the root
-- object. Unknown fields (including their subtrees) affect syntax only.
private inductive Dest where
  | event | ignored | elapsed | time
  | text (field goType : String)

-- These are the only non-ASCII simple folds reaching ASCII field names.
private def foldFieldChar (c : Char) : Char :=
  if c == 'ſ' then 's' else if c == 'K' then 'k'
  else if 'A' ≤ c && c ≤ 'Z' then c.toLower else c

private def fieldDest (key : String) : Dest :=
  match key.map foldFieldChar with
  | "action" => .text "Action" "parse.Action"
  | "output" => .text "Output" "string"
  | "package" => .text "Package" "string"
  | "test" => .text "Test" "string"
  | "failedbuild" => .text "FailedBuild" "string"
  | "importpath" => .text "ImportPath" "string"
  | "time" => .time
  | "elapsed" => .elapsed
  | _ => .ignored

private inductive Finding where
  | clean
  | saved (msg : String)
  | fatal (msg : String)

private def wrongField (kind field ty : String) : Finding :=
  .saved ("json: cannot unmarshal " ++ kind ++ " into Go struct field Event." ++ field ++ " of type " ++ ty)

-- Ordinary type errors are saved (first one wins). A custom unmarshaler
-- failure aborts decoding, superseding any saved ordinary type error.
private def observe (old : Finding) (dst : Dest) (t : Token) (kind spelling : String) : Finding :=
  match old, t, dst with
  | .fatal _, _, _ | _, .null, _ | _, _, .ignored => old
  | _, .str _, .time => match timeError? spelling with
    | some msg => .fatal msg
    | none => old
  | _, _, .time => .fatal "Time.UnmarshalJSON: input is not a JSON string"
  | .saved _, _, _ => old
  | .clean, .obj, .event | .clean, .str _, .text .. => .clean
  | .clean, _, .event => .saved ("json: cannot unmarshal " ++ kind ++ " into Go value of type parse.Event")
  | .clean, _, .text name ty => wrongField kind name ty
  | .clean, .num n, .elapsed =>
    if n.toFloat?.isSome then .clean else wrongField ("number " ++ spelling) "Elapsed" "float64"
  | .clean, _, .elapsed => wrongField kind "Elapsed" "float64"

private def kind? : Token → Option String
  | .obj => some "object"
  | .arr => some "array"
  | .boolean => some "bool"
  | .str _ => some "string"
  | .num _ => some "number"
  | .null => some "null"
  | _ => none

-- JsonLex provides decoded strings and decimals, but two Go diagnostics
-- depend on spelling. Track a cursor alongside the token fold; retain text
-- only for a Time string or an Elapsed number, never a second token tree.
private def rawQuoted (keep : Bool) (cs : List Char) (acc : String) : String × List Char :=
  match cs with
  | [] => (acc, [])
  | '"' :: rest => (acc, rest)
  | '\\' :: c :: rest =>
    rawQuoted keep rest (if keep then (acc.push '\\').push c else acc)
  | c :: rest => rawQuoted keep rest (if keep then acc.push c else acc)

private def numChar (c : Char) : Bool :=
  c.isDigit || c == 'e' || c == 'E' || c == '+' || c == '-' || c == '.'

private def sourceStep (keep : Bool) (t : Token) (cs : List Char) : String × List Char :=
  let xs := cs.dropWhile fun c => c == ' ' || c == '\t' || c == '\r' || c == '\n'
  match t, xs with
  | .str _, '"' :: more => rawQuoted keep more ""
  | .num _, more =>
    (if keep then String.ofList (more.takeWhile numChar) else "", more.dropWhile numChar)
  | .boolean, 'f' :: more => ("", more.drop 4)
  | .boolean, more | .null, more => ("", more.drop 4)
  | _, more => ("", more.drop 1)

-- Each pending instruction consumes a token. A container leaves a rest
-- instruction for its parent; an empty pending stack denotes exactly one
-- complete top-level JSON value.
private inductive Expect where
  | value (dst : Dest)
  | key (isEvent canEnd : Bool)
  | colon (dst : Dest)
  | firstElement
  | objRest (isEvent : Bool)
  | arrRest

private structure Scan where
  source : List Char
  pending : List Expect := [.value .event]
  depth : Nat := 0
  finding : Finding := .clean

private def enter (s : Scan) (q : Expect) (qs : List Expect) : Option Scan :=
  if s.depth ≥ 10000 then none
  else some { s with pending := q :: qs, depth := s.depth + 1 }

private def leave (s : Scan) (qs : List Expect) : Option Scan :=
  some { s with pending := qs, depth := s.depth - 1 }

private def valueStep (s : Scan) (qs : List Expect) (dst : Dest) (t : Token) (raw : String) :
    Option Scan := do
  let kind ← kind? t
  let s := { s with finding := observe s.finding dst t kind raw }
  match t with
  | .obj => enter s (.key (match dst with | .event => true | _ => false) true) qs
  | .arr => enter s .firstElement qs
  | _ => some { s with pending := qs }

private def step (s : Scan) (t : Token) : Option Scan := do
  let q :: qs := s.pending | none
  let capture := match q, t with
    | .value .time, .str _ | .value .elapsed, .num _ => true
    | _, _ => false
  let (raw, source) := sourceStep capture t s.source
  let s := { s with source }
  match q, t with
  | .value dst, _ => valueStep s qs dst t raw
  | .key isEvent _, .str key =>
    let dst := if isEvent then fieldDest key else .ignored
    some { s with pending := .colon dst :: .objRest isEvent :: qs }
  | .key _ true, .endObj => leave s qs
  | .colon dst, .colon => some { s with pending := .value dst :: qs }
  | .firstElement, .endArr => leave s qs
  | .firstElement, _ => valueStep s (.arrRest :: qs) .ignored t raw
  | .objRest isEvent, .comma => some { s with pending := .key isEvent false :: qs }
  | .objRest _, .endObj => leave s qs
  | .arrRest, .comma => some { s with pending := .value .ignored :: .arrRest :: qs }
  | .arrRest, .endArr => leave s qs
  | _, _ => none

private def syntaxMessage := "no parsable events: Make sure to run go test with -json flag"

/-- Diagnostic for a single rejected event line after an event has decoded.
No framing, stream state, or trailing newline; a decodable line has no diagnostic. -/
def message (line : String) : String :=
  match foldTokens? line { source := line.toList : Scan } step with
  | some { pending := [], finding := .saved msg, .. }
  | some { pending := [], finding := .fatal msg, .. } => msg
  | some { pending := [], finding := .clean, .. } => ""
  | _ => syntaxMessage

end Tparse.Diagnostic
