import Jq.Types
namespace Jq.Json
open Jq.Types

-- Preserve the decimal coefficient's trailing zeros and its quantum.
private def decimal (neg : Bool) (ds : List Char) (q : Int) : String :=
  let coeff := ds.dropWhile (· == '0')
  let digits := if coeff.isEmpty then ['0'] else coeff
  let n := digits.length
  let exp := q + Int.ofNat n - 1
  let sign := if neg then "-" else ""
  if q > 0 || exp < -6 then
    let tail := if n > 1 then "." ++ String.ofList digits.tail else ""
    sign ++ String.ofList (digits.take 1) ++ tail ++ "E" ++
      (if exp >= 0 then "+" else "") ++ toString exp
  else if q == 0 then sign ++ String.ofList digits
  else if exp < 0 then
    sign ++ "0." ++ String.ofList (List.replicate (-exp-1).toNat '0' ++ digits)
  else
    let k := (exp+1).toNat
    sign ++ String.ofList (digits.take k) ++ "." ++ String.ofList (digits.drop k)

private def unsign : List Char → Bool × List Char
  | '-' :: xs => (true, xs)
  | '+' :: xs => (false, xs)
  | xs => (false, xs)

private def exponent? : List Char → Option Int
  | [] => some 0
  | c :: cs => do
    guard (c == 'e' || c == 'E')
    let (neg, ds) := unsign cs
    guard (!ds.isEmpty && ds.all Char.isDigit)
    let e := ds.foldl (fun n d => min 1000000000 (n*10 + (d.toNat - 48))) 0
    return if neg then -(Int.ofNat e) else Int.ofNat e

private def number? (s : String) : Option String := do
  let (neg, cs) := unsign s.toList
  let word := (String.ofList cs).toLower
  if word == "inf" || word == "infinity" then
    return if neg then "-Infinity" else "Infinity"
  if word == "nan" || word == "snan" then return "NaN"
  let a := cs.takeWhile Char.isDigit
  let (b, tail) := match cs.drop a.length with
    | '.' :: rest =>
      let frac := rest.takeWhile Char.isDigit
      (frac, rest.drop frac.length)
    | rest => ([], rest)
  guard (!a.isEmpty || !b.isEmpty)
  let e ← exponent? tail
  return decimal neg (a ++ b) (e - Int.ofNat b.length)

def normalize (s : String) : String := (number? s).getD s

private def hexChar (x : Nat) : Char :=
  Char.ofNat (if x < 10 then 48 + x else 87 + x)

private def uescape (n : Nat) : String :=
  String.ofList ['\\','u',hexChar (n/4096),hexChar (n/256%16),
    hexChar (n/16%16),hexChar (n%16)]

private def escapedChar (ascii : Bool) (out : String) (c : Char) : String :=
  match c with
  | '"' => out ++ "\\\""
  | '\\' => out ++ "\\\\"
  | '\n' => out ++ "\\n"
  | '\r' => out ++ "\\r"
  | '\t' => out ++ "\\t"
  | _ =>
    let n := c.toNat
    if n == 8 then out ++ "\\b"
    else if n == 12 then out ++ "\\f"
    else if n < 32 || n == 127 || (ascii && n > 127) then
      if n <= 65535 then out ++ uescape n
      else out ++ uescape (0xd800 + (n - 65536)/1024) ++
        uescape (0xdc00 + (n - 65536)%1024)
    else out.push c

private def quote (ascii : Bool) (s : String) : String :=
  (s.foldl (escapedChar ascii) "\"").push '"'

private def palette (opt : PrintOpts) : List String :=
  let defaults := ["0;90","0;39","0;39","0;39","0;32","1;39","1;39","1;34"]
  let codes := if opt.colors == "" then [] else opt.colors.splitOn ":"
  defaults.zipIdx.map fun (fallback, i) =>
    let x := codes[i]?.getD ""
    if i >= codes.length || !x.toList.all (fun c => c.isDigit || c == ';') then fallback else x

private def paint (colors : List String) (i : Nat) (s : String) : String :=
  match colors[i]? with
  | none => s
  | some code => "\x1b[" ++ code ++ "m" ++ s ++ "\x1b[0m"

private def displayNumber (s : String) : String :=
  if s == "NaN" then "null"
  else if s == "Infinity" then "1.7976931348623157e+308"
  else if s == "-Infinity" then "-1.7976931348623157e+308"
  else s

private def pretty (o : PrintOpts) (colors : List String) :
    Nat → String → J → String
  | 0, _, _ => "<skipped: too deep>"
  | depth+1, pad, v =>
    let color := paint colors
    let next := if o.compact then "" else pad ++ o.indent
    let inner := pretty o colors depth next
    let group := fun (i : Nat) (l r : String) (xs : List String) =>
      if xs.isEmpty then color i (l ++ r)
      else color i l ++ next ++ String.intercalate (color i "," ++ next) xs ++ pad ++ color i r
    match v with
    | .null => color 0 "null"
    | .bool false => color 1 "false"
    | .bool true => color 2 "true"
    | .num s => color 3 (displayNumber s)
    | .str s => color 4 (quote o.ascii s)
    | .arr xs => group 5 "[" "]" (xs.map inner)
    | .obj xs =>
      let entries := if o.sortKeys then xs.mergeSort (fun x y => x.1 <= y.1) else xs
      let sep := color 6 ":" ++ (if o.compact then "" else " ")
      group 6 "{" "}" (entries.map fun (k,x) => color 7 (quote o.ascii k) ++ sep ++ inner x)

def render (opt : PrintOpts) (value : J) : String :=
  pretty opt (if opt.color then palette opt else []) 257 (if opt.compact then "" else "\n") value

def dump (value : J) : String := render { compact := true } value

private def leaf (revPath : List J) (v : J) : J := .arr [.arr revPath.reverse, v]

private def finish (revPath : List J) : J := .arr [.arr revPath.reverse]

-- Each nonempty container ends with the path of its last child.
private def walk (path : List J) (v : J) : List J :=
  match v with
  | .arr (x :: xs) =>
    walk (jnat 0 :: path) x ++
      (xs.attach.zipIdx 1).flatMap (fun p => walk (jnat p.2 :: path) p.1.val) ++
      [finish (jnat xs.length :: path)]
  | .obj ((k,x) :: xs) =>
    walk (.str k :: path) x ++
      xs.attach.flatMap (fun p => walk (.str p.val.1 :: path) p.val.2) ++
      [finish (.str ((xs.getLast?.map Prod.fst).getD k) :: path)]
  | _ => [leaf path v]
termination_by sizeOf v
decreasing_by
  all_goals simp_wf
  · omega
  · have h := List.sizeOf_lt_of_mem p.1.property
    omega
  · omega
  · have h := List.sizeOf_lt_of_mem p.property
    have h' : sizeOf p.val = 1 + sizeOf p.val.1 + sizeOf p.val.2 := by
      cases p.val; rfl
    omega

def streamOf (value : J) : List J := walk [] value

private def hexDigit? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48)
  else if c >= 'a' && c <= 'f' then some (c.toNat - 87)
  else if c >= 'A' && c <= 'F' then some (c.toNat - 55)
  else none

private def hex4? (a b c d : Char) : Option Nat := do
  let a ← hexDigit? a
  let b ← hexDigit? b
  let c ← hexDigit? c
  let d ← hexDigit? d
  return ((a * 16 + b) * 16 + c) * 16 + d

private def unicodeEscape : List Char → Except String (Char × List Char)
  | a::b::c::d::more => do
    let some n := hex4? a b c d | throw "Invalid characters in \\uXXXX escape"
    if n >= 0xd800 && n <= 0xdbff then
      let err := "Invalid \\uXXXX\\uXXXX surrogate pair escape"
      let '\\'::'u'::p::q::r::s::rest := more | throw err
      let some lo := hex4? p q r s | throw err
      if lo < 0xdc00 || lo > 0xdfff then throw err
      return (Char.ofNat (0x10000 + (n - 0xd800) * 1024 + (lo - 0xdc00)), rest)
    else if n >= 0xdc00 && n <= 0xdfff then return ('�',more)
    else return (Char.ofNat n, more)
  | _ => .error "Invalid \\uXXXX escape"

private def shortEscape : Char → Option Char
  | '"' => some '"'
  | '/' => some '/'
  | '\\' => some '\\'
  | 'b' => some (Char.ofNat 8)
  | 'f' => some (Char.ofNat 12)
  | 'n' => some '\n'
  | 'r' => some '\r'
  | 't' => some '\t'
  | _ => none

-- Decode when the closing quote is scanned: diagnostics point at that quote.
private def decode : Nat → List Char → String → Except String String
  | _, [], acc => .ok acc
  | 0, _, _ => .error "Invalid escape"
  | fuel+1, '\\' :: 'u' :: cs, acc =>
    match unicodeEscape cs with
    | .error m => .error m
    | .ok (c,rest) => decode fuel rest (acc.push c)
  | fuel+1, '\\' :: c :: cs, acc =>
    match shortEscape c with
    | some ch => decode fuel cs (acc.push ch)
    | none => .error "Invalid escape"
  | fuel+1, c :: cs, acc =>
    if c.toNat < 32 then
      .error "Invalid string: control characters from U+0000 through U+001F must be escaped"
    else decode fuel cs (acc.push c)

private def literal (cs : List Char) : Except String J :=
  let s := String.ofList cs
  if s == "true" then .ok (.bool true)
  else if s == "false" then .ok (.bool false)
  else if s == "null" then .ok .null
  else match number? s with
    | some n => .ok (.num n)
    | none => match cs with
      | 't'::_ | 'f'::_ | 'n'::'u'::_ => .error "Invalid literal"
      | _ => .error "Invalid numeric literal"

private structure Config where
  file : String
  stream : Bool
  errors : Bool
  seqMode : Bool

private inductive Mode where
  | plain | quoted | slash | waiting | stopped | discard

-- index counts completed items. During a descent the parent retains the
-- incoming key/index, so the stack itself also represents the stream path.
private structure Frame where
  object : Bool
  index : Nat := 0
  key : Option String := none
  elems : List J := []
  entries : List (String × J) := []

private def Frame.part (f : Frame) : J :=
  if f.object then (f.key.map J.str).getD .null else jnat f.index

private structure Parser where
  mode : Mode := .plain
  token : List Char := []
  stack : List Frame := []
  depth : Nat := 0
  pending : Option J := none
  sent : Bool := false
  line : Nat := 1
  column : Nat := 0
  output : List Input := []

private def Parser.path (p : Parser) := p.stack.map Frame.part

private def emit (cfg : Config) (p : Parser) (v : J) : Parser :=
  let line := if p.column == 0 && p.line > 1 then p.line - 1 else p.line
  let i : Input := { val := v, file := cfg.file, line }
  { p with output := i :: p.output }

private def putValue (cfg : Config) (p : Parser) (v : J) (sent := false) :
    Except String Parser :=
  if p.pending.isSome then .error "Expected separator between values"
  else if p.stack.isEmpty then
    .ok (if sent then p else emit cfg p (if cfg.stream then leaf [] v else v))
  else .ok { p with pending := some v, sent }

private def endAtom (cfg : Config) (p : Parser) : Except String Parser := do
  if p.token.isEmpty then return p
  let v ← literal p.token.reverse
  putValue cfg { p with token := [] } v

private def pushFrame (cfg : Config) (p : Parser) (object : Bool) : Except String Parser :=
  if p.pending.isSome then .error (if cfg.stream then "Expected a separator between values" else "Expected separator between values")
  else if p.depth >= 256 then .error "Exceeds depth limit for parsing"
  else .ok { p with stack := { object } :: p.stack, depth := p.depth + 1 }

private def colon (p : Parser) : Except String Parser := do
  let some v := p.pending | throw "Expected string key before ':'"
  let f :: fs := p.stack | throw "':' not as part of an object"
  if !f.object || f.key.isSome then throw "':' not as part of an object"
  let .str k := v | throw "Object keys must be strings"
  return { p with stack := { f with key := some k } :: fs, pending := none, sent := false }

-- Streaming frames track only positions; sent suppresses a second leaf
-- when the child was a container already emitted at its closing token.
private def addItem (cfg : Config) (p : Parser) (f : Frame) (v : J) :
    Except String (Parser × Frame) := do
  if f.object && f.key.isNone then throw "Objects must consist of key:value pairs"
  let out := if cfg.stream && !p.sent then emit cfg p (leaf p.path v) else p
  let next := { f with index := f.index + 1, key := none }
  let updated := if cfg.stream then next
    else match f.key with
      | none => { next with elems := v :: f.elems }
      | some k => { next with entries := (k,v) :: f.entries }
  return ({ out with pending := none, sent := false }, updated)

private def comma (cfg : Config) (p : Parser) : Except String Parser := do
  let some v := p.pending | throw "Expected value before ','"
  let f :: fs := p.stack | throw "',' not as part of an object or array"
  let (p', f') ← addItem cfg p f v
  return { p' with stack := f' :: fs }

-- jq retains the position of the first occurrence of a key, but the last value.
private def collectFields (rev : List (String × J)) : List (String × J) :=
  let (order, table) := rev.reverse.foldl (fun (acc : List String × Std.HashMap String J) kv =>
    let keys := if acc.2.contains kv.1 then acc.1 else kv.1 :: acc.1
    (keys, acc.2.insert kv.1 kv.2)) ([], {})
  order.foldl (fun xs k => (k, table.getD k .null) :: xs) []

private def popFrame (cfg : Config) (p : Parser) (object : Bool) : Except String Parser := do
  let unmatched := if object then "Unmatched '}'" else "Unmatched ']'"
  let f :: fs := p.stack | throw unmatched
  if cfg.stream && object && p.pending.isNone then
    if f.key.isSome then throw "Missing value in key:value pair"
    if f.index != 0 then throw "Expected another key:value pair"
  if object != f.object then
    if cfg.stream then throw (unmatched ++ if object then " in the middle of an array" else " in the middle of an object")
    if object && p.pending.isSome then throw "Objects must consist of key:value pairs"
    throw unmatched
  let (next, done) ← match p.pending with
    | some v => addItem cfg p f v
    | none => do
      if f.key.isSome then throw unmatched
      if f.index != 0 then
        throw (if object then "Expected another key-value pair" else "Expected another array element")
      pure (p, f)
  let parent := { next with stack := fs, depth := p.depth - 1 }
  let v := if object then J.obj (collectFields done.entries) else J.arr done.elems.reverse
  if cfg.stream then
    let event := if done.index == 0 then leaf parent.path v else finish p.path
    putValue cfg (emit cfg parent event) v true
  else putValue cfg parent v

private def structural (cfg : Config) (p : Parser) : Char → Except String Parser
  | '[' => pushFrame cfg p false
  | '{' => pushFrame cfg p true
  | ']' => popFrame cfg p false
  | '}' => popFrame cfg p true
  | ',' => comma cfg p
  | ':' => colon p
  | '"' => .ok { p with mode := .quoted }
  | _ => .ok p

private def separator : Char → Bool
  | '[' | ']' | '{' | '}' | ':' | ',' | '"' | ' ' | '\n' | '\r' | '\t' => true
  | _ => false

private def scan (cfg : Config) (p : Parser) (c : Char) : Except String Parser :=
  match p.mode with
  | .quoted =>
    if c == '"' then do
      let s ← decode p.token.length p.token.reverse ""
      putValue cfg { p with mode := .plain, token := [] } (.str s)
    else
      let m := if c == '\\' then Mode.slash else Mode.quoted
      .ok { p with mode := m, token := c :: p.token }
  | .slash => .ok { p with mode := .quoted, token := c :: p.token }
  | .plain =>
    if separator c then do
      let ready ← endAtom cfg p
      structural cfg ready c
    else .ok { p with token := c :: p.token }
  | _ => .ok p

private def failure (cfg : Config) (p : Parser) (msg : String) (resync : Bool := false) : Parser :=
  let suffix := if resync then " (need RS to resync)" else ""
  let err := msg ++ " at line " ++ toString p.line ++ ", column " ++ toString p.column ++ suffix
  let i : Input :=
    if cfg.errors then { file := cfg.file, line := p.line, val := .arr [.str err, .arr p.path.reverse] }
    else { file := cfg.file, line := p.line, err }
  let mode := if resync then Mode.waiting
    else if cfg.errors && !cfg.seqMode && p.column != 0 then Mode.discard
    else if cfg.errors || cfg.seqMode then Mode.plain else Mode.stopped
  { line := p.line, column := p.column, mode, output := i :: p.output }

private def truncatedNumber := "Potentially truncated top-level numeric value"

private def recordSeparator (cfg : Config) (p : Parser) : Parser :=
  if !p.stack.isEmpty then failure cfg p "Truncated value"
  else match p.mode with
    | .waiting => { p with mode := .plain }
    | .plain =>
      if p.token.isEmpty then p
      else match literal p.token.reverse with
        | .ok (.num _) => failure cfg p truncatedNumber
        | .ok v => emit cfg { p with token := [] } (if cfg.stream then leaf [] v else v)
        | .error _ => failure cfg p "Truncated value"
    | _ => failure cfg p "Truncated value"

private def step (cfg : Config) (old : Parser) (c : Char) : Parser :=
  match old.mode with
  | .stopped => old
  | .discard => if c == '\n' then {old with mode := .plain} else old
  | _ =>
    let p := if c == '\n' then { old with line := old.line + 1, column := 0 }
             else { old with column := old.column + c.utf8Size }
    if cfg.seqMode && c.toNat == 30 then recordSeparator cfg p
    else match scan cfg p c with
      | .ok next => next
      | .error msg => failure cfg p msg cfg.seqMode

private def eof (cfg : Config) (p : Parser) : Parser :=
  match p.mode with
  | .discard | .waiting | .stopped => p
  | .quoted | .slash => failure cfg p "Unfinished string at EOF"
  | .plain =>
    match endAtom cfg p with
    | .error msg => failure cfg p (msg ++ " at EOF")
    | .ok next =>
      if !next.stack.isEmpty then failure cfg next "Unfinished JSON term at EOF"
      else if cfg.seqMode && !p.token.isEmpty then
        match literal p.token.reverse with
        | .ok (.num _) => failure cfg p (truncatedNumber ++ " at EOF")
        | _ => next
      else next

-- Incremental counterpart to parseInputs for line-fed stdin. Drain the
-- completed event queue before reading another chunk. Preserve the parser
-- stack for containers and tokens which span lines.
structure Feed where
  state : Parser := {}
  first : Bool := true

def feed (prior : Feed) (text : String) (atEnd stream errors : Bool) : Feed × List Input :=
  let cfg : Config := ⟨"<stdin>",stream || errors,errors,false⟩
  let chunk := if prior.first && text.startsWith "\uFEFF" then (text.drop 1).toString else text
  let p := chunk.foldl (step cfg) prior.state
  let q := if atEnd then eof cfg p else p
  (⟨{q with output := []},false⟩,q.output.reverse)

-- Track UTF-8 byte columns independently from input line numbers.
def parseInputs (text file : String) (stream streamErrors seqMode : Bool) : List Input :=
  let cfg : Config := ⟨file, stream || streamErrors, streamErrors, seqMode⟩
  let init : Parser := { mode := if seqMode then .waiting else .plain }
  let text := if text.startsWith "\uFEFF" then (text.drop 1).toString else text
  (eof cfg (text.foldl (step cfg) init)).output.reverse

def fromJson (text : String) : Except String J :=
  let fail := fun msg => Except.error (msg ++ " (while parsing '" ++ text ++ "')")
  match parseInputs text "<stdin>" false false false with
  | [] => fail "Expected JSON value"
  | first :: rest =>
    if !first.err.isEmpty then fail first.err
    else match rest with
      | [] => .ok first.val
      | next :: _ =>
        if !next.err.isEmpty then fail next.err else fail "Unexpected extra JSON values"


end Jq.Json
