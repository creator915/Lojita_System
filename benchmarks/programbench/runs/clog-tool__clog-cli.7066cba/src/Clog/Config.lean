import Clog.Types
namespace Clog.Config

open Clog.Types

-- The lexer and parser share a cursor so that a #, =, comma, or bracket
-- inside a quoted title/alias is never mistaken for config syntax.
private structure Cursor where
  rest : List Char
  line : Nat := 1
  col : Nat := 1

private abbrev P := StateT Cursor (Except String)

private def bad {α : Type} (why : String) : P α := do
  let s ← get
  throw s!"{s.line}:{s.col}: {why}"

private def peek : P (Option Char) := do return (← get).rest.head?

private def pop : P Char := do
  let s ← get
  match s.rest with
  | [] => bad "unexpected end of input"
  | c :: cs =>
    set ({ rest := cs
           line := if c == '\n' then s.line + 1 else s.line
           col := if c == '\n' then 1 else s.col + 1 } : Cursor)
    return c

private def eat (c : Char) : P Bool := do
  if (← peek) == some c then
    discard pop
    return true
  return false

private def need (c : Char) : P Unit := do
  unless (← eat c) do bad s!"expected '{c}'"

-- Used only for predicates that exclude newlines.
private def scan (p : Char → Bool) : P String := do
  let s ← get
  let (xs, rest) := s.rest.span p
  set { s with rest := rest, col := s.col + xs.length }
  return String.ofList xs

private def horizontal (c : Char) := c == ' ' || c == '\t'
private def spaces : P Unit := discard (scan horizontal)
private def comment : P Unit := do
  if ← eat '#' then
    discard <| scan fun c => c == '\t' || c.toNat ≥ 32

private def layout : Nat → P Unit
  | 0 => bad "expected a value or table"
  | n+1 => do
    spaces
    comment
    if ← eat '\n' then layout n

private def lineEnd : P Unit := do
  spaces
  comment
  unless (← eat '\n') || (← peek).isNone do bad "expected end of line"

private def hexDigit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

private def hexEscape : Nat → Nat → P Char
  | 0, a =>
    if a ≤ 0x10FFFF && !(0xD800 ≤ a && a ≤ 0xDFFF) then pure (Char.ofNat a)
    else bad "invalid Unicode scalar"
  | n+1, a => do
    let some d := hexDigit (← pop) | bad "expected a hexadecimal digit"
    hexEscape n (a * 16 + d)

private def escaped : P Char := do
  match ← pop with
  | 'b' => return Char.ofNat 8
  | 't' => return '\t'
  | 'n' => return '\n'
  | 'f' => return Char.ofNat 12
  | 'r' => return '\r'
  | '"' => return '"'
  | '\\' => return '\\'
  | 'u' => hexEscape 4 0
  | 'U' => hexEscape 8 0
  | _ => bad "invalid escape in string"

private def continuationSpace : Nat → P Unit
  | 0 => bad "unfinished multiline string"
  | n+1 => do
    spaces
    if ← eat '\n' then continuationSpace n

private def stringBody (q : Char) (multi : Bool) : Nat → String → P String
  | 0, _ => bad "unterminated string"
  | n+1, buf => do
    let c ← pop
    if c == q then
      if !multi then return buf
      if ← eat q then
        if ← eat q then
          if ← eat q then
            if ← eat q then return (buf.push q).push q
            return buf.push q
          return buf
        return ← stringBody q multi n ((buf.push q).push q)
      return ← stringBody q multi n (buf.push q)
    if c == '\\' && q == '"' then
      if multi then
        match ← peek with
        | some w =>
          if horizontal w || w == '\n' then
            spaces
            need '\n'
            continuationSpace (n+1)
            return ← stringBody q multi n buf
        | none => bad "unterminated escape"
      return ← stringBody q multi n (buf.push (← escaped))
    if (c.toNat < 32 && c != '\t' && !(multi && c == '\n')) || c.toNat == 127 then
      bad "control character in string"
    stringBody q multi n (buf.push c)

private def quoted (limit : Nat) (allowMulti : Bool) : P String := do
  let q ← pop
  if allowMulti then
    match (← get).rest with
    | a :: b :: _ =>
      if a == q && b == q then
        discard pop
        discard pop
        discard <| eat '\n'
        return ← stringBody q true limit ""
    | _ => pure ()
  stringBody q false limit ""

private abbrev Key := List String

private def keyChar (c : Char) :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c.isDigit || c == '_' || c == '-'

private def keyPath : Nat → Key → P Key
  | 0, _ => bad "expected a key"
  | n+1, rev => do
    spaces
    let k ← match ← peek with
      | some '"' | some '\'' => quoted (n+1) false
      | _ => do
        let s ← scan keyChar
        if s.isEmpty then bad "expected a key" else pure s
    spaces
    if ← eat '.' then keyPath n (k :: rev)
    else return (k :: rev).reverse

private inductive Val where
  | str (s : String)
  | flag (b : Bool)
  | array (xs : List Val)
  | dict (fields : List (Key × Val))
  | other

-- Integers, floats and dates aren't settings, but occur legally in unrelated
-- tables. An unquoted arbitrary word, on the other hand, is not a TOML string.
private def digitRun (ok : Char → Bool) : List Char → Bool
  | [] => false
  | c :: cs => ok c && tail cs
where
  tail : List Char → Bool
    | [] => true
    | '_' :: d :: ds => ok d && tail ds
    | d :: ds => ok d && tail ds

private def stripSign : List Char → List Char
  | '+' :: cs | '-' :: cs => cs
  | cs => cs

private def decimalPart (c : Char) := c.isDigit || c == '_'

private def exponentOk : List Char → Bool
  | [] => true
  | 'e' :: xs | 'E' :: xs => digitRun Char.isDigit (stripSign xs)
  | _ => false

-- Validate TOML integers without constructing an arbitrarily large Nat.
private def maxInt : Nat := 9223372036854775807

private def intRunOk (radix limit : Nat) (cs : List Char) := go 0 true cs
where
  go (acc : Nat) (needDigit : Bool) : List Char → Bool
    | [] => !needDigit
    | '_' :: xs => !needDigit && go acc true xs
    | c :: xs =>
      match hexDigit c with
      | none => false
      | some d =>
        let next := acc * radix + d
        d < radix && next ≤ limit && go next false xs

private def numberOk (s : String) : Bool :=
  let raw := s.toList
  match raw with
  | '0' :: 'x' :: xs => intRunOk 16 maxInt xs
  | '0' :: 'o' :: xs => intRunOk 8 maxInt xs
  | '0' :: 'b' :: xs => intRunOk 2 maxInt xs
  | _ =>
    let cs := stripSign raw
    let (whole, rest) := cs.span decimalPart
    cs == "nan".toList || cs == "inf".toList ||
      ((whole.head? != some '0' || whole.length == 1) &&
        match rest with
        | [] => intRunOk 10 (if raw.head? == some '-' then maxInt + 1 else maxInt) whole
        | '.' :: xs =>
          let (frac, e) := xs.span decimalPart
          digitRun Char.isDigit whole && digitRun Char.isDigit frac && exponentOk e
        | es => digitRun Char.isDigit whole && exponentOk es)

-- These literals are recognized by lexical shape, not interpreted as
-- calendar values. For instance 88:88:88 is a time token in a clog file.
private def timeOk (allowZone : Bool) : List Char → Bool
  | h :: i :: ':' :: m :: n :: ':' :: s :: t :: tail =>
    [h,i,m,n,s,t].all Char.isDigit &&
      (match tail with
       | '.' :: cs => let (frac, z) := cs.span Char.isDigit; !frac.isEmpty && zoneOk z
       | z => zoneOk z)
  | _ => false
where
  zoneOk : List Char → Bool
    | [] => true
    | ['Z'] | ['z'] => allowZone
    | [p,h,i,':',m,n] =>
      allowZone && (p == '+' || p == '-') && [h,i,m,n].all Char.isDigit
    | _ => false

private def dateOk : List Char → Bool
  | y₁ :: y₂ :: y₃ :: y₄ :: '-' :: m :: n :: '-' :: d :: e :: tail =>
    [y₁,y₂,y₃,y₄,m,n,d,e].all Char.isDigit &&
      (match tail with
       | [] => true
       | 'T' :: cs | 't' :: cs | ' ' :: cs => timeOk true cs
       | _ => false)
  | _ => false

private def bare : P Val := do
  let part := fun c => !horizontal c && !(['\n', '\r', '#', ',', ']', '}'].contains c)
  let s ← scan part
  if s == "true" then return .flag true
  if s == "false" then return .flag false
  if numberOk s then return .other
  if dateOk s.toList then
    match (← get).rest with
    | ' ' :: c :: _ =>
      if s.length == 10 && c.isDigit then
        discard pop
        unless timeOk true (← scan part).toList do bad "invalid time after date"
    | _ => pure ()
    return .other
  if timeOk false s.toList then return .other
  bad "expected a TOML value"

private def items {α : Type} (elem : P α) (skip : P Unit) (close : Char) (trailing : Bool) :
    Nat → List α → P (List α)
  | 0, _ => bad s!"expected '{close}'"
  | n+1, rev => do
    skip
    if ← eat close then
      if !trailing && !rev.isEmpty then bad "unexpected trailing comma" else return rev.reverse
    let x ← elem
    skip
    if ← eat close then return (x :: rev).reverse
    need ','
    items elem skip close trailing n (x :: rev)

-- Repeated assignments are handed to the schema decoder. Assigning a
-- value and also extending it as a table is always a structural error.
private def fieldClashes (a b : Key) : Bool :=
  a != b && (a.isPrefixOf b || b.isPrefixOf a)

private def value : Nat → P Val
  | 0 => bad "expected a value"
  | n+1 => do
    spaces
    match ← peek with
    | some '"' | some '\'' => return .str (← quoted (n+1) true)
    | some '[' =>
      discard pop
      return .array (← items (value n) (layout (n+1)) ']' true (n+1) [])
    | some '{' =>
      discard pop
      let field := do
        let path ← keyPath (n+1) []
        need '='
        return (path, ← value n)
      let fields ← items field spaces '}' false (n+1) []
      let mut seen := []
      for (k, _) in fields do
        if seen.any (fieldClashes k) then bad "key/table collision in inline table"
        seen := k :: seen
      return .dict fields
    | _ => bare

private def preview (v : Val) : String :=
  match v with
  | .str s => s
  | .flag b => toString b
  | .array xs => reprStr (xs.map fun | .str s => s | _ => "non-string")
  | .dict xs => reprStr (xs.map Prod.fst)
  | .other => "scalar"

private def probeOne (t : String) : String :=
  match ((do let v ← value (t.length+1); lineEnd; return preview v) : P String).run ⟨t.toList, 1, 1⟩ with
  | .ok (x, _) => x
  | .error e => e

def parserProbe : String := reprStr <| ["\"doc,#\\u03b1\"", "[ 'feat', # x\n \"f\\\"ix\", ]",
  "false", "true?", "0001", "1e+2", "1_", "[\"ok\" \"bad\"]", "'unclosed",
  "{ 'a.b' = [true], b = 42 }", "2025-01-23T01:02:03Z"].map probeOne


-- A header may introduce parents implicitly. Those parents can later acquire
-- their own header; a table defined explicitly or via a dotted key cannot.
private inductive Origin where
  | implied | header | dotted

private inductive Node where
  -- Keep every assignment at a leaf. The schema, not TOML path traversal,
  -- decides whether repetitions are ignored, rejected or last-wins.
  | atom (latest : Val) (earlier : List Val)
  | table (origin : Origin) (fields : List (String × Node))
  -- Only the last element of an array of tables can be extended by a header.
  -- Its type (array of tables, not strings) is all the decoder needs.
  | tableArray (lastFields : List (String × Node))

private abbrev Fields := List (String × Node)
private abbrev Edit (α : Type) := Except String α

-- Keep field order, including the order of the headings in [sections].
private def adjust (k : String) (f : Option Node → Edit Node) : Fields → Edit Fields
  | [] => do return [(k, ← f none)]
  | p :: ps => do
    if p.1 == k then return (k, ← f (some p.2)) :: ps
    return p :: (← adjust k f ps)

private def descend (dotted : Bool) (f : Fields → Edit Fields) : Option Node → Edit Node
  | none => return .table (if dotted then .dotted else .implied) (← f [])
  | some (.table origin fs) => do
    if dotted then
      match origin with
      | .header => throw "dotted key reopens a declared table"
      | _ => return .table .dotted (← f fs)
    return .table origin (← f fs)
  | some (.tableArray fs) =>
    if dotted then throw "dotted key redefines an array"
    else return .tableArray (← f fs)
  | some (.atom _ _) => throw "attempt to extend an assigned value"

private inductive Action where
  | assign (v : Val)
  | header
  | arrayHeader

private def finish : Action → Option Node → Edit Node
  | .assign v, none => .ok (.atom v [])
  | .assign v, some (.atom w earlier) => .ok (.atom v (w :: earlier))
  | .header, none => .ok (.table .header [])
  | .header, some (.table .implied fs) => .ok (.table .header fs)
  | .arrayHeader, none | .arrayHeader, some (.tableArray _) => .ok (.tableArray [])
  | _, _ => .error "key or table already defined"

private def insert (act : Action) : Key → Fields → Edit Fields
  | [], _ => .error "missing key"
  | [k], fs => adjust k (finish act) fs
  | k :: ks@(_ :: _), fs =>
    let dotted := match act with | .assign _ => true | _ => false
    adjust k (descend dotted (insert act ks)) fs

private def under (f : Fields → Edit Fields) : Key → Fields → Edit Fields
  | [], fs => f fs
  | k :: ks, fs => adjust k (descend false (under f ks)) fs

private def checked {α : Type} : Edit α → P α
  | .error e => bad e
  | .ok x => pure x

private def document : Nat → Key → Fields → P Fields
  | 0, _, _ => bad "unexpected end of document"
  | n+1, here, fs => do
    layout (n+1)
    if (← peek).isNone then return fs
    if ← eat '[' then
      let many ← eat '['
      let path ← keyPath (n+1) []
      need ']'
      if many then need ']'
      lineEnd
      let act := if many then Action.arrayHeader else Action.header
      return ← document n path (← checked (insert act path fs))
    let path ← keyPath (n+1) []
    need '='
    let v ← value (n+1)
    lineEnd
    document n here (← checked (under (insert (.assign v) path) here fs))

private def parseDoc (toml : String) : Edit Fields := do
  let cs := match (toml.replace "\r\n" "\n").toList with
    | '\uFEFF' :: rest => rest
    | rest => rest
  let (fs, _) ← (document (cs.length + 1) [] []).run { rest := cs }
  return fs

private def singleValue : Node → Edit Val
  | .atom v [] => pure v
  | .atom _ (_ :: _) => throw "repeated setting"
  | _ => throw "expected an assigned value"

-- Inline and header tables expose exactly the same typed fields. Inline
-- tables are kept sealed during parsing, even for settings we don't use.
private def fieldsOf : Node → Edit Fields
  | .table _ fs => pure fs
  | n => do
    let .dict xs ← singleValue n | throw "expected a table"
    xs.foldlM (fun fs (k, v) => insert (.assign v) k fs) []

private def stringField (n : Node) : Edit String := do
  let .str s ← singleValue n | throw "expected a string setting"
  return s

private def choice (n : Node) (choices : List String) : Edit String := do
  let s := (← stringField n).toLower
  if choices.contains s then return s
  throw "unrecognized setting value"

private def setting (cfg : Opts) (p : String × Node) : Edit Opts := do
  let (k, v) := p
  match k with
  | "git-dir" => return { cfg with gitDir := some (← stringField v) }
  | "git-work-tree" => return { cfg with workTree := some (← stringField v) }
  | "repository" => return { cfg with repository := some (← stringField v) }
  | "infile" => return { cfg with infile := some (← stringField v) }
  | "outfile" => return { cfg with outfile := some (← stringField v) }
  | "changelog" => return { cfg with changelog := some (← stringField v) }
  | "link-style" =>
    let s ← choice v ["github", "gitlab", "stash", "cgit"]
    return { cfg with linkStyle := some s }
  | "from-latest-tag" =>
    let .flag b ← singleValue v | throw "expected a boolean flag"
    return { cfg with latestTag := b }
  -- The CLI supplies these two settings (including their defaults), but
  -- overriding them doesn't make a malformed config file well typed.
  | "subtitle" => discard (stringField v); return cfg
  | "output-format" => discard (choice v ["markdown", "json"]); return cfg
  | _ => return cfg

private def aliases : Val → Edit (List String)
  | .array xs => xs.mapM fun
    | .str s => pure s
    | _ => throw "expected a string section alias"
  | _ => throw "expected an array of section aliases"

private def decodeSection (p : String × Node) : Edit (String × List String) := do
  let .atom latest earlier := p.2 | throw "expected section aliases"
  for v in earlier do discard (aliases v)
  return (p.1, ← aliases latest)

private def decode (root : Fields) : Edit Opts := do
  let some n := root.lookup "clog" | throw "missing clog table"
  let cfg ← (← fieldsOf n).foldlM setting {}
  match root.lookup "sections" with
  | none => return cfg
  | some v => return { cfg with sections := ← (← fieldsOf v).mapM decodeSection }

private def merge (cli cfg : Opts) : Opts :=
  { cli with
    gitDir := cli.gitDir <|> cfg.gitDir
    workTree := cli.workTree <|> cfg.workTree
    repository := cli.repository <|> cfg.repository
    infile := cli.infile <|> cfg.infile
    outfile := cli.outfile <|> cfg.outfile
    changelog := cli.changelog <|> cfg.changelog
    linkStyle := cli.linkStyle <|> cfg.linkStyle
    latestTag := cli.latestTag || cfg.latestTag
    sections := if cli.sections.isEmpty then cfg.sections else cli.sections }

/-- Parse and type-check the entire file before applying any CLI overrides.
    Git operations (including the one-path/latest-tag failure) are outside
    this pure configuration merge. -/
def applyConfig (opts : Opts) (toml : String) : Except Response Opts :=
  match parseDoc toml >>= decode with
  | .ok cfg => .ok (merge opts cfg)
  | .error _ => .error {
      code := 1
      stderr := "\x1b[1;31merror:\x1b[0m Failed to parse TOML configuration file\n" }

end Clog.Config
