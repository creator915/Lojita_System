import Rum.Types
namespace Rum.Convert
open Rum.Types

-- Keep object order through parsing, in particular for the global rule lists.
inductive Value where
  | obj (fields : List (String × Value))
  | arr (items : List Value)
  | str (s : String)
  | atom (s : String)
  deriving Inhabited

abbrev Fields := List (String × Value)
abbrev Parse := StateT (List Char) (Except (String × List Char))

def failAt {α : Type} (msg : String) : Parse α := do
  throw (msg, ← getThe (List Char))

def peek : Parse Char := do
  return (← getThe (List Char)).headD '\x00'

def step : Parse Unit := modify List.tail

def accept (c : Char) : Parse Bool := do
  if (← peek) != c then return false
  step
  return true

def skipSpace (comments : Bool) : Parse Unit := do
  modify (·.dropWhile Char.isWhitespace)
  if !comments then return
  for _ in [0:(← getThe (List Char)).length] do
    let xs ← getThe (List Char)
    match xs with
    | '/' :: '/' :: rest => set (rest.dropWhile (· != '\n'))
    | '/' :: '*' :: rest =>
      let mut ys := rest
      for _ in rest do
        if ys.take 2 == ['*', '/'] then break
        ys := ys.tail
      if ys.isEmpty then return ← failAt "EOF while parsing a value"
      set (ys.drop 2)
    | _ => break
    modify (·.dropWhile Char.isWhitespace)

def hexDigits := "0123456789abcdef".toList

def readHex : Parse Nat := do
  let mut n := 0
  for _ in [0:4] do
    let v := hexDigits.idxOf (← peek).toLower
    if v >= 16 then return ← failAt "invalid escape"
    step
    n := 16*n + v
  return n

def readEscape : Parse Char := do
  let c ← peek
  step
  match c with
  | 'b' => return '\x08'
  | 'f' => return '\x0c'
  | 'n' => return '\n'
  | 'r' => return '\r'
  | 't' => return '\t'
  | '"' | '/' | '\\' => return c
  | 'u' =>
    let v ← readHex
    if v >= 0xd800 && v <= 0xdbff then
      unless (← accept '\\') && (← accept 'u') do
        return ← failAt "unexpected end of hex escape"
      let low ← readHex
      if low < 0xdc00 || low > 0xdfff then return ← failAt "invalid escape"
      return Char.ofNat (65536 + (v - 0xd800)*1024 + (low - 0xdc00))
    if v >= 0xdc00 && v <= 0xdfff then return ← failAt "lone leading surrogate in hex escape"
    return Char.ofNat v
  | _ => failAt "invalid escape"

def quoted (q : Char) : Parse String := do
  step
  let mut s := ""
  for _ in (← getThe (List Char)) do
    let c ← peek
    if c == '\x00' then break
    step
    if c == q then
      if q == '\'' && (← accept q) then s := s.push q
      else return s
    else if c == '\\' && q == '"' then s := s.push (← readEscape)
    else if c.toNat < 32 then return ← failAt "control character (\\u0000-\\u001F) found while parsing a string"
    else s := s.push c
  failAt "EOF while parsing a string"

def takeChars (p : Char → Bool) : Parse String := do
  let xs ← getThe (List Char)
  let cs := xs.takeWhile p
  set (xs.drop cs.length)
  return String.ofList cs

def number : Parse String := do
  let mut s := if ← accept '-' then "-" else ""
  unless (← peek).isDigit do return ← failAt "invalid number"
  if ← accept '0' then
    if (← peek).isDigit then return ← failAt "invalid number"
    s := s ++ "0"
  else s := s ++ (← takeChars Char.isDigit)
  if ← accept '.' then
    unless (← peek).isDigit do return ← failAt "invalid number"
    s := s ++ "." ++ (← takeChars Char.isDigit)
  if (← peek).toLower == 'e' then
    step
    s := s ++ "e"
    let sign ← peek
    if sign == '+' || sign == '-' then
      step
      s := s.push sign
    unless (← peek).isDigit do return ← failAt "invalid number"
    s := s ++ (← takeChars Char.isDigit)
  return s

def scalar (s : String) : Value :=
  let lower := s.toLower
  if ["true","false","null"].contains lower then .atom lower
  else if s == "~" || s.isEmpty then .atom "null"
  else match number.run s.toList with
    | .ok (n, []) => .atom n
    | _ => .str s

def keyName (yaml : Bool) : Parse String := do
  let c ← peek
  if c == '"' || (yaml && c == '\'') then return ← quoted c
  if yaml then
    let s := strip (← takeChars fun ch => ![':',',','}'].contains ch)
    if !s.isEmpty then return s
  if c == '\x00' then return ← failAt "EOF while parsing an object"
  failAt "key must be a string"

def flow (yaml comments : Bool) : Nat → Parse Value
  | 0 => failAt "recursion limit exceeded"
  | depth+1 => do
    skipSpace comments
    let c ← peek
    if c == '"' || (yaml && c == '\'') then return .str (← quoted c)
    if c == '[' || c == '{' then
      step
      let obj := c == '{'
      let close := if obj then '}' else ']'
      let mut entries := []
      let mut items := []
      skipSpace comments
      if !(← accept close) then
        for _ in [0:(← getThe (List Char)).length + 1] do
          if obj then
            let k ← keyName yaml
            skipSpace comments
            unless ← accept ':' do return ← failAt "expected `:`"
            let v ← flow yaml comments depth
            entries := (k, v) :: entries
          else
            let v ← flow yaml comments depth
            items := v :: items
          skipSpace comments
          if ← accept close then break
          if (← peek) == '\x00' then
            return ← failAt (if obj then "EOF while parsing an object" else "EOF while parsing a list")
          unless ← accept ',' do
            return ← failAt (if obj then "expected `,` or `}`" else "expected `,` or `]`")
          skipSpace comments
          if (← peek) == close then
            if !(yaml || comments) then return ← failAt "trailing comma"
            step
            break
      return if obj then .obj entries.reverse else .arr items.reverse
    if c == '\x00' then return ← failAt "EOF while parsing a value"
    if yaml then
      let s := strip (← takeChars fun ch => ![',',']','}'].contains ch)
      return scalar s
    if c.isDigit || c == '-' then return .atom (← number)
    let ident := match c with
      | 't' => "true"
      | 'f' => "false"
      | 'n' => "null"
      | _ => ""
    if ident.isEmpty then return ← failAt "expected value"
    for ch in ident.toList do
      if (← peek) == '\x00' then return ← failAt "EOF while parsing a value"
      unless ← accept ch do return ← failAt "expected ident"
    return .atom ident

def parseFlow (s : String) (yaml comments : Bool) : Except String Value :=
  let parser : Parse Value := do
    let v ← flow yaml comments 128
    skipSpace comments
    unless (← getThe (List Char)).isEmpty do return ← failAt "trailing characters"
    return v
  match parser.run s.toList with
  | .ok (v, _) => .ok v
  | .error (msg, rem) =>
    let before := firstN s (s.length - rem.length)
    let lines := before.splitOn "\n"
    let col := (lines.getLast?.getD "").utf8ByteSize + (if rem.isEmpty then 0 else 1)
    .error (msg ++ " at line " ++ toString lines.length ++ " column " ++ toString col)

-- Block-style YAML uses indentation for scope; flow collections reuse the
-- delimited reader above. A hash in a quoted scalar isn't a comment.
def yamlLine (s : String) : String := Id.run do
  let mut q := '\x00'
  let mut escaped := false
  let mut space := true
  let mut out := ""
  for c in s.toList do
    if escaped then escaped := false
    else if q != '\x00' then
      if c == q then q := '\x00'
      else if c == '\\' && q == '"' then escaped := true
    else if c == '#' && space then break
    else if c == '"' || c == '\'' then q := c
    out := out.push c
    space := c.isWhitespace
  return rstrip out

def yamlInline (s : String) : Except String Value :=
  if ["{","[","\"","'"].any (fun p => s.startsWith p) then parseFlow s true false
  else .ok (scalar s)

abbrev Rows := List (Nat × String)

def dash (s : String) : Bool := s == "-" || s.startsWith "- "

def block : Nat → Rows → Except String Value
  | 0, _ => .error "recursion limit exceeded"
  | depth+1, rows => do
    let some (ind, first) := rows.head? | return .atom "null"
    let seq := dash first
    let mut tailRows := rows
    let mut fields := []
    let mut vals := []
    for _ in rows do
      let (n,s) :: tail := tailRows | break
      if n != ind || seq != dash s then throw "invalid indentation"
      let (k, raw) ← if seq then pure ("", strip (cut s 1)) else do
        let key :: rest := s.splitOn ":" | throw "expected a mapping"
        if rest.isEmpty then throw "expected a mapping"
        let .str name ← yamlInline (strip key) | throw "expected a string key"
        pure (name, strip (String.intercalate ":" rest))
      let children := tail.takeWhile (fun (i,t) =>
        i > ind || (i == ind && !seq && raw.isEmpty && dash t))
      tailRows := tail.drop children.length
      let v ← if raw.isEmpty then block depth children
        else if children.isEmpty then yamlInline raw
        else yamlInline (String.intercalate " " (raw :: children.map Prod.snd))
      if seq then vals := v :: vals else fields := (k,v) :: fields
    return if seq then .arr vals.reverse else .obj fields.reverse

def parseYaml (s : String) : Except String Value :=
  let rows := ((s.splitOn "\n").map yamlLine).filterMap fun line =>
    let t := lstrip line
    if t.isEmpty || t == "---" || t == "..." then none
    else some (line.length - t.length, t)
  match rows with
  | (_, first) :: _ =>
    if first.startsWith "{" || first.startsWith "[" then
      parseFlow (String.intercalate "\n" (rows.map Prod.snd)) true false
    else block 128 rows
  | _ => .ok (.obj [])

def aliases : Options := [
  ("heading-increment", "MD001"),
  ("heading-style", "MD003"),
  ("ul-style", "MD004"),
  ("list-indent", "MD005"),
  ("ul-indent", "MD007"),
  ("no-trailing-spaces", "MD009"),
  ("no-hard-tabs", "MD010"),
  ("no-reversed-links", "MD011"),
  ("no-multiple-blanks", "MD012"),
  ("line-length", "MD013"),
  ("commands-show-output", "MD014"),
  ("no-missing-space-atx", "MD018"),
  ("no-multiple-space-atx", "MD019"),
  ("no-missing-space-closed-atx", "MD020"),
  ("no-multiple-space-closed-atx", "MD021"),
  ("blanks-around-headings", "MD022"),
  ("heading-start-left", "MD023"),
  ("no-duplicate-heading", "MD024"),
  ("single-h1", "MD025"),
  ("no-trailing-punctuation", "MD026"),
  ("no-multiple-space-blockquote", "MD027"),
  ("no-blanks-blockquote", "MD028"),
  ("ol-prefix", "MD029"),
  ("list-marker-space", "MD030"),
  ("blanks-around-fences", "MD031"),
  ("blanks-around-lists", "MD032"),
  ("no-inline-html", "MD033"),
  ("no-bare-urls", "MD034"),
  ("hr-style", "MD035"),
  ("no-emphasis-as-heading", "MD036"),
  ("no-space-in-emphasis", "MD037"),
  ("no-space-in-code", "MD038"),
  ("no-space-in-links", "MD039"),
  ("fenced-code-language", "MD040"),
  ("first-line-h1", "MD041"),
  ("no-empty-links", "MD042"),
  ("required-headings", "MD043"),
  ("proper-names", "MD044"),
  ("no-alt-text", "MD045"),
  ("code-block-style", "MD046"),
  ("single-trailing-newline", "MD047"),
  ("code-fence-style", "MD048"),
  ("emphasis-style", "MD049"),
  ("strong-style", "MD050"),
  ("link-fragments", "MD051"),
  ("reference-links-images", "MD052"),
  ("link-image-reference-definitions", "MD053"),
  ("link-image-style", "MD054"),
  ("table-pipe-style", "MD055"),
  ("table-column-count", "MD056"),
  ("existing-relative-links", "MD057"),
  ("blanks-around-tables", "MD058"),
  ("descriptive-link-text", "MD059"),
  ("table-cell-alignment", "MD060"),
  ("forbidden-terms", "MD061"),
  ("link-destination-whitespace", "MD062"),
  ("heading-capitalization", "MD063"),
  ("no-multiple-consecutive-spaces", "MD064"),
  ("blanks-around-horizontal-rules", "MD065"),
  ("footnote-validation", "MD066"),
  ("footnote-definition-order", "MD067"),
  ("empty-footnote-definition", "MD068"),
  ("no-duplicate-list-markers", "MD069"),
  ("nested-code-fence", "MD070"),
  ("blank-line-after-frontmatter", "MD071"),
  ("frontmatter-key-sort", "MD072"),
  ("toc-validation", "MD073"),
  ("header-increment", "MD001"),
  ("header-style", "MD003"),
  ("blanks-around-headers", "MD022"),
  ("header-start-left", "MD023"),
  ("no-duplicate-header", "MD024"),
  ("single-title", "MD025"),
  ("no-emphasis-as-header", "MD036"),
  ("first-line-heading", "MD041"),
  ("required-headers", "MD043")]

def rule (s : String) : Option String :=
  let id := s.toUpper
  if aliases.any (·.2 == id) then some id else aliases.lookup s.toLower

def sorted (fields : Fields) : Fields :=
  fields.mergeSort (fun a b => a.1 <= b.1)

def convert (input : Fields) : Fields := Id.run do
  let mut enabled := []
  let mut disabled := []
  let mut sections : Fields := []
  for (k,v) in input do
    let some id := rule k | continue
    match v with
    | .atom "true" => enabled := Value.str id :: enabled
    | .atom "false" => disabled := Value.str id :: disabled
    | .obj fs =>
      let params := fs.map fun (name, value) => (name.replace "_" "-", value)
      sections := (id, .obj (sorted params)) :: sections.filter (·.1 != id)
    | _ => continue
  let mut globalFields : Fields := []
  if !disabled.isEmpty then globalFields := [("disable", .arr disabled.reverse)]
  if !enabled.isEmpty then globalFields := ("enable", .arr enabled.reverse) :: globalFields
  if globalFields.isEmpty then return sorted sections
  return ("global", .obj globalFields) :: sorted sections

def quoteText (s : String) (json : Bool) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    match c with
    | '\\' => out := out ++ "\\\\"
    | '"' => out := out ++ "\\\""
    | '\x08' => out := out ++ "\\b"
    | '\x0c' => out := out ++ "\\f"
    | '\n' => out := out ++ "\\n"
    | '\r' => out := out ++ "\\r"
    | '\t' => out := out ++ "\\t"
    | _ =>
      if c.toNat < 32 || (!json && c.toNat == 127) then
        let hi := hexDigits[c.toNat/16]?.getD '0'
        let lo := hexDigits[c.toNat%16]?.getD '0'
        out := ((out ++ "\\u00").push hi).push lo
      else out := out.push c
  return out.push '"'

def keyText (k : String) (json : Bool) : String :=
  if !json && !k.isEmpty && k.toList.all (fun c => c.isAlphanum || c == '-' || c == '_') then k
  else quoteText k json

def wrap (json : Bool) (pad left right : String) (parts : List String) : String :=
  if parts.isEmpty then left ++ right
  else if !json then left ++ String.intercalate ", " parts ++ right
  else
    let gap := "\n" ++ pad ++ "  "
    left ++ gap ++ String.intercalate ("," ++ gap) parts ++ "\n" ++ pad ++ right

def render (json : Bool) : Nat → String → Value → String
  | 0, _, _ => "null"
  | _+1, _, .atom s => s
  | _+1, _, .str s => quoteText s json
  | d+1, pad, .arr items =>
    wrap json pad "[" "]" (items.map (render json d (pad ++ "  ")))
  | d+1, pad, .obj fields =>
    wrap json pad "{" "}" (fields.map fun (k,v) =>
      keyText k json ++ (if json then ": " else " = ") ++ render json d (pad ++ "  ") v)

def toml (sections : Fields) : String := Id.run do
  let mut s := ""
  for (name, v) in sections do
    let .obj fields := v | continue
    s := s ++ "[" ++ name ++ "]\n"
    for (k, x) in fields do
      s := s ++ keyText k false ++ " = " ++ render false 260 "" x ++ "\n"
    s := s ++ "\n"
  return s

def parseConfig (path s : String) : Except String Fields := do
  let ext := ((path.splitOn ".").getLast?.getD "").toLower
  let yaml := ["yml","yaml"].contains ext ||
    (!["json","jsonc"].contains ext && !(lstrip s).startsWith "{" && s.contains ':')
  let parsed := if yaml then parseYaml s else parseFlow s false (ext == "jsonc")
  let kind := if yaml then "YAML" else "JSON"
  match parsed with
  | .ok (.obj fields) => return fields
  | .ok _ => throw "Expected a configuration object"
  | .error msg => throw ("Failed to parse " ++ kind ++ ": " ++ msg)

def errorResult (msg : String) : Result := { err := msg ++ "\n", code := 2 }

def run (path : String) (content : Option String) (opts : Options) (existsOutput : Bool) : Result := Id.run do
  let fmt := get opts "format" "toml"
  let output := get opts "output" ".rumdl.toml"
  if fmt != "toml" && fmt != "json" then
    return errorResult ("Error: Unsupported format '" ++ fmt ++ "'. Use 'toml' or 'json'.")
  let some s := content | return errorResult ("Import error: Failed to read config file " ++ path ++
    ": No such file or directory (os error 2)")
  match parseConfig path s with
  | .error msg => return errorResult ("Import error: " ++ msg)
  | .ok input =>
    let sections := convert input
    let body := if fmt == "json" then render true 260 "" (.obj sections) else toml sections
    if has opts "dry-run" then return { out := body ++ "\n" }
    if existsOutput then return errorResult ("Error: Output file '" ++ output ++ "' already exists.")
    let msg := "Converted markdownlint config from '" ++ path ++ "' to '" ++ output ++ "'\n" ++
      "You can now use: rumdl check --config " ++ output ++ " .\n"
    return { out := msg, writes := [(output, body)] }


end Rum.Convert
