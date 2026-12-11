import Rg.Types
import Rg.Labels
import Rg.Links
namespace Rg.Cli
open Rg.Types

-- The two lookup paths (long and clustered short) produce the same Flag.
-- In particular, an inverse such as --no-pre is a switch even if its
-- counterpart takes a value.
private inductive Kind where
  | switch | raw | number | size | engine | color | sort | generate
  | encoding | colors | pathSep | hyperlink
  deriving DecidableEq

private structure Flag where
  key : String
  kind : Kind
  short : Option Char

private def sw (key : String) (short : Option Char := none) : Flag :=
  ⟨key, .switch, short⟩

private def arg (key : String) (kind : Kind) (short : Option Char := none) : Flag :=
  ⟨key, kind, short⟩

private def primary : List Flag := [
  -- Input
  arg "regexp" .raw 'e', arg "file" .raw 'f', arg "pre" .raw,
  arg "pre-glob" .raw, sw "search-zip" 'z',
  -- Search
  sw "case-sensitive" 's', sw "crlf", arg "dfa-size-limit" .size,
  arg "encoding" .encoding 'E', arg "engine" .engine, sw "fixed-strings" 'F',
  sw "ignore-case" 'i', sw "invert-match" 'v', sw "line-regexp" 'x',
  arg "max-count" .number 'm', sw "mmap", sw "multiline" 'U',
  sw "multiline-dotall", sw "no-unicode", sw "null-data", sw "pcre2" 'P',
  arg "regex-size-limit" .size, sw "smart-case" 'S', sw "stop-on-nonmatch",
  sw "text" 'a', arg "threads" .number 'j', sw "word-regexp" 'w',
  sw "auto-hybrid-regex", sw "no-pcre2-unicode",
  -- Filter
  sw "binary", sw "follow" 'L', arg "glob" .raw 'g', sw "glob-case-insensitive",
  sw "hidden" '.', arg "iglob" .raw, arg "ignore-file" .raw,
  sw "ignore-file-case-insensitive", arg "max-depth" .number 'd',
  arg "max-filesize" .size, sw "no-ignore", sw "no-ignore-dot",
  sw "no-ignore-exclude", sw "no-ignore-files", sw "no-ignore-global",
  sw "no-ignore-parent", sw "no-ignore-vcs", sw "no-require-git",
  sw "one-file-system", arg "type" .raw 't', arg "type-not" .raw 'T',
  arg "type-add" .raw, arg "type-clear" .raw, sw "unrestricted" 'u',
  -- Output
  arg "after-context" .number 'A', arg "before-context" .number 'B',
  sw "block-buffered", sw "byte-offset" 'b', arg "color" .color,
  arg "colors" .colors, sw "column", arg "context" .number 'C',
  arg "context-separator" .raw, arg "field-context-separator" .raw,
  arg "field-match-separator" .raw, sw "heading", sw "help" 'h',
  arg "hostname-bin" .raw, arg "hyperlink-format" .hyperlink, sw "include-zero",
  sw "line-buffered", sw "line-number" 'n', sw "no-line-number" 'N',
  arg "max-columns" .number 'M', sw "max-columns-preview", sw "null" '0',
  sw "only-matching" 'o', arg "path-separator" .pathSep, sw "passthru",
  sw "pretty" 'p', sw "quiet" 'q', arg "replace" .raw 'r', arg "sort" .sort,
  arg "sortr" .sort, sw "trim", sw "vimgrep", sw "with-filename" 'H',
  sw "no-filename" 'I', sw "sort-files",
  -- Modes, logging and other behaviors
  sw "count" 'c', sw "count-matches", sw "files-with-matches" 'l',
  sw "files-without-match", sw "json", sw "debug", sw "no-ignore-messages",
  sw "no-messages", sw "stats", sw "trace", sw "files", arg "generate" .generate,
  sw "no-config", sw "pcre2-version", sw "type-list", sw "version" 'V'
]

private def inverses : List String := ["no-byte-offset","no-invert-match",
  "no-pre", "no-search-zip", "no-crlf", "no-encoding", "no-fixed-strings",
  "no-mmap", "no-multiline", "no-multiline-dotall", "unicode", "no-pcre2",
  "no-text", "no-auto-hybrid-regex", "pcre2-unicode", "no-binary",
  "no-follow", "no-glob-case-insensitive", "no-hidden",
  "no-ignore-file-case-insensitive", "ignore", "ignore-dot", "ignore-exclude",
  "ignore-files", "ignore-global", "ignore-parent", "ignore-vcs", "require-git",
  "no-one-file-system", "no-block-buffered", "no-column", "no-context-separator",
  "no-heading", "no-include-zero", "no-line-buffered", "no-max-columns-preview",
  "no-trim", "no-sort-files", "no-json", "ignore-messages", "messages", "no-stats"
]

private def aliases : List (String × String) := [
  ("maxdepth", "max-depth"), ("passthrough", "passthru")
]

private def longFlag? (name : String) : Option Flag :=
  let key := ((aliases.find? (fun p => p.1 == name)).map Prod.snd).getD name
  if inverses.contains key then some (sw key) else primary.find? (·.key == key)

private def shortFlag? (c : Char) : Option Flag :=
  primary.find? (·.short == some c)

-- ripgrep's unsigned numeric arguments are machine-sized on this target.
-- Bound the accumulator as we scan, rather than allocating a huge Nat on
-- overflow or using a default of zero for a malformed value.
private def maxU64 : Nat := 18446744073709551615

private def digitsToU64 (n : Nat) : List Char → Except String Nat
  | [] => .ok n
  | c :: cs =>
    if !c.isDigit then .error "invalid digit found in string"
    else
      let m := 10 * n + (c.toNat - '0'.toNat)
      if m > maxU64 then .error "number too large to fit in target type"
      else digitsToU64 m cs

private def unsigned (s : String) : Except String Nat :=
  match s.toList with
  | [] => .error "cannot parse integer from empty string"
  | ['+'] => .error "invalid digit found in string"
  | '+' :: cs => digitsToU64 0 cs
  | cs => digitsToU64 0 cs

private def sizeError? (s : String) : Option String := Id.run do
  let cs := s.toList
  let ds := cs.takeWhile Char.isDigit
  let scale : Nat := match cs.drop ds.length with
    | [] => 1 | ['K'] => 1024 | ['M'] => 1048576 | ['G'] => 1073741824 | _ => 0
  if ds.isEmpty || scale == 0 then
    return some ("invalid size: invalid format for size '" ++ s ++
      "', which should be a non-empty sequence of digits followed by an optional 'K', 'M' or 'G' suffix")
  match digitsToU64 0 ds with
  | .ok n => if n * scale ≤ maxU64 then return none
  | .error _ => pure ()
  return some ("invalid size: size '" ++ s ++ "' is too big")

private def choiceError? (s : String) (choices : List String) : Option String :=
  if choices.contains s then none else some ("choice '" ++ s ++ "' is unrecognized")

-- Encoding names are labels (case-insensitive, with surrounding ASCII
-- whitespace ignored); unlike encodings, regex engines are exact choices.
private def encodingLabels : List String := ([
  "unicode-1-1-utf-8 unicode11utf8 unicode20utf8 utf-8 utf8 x-unicode20utf8",
  "866 cp866 csibm866 ibm866",
  "csisolatin2 iso-8859-2 iso-ir-101 iso8859-2 iso88592 iso_8859-2 iso_8859-2:1987 l2 latin2",
  "csisolatin3 iso-8859-3 iso-ir-109 iso8859-3 iso88593 iso_8859-3 iso_8859-3:1988 l3 latin3",
  "csisolatin4 iso-8859-4 iso-ir-110 iso8859-4 iso88594 iso_8859-4 iso_8859-4:1988 l4 latin4",
  "csisolatincyrillic cyrillic iso-8859-5 iso-ir-144 iso8859-5 iso88595 iso_8859-5 iso_8859-5:1988",
  "arabic asmo-708 csiso88596e csiso88596i csisolatinarabic ecma-114 iso-8859-6 iso-8859-6-e iso-8859-6-i iso-ir-127 iso8859-6 iso88596 iso_8859-6 iso_8859-6:1987",
  "csisolatingreek ecma-118 elot_928 greek greek8 iso-8859-7 iso-ir-126 iso8859-7 iso88597 iso_8859-7 iso_8859-7:1987 sun_eu_greek",
  "csiso88598e csisolatinhebrew hebrew iso-8859-8 iso-8859-8-e iso-ir-138 iso8859-8 iso88598 iso_8859-8 iso_8859-8:1988 visual",
  "csiso88598i iso-8859-8-i logical",
  "csisolatin6 iso-8859-10 iso-ir-157 iso8859-10 iso885910 l6 latin6",
  "iso-8859-13 iso8859-13 iso885913 iso-8859-14 iso8859-14 iso885914",
  "csisolatin9 iso-8859-15 iso8859-15 iso885915 iso_8859-15 l9 iso-8859-16",
  "cskoi8r koi koi8 koi8-r koi8_r koi8-u koi8-ru",
  "csmacintosh mac macintosh x-mac-roman x-mac-cyrillic x-mac-ukrainian",
  "dos-874 iso-8859-11 iso8859-11 iso885911 tis-620 windows-874",
  "cp1250 windows-1250 x-cp1250 cp1251 windows-1251 x-cp1251",
  "ansi_x3.4-1968 ascii cp1252 cp819 csisolatin1 ibm819 iso-8859-1 iso-ir-100 iso8859-1 iso88591 iso_8859-1 iso_8859-1:1987 l1 latin1 us-ascii windows-1252 x-cp1252",
  "cp1253 windows-1253 x-cp1253",
  "cp1254 csisolatin5 iso-8859-9 iso-ir-148 iso8859-9 iso88599 iso_8859-9 iso_8859-9:1989 l5 latin5 windows-1254 x-cp1254",
  "cp1255 windows-1255 x-cp1255 cp1256 windows-1256 x-cp1256 cp1257 windows-1257 x-cp1257 cp1258 windows-1258 x-cp1258",
  "chinese csgb2312 csiso58gb231280 gb2312 gb_2312 gb_2312-80 gbk iso-ir-58 x-gbk gb18030",
  "big5 big5-hkscs cn-big5 csbig5 x-x-big5",
  "cseucpkdfmtjapanese euc-jp x-euc-jp csiso2022jp iso-2022-jp",
  "csshiftjis ms932 ms_kanji shift-jis shift_jis sjis windows-31j x-sjis",
  "cseuckr csksc56011987 euc-kr iso-ir-149 korean ks_c_5601-1987 ks_c_5601-1989 ksc5601 ksc_5601 windows-949",
  "csiso2022kr hz-gb-2312 iso-2022-cn iso-2022-cn-ext iso-2022-kr replacement",
  "unicodefffe utf-16be csunicode iso-10646-ucs-2 ucs-2 unicode unicodefeff utf-16 utf-16le x-user-defined"
  ] : List String).flatMap (·.splitOn " ")

private def hexVal? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then some (10 + c.toLower.toNat - 'a'.toNat)
  else none

private def hexByte (n : Nat) : List Char → Bool
  | [] => true
  | c :: cs => match hexVal? c with
    | none => false
    | some d => let m := n * 16 + d; m < 256 && hexByte m cs

private def colorByte (s : String) : Bool :=
  match s.toList with
  | '0' :: 'x' :: ds => !ds.isEmpty && hexByte 0 ds
  | _ => match unsigned s with | .ok n => n < 256 | .error _ => false

private def isColor (s : String) : Bool :=
  ["black", "blue", "green", "red", "cyan", "magenta", "yellow", "white"].contains s ||
  match s.splitOn "," with
  | [n] => colorByte n
  | [r, g, b'] => colorByte r && colorByte g && colorByte b'
  | _ => false

private def colorSpecError? (s : String) : Option String :=
  let badFormat := some ("invalid color spec format: '" ++ s ++
    "'. Valid format is '(path|line|column|match):(fg|bg|style):(value)'.")
  let target := fun k => ["path", "line", "column", "match"].contains k
  let badTarget := fun k => some ("unrecognized output type '" ++ k ++ "'. Choose from: path, line, column, match.")
  match s.splitOn ":" with
  | [k, "none"] => if target k then none else badTarget k
  | [k, a, v] =>
    if !target k then badTarget k
    else if a == "style" then
      if ["bold", "nobold", "intense", "nointense", "underline", "nounderline", "italic", "noitalic"].contains v
      then none else some ("unrecognized style attribute '" ++ v ++ "'. Choose from: nobold, bold, nointense, intense, nounderline, underline, noitalic, italic.")
    else if a == "fg" || a == "bg" then
      if isColor v.toLower then none else some ("unrecognized color name '" ++ v ++ "'. Choose from: black, blue, green, red, cyan, magenta, yellow, white.")
    else some ("unrecognized spec type '" ++ a ++ "'. Choose from: fg, bg, style, none.")
  | _ => badFormat

-- Count bytes, not code points. Escapes such as \xFF denote a single
-- byte even when the resulting separator is not itself a UTF-8 string.
private def sepLength (n : Nat) : List Char → Nat
  | [] => n
  | '\\' :: 'x' :: a :: b' :: cs =>
    if (hexVal? a).isSome && (hexVal? b').isSome then sepLength (n + 1) cs
    else sepLength (n + 2) (a :: b' :: cs)
  | '\\' :: c :: cs =>
    if ['0', 't', 'n', 'r', '\\'].contains c then sepLength (n + 1) cs
    else sepLength (n + 1 + (String.singleton c).utf8ByteSize) cs
  | c :: cs => sepLength (n + (String.singleton c).utf8ByteSize) cs

private def pathSepError? (s : String) : Option String :=
  let n := sepLength 0 s.toList
  if n ≤ 1 then none else
    some ("A path separator must be exactly one byte, but the given separator is " ++
      toString n ++ " bytes: " ++ s ++
      "\nIn some shells on Windows '/' is automatically expanded. Use '//' instead.")

private def linkAliases : List String := [
  "", "none", "default", "file", "grep+", "kitty", "macvim", "textmate",
  "vscode", "vscode-insiders", "vscodium"
]

private def linkVars : List Char → Except String (List String)
  | [] => .ok []
  | '{' :: '{' :: cs | '}' :: '}' :: cs => linkVars cs
  | '}' :: _ => .error "unopened '}' in hyperlink format"
  | '{' :: cs => readVar [] cs
  | _ :: cs => linkVars cs
where
  readVar (rev : List Char) : List Char → Except String (List String)
    | [] => .error "unclosed '{' in hyperlink format"
    | '}' :: cs => do
      let v := String.ofList rev.reverse
      if !["path", "host", "line", "column", "wslprefix"].contains v then
        throw ("unrecognized variable '" ++ v ++ "' in hyperlink format")
      return v :: (← linkVars cs)
    | c :: cs => readVar (c :: rev) cs

private def linkError? (s : String) : Option String :=
  if linkAliases.contains s then none else
    match linkVars s.toList with
    | .error e => some e
    | .ok vars =>
      if !vars.contains "path" then some "hyperlink format must contain a {path} variable"
      else if vars.contains "column" && !vars.contains "line" then
        some "hyperlink format with a {column} variable must also contain a {line} variable"
      else none

private def valueError? (k : Kind) (v : String) : Option String :=
  match k with
  | .raw | .switch => none
  | .number => match unsigned v with
    | .ok _ => none
    | .error e => some ("value is not a valid number: " ++ e)
  | .size => sizeError? v
  | .engine =>
    if ["default", "pcre2", "auto"].contains v then none
    else some ("unrecognized regex engine '" ++ v ++ "'")
  | .color => choiceError? v ["never", "auto", "always", "ansi"]
  | .sort => choiceError? v ["none", "path", "modified", "accessed", "created"]
  | .generate => choiceError? v ["man", "complete-bash", "complete-zsh", "complete-fish", "complete-powershell"]
  | .encoding =>
    if (Rg.Labels.lookup v).isSome then none
    else some ("grep config error: unknown encoding: " ++ v)
  | .colors => colorSpecError? v
  | .pathSep => pathSepError? v
  | .hyperlink => Rg.Links.validate v

-- A conservative trigram similarity test avoids suggesting an unrelated
-- option merely because it differs from a short misspelling by one letter.
private def trigrams : List Char → List (Char × Char × Char)
  | a :: b' :: c :: cs => (a, b', c) :: trigrams (b' :: c :: cs)
  | _ => []

private def gramIndex : List (String × List (Char × Char × Char)) :=
  let names := primary.map Flag.key ++ inverses ++ aliases.map Prod.fst
  names.map fun s => (s, (trigrams s.toList).eraseDups)

-- Once the query has more than twice the largest candidate's number of
-- distinct trigrams, no candidate can pass the overlap test. Bound the
-- working set accordingly, even for an arbitrarily long unknown option.
private def queryGrams (room : Nat) (seen : List (Char × Char × Char)) :
    List Char → Option (List (Char × Char × Char))
  | x :: y :: z :: cs =>
    let g := (x, y, z)
    if seen.contains g then queryGrams room seen (y :: z :: cs)
    else match room with
      | 0 => none
      | n + 1 => queryGrams n (g :: seen) (y :: z :: cs)
  | _ => some seen

private def suggestions (name : String) : List String := Id.run do
  let maxLen := gramIndex.foldl (fun acc p => max acc p.2.length) 0
  let some a := queryGrams (2 * maxLen) [] name.toList | return []
  let n := a.length
  if n < 2 then return []
  let near := gramIndex.filterMap fun (candidate, gs) =>
    let overlap := gs.countP (a.contains ·)
    if 3 * overlap ≥ n + gs.length then some candidate else none
  return (near.mergeSort (fun x y => x ≤ y)).map ("--" ++ ·)

private def unknownLong (name : String) : String :=
  let msg := "rg: unrecognized flag --" ++ name
  match suggestions name with
  | [] => msg ++ "\n"
  | xs => msg ++ "\n\nsimilar flags that are available: " ++ String.intercalate ", " xs ++ "\n"

private def hexChar (n : Nat) : Char :=
  Char.ofNat (if n < 10 then '0'.toNat + n else 'a'.toNat + n - 10)

private def debugChar (c : Char) : List Char :=
  match c with
  | '"' => ['\\', '"'] | '\\' => ['\\', '\\'] | '\n' => ['\\', 'n']
  | '\t' => ['\\', 't'] | '\r' => ['\\', 'r']
  | _ =>
    let n := c.toNat
    if n == 0 then ['\\', '0']
    else if n < 32 || (n ≥ 127 && n < 160) then
      let ds := if n < 16 then [hexChar n] else [hexChar (n / 16), hexChar (n % 16)]
      ['\\', 'u', '{'] ++ ds ++ ['}']
    else [c]

private def debugString (s : String) : String :=
  "\"" ++ String.ofList (s.toList.flatMap debugChar) ++ "\""

private def unexpected (written v : String) : String :=
  "rg: invalid CLI arguments: unexpected argument for option '" ++ written ++ "': " ++
    debugString v ++ "\n"

private def missing (written : String) : String :=
  "rg: missing value for flag " ++ written ++ ": missing argument for option '" ++ written ++ "'\n"

private inductive Phase where
  | flags
  | need (flag : Flag) (written : String)
  | operands

private structure Scan where
  opts : Opts := {}
  posRev : List String := []
  unrestricted : Nat := 0
  phase : Phase := .flags

private def switchOn (s : Scan) (f : Flag) (short : Bool) : Scan :=
  if f.key == "unrestricted" then
    match s.unrestricted with
    | 0 => { s with opts := s.opts.put "no-ignore", unrestricted := 1 }
    | 1 => { s with opts := s.opts.put "hidden", unrestricted := 2 }
    | 2 => { s with opts := s.opts.put "binary", unrestricted := 3 }
    | _ => s
  else
    let v := if f.key == "help" || f.key == "version" then
               (if short then "short" else "long")
             else ""
    { s with opts := s.opts.put f.key v }

private def withValue (s : Scan) (f : Flag) (written v : String) : Except String Scan :=
  match valueError? f.kind v with
  | some e => .error ("rg: error parsing flag " ++ written ++ ": " ++ e ++ "\n")
  | none => .ok { s with opts := s.opts.put f.key v, phase := .flags }

private def operator (s : Scan) (f : Flag) (written : String) (short : Bool)
    (attached : Option String) : Except String Scan :=
  if f.kind == .switch then
    match attached with
    | some v => .error (unexpected written v)
    | none => .ok (switchOn s f short)
  else
    match attached with
    | some v => withValue s f written v
    | none => .ok { s with phase := .need f written }

private def longArg (s : Scan) (cs : List Char) : Except String Scan :=
  let ns := cs.takeWhile (· != '=')
  let n := String.ofList ns
  let val := match cs.drop ns.length with
    | [] => none
    | _ :: vs => some (String.ofList vs)
  match longFlag? n with
  | none => .error (unknownLong n)
  | some f => operator s f ("--" ++ n) false val

private def shortArgs (s : Scan) : List Char → Except String Scan
  | [] => .ok s
  | c :: cs =>
    let written := "-" ++ String.singleton c
    match shortFlag? c with
    | none => .error ("rg: unrecognized flag " ++ written ++ "\n")
    | some f =>
      match cs with
      | '=' :: rest => operator s f written true (some (String.ofList rest))
      | _ =>
        if f.kind == .switch then shortArgs (switchOn s f true) cs
        else operator s f written true (if cs.isEmpty then none else some (String.ofList cs))

private def pushPos (s : Scan) (v : String) : Scan :=
  { s with posRev := v :: s.posRev }

private def scanArg (s : Scan) (v : String) : Except String Scan :=
  match s.phase with
  | .operands => .ok (pushPos s v)
  | .need f written => withValue s f written v
  | .flags =>
    match v.toList with
    | ['-', '-'] => .ok { s with phase := .operands }
    | '-' :: '-' :: cs => longArg s cs
    | '-' :: c :: cs => shortArgs s (c :: cs)
    | _ => .ok (pushPos s v)

/-- Parse argv *after* argv[0]. Keep occurrences (including -e and -f)
in newest-first order; interpreting competing search and output modes
is deliberately left to the caller. A pending option consumes the next
word verbatim, even when that word would otherwise end option parsing. -/
def parse (args : List String) : Except String (Opts × List String) := do
  let s ← args.foldlM scanArg {}
  match s.phase with
  | .need _ written => throw (missing written)
  | _ => return (s.opts, s.posRev.reverse)

end Rg.Cli
