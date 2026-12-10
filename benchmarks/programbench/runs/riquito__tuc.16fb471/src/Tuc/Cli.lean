import Tuc.Types
namespace Tuc.Cli

open Tuc.Types

private abbrev Scan (α : Type) := StateT (List String) (Except String) α

private def dropChars (s : String) (n : Nat) : String :=
  String.ofList (s.toList.drop n)

-- Take at most one occurrence of a switch (including one letter of a short group).
-- Some none means the entire argument disappears, none means no match.
private def withoutFirst (c : Char) (cs : List Char) : Option (List Char) := go [] cs
where
  go (before : List Char) : List Char → Option (List Char)
    | [] => none
    | x :: xs => if x == c then some (before.reverseAux xs) else go (x :: before) xs

private def popSwitch (short : Option Char) (long arg : String) : Option (Option String) :=
  if arg == long then some none
  else if short.isNone || !arg.startsWith "-" || arg.startsWith "--" then none
  else
    match short, arg.toList with
    | some c, '-' :: cs =>
      match withoutFirst c cs with
      | some [] => some none
      | some rem => some (some (String.ofList ('-' :: rem)))
      | none => none
    | _, _ => none

private def bestArg (rank : String → Nat) (args : List String) : Option String :=
  let (best, _) := args.foldl (fun (v, n) a => let k := rank a; if k < n then (some a,k) else (v,n)) (none,10)
  best

private def takeSwitch (short : Option Char) (long : String) : Scan Bool :=
  fun args =>
    let selected := bestArg (fun a => if short.any (fun c => a == "-" ++ String.singleton c) then 0
       else if (popSwitch short "" a).isSome && !a.isEmpty then 1 else if a == long then 2 else 10) args
    go selected [] args
where
  go (selected : Option String) (prev : List String) : List String → Except String (Bool × List String)
    | [] => .ok (false, prev.reverse)
    | a :: rest =>
      match (if selected == some a then popSwitch short long a else none) with
      | none => go selected (a :: prev) rest
      | some none => .ok (true, prev.reverse ++ rest)
      | some (some a') => .ok (true, prev.reverse ++ a' :: rest)

-- Value options match only a whole key, a long key followed by '=', or the
-- leading letter of a short option. They may consume a switch-looking argument.
private def valueKey (short long a : String) : Option (String × Option String) :=
  if a == long then some (long, none)
  else if a.startsWith (long ++ "=") then some (long, some (dropChars a (long.length + 1)))
  else if !short.isEmpty && a.startsWith short then
    if a == short then some (short, none)
    else if a.startsWith (short ++ "=") then some (short, some (dropChars a (short.length + 1)))
    else some (short, some (dropChars a short.length))
  else none

private def missing (key : String) : String :=
  "the '" ++ key ++ "' option doesn't have an associated value\n"

private def unquote (s : String) : Option String := do
  let cs := s.toList
  let some h := cs.head? | return s
  if h == '\'' || h == '"' then
    if cs.getLast? == some h && cs.length > 2 then return String.ofList (cs.tail!.take (cs.length-2))
    else none
  else return s

private def takeOption (short long : String) (decode : String → Except String α) :
    Scan (Option α) := fun args =>
    let selected := bestArg (fun a =>
      if !short.isEmpty && a == short then 0 else if a == long then 1
      else if !short.isEmpty && a.startsWith short then 2 else if a.startsWith (long ++ "=") then 3 else 10) args
    go selected [] args
where
  go (selected : Option String) (prev : List String) : List String → Except String (Option α × List String)
    | [] => .ok (none, prev.reverse)
    | a :: rest => do
      match (if selected == some a then valueKey short long a else none) with
      | none => go selected (a :: prev) rest
      | some (key, some s) =>
        let some s := unquote s | throw (missing key)
        if s.isEmpty && !short.isEmpty then throw (missing key)
        let value ← decode s
        return (some value, prev.reverse ++ rest)
      | some (key, none) =>
        match rest with
        | [] => throw (missing key)
        | s :: more =>
          let value ← decode s
          return (some value, prev.reverse ++ more)

private def badValue (s why : String) : String := "failed to parse '" ++ s ++ "': " ++ why ++ "\n"

private def trimFlags (s : String) : Except String (Bool × Bool) :=
  match s with
  | "l" | "L" => .ok (true, false)
  | "r" | "R" => .ok (false, true)
  | "b" | "B" => .ok (true, true)
  | _ => .error (badValue s "Valid trim values are (l|L)eft, (r|R)ight, (b|B)oth")

-- The external option is a decimal usize on a 64-bit target; do not wrap it.
private def memorySize (s : String) : Except String Nat :=
  match s.toList with
  | [] => .error (badValue s "cannot parse integer from empty string")
  | ['+'] => .error (badValue s "invalid digit found in string")
  | '+' :: digits => go 0 digits
  | digits => go 0 digits
where
  go (acc : Nat) : List Char → Except String Nat
    | [] => .ok acc
    | c :: cs =>
      if !c.isDigit then .error (badValue s "invalid digit found in string")
      else
        let n := acc * 10 + (c.toNat - '0'.toNat)
        if n > 18446744073709551615 then .error (badValue s "number too large to fit in target type")
        else go n cs

private def chooseMode (f b c l : Option (List Piece)) : Mode × List Piece :=
  match f, b, c, l with
  | some v, _, _, _ => (.fields, v)
  | _, some v, cs, _ => (.bytes, cs.getD v)
  | _, _, some v, _ => (.chars, v)
  | _, _, _, some v => (.lines, v)
  | _, _, _, _ => (.fields, ({} : Config).pieces)

private def delimiter (mode : Mode) (d : Option B) (zero : Bool) : B :=
  match mode with
  | .fields => d.getD [9]
  | .lines => [10]
  | .chars | .bytes => []

-- Extraction uses one lookup per option, not a left-to-right token fold:
-- options may be interspersed with the filename and duplicates remain unused.
private def options (pb : BoundsParser) : Scan Config := do
  let fields ← takeOption "-f" "--fields" pb
  let chars ← takeOption "-c" "--characters" pb
  let bytes ← takeOption "-b" "--bytes" pb
  let lines ← takeOption "-l" "--lines" pb
  let (mode, pieces) := chooseMode fields bytes chars lines
  let delim ← takeOption "-d" "--delimiter" (fun s => .ok (utf s))
  let greedy ← takeSwitch 'g' "--greedy-delimiter"
  let replaceDelim ← takeOption "-r" "--replace-delimiter" (fun s => .ok (utf s))
  let fixedMem ← takeOption "-M" "--fixed-memory" memorySize
  let join ← takeSwitch 'j' "--join"
  let disableJoin ← takeSwitch none "--no-join"
  let json ← takeSwitch none "--json"
  let pattern ← takeOption "-e" "--regex" Except.ok
  let onlyDelim ← takeSwitch 's' "--only-delimited"
  let compress ← takeSwitch 'p' "--compress-delimiter"
  let complement ← takeSwitch 'm' "--complement"
  let trims ← takeOption "-t" "--trim" trimFlags
  let (trimL, trimR) := trims.getD (false, false)
  let zero ← takeSwitch 'z' "--zero-terminated"
  let fallback ← fun args => match (takeOption "" "--fallback-oob" (fun s => .ok (utf s))).run args with
    | .ok pair => .ok pair
    | .error _ => .ok (none, args)
  let noMmap ← takeSwitch none "--no-mmap"
  return {
    mode, pieces, delim := delimiter mode delim zero, pattern, replaceDelim, trimL, trimR,
    greedy, compress, onlyDelim, zero, complement, join, json, noMmap, fallback, fixedMem, disableJoin
  }

private def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 97 + (n - 10))

private def hexChars : Nat → Nat → List Char
  | 0, n => [hexDigit (n % 16)]
  | k+1, n => if n < 16 then [hexDigit n] else hexChars k (n / 16) ++ [hexDigit (n % 16)]

private def debugChar (c : Char) : String :=
  match c with
  | '\'' => "\\'"
  | '"' => "\\\""
  | '\\' => "\\\\"
  | '\t' => "\\t"
  | '\r' => "\\r"
  | '\n' => "\\n"
  | _ =>
    let n := c.toNat
    if n == 0 then "\\0"
    else if n < 32 || (127 ≤ n && n ≤ 159) || n == 0x2028 || n == 0x2029 then
      "\\u{" ++ String.ofList (hexChars 5 n) ++ "}"
    else String.singleton c

def debugArg (s : String) : String :=
  "\"" ++ String.join (s.toList.map debugChar) ++ "\""

private def inputFile (rest : List String) : Except String (Option String) :=
  match rest with
  | [] => .ok none
  | [path] => if !path.startsWith "-" then .ok (some path) else unexpected rest
  | _ => unexpected rest
where
  unexpected (xs : List String) : Except String (Option String) :=
    .error ("tuc: unexpected arguments: [" ++ String.intercalate ", " (xs.map debugArg) ++
      "]\nTry 'tuc --help' for more information.\n")

-- Stream bounds have to be positive, left-to-right and non-repeated. Literal
-- pieces need no fields and therefore do not advance the cursor.
private def forward (prev : Option Bound) : List Piece → Bool
  | [] => true
  | .lit _ :: rest => forward prev rest
  | .field b :: rest =>
    let lo := b.lo.getD 1
    let ordered := match prev with
      | none => true
      | some p => match p.hi with
        | none => false
        | some hi => hi ≤ lo && !(p.lo.getD 1 == lo && b.hi == some hi)
    0 < lo && (b.hi.all fun hi => lo ≤ hi) && ordered && forward (some b) rest

private def runtime (msg : String) : String := "tuc: runtime error. " ++ msg ++ "\n"

private def streamCheck (cfg : Config) : Except String Unit := do
  match cfg.fixedMem with
  | none => pure ()
  | some n =>
    if n == 0 then throw (runtime "--fixed-memory cannot be 0")
    if cfg.delim.length != 1 then throw (runtime "Delimiter must be 1 byte wide for FastOpt")
    if cfg.replaceDelim.any (fun r => r.length != 1) || cfg.mode != .fields || cfg.regex.isSome || cfg.json || cfg.trimL || cfg.trimR ||
        cfg.greedy || cfg.compress || cfg.onlyDelim || cfg.complement then
      throw (runtime "StreamOpt supports solely forward fields, join and single-character delimiters")
    if !(forward none cfg.pieces) then throw (runtime "Bounds cannot be converted to ForwardBounds")

def configure (pr : RegexParser) (raw : Config) : Except String Config := do
  let noJoin := raw.disableJoin
  if raw.fixedMem == some 0 then throw (runtime "--fixed-memory cannot be 0")
  if raw.join && noJoin then throw (runtime "It's not possible to use --join and --no-join simultaneously")
  if raw.json && noJoin then throw (runtime "Using both --json and --no-join is not permitted")
  if raw.json && raw.replaceDelim.isSome then throw (runtime "The use of --replace with --json is not supported")
  if raw.json && raw.mode != .fields && raw.mode != .chars then
    throw (runtime "--json support is available only for --fields and --characters")
  if noJoin && raw.replaceDelim.isSome then
    throw (runtime "You can't pass --no-join when using --replace, which implies --join")
  if noJoin && raw.mode == .chars then
    throw (runtime "Since --characters implies --join, you can't pass --no-join")
  let regex ← match raw.pattern with
    | some p => if raw.mode != .chars then some <$> pr p else pure none
    | none => pure none
  let join := !noJoin && (raw.join || raw.replaceDelim.isSome || raw.json || raw.mode == .lines || raw.mode == .chars)
  if regex.isSome && raw.replaceDelim.isNone && !raw.json then
    if join then throw (runtime "Cannot use --regex and --join without --replace-delimiter")
    if raw.compress then throw (runtime "Cannot use --regex and --compress-delimiter without --replace-delimiter")
  if raw.json && raw.pieces.any (fun | .lit _ => true | _ => false) then
    throw (runtime "Cannot format fields when using --json")
  if raw.compress && raw.mode != .fields && raw.mode != .lines then
    throw (runtime "Delimiters can be compressed only with --fields and --lines")
  let greedyRegex ← match raw.pattern with
    | some p => if regex.isSome && (raw.greedy || raw.compress || raw.trimL || raw.trimR) then
                  some <$> pr ("(" ++ p ++ ")+")
                else pure none
    | none => pure none
  let cfg := { raw with join, regex, greedyRegex }
  streamCheck cfg
  return cfg

def parseRaw (pb : BoundsParser) (args : List String) : Except String Action := do
  if args.any (fun s => (popSwitch 'h' "--help" s).isSome) then return .help
  if args.any (fun s => (popSwitch 'V' "--version" s).isSome) then return .version
  let (raw, rest) ← (options pb).run args
  let path ← inputFile rest
  return .run {raw with path}

def parse (pb : BoundsParser) (pr : RegexParser) (args : List String) : Except String Action := do
  match ← parseRaw pb args with
  | .run c => return .run (← configure pr c)
  | a => return a

end Tuc.Cli
