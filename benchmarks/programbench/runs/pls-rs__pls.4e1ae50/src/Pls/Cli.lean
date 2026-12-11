import Pls.Types
namespace Pls.Cli

open Pls.Types

private def shortHelp : String := String.intercalate "\n" [
  "pls is a prettier and powerful ls(1) for the pros.",
  "",
  "Usage: executable [OPTIONS] [PATHS]...",
  "",
  "Arguments:",
  "  [PATHS]...  the paths to list, each of which may be a file or directory [default: .]",
  "",
  "Options:",
  "  -h, --help     Print help (see more with '--help')",
  "  -V, --version  Print version",
  "",
  "Detail view:",
  "  -d, --det <DETAILS>    the data points to show about each node [default: none] [possible values:",
  "                         dev, ino, nlink, typ, perm, oct, user, uid, group, gid, size, blocks,",
  "                         btime, ctime, mtime, atime, git, none, std, all]",
  "  -H, --header <HEADER>  show headers above columnar data [default: true] [possible values: true,",
  "                         false]",
  "  -u, --unit <UNIT>      the type of units to use for the node sizes [default: binary] [possible",
  "                         values: binary, decimal, none]",
  "",
  "Grid view:",
  "  -g, --grid <GRID>  display node names in multiple columns [default: false] [possible values: true,",
  "                     false]",
  "  -D, --down <DOWN>  display node names column-first [default: false] [possible values: true, false]",
  "",
  "Presentation:",
  "  -i, --icon <ICON>          display icons next to node names [default: true] [possible values:",
  "                             true, false]",
  "  -S, --suffix <SUFFIX>      display node type suffixes after the node name [default: true]",
  "                             [possible values: true, false]",
  "  -l, --sym <SYM>            show symlink targets [default: true] [possible values: true, false]",
  "  -c, --collapse <COLLAPSE>  show dependent nodes as children of their principal nodes [default:",
  "                             true] [possible values: true, false]",
  "  -a, --align <ALIGN>        align items accounting for leading dots [default: true] [possible",
  "                             values: true, false]",
  "",
  "Filtering:",
  "  -t, --typ <TYPES>        the set of node types to include in the output [default: all] [possible",
  "                           values: dir, symlink, fifo, socket, block-device, char-device, file,",
  "                           none, all]",
  "  -I, --imp <IMP>          the importance cutoff to dim or hide unimportant files [default: 0]",
  "  -e, --exclude <EXCLUDE>  the pattern of files to selectively hide from the output",
  "  -o, --only <ONLY>        the pattern of files to exclusively show in the output",
  "",
  "Sorting:",
  "  -s, --sort <SORT_BASES>  the set of fields to sort by, trailing `_` reverses the direction",
  "                           [default: cat cname] [possible values: dev, ino, nlink, typ, cat, user,",
  "                           uid, group, gid, size, blocks, btime, ctime, mtime, atime, name, cname,",
  "                           ext, inode_, nlinks_, typ_, cat_, user_, uid_, group_, gid_, size_,",
  "                           blocks_, btime_, ctime_, mtime_, atime_, name_, cname_, ext_, none]",
  ""]

private def longHelp : String := String.intercalate "\n" [
  "pls is a prettier and powerful ls(1) for the pros.",
  "",
  "Read docs: https://pls.cli.rs/",
  "Get source: https://github.com/pls-rs/pls/",
  "Sponsor: https://github.com/sponsors/dhruvkb/",
  "",
  "Usage: executable [OPTIONS] [PATHS]...",
  "",
  "Arguments:",
  "  [PATHS]...",
  "          the paths to list, each of which may be a file or directory",
  "          ",
  "          [default: .]",
  "",
  "Options:",
  "  -h, --help",
  "          Print help (see a summary with '-h')",
  "",
  "  -V, --version",
  "          Print version",
  "",
  "Detail view:",
  "  -d, --det <DETAILS>",
  "          the data points to show about each node",
  "          ",
  "          [default: none]",
  "          [possible values: dev, ino, nlink, typ, perm, oct, user, uid, group, gid, size, blocks,",
  "          btime, ctime, mtime, atime, git, none, std, all]",
  "",
  "  -H, --header <HEADER>",
  "          show headers above columnar data",
  "          ",
  "          [default: true]",
  "          [possible values: true, false]",
  "",
  "  -u, --unit <UNIT>",
  "          the type of units to use for the node sizes",
  "          ",
  "          [default: binary]",
  "          [possible values: binary, decimal, none]",
  "",
  "Grid view:",
  "  -g, --grid <GRID>",
  "          display node names in multiple columns",
  "          ",
  "          [default: false]",
  "          [possible values: true, false]",
  "",
  "  -D, --down <DOWN>",
  "          display node names column-first",
  "          ",
  "          [default: false]",
  "          [possible values: true, false]",
  "",
  "Presentation:",
  "  -i, --icon <ICON>",
  "          display icons next to node names",
  "          ",
  "          [default: true]",
  "          [possible values: true, false]",
  "",
  "  -S, --suffix <SUFFIX>",
  "          display node type suffixes after the node name",
  "          ",
  "          [default: true]",
  "          [possible values: true, false]",
  "",
  "  -l, --sym <SYM>",
  "          show symlink targets",
  "          ",
  "          [default: true]",
  "          [possible values: true, false]",
  "",
  "  -c, --collapse <COLLAPSE>",
  "          show dependent nodes as children of their principal nodes",
  "          ",
  "          [default: true]",
  "          [possible values: true, false]",
  "",
  "  -a, --align <ALIGN>",
  "          align items accounting for leading dots",
  "          ",
  "          [default: true]",
  "          [possible values: true, false]",
  "",
  "Filtering:",
  "  -t, --typ <TYPES>",
  "          the set of node types to include in the output",
  "          ",
  "          [default: all]",
  "          [possible values: dir, symlink, fifo, socket, block-device, char-device, file, none, all]",
  "",
  "  -I, --imp <IMP>",
  "          the importance cutoff to dim or hide unimportant files",
  "          ",
  "          [default: 0]",
  "",
  "  -e, --exclude <EXCLUDE>",
  "          the pattern of files to selectively hide from the output",
  "",
  "  -o, --only <ONLY>",
  "          the pattern of files to exclusively show in the output",
  "",
  "Sorting:",
  "  -s, --sort <SORT_BASES>",
  "          the set of fields to sort by, trailing `_` reverses the direction",
  "          ",
  "          [default: cat cname]",
  "          [possible values: dev, ino, nlink, typ, cat, user, uid, group, gid, size, blocks, btime,",
  "          ctime, mtime, atime, name, cname, ext, inode_, nlinks_, typ_, cat_, user_, uid_, group_,",
  "          gid_, size_, blocks_, btime_, ctime_, mtime_, atime_, name_, cname_, ext_, none]",
  ""]

private inductive Key where
  | detail | header | unit | grid | down | icon | suffix | sym | collapse | align
  | nodeType | importance | hide | onlyShow | sortBy | help | version
  deriving BEq, Inhabited

private structure OptionDef where
  key : Key
  shortName : Char
  name : String
  metavar : String
  values : List String := []
  deriving Inhabited

private def allOptions : List OptionDef :=
  let b := ["true", "false"]
  [⟨.detail, 'd', "det", "DETAILS",
     ["dev","ino","nlink","typ","perm","oct","user","uid","group","gid","size",
      "blocks","btime","ctime","mtime","atime","git","none","std","all"]⟩,
   ⟨.header, 'H', "header", "HEADER", b⟩,
   ⟨.unit, 'u', "unit", "UNIT", ["binary","decimal","none"]⟩,
   ⟨.grid, 'g', "grid", "GRID", b⟩,
   ⟨.down, 'D', "down", "DOWN", b⟩,
   ⟨.icon, 'i', "icon", "ICON", b⟩,
   ⟨.suffix, 'S', "suffix", "SUFFIX", b⟩,
   ⟨.sym, 'l', "sym", "SYM", b⟩,
   ⟨.collapse, 'c', "collapse", "COLLAPSE", b⟩,
   ⟨.align, 'a', "align", "ALIGN", b⟩,
   ⟨.nodeType, 't', "typ", "TYPES",
     ["dir","symlink","fifo","socket","block-device","char-device","file","none","all"]⟩,
   ⟨.importance, 'I', "imp", "IMP", []⟩,
   ⟨.hide, 'e', "exclude", "EXCLUDE", []⟩,
   ⟨.onlyShow, 'o', "only", "ONLY", []⟩,
   ⟨.sortBy, 's', "sort", "SORT_BASES",
     ["dev","ino","nlink","typ","cat","user","uid","group","gid","size","blocks","btime",
      "ctime","mtime","atime","name","cname","ext","inode_","nlinks_","typ_","cat_","user_",
      "uid_","group_","gid_","size_","blocks_","btime_","ctime_","mtime_","atime_",
      "name_","cname_","ext_","none"]⟩,
   ⟨.help, 'h', "help", "", []⟩,
   ⟨.version, 'V', "version", "", []⟩]

private def OptionDef.display (p : OptionDef) : String :=
  "--" ++ p.name ++ (if p.metavar.isEmpty then "" else " <" ++ p.metavar ++ ">")

private def OptionDef.listOption (p : OptionDef) : Bool :=
  p.key == .detail || p.key == .nodeType || p.key == .sortBy

-- Jaro similarity, on characters (not UTF-8 bytes). The matching window
-- and the cutoff are both important for clap's short misspelling hints.
private def jaro (input candidate : String) : Float := Id.run do
  let a := input.toList.toArray
  let b := candidate.toList.toArray
  let n := a.size
  let m := b.size
  if n == 0 || m == 0 then return if n == m then 1 else 0
  let window := max n m / 2 - 1
  let mut mark := Array.replicate m false
  let mut left : Array Char := #[]
  for i in [:n] do
    for j in [i - window : min m (i + window + 1)] do
      if a[i]! == b[j]! && !mark[j]! then
        mark := mark.setIfInBounds j true
        left := left.push a[i]!
        break
  let count := left.size
  if count == 0 then return 0
  let mut atLeft := 0
  let mut diff := 0
  for j in [:m] do
    if mark[j]! then
      if b[j]! != left[atLeft]! then diff := diff + 1
      atLeft := atLeft + 1
  let f := fun (x : Nat) => x.toUInt64.toFloat
  return (f count / f n + f count / f m + f (count - diff / 2) / f count) / 3

private def similar (v : String) (possible : List String) : Option String := Id.run do
  let mut score : Float := 0.7
  let mut answer := none
  for w in possible do
    let f := jaro v w
    if f > 0.7 && f >= score then
      answer := some w
      score := f
  return answer

private def failWith (msg : String) : Output :=
  { err := "error: " ++ msg ++ "\n\nFor more information, try '--help'.\n", code := 2 }

private def showValues (p : OptionDef) : String :=
  if p.values.isEmpty then ""
  else "\n  [possible values: " ++ String.intercalate ", " p.values ++ "]"

private def missing (p : OptionDef) : Output :=
  failWith ("a value is required for '" ++ p.display ++ "' but none was supplied" ++ showValues p)

private def invalid (p : OptionDef) (value : String) (reason : String) : Output :=
  failWith ("invalid value '" ++ value ++ "' for '" ++ p.display ++ "'" ++ reason)

private def invalidEnum (p : OptionDef) (v : String) : Output :=
  let tip := match similar v p.values with
    | none => ""
    | some w => "\n\n  tip: a similar value exists: '" ++ w ++ "'"
  invalid p v (showValues p ++ tip)

private def defaultUsage : String := "Usage: executable [OPTIONS] [PATHS]..."

private def usage (used : List OptionDef) (hasPaths : Bool) : String :=
  if used.isEmpty && !hasPaths then defaultUsage
  else String.intercalate " " (["Usage:", "executable"] ++ used.map OptionDef.display ++
    [if hasPaths then "<PATHS>..." else "[PATHS]..."])

private def unexpected (flag : String) (tip usg : String) : Output :=
  failWith ("unexpected argument '" ++ flag ++ "' found\n\n  tip: " ++ tip ++ "\n\n" ++ usg)

private def passTip (flag : String) : String :=
  "to pass '" ++ flag ++ "' as a value, use '-- " ++ flag ++ "'"

private def unknownShort (c : Char) : Output :=
  let flag := "-" ++ String.singleton c
  unexpected flag (passTip flag) defaultUsage

private def unknownLong (name : String) (used : List OptionDef) (hasPaths : Bool) : Output :=
  let flag := "--" ++ name
  match (similar name (allOptions.map OptionDef.name)).bind
      (fun s => allOptions.find? (fun p => p.name == s)) with
  | none => unexpected flag (passTip flag) (usage used hasPaths)
  | some p =>
    let used := if used.any (fun o => o.key == p.key) then used else used ++ [p]
    unexpected flag ("a similar argument exists: '--" ++ p.name ++ "'") (usage used hasPaths)

private def unexpectedValue (p : OptionDef) (v : String) (prev : Bool) : Output :=
  let others := allOptions.filterMap (fun o => if o.metavar.isEmpty then none else some o.display)
  let paths := if prev then "<" ++ String.intercalate "|" ("PATHS" :: others) ++ ">"
               else "[PATHS]..."
  failWith ("unexpected value '" ++ v ++ "' for '" ++ p.display ++ "' found; no more were expected" ++
    "\n\nUsage: executable " ++ p.display ++ " " ++ paths)

private def parseMagnitude (negative : Bool) (acc : Nat) : List Char → Except String Nat
  | [] => .ok acc
  | c :: cs =>
    if c < '0' || c > '9' then .error "invalid digit found in string"
    else
      let x := acc * 10 + (c.toNat - '0'.toNat)
      let limit := if negative then 9223372036854775808 else 9223372036854775807
      if x > limit then .error (if negative then "number too small to fit in target type"
                                else "number too large to fit in target type")
      else parseMagnitude negative x cs

private def parseImportance (s : String) : Except String Int := do
  if s.isEmpty then throw "cannot parse integer from empty string"
  let (neg, ds) := match s.toList with
    | '-' :: ds => (true, ds)
    | '+' :: ds => (false, ds)
    | ds => (false, ds)
  if ds.isEmpty then throw "invalid digit found in string"
  let n ← parseMagnitude neg 0 ds
  let i := if neg then -Int.ofNat n else Int.ofNat n
  if i < -128 || i > 127 then throw (toString i ++ " is not in -128..=127")
  return i


-- Separate tokens can remain pending until the next option is recognized.
-- In particular, an unknown switch beats errors in that pending argument.
private inductive Token where
  | path (s : String)
  | flag (d : OptionDef) (attached : Option String) (longForm : Bool)
  | badShort (c : Char)
  | badLong (s : String)
  | endOptions

private def splitLong (cs : List Char) : String × Option String :=
  let n := cs.takeWhile (· != '=')
  (String.ofList n, match cs.drop n.length with
    | [] => none
    | _ :: rest => some (String.ofList rest))

private def tokenize (s : String) : Token :=
  match s.toList with
  | ['-', '-'] => .endOptions
  | '-' :: '-' :: rest =>
    let (name, arg) := splitLong rest
    match allOptions.find? (fun p => p.name == name) with
    | none => .badLong name
    | some p => .flag p arg true
  | '-' :: c :: rest =>
    match allOptions.find? (fun p => p.shortName == c) with
    | none => .badShort c
    | some p =>
      let v := match rest with
        | [] => none
        | '=' :: xs => some (String.ofList xs)
        | xs => some (String.ofList xs)
      .flag p (if p.metavar.isEmpty then none else v) false
  | _ => .path s

private structure Acc where
  opts : Opts := {}
  used : List OptionDef := []
  pathsRev : List String := []

private def Acc.has (a : Acc) (key : Key) : Bool := a.used.any (fun x => x.key == key)

private def remember (used : List OptionDef) (p : OptionDef) : List OptionDef :=
  if used.any (fun q => q.key == p.key) then
    if p.listOption then used else (used.filter (fun q => q.key != p.key)) ++ [p]
  else used ++ [p]

private abbrev Validator := String → Except String Unit

private def applyValue (regex : Validator) (a : Acc) (p : OptionDef) (v : String) :
    Except Output Acc := do
  if !p.values.isEmpty && !p.values.contains v then
    throw (if v.isEmpty then missing p else invalidEnum p v)
  let b := v == "true"
  let o := a.opts
  let listVal := fun old => if a.has p.key then v :: old else [v]
  let opts ← match p.key with
    | .detail => pure { o with det := listVal o.det }
    | .header => pure { o with header := b }
    | .unit => pure { o with unit := v }
    | .grid => pure { o with grid := b }
    | .down => pure { o with down := b }
    | .icon => pure { o with icon := b }
    | .suffix => pure { o with suffix := b }
    | .sym => pure { o with sym := b }
    | .collapse => pure { o with collapse := b }
    | .align => pure { o with align := b }
    | .nodeType => pure { o with typ := listVal o.typ }
    | .importance =>
      match parseImportance v with
      | .ok i => pure { o with imp := i }
      | .error msg => throw (invalid p v (": " ++ msg))
    | .hide | .onlyShow =>
      match regex v with
      | .error msg => throw (invalid p v (": " ++ msg))
      | .ok () =>
        pure (if p.key == .hide then { o with exclude := [v] } else { o with only := [v] })
    | .sortBy => pure { o with sort := listVal o.sort }
    | .help | .version => throw (unexpectedValue p v false)
  pure { a with opts, used := remember a.used p }

private inductive Pending where
  | idle
  | waiting (p : OptionDef)
  | valued (p : OptionDef) (v : String)
  | paths (rev : List String)

private def accumulatePaths (a : Acc) (rev : List String) : Except Output Acc :=
  if rev.contains "" then .error (failWith "a value is required for '[PATHS]...' but none was supplied")
  else .ok { a with pathsRev := rev ++ a.pathsRev }

private def flushPending (regex : Validator) (a : Acc) : Pending → Except Output Acc
  | .idle => .ok a
  | .waiting p => .error (missing p)
  | .valued p v => applyValue regex a p v
  | .paths rev => accumulatePaths a rev

private def usageWithPending (a : Acc) (name : String) : Pending → Output
  | .valued p _ => unknownLong name (remember a.used p) (!a.pathsRev.isEmpty)
  | .paths _ => unknownLong name a.used true
  | _ => unknownLong name a.used (!a.pathsRev.isEmpty)

private def finish (a : Acc) : Opts :=
  let o := a.opts
  { o with paths := a.pathsRev.reverse
           det := if a.has .detail then o.det.reverse else o.det
           typ := if a.has .nodeType then o.typ.reverse else o.typ
           sort := if a.has .sortBy then o.sort.reverse else o.sort }

private def parseArgs (regex : Validator) (a : Acc) (pending : Pending) :
    List String → Except Output Opts
  | [] => finish <$> flushPending regex a pending
  | arg :: more => do
    match tokenize arg with
    | .badShort c => throw (unknownShort c)
    | .badLong s => throw (usageWithPending a s pending)
    | .path s =>
      match pending with
      | .waiting p => parseArgs regex a (.valued p s) more
      | .paths rev => parseArgs regex a (.paths (s :: rev)) more
      | _ =>
        let next ← flushPending regex a pending
        parseArgs regex next (.paths [s]) more
    | .endOptions =>
      let next ← flushPending regex a pending
      finish <$> accumulatePaths next more.reverse
    | .flag p v longForm =>
      if p.metavar.isEmpty then
        if let some bad := v then
          throw (unexpectedValue p bad (!a.used.isEmpty || !a.pathsRev.isEmpty))
      let next ← flushPending regex a pending
      if p.key == .help then
        throw { out := if longForm then longHelp else shortHelp }
      if p.key == .version then throw { out := "pls 0.0.1-beta.9\n" }
      match v with
      | some x =>
        let updated ← applyValue regex next p x
        parseArgs regex updated .idle more
      | none => parseArgs regex next (.waiting p) more


-- The filtering options take byte-mode regular expressions. This pass checks
-- the argument and its source spans; it does not transform the expression or
-- decide which paths match it.
private structure Span where
  lo : Nat
  stop : Nat
  deriving Inhabited

private structure Fault where
  whereAt : Span
  reason : String
  other : Option Span := none
  deriving Inhabited

private def rxFault (lo stop : Nat) (msg : String) : Fault :=
  { whereAt := ⟨lo, stop⟩, reason := msg }

private def rxFail {α : Type} (lo stop : Nat) (msg : String) : Except Fault α :=
  .error (rxFault lo stop msg)

private def fill (c : Char) (n : Nat) := String.ofList (List.replicate n c)

private def markLine (ranges : List Span) : String :=
  let width := ranges.foldl (fun n r => max n (max (r.lo+1) r.stop)) 0
  String.ofList ((List.range width).map fun i =>
    if ranges.any (fun r => i >= r.lo && i < max r.stop (r.lo+1)) then '^' else ' ')

private def lineCol (cs : List Char) (offset : Nat) : Nat × Nat :=
  (cs.take offset).foldl (fun (line, col) c =>
    if c == '\n' then (line+1, 0) else (line, col+1)) (1,0)

private def renderFault (s : String) (e : Fault) : String := Id.run do
  let ranges := e.whereAt :: e.other.toList
  let start := "regex parse error:\n"
  if !s.contains '\n' then
    return start ++ "    " ++ s ++ "\n    " ++ markLine ranges ++ "\nerror: " ++ e.reason
  let border := fill '~' 79 ++ "\n"
  let lines := s.splitOn "\n"
  let lines := if s.endsWith "\n" then lines.dropLast else lines
  let places := ranges.map fun r => (lineCol s.toList r.lo, lineCol s.toList r.stop)
  let digits := (toString lines.length).length
  let mut parts := [start ++ border]
  for (line, i) in lines.zipIdx do
    let index := i+1
    let num := toString index
    let line := if line.endsWith "\r" then (line.dropEnd 1).toString else line
    parts := (fill ' ' (digits-num.length) ++ num ++ ": " ++ line ++ "\n") :: parts
    let marks := places.filterMap fun (lo, hi) =>
      if lo.1 == index && hi.1 == index then some ({lo := lo.2, stop := hi.2} : Span) else none
    if !marks.isEmpty then parts := (fill ' ' (digits+2) ++ markLine marks ++ "\n") :: parts
  parts := border :: parts
  for (lo, hi) in places do
    if lo.1 != hi.1 then
      parts := ("on line " ++ toString lo.1 ++ " (column " ++ toString (lo.2+1) ++
        ") through line " ++ toString hi.1 ++ " (column " ++ toString hi.2 ++ ")\n") :: parts
  return String.join parts.reverse ++ "error: " ++ e.reason

private structure RxMode where
  verbose : Bool := false
  unicode : Bool := false
  deriving Inhabited

private def rxSpace (c : Char) : Bool :=
  let n := c.toNat
  n == 32 || (9 <= n && n <= 13) || n == 133 || n == 160 || n == 5760 ||
    (8192 <= n && n <= 8202) || n == 8232 || n == 8233 || n == 8239 || n == 8287 || n == 12288

private def nextToken (a : Array Char) (i : Nat) (x : Bool) : Nat := Id.run do
  if !x then return i
  let mut comment := false
  for j in [i:a.size] do
    let c := a[j]!
    if comment then comment := c != '\n'
    else if c == '#' then comment := true
    else if !rxSpace c then return j
  return a.size

private def skipSpaces (a : Array Char) (start : Nat) : Nat := Id.run do
  for j in [start:a.size] do
    if !rxSpace a[j]! then return j
  return a.size

private def slice (a : Array Char) (i j : Nat) := String.ofList (a.extract i j).toList

private def charAt (a : Array Char) (i : Nat) : Char := a[i]?.getD '\x00'

private def hexDigit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if c >= 'a' && c <= 'f' then some (10 + c.toNat - 'a'.toNat)
  else if c >= 'A' && c <= 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

private structure ReadAtom where
  stop : Nat
  literal : Option Nat := none
  deferred : Option Fault := none
  deriving Inhabited

private def incomplete := "incomplete escape sequence, reached end of pattern prematurely"

private def hexEscape (a : Array Char) (i : Nat) (mode : RxMode) (inClass : Bool) :
    Except Fault ReadAtom := do
  let kind := a[i+1]!
  let pos := nextToken a (i+2) mode.verbose
  let brace := charAt a pos == '{'
  let digits := if kind == 'x' then 2 else if kind == 'u' then 4 else 8
  let first := if brace then nextToken a (pos+1) mode.verbose else pos
  let mut atPos := first
  let mut val := 0
  let mut count := 0
  for j in [first:a.size] do
    if j < atPos then continue
    let c := a[j]!
    if brace && c == '}' then break
    let some d := hexDigit c | rxFail j (j+1) "invalid hexadecimal digit"
    val := min 0x110000 (val*16+d)
    count := count+1
    atPos := if !brace && count == digits then j+1 else nextToken a (j+1) mode.verbose
    if !brace && count == digits then break
  if brace && atPos == a.size then rxFail pos atPos incomplete
  if !brace && count != digits then rxFail atPos atPos incomplete
  if brace && count == 0 then rxFail pos (atPos+1) "hexadecimal literal empty"
  if val >= 0x110000 || (0xd800 <= val && val <= 0xdfff) then
    rxFail first atPos "hexadecimal literal is not a Unicode scalar value"
  let stop := if brace then atPos+1 else atPos
  let noUnicode := inClass && !mode.unicode && (brace || kind != 'x') && val >= 128
  return { stop, literal := some val, deferred :=
    if noUnicode then some (rxFault i stop "Unicode not allowed here") else none }

private def specialBoundary (a : Array Char) (i after : Nat) (verbose : Bool) : Except Fault Nat := do
  let brace := nextToken a after verbose
  if charAt a brace != '{' then return after
  let first := nextToken a (brace+1) verbose
  if first == a.size then
    rxFail i first ("found either the beginning of a special word boundary or a bounded repetition on " ++
      "a \\b with an opening brace, but no closing brace")
  if !(a[first]!.isAlpha || a[first]! == '-') then return after
  let mut chars := []
  let mut endName := first
  for j in [first:a.size] do
    if j < endName then continue
    let c := a[j]!
    if !(c.isAlpha || c == '-') then break
    chars := c :: chars
    endName := nextToken a (j+1) verbose
  if charAt a endName != '}' then
    rxFail brace endName "special word boundary assertion is either unclosed or contains an invalid character"
  if !["start","end","start-half","end-half"].contains (String.ofList chars.reverse) then
    rxFail first endName ("unrecognized special word boundary assertion, valid choices are: " ++
      "start, end, start-half or end-half")
  return endName+1

private def readEscape (a : Array Char) (i : Nat) (mode : RxMode) (inClass : Bool) :
    Except Fault ReadAtom := do
  let k := i+1
  if k >= a.size then rxFail i k incomplete
  let c := a[k]!
  let stop := k+1
  if c.isDigit then rxFail i stop "backreferences are not supported"
  if "xuU".contains c then return ← hexEscape a i mode inClass
  if "pP".contains c then
    let p := nextToken a stop mode.verbose
    if p >= a.size then rxFail p p incomplete
    if charAt a p == '\\' then rxFail p (p+1) "invalid Unicode character class"
    let brace := a[p]! == '{'
    let mut hi := p+1
    if brace then
      for j in [hi:a.size] do
        if a[j]! == '}' then break
        hi := j+1
      if hi == a.size then rxFail hi hi incomplete
      hi := hi+1
    let badSingle := !brace && !"CLMNPSZ".contains a[p]!.toUpper
    let deferred := if !mode.unicode then some (rxFault i hi "Unicode not allowed here")
      else if badSingle || (brace && hi == p+2) then some (rxFault i hi "Unicode property not found")
      else none
    return {stop := hi, deferred}
  if "AzbB<>".contains c then
    if inClass then rxFail i stop "invalid escape sequence found in character class"
    let endPos ← if c == 'b' then specialBoundary a i stop mode.verbose else pure stop
    return {stop := endPos}
  if "dDsSwW".contains c then return {stop}
  let n := match c with
    | 'n' => 10 | 'r' => 13 | 't' => 9 | 'f' => 12 | 'v' => 11 | 'a' => 7
    | _ => c.toNat
  if c.toNat >= 128 || (c.isAlpha && !"nrtfva".contains c) then
    rxFail i stop "unrecognized escape sequence"
  return {stop, literal := some n}

private def countDecimal (a : Array Char) (start : Nat) (verbose : Bool) :
    Except Fault (Nat × Nat) := do
  let first := nextToken a (skipSpaces a start) verbose
  if !(charAt a first).isDigit then rxFail first first "repetition quantifier expects a valid decimal"
  let mut val := 0
  let mut pos := first
  for j in [first:a.size] do
    if j < pos then continue
    if !a[j]!.isDigit then break
    val := min 4294967296 (val * 10 + a[j]!.toNat - 48)
    pos := nextToken a (j+1) verbose
  if val > 4294967295 && pos < a.size then rxFail first pos "decimal literal invalid"
  return (val, skipSpaces a pos)

private def counted (a : Array Char) (i : Nat) (x : Bool) : Except Fault Nat := do
  let start := nextToken a (skipSpaces a (i+1)) x
  let unclosed := "unclosed counted repetition"
  if start >= a.size then rxFail i start unclosed
  let (lo, j) ← countDecimal a start x
  if charAt a j == '}' then return j+1
  if charAt a j != ',' then rxFail i j unclosed
  let k := nextToken a (j+1) x
  if k == a.size then rxFail i k unclosed
  if charAt a k == '}' then return k+1
  let (hi, endPos) ← countDecimal a k x
  if charAt a endPos != '}' then rxFail i endPos unclosed
  if lo > hi then rxFail i (endPos+1) "invalid repetition count range, the start must be <= the end"
  return endPos+1


private def classHeader (a : Array Char) (i : Nat) (x : Bool) : Span × Nat := Id.run do
  let mut k := nextToken a (i+1) x
  if charAt a k == '^' then k := nextToken a (k+1) x
  let before := k
  for j in [k:a.size] do
    if j < k then continue
    if a[j]! != '-' then break
    k := nextToken a (j+1) x
  let dash := before != k
  if !dash && charAt a k == ']' then k := nextToken a (k+1) x
  return (⟨i, if dash && k == a.size then i+1 else k⟩, k)

private def classLiteral (a : Array Char) (i : Nat) (m : RxMode) : Except Fault ReadAtom :=
  if charAt a i == '\\' then readEscape a i m true
  else
    let n := (charAt a i).toNat
    .ok { stop := i+1, literal := some n, deferred :=
       if !m.unicode && n >= 128 then some (rxFault i (i+1) "Unicode not allowed here") else none }

private def readClass (a : Array Char) (i : Nat) (m : RxMode) : Except Fault ReadAtom := do
  let (initial, s) := classHeader a i m.verbose
  let mut stack := [initial]
  let mut pos := s
  let mut deferred : Option Fault := none
  for j in [s:a.size] do
    if j < pos then continue
    let n := nextToken a j m.verbose
    if j < n then
      pos := n
      continue
    let c := a[j]!
    if c == ']' then
      stack := stack.drop 1
      if stack.isEmpty then return { stop := j+1, deferred }
      pos := j+1
    else if c == '[' then
      let (h, k) := classHeader a j m.verbose
      stack := h :: stack
      pos := k
    else if "-~&".contains c && charAt a (j+1) == c then
      pos := j+2
    else
      let left ← classLiteral a j m
      if deferred.isNone then deferred := left.deferred
      let dash := nextToken a left.stop m.verbose
      let rightPos := nextToken a (dash+1) m.verbose
      if charAt a dash == '-' && rightPos < a.size && charAt a rightPos != ']' &&
          charAt a rightPos != '-' then
        let right ← classLiteral a rightPos m
        let some l := left.literal | rxFail j left.stop "invalid range boundary, must be a literal"
        let some r := right.literal | rxFail rightPos right.stop "invalid range boundary, must be a literal"
        if l > r then rxFail j right.stop "invalid character class range, the start must be <= the end"
        if deferred.isNone then deferred := right.deferred
        pos := right.stop
      else pos := left.stop
  let h := stack.headD initial
  rxFail h.lo h.stop "unclosed character class"

private def duplicate (first second : Span) (msg : String) : Fault :=
  { whereAt := second, other := some first, reason := msg }

private structure GroupHeader where
  stop : Nat
  scopedGroup : Bool := true
  mode : RxMode
  capture : Option (String × Span) := none

private def captureName (a : Array Char) (start : Nat) :
    Except Fault (String × Span) := do
  for j in [start:a.size] do
    let c := a[j]!
    if c == '>' then
      if j == start then rxFail j (j+1) "empty capture group name"
      return (slice a start j, ⟨start, j⟩)
    let letter := c.isAlpha || c == '_' || (c.toNat >= 128 && !rxSpace c)
    if !letter && (j == start || !(c.isDigit || ".[]".contains c)) then
      rxFail j (j+1) "invalid capture group character"
  rxFail a.size a.size "unclosed capture group name"

private def readFlags (a : Array Char) (start : Nat) (mode : RxMode) : Except Fault GroupHeader := do
  let mut neg := false
  let mut seen : List (Char × Nat) := []
  let mut m := mode
  for j in [start:a.size] do
    let c := a[j]!
    if c == ')' || c == ':' then
      if seen.head?.map Prod.fst == some '-' then rxFail (j-1) j "dangling flag negation operator"
      return {stop := j+1, scopedGroup := c == ':', mode := m}
    if !"-imsUuxR".contains c then rxFail j (j+1) "unrecognized flag"
    if let some (_, prev) := seen.find? (fun v => v.1 == c) then
      throw (duplicate ⟨prev,prev+1⟩ ⟨j,j+1⟩
        (if c == '-' then "flag negation operator repeated" else "duplicate flag"))
    seen := (c, j) :: seen
    if c == '-' then neg := true
    if c == 'x' then m := { m with verbose := !neg }
    if c == 'u' then m := { m with unicode := !neg }
  rxFail a.size a.size "expected flag but got end of regex"

private def missingExpression := "repetition operator missing expression"

private def readGroup (a : Array Char) (i : Nat) (m : RxMode) : Except Fault GroupHeader := do
  let q := nextToken a (i+1) m.verbose
  if charAt a q != '?' then return { stop := q, mode := m }
  let tag := q+1
  let c := charAt a tag
  if tag == a.size then rxFail i (i+1) "unclosed group"
  if c == ')' then rxFail q tag missingExpression
  let behind := c == '<' && "=!".contains (charAt a (tag+1))
  if c == '=' || c == '!' || behind then
    rxFail i (if behind then tag+2 else tag+1)
      "look-around, including look-ahead and look-behind, is not supported"
  if c == '<' || (c == 'P' && charAt a (tag+1) == '<') then
    let cap ← captureName a (if c == '<' then tag+1 else tag+2)
    return { stop := cap.2.stop+1, mode := m, capture := some cap }
  readFlags a tag m

private def checkSyntax (a : Array Char) : Except Fault Unit := do
  let mut groups : List (Nat × RxMode) := []
  let mut names : List (String × Span) := []
  let mut m : RxMode := {}
  let mut pos := 0
  let mut previous := false
  let mut deferred : Option Fault := none
  for i in [:a.size] do
    if i < pos then continue
    let k := nextToken a i m.verbose
    if k > i then
      pos := k
      continue
    match a[i]! with
    | '(' =>
      let g ← readGroup a i m
      if let some (name, place) := g.capture then
        if let some (_, used) := names.find? (fun x => x.1 == name) then
          throw (duplicate used place "duplicate capture group name")
        names := (name, place) :: names
      if g.scopedGroup then groups := (i, m) :: groups
      pos := g.stop
      previous := false
      m := g.mode
    | ')' =>
      let (_, saved) :: rest := groups | rxFail i (i+1) "unopened group"
      groups := rest
      m := saved
      previous := true
    | '|' => previous := false
    | '*' | '+' | '?' | '{' =>
      if !previous then rxFail i (i+1) missingExpression
      if a[i]! == '{' then pos ← counted a i m.verbose
    | '\\' | '[' =>
      let atom ← if a[i]! == '[' then readClass a i m else readEscape a i m false
      pos := atom.stop
      if deferred.isNone then deferred := atom.deferred
      previous := true
    | _ => previous := true
  if let (i, _) :: _ := groups then rxFail i (i+1) "unclosed group"
  if let some err := deferred then throw err
  return ()

private def validatePattern (s : String) : Except String Unit :=
  match checkSyntax s.toList.toArray with
  | .ok () => .ok ()
  | .error e => .error (renderFault s e)

-- argv excludes argv[0]. Help and version bypass the listing just like errors,
-- but with stdout populated and exit code zero. Layout is not part of parsing.
def parse (args : List String) : Except Pls.Types.Output Pls.Types.Opts :=
  parseArgs validatePattern {} .idle args

end Pls.Cli
