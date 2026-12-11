import Xz.Types
import Xz.Display
namespace Xz.Args

open Xz.Types

private def progName : String := "/workspace/executable"
private def diag (msg : String) : String := progName ++ ": " ++ msg ++ "\n"

private abbrev Reply := Except String

private def u32 : Nat := 4294967295
private def u64 : Nat := 18446744073709551615

private def startsNumber (s : String) : Bool :=
  match s.toList with
  | c :: _ => c.isDigit
  | [] => false

private def splitFirst (s : String) (p : Char → Bool) : String × Option String :=
  let (a, b) := s.toList.span (!p ·)
  (String.ofList a, b.tail?.map String.ofList)

private def scale (s : String) : Option Nat :=
  match s with
  | "" => some 1
  | "KiB" | "Ki" | "k" | "kB" | "K" | "KB" => some 1024
  | "MiB" | "Mi" | "m" | "mB" | "M" | "MB" => some 1048576
  | "GiB" | "Gi" | "g" | "gB" | "G" | "GB" => some 1073741824
  | _ => none

private inductive NumIssue where
  | digits | unit (bad : String) | range

-- Saturate rather than build a bignum proportional to an overlong decimal.
private def uint (s : String) (lo hi : Nat) : Except NumIssue Nat := do
  if (s.trimAsciiStart.toString) == "max" then return hi
  let (ds, suf) := (s.toList.dropWhile Char.isWhitespace).span Char.isDigit
  if ds.isEmpty then throw .digits
  let n := ds.foldl (fun a c => min (a * 10 + (c.toNat - '0'.toNat)) (hi + 1)) 0
  let some k := scale (String.ofList suf) | throw (.unit (.ofList suf))
  let x := n * k
  if x < lo || x > hi then throw .range
  return x

private def number (name s : String) (lo hi : Nat) : Reply Nat :=
  match uint s lo hi with
  | .ok n => .ok n
  | .error .digits => .error (diag (s ++ ": Value is not a non-negative decimal integer"))
  | .error (.unit x) => .error (diag (x ++ ": Invalid multiplier suffix") ++
      diag "Valid suffixes are 'KiB' (2^10), 'MiB' (2^20), and 'GiB' (2^30).")
  | .error .range => .error (diag ("Value of the option '" ++ name ++
      "' must be in the range [" ++ toString lo ++ ", " ++ toString hi ++ "]"))

private def descriptor (s : String) : Option (Nat × Bool) := do
  let d :: mods := s.toList | none
  if !d.isDigit || !(mods.all (· == 'e')) then none
  else some (d.toNat - '0'.toNat, !mods.isEmpty)

private def defaultMf (preset : Nat) (extreme : Bool) : String :=
  if extreme || preset ≥ 4 then "bt4" else if preset == 0 then "hc3" else "hc4"

private structure Coding where
  level : Nat := 6
  extreme : Bool := false
  lc : Nat := 3
  lp : Nat := 0
  pb : Nat := 2
  dict : Nat := 0  -- no explicit override; use Types.presetDict
  mf : String := "bt4"
  nice : Nat := 64
  start : Nat := 0
  dist : Nat := 1
  deriving Repr

private def codingPreset (n : Nat) (e : Bool) : Coding :=
  { level := n, extreme := e, mf := defaultMf n e }

private def bcjNames : List String :=
  ["x86", "arm", "armthumb", "arm64", "powerpc", "ia64", "sparc", "riscv"]

private def isLz (name : String) : Bool := name == "lzma1" || name == "lzma2"
private def isFilter (name : String) : Bool :=
  isLz name || name == "delta" || bcjNames.contains name

private structure Entry where
  name : String
  value : String
  deriving Repr

private structure FilterDesc where
  name : String
  raw : String
  opts : List Entry
  coding : Coding
  deriving Repr

private inductive FilterIssue where
  | pair (input : String)
  | key (name : String)
  | enum (value : String)
  | preset (value : String)
  | num (key val : String) (lo hi : Nat) (e : NumIssue)
  | contexts
  | matchLen (minLen : Nat)
  | detail (msg : String)
  | noFilter | unknownFilter | tooMany | badOrder | presetFlag

private def filterNum (opt : Entry) (lo hi : Nat) : Except FilterIssue Nat :=
  (uint opt.value lo hi).mapError (.num opt.name opt.value lo hi ·)

private def applyLz (c : Coding) (o : Entry) : Except FilterIssue Coding := do
  match o.name with
  | "preset" =>
    let some (n, e) := descriptor o.value | throw (.preset o.value)
    return codingPreset n e
  | "lc" => return {c with lc := ← filterNum o 0 4}
  | "lp" => return {c with lp := ← filterNum o 0 4}
  | "pb" => return {c with pb := ← filterNum o 0 4}
  | "dict" => return {c with dict := ← filterNum o 4096 1610612736}
  | "mf" =>
    if !(["hc3", "hc4", "bt2", "bt3", "bt4"].contains o.value) then throw (.enum o.value)
    return {c with mf := o.value}
  | "mode" =>
    if !(["normal", "fast"].contains o.value) then throw (.enum o.value)
    return c
  | "nice" => return {c with nice := ← filterNum o 2 273}
  | "depth" =>
    let _ ← filterNum o 0 u32
    return c
  | _ => throw (.key o.name)

private def applyFilter (name : String) (c : Coding) (o : Entry) : Except FilterIssue Coding := do
  if isLz name then return ← applyLz c o
  if name == "delta" && o.name == "dist" then
    return {c with dist := ← filterNum o 1 256}
  if bcjNames.contains name && o.name == "start" then
    return {c with start := ← filterNum o 0 u32}
  throw (.key o.name)

private def validCoding (c : Coding) : Except FilterIssue Unit := do
  if c.lc + c.lp > 4 then throw .contexts
  return ()

private abbrev Located := Except (Nat × FilterIssue)

-- Offsets in a diagnostic refer to UTF-8 bytes, not the number of options.
private def readOptions (name raw : String) (offset : Nat) (whole : Bool := false) : Located FilterDesc := do
  let mut c : Coding := {}
  let mut entries := []
  let mut pos := offset
  for part in raw.splitOn "," do
    if !part.isEmpty then
      let (k, v?) := splitFirst part (· == '=')
      let some v := v? | throw (pos, .pair raw)
      let startVal := pos + k.utf8ByteSize + 1
      if whole then
        if k.isEmpty then throw (pos,.pair raw)
        if !(if isLz name then ["preset","dict","lc","lp","pb","mode","mf","nice","depth"].contains k
            else if name == "delta" then k == "dist" else k == "start") then throw (pos,.key k)
      if v.isEmpty then
        if whole then throw (startVal,.detail "Option value cannot be empty")
        else throw (pos, .pair raw)
      let mut val := v
      if whole && !(["mf","mode","preset"].contains k) then
        let (ds,suff) := v.toList.span Char.isDigit
        if ds.isEmpty then throw (startVal,.detail "Value is not a non-negative decimal integer")
        if !suff.isEmpty then
          if !(k == "dict" || k == "start") then throw (startVal+ds.length,.detail "This option does not support any multiplier suffixes")
          let suffix := String.ofList suff
          let normalized := match suffix.toList with
            | h::t => String.ofList (h.toUpper :: t)
            | [] => ""
          if (scale normalized).isNone then throw (startVal+ds.length,.detail "Invalid multiplier suffix (KiB, MiB, or GiB)")
          val := String.ofList ds ++ normalized
      if whole && k == "preset" && startsNumber v && (descriptor v).isNone then
        throw (startVal+1+((v.toList.drop 1).takeWhile (· == 'e')).length,.presetFlag)
      let ent := Entry.mk k val
      c ← (applyFilter name c ent).mapError fun issue =>
        let loc := match issue with
          | .key _ => pos
          | _ => pos + k.utf8ByteSize + 1
        (loc, issue)
      entries := ent :: entries
    pos := pos + part.utf8ByteSize + 1
  (validCoding c).mapError (fun issue => (offset + raw.utf8ByteSize, issue))
  return ⟨name, raw, entries.reverse, c⟩

private def readBlocks (s : String) : Reply (List (Nat × Nat)) := do
  let mut acc : List (Nat × Nat) := []
  for word in s.splitOn "," do
    if let some (_, 0) := acc.head? then
      throw (diag "0 can only be used as the last element in --block-list")
    if word == "" then
      let some previous := acc.head? | throw (diag (s ++ ": Invalid argument to --block-list"))
      acc := previous :: acc
    else
      let (front, rest) := if word.toList[1]? == some ':' && startsNumber word then splitFirst word (· == ':') else (word, none)
      let (chain, size) ← match rest with
        | none => pure (0, front)
        | some sz => do
          if sz.isEmpty then throw (diag ("In --block-list, block size is missing after filter chain number '" ++ word ++ "'"))
          let i ← number "filter chain number" front 0 9
          pure (i, sz)
      let n ← number "block-list" size 0 u64
      acc := (chain, n) :: acc
  return acc.reverse


private def parseWhole (s : String) (numbered : Bool := false) : Located (List FilterDesc) := do
  let bare := s.trimAscii.toString
  if bare == "" then throw (s.utf8ByteSize, .noFilter)
  let presetWord := if bare.startsWith "-" then (bare.drop 1).toString else bare
  if startsNumber presetWord then
    let leading := (s.toList.takeWhile (· == ' ')).length
    if presetWord.contains ' ' then throw (leading,.preset presetWord)
    let some (n, e) := descriptor presetWord | throw (leading+(if bare.startsWith "-" then 1 else 0)+1+((presetWord.toList.drop 1).takeWhile (· == 'e')).length,.presetFlag)
    return [⟨"lzma2", "preset=" ++ presetWord, [⟨"preset", presetWord⟩], codingPreset n e⟩]
  if bare == "--" || s.endsWith "--" then throw (s.utf8ByteSize,.detail "Filter name is missing")
  if s.contains "-- " then
    throw (((s.splitOn "-- ").head?.getD "").utf8ByteSize+2,.detail "Filter name is missing")
  let mut rev : List FilterDesc := []
  let mut start := 0
  for word in (s.replace "--" "  ").splitOn " " do
    if !word.isEmpty then
      if rev.length == 4 then throw (if (s.take start).toString.endsWith "--" then start-2 else start, .tooMany)
      let (name, opts) := splitFirst word (fun ch => ch == ':' || ch == '=')
      if !isFilter name then throw (start, .unknownFilter)
      if numbered && name == "lzma1" then throw (start,.detail "This filter cannot be used in the .xz format")
      let f ← readOptions name (opts.getD "") (start + name.utf8ByteSize + 1) true
      rev := f :: rev
    start := start + word.utf8ByteSize + 1
  let last :: pre := rev | throw (s.utf8ByteSize, .noFilter)
  if !isLz last.name || pre.any (fun d => isLz d.name) then throw (s.utf8ByteSize, .badOrder)
  return rev.reverse

private def issueText (issue : FilterIssue) : String :=
  match issue with
  | .detail msg => msg
  | .noFilter => "Empty string is not allowed, try '6' if a default value is needed"
  | .unknownFilter => "Unknown filter name"
  | .tooMany => "The maximum number of filters is four"
  | .badOrder => "Invalid filter chain ('lzma2' missing at the end?)"
  | .presetFlag => "Unsupported flag in the preset"
  | .pair _ => "Options must be 'name=value' pairs separated with commas"
  | .key _ => "Unknown option name"
  | .enum _ => "Invalid option value"
  | .preset _ => "Unsupported preset"
  | .num _ _ _ _ .range => "Value out of range"
  | .num _ _ _ _ (.unit _) => "Invalid multiplier suffix (KiB, MiB, or GiB)"
  | .num _ _ _ _ .digits => "Value is not a non-negative decimal integer"
  | .contexts => "The sum of lc and lp must not exceed 4"
  | .matchLen _ => "The match finder requires a greater nice length"

private def oldFilterError (issue : FilterIssue) : String :=
  match issue with
  | .pair val => diag (val ++ ": Options must be 'name=value' pairs separated with commas")
  | .key k => diag (k ++ ": Invalid option name")
  | .enum v => diag (v ++ ": Invalid option value")
  | .preset v => diag ("Unsupported LZMA1/LZMA2 preset: " ++ v)
  | .num k v lo hi _ => match number k v lo hi with
    | .ok _ => diag "Invalid option value"
    | .error msg => msg
  | .contexts => diag "The sum of lc and lp must not exceed 4"
  | .matchLen n => diag ("The selected match finder requires at least nice=" ++ toString n)
  | _ => diag (issueText issue)

private def wholeError (name val : String) (pos : Nat) (issue : FilterIssue) : String :=
  diag ("Error in --" ++ name ++ "=FILTERS option:") ++ diag val ++
  diag ((String.ofList (List.replicate (min pos val.utf8ByteSize) ' ')) ++ "^") ++ diag (issueText issue)


private def numberedChains : List String := (List.range 9).map fun n => "filters" ++ toString (n+1)

private def longNames : List String :=
  ["compress", "decompress", "uncompress", "test", "list", "keep", "force",
   "stdout", "to-stdout", "no-sync", "single-stream", "no-sparse", "suffix", "files", "files0",
   "format", "check", "ignore-check", "extreme", "threads",
   "block-size", "block-list", "flush-timeout", "fast", "best", "memlimit-compress", "memlimit-decompress",
   "memlimit-mt-decompress", "memlimit", "memory", "no-adjust",
   "lzma1", "lzma2", "delta"] ++ bcjNames ++ ["filters"] ++ numberedChains ++
   ["filters-help", "quiet", "verbose", "no-warn", "robot", "info-memory",
    "help", "long-help", "version"]

private def canonical : String → String
  | "uncompress" => "decompress"
  | "to-stdout" => "stdout"
  | "fast" => "0"
  | "best" => "9"
  | "memory" => "memlimit"
  | other => other

private def shortName (ch : Char) : Option String :=
  match ch with
  | 'z' => some "compress"
  | 'd' => some "decompress"
  | 't' => some "test"
  | 'l' => some "list"
  | 'k' => some "keep"
  | 'f' => some "force"
  | 'c' => some "stdout"
  | 'S' => some "suffix"
  | 'F' => some "format"
  | 'C' => some "check"
  | 'e' => some "extreme"
  | 'T' => some "threads"
  | 'M' => some "memlimit"
  | 'q' => some "quiet"
  | 'v' => some "verbose"
  | 'Q' => some "no-warn"
  | 'h' => some "help"
  | 'H' => some "long-help"
  | 'V' => some "version"
  | c => if c.isDigit then some (String.singleton c) else none

private inductive ArgKind where
  | flag | required | optional
  deriving BEq

private def kind (key : String) : ArgKind :=
  if ["threads", "suffix", "format", "check", "block-list", "block-size", "flush-timeout",
      "memlimit", "memlimit-compress", "memlimit-decompress", "memlimit-mt-decompress",
      "filters"].contains key || numberedChains.contains key then .required
  else if key == "files" || key == "files0" || isFilter key then .optional
  else .flag

private inductive ScanStep (S : Type) where
  | next (s : S)
  | need (s : S) (key : String) (missing : String)

private structure Scanner (S : Type) where
  option : S → String → Option String → Reply S
  operand : S → String → S
  finished : S → Bool
  badSyntax : S → String → String

private def scanLong {S : Type} (act : Scanner S) (s : S) (word : String) : Reply (ScanStep S) := do
  let arg := (word.drop 2).toString
  let (key, v) := splitFirst arg (· == '=')
  let name ← if longNames.contains key then pure key else do
    let hits := longNames.filter (fun n => n.startsWith key)
    match hits with
    | [] => throw (act.badSyntax s ("unrecognized option '" ++ word ++ "'"))
    | n :: rest =>
      if !key.isEmpty && rest.all (fun m => canonical n == canonical m) then pure n
      else throw (act.badSyntax s ("option '" ++ word ++ "' is ambiguous; possibilities:" ++
        String.join (hits.map (fun m => " '--" ++ m ++ "'"))))
  let id := canonical name
  match kind id, v with
  | .flag, some _ =>
    throw (act.badSyntax s ("option '--" ++ name ++ "' doesn't allow an argument"))
  | .required, none =>
    return .need s id ("option '--" ++ name ++ "' requires an argument")
  | _, val => return .next (← act.option s id val)

private def scanShort {S : Type} (act : Scanner S) (s : S) : List Char → Reply (ScanStep S)
  | [] => .ok (.next s)
  | ch :: more => do
    let some key := shortName ch |
      throw (act.badSyntax s ("invalid option -- '" ++ String.singleton ch ++ "'"))
    if kind key == .required then
      if more.isEmpty then
        return .need s key ("option requires an argument -- '" ++ String.singleton ch ++ "'")
      return .next (← act.option s key (some (String.ofList more)))
    let next ← act.option s key none
    if act.finished next then return .next next
    scanShort act next more

-- An operand need not be last. Required option arguments consume one whole
-- word (even "--"); optional arguments can only be supplied after '='.
private def scan {S : Type} (act : Scanner S) (s : S) : List String → Reply (S × List String)
  | [] => .ok (s, [])
  | word :: rest => do
    if word == "--" then return (rest.foldl act.operand s, [])
    let step ← if word.startsWith "--" then scanLong act s word
      else if word.startsWith "-" && word != "-" then scanShort act s (word.toList.drop 1)
      else pure (.next (act.operand s word))
    match step with
    | .next s' => if act.finished s' then return (s', rest) else scan act s' rest
    | .need s' key missing =>
      match rest with
      | [] => throw (act.badSyntax s' missing)
      | arg :: more =>
        let s'' ← act.option s' key (some arg)
        if act.finished s'' then return (s'', more) else scan act s'' more


private inductive Memory where
  | bytes (n : Nat) | percent (n : Nat)
  deriving Repr

private def memValue (name s : String) : Reply Memory := do
  if s.endsWith "%" then return .percent (← number (name ++ "%") (s.dropEnd 1).toString 1 100)
  return .bytes (← number name s 0 u64)

-- Preserve distinctions needed until end of scanning (notably -T1 vs -T+1,
-- no --files vs --files without a value, and preset vs whole-chain syntax).
private structure Options where
  mode : String := "compress"
  format : String := "auto"
  check : String := "crc64"
  stdout : Bool := false
  keep : Bool := false
  force : Bool := false
  singleStream : Bool := false
  noWarn : Bool := false
  noSparse : Bool := false
  noSync : Bool := false
  noAdjust : Bool := false
  robot : Bool := false
  ignoreCheck : Bool := false
  verb : Nat := 2
  info : String := ""
  revFiles : List String := []
  fileSource : Option (Option String × Bool) := none
  suffix : Option String := none
  threads : Nat := 0
  forceSingle : Bool := false
  blockSize : Nat := 0
  blockList : List (Nat × Nat) := []
  flushTimeout : Nat := 0
  memC : Memory := .bytes 0
  memD : Memory := .bytes 0
  memMT : Memory := .bytes 0
  cod : Coding := {}
  filters : List FilterDesc := []
  whole : Bool := false
  numbered : List (Nat × List FilterDesc) := []

private def chooseLevel (s : Options) (n : Nat) (e : Bool) : Options :=
  {s with cod := codingPreset n e, filters := [], whole := false}

private def setIndividual (s : Options) (name val : String) : Reply Options := do
  let fs := if s.whole then [] else s.filters
  let f ← (readOptions name val 0).mapError (fun (_, err) => oldFilterError err)
  if fs.length ≥ 4 then throw (diag "Maximum number of filters is four")
  return {s with
    filters := fs ++ [f]
    whole := false
    cod := if isLz name then f.coding else if fs.isEmpty then {} else s.cod}

private def setWhole (s : Options) (name val : String) : Reply Options := do
  let fs ← (parseWhole val (name != "filters")).mapError (fun (pos, err) => wholeError name val pos err)
  if name == "filters" then
    return {s with filters := fs, whole := true, cod := (fs.getLast?.map (·.coding)).getD {}}
  let n := (name.drop 7).toString.toNat?.getD 0
  return {s with numbered := (n, fs) :: s.numbered.filter (fun p => p.1 != n)}

private def setValue (s : Options) (key : String) (v? : Option String) : Reply Options := do
  let v := v?.getD ""
  match key with
  | "compress" | "decompress" | "test" | "list" => return {s with mode := key}
  | "help" | "long-help" | "version" | "info-memory" | "filters-help" => return {s with info := key}
  | "stdout" => return {s with stdout := true}
  | "force" => return {s with force := true}
  | "keep" => return {s with keep := true}
  | "single-stream" => return {s with singleStream := true}
  | "no-sparse" => return {s with noSparse := true}
  | "no-sync" => return {s with noSync := true}
  | "ignore-check" => return {s with ignoreCheck := true}
  | "no-adjust" => return {s with noAdjust := true}
  | "no-warn" => return {s with noWarn := true}
  | "robot" => return {s with robot := true}
  | "quiet" => return {s with verb := s.verb - 1}
  | "verbose" => return {s with verb := min 4 (s.verb + 1)}
  | "extreme" => return chooseLevel s (if s.filters.isEmpty then s.cod.level else 6) true
  | "format" =>
    if !(["auto", "xz", "lzma", "alone", "raw", "lzip"].contains v) then
      throw (diag (v ++ ": Unknown file format type"))
    return {s with format := if v == "alone" then "lzma" else v}
  | "check" =>
    if !(["none", "crc32", "crc64", "sha256"].contains v) then
      throw (diag (v ++ ": Unsupported integrity check type"))
    return {s with check := v}
  | "threads" =>
    let plus := v.startsWith "+"
    let n ← number "threads" (if plus then (v.drop 1).toString else v) 0 16384
    return {s with threads := n, forceSingle := n == 1 && !plus}
  | "suffix" =>
    if v.isEmpty || v.contains '/' then throw (diag (v ++ ": Invalid filename suffix"))
    return {s with suffix := some v}
  | "files" | "files0" =>
    if s.fileSource.isSome then throw (diag "Only one file can be specified with '--files' or '--files0'.")
    return {s with fileSource := some (v?, key == "files0")}
  | "memlimit" | "memlimit-compress" | "memlimit-decompress" | "memlimit-mt-decompress" =>
    let m ← memValue key v
    if key == "memlimit" then return {s with memC := m, memD := m, memMT := m}
    if key == "memlimit-compress" then return {s with memC := m}
    if key == "memlimit-decompress" then return {s with memD := m}
    return {s with memMT := m}
  | "block-size" => return {s with blockSize := ← number key v 0 u64}
  | "block-list" => return {s with blockList := ← readBlocks v}
  | "flush-timeout" => return {s with flushTimeout := ← number key v 0 u64}
  | _ =>
    if key == "filters" || numberedChains.contains key then return ← setWhole s key v
    if isFilter key then return ← setIndividual s key v
    if let some n := key.toNat? then
      return chooseLevel s n (s.filters.isEmpty && s.cod.extreme)
    throw (diag ("Unknown option: " ++ key))

private def actions : Scanner Options where
  option := fun s k v => (setValue s k v).mapError (fun msg => if s.verb == 0 then "" else msg)
  operand := fun s word => {s with revFiles := word :: s.revFiles}
  finished := fun s => s.info != ""
  badSyntax := fun s msg => (if msg == "invalid option -- 'r'" then "" else diag msg) ++ (if s.verb < 2 then "" else
    diag ("Try '" ++ progName ++ " --help' for more information."))

-- The one-argument interface is deterministic even without host information.
-- A driver that knows the physical memory size can supply it to plan/parseWith.
def fallbackRamBytes : Nat := 128 * 1024 * 1024

private def Memory.resolve (ramBytes : Nat) : Memory → Nat
  | .bytes n => n
  | .percent pct =>
    let total := if ramBytes == 0 then fallbackRamBytes else ramBytes
    total * pct / 100

private def asFilter (f : FilterDesc) : Filter :=
  {name := f.name, options := if f.name == "delta" then "dist=" ++ toString f.coding.dist
         else if bcjNames.contains f.name then "start=" ++ toString f.coding.start else f.raw}

private def asConfig (ramBytes : Nat) (s : Options) : Config := {
  mode := s.mode
  format := s.format
  checkId := match s.check with | "none" => 0 | "crc32" => 1 | "sha256" => 10 | _ => 4
  preset := s.cod.level
  extreme := s.cod.extreme
  threads := s.threads
  forceSingle := s.forceSingle
  flushTimeout := s.flushTimeout
  noSync := s.noSync
  noSparse := s.noSparse
  blockSize := s.blockSize
  blockList := s.blockList
  filters := s.filters.map asFilter
  chains := s.numbered.reverse.map fun (i, fs) => (i, fs.map asFilter)
  lc := s.cod.lc
  lp := s.cod.lp
  pb := s.cod.pb
  dictSize := s.cod.dict
  stdout := s.stdout
  keep := s.keep
  force := s.force
  singleStream := s.singleStream
  ignoreCheck := s.ignoreCheck
  verbosity := Int.ofNat s.verb - 2
  noWarn := s.noWarn
  robot := s.robot
  noAdjust := s.noAdjust
  memComp := s.memC.resolve ramBytes
  memDec := s.memD.resolve ramBytes
  memMtDec := s.memMT.resolve ramBytes
  suffix := s.suffix.getD ""
  filesFrom := s.fileSource.map fun (path, nul) => (path.getD "-", nul)
  files := s.revFiles.reverse
  info := s.info
}

def blockNote := diag "--block-list is ignored unless compressing to the .xz format"

private def ignoreList (s : Options) : Bool :=
  !s.blockList.isEmpty && (s.mode != "compress" || (s.format != "xz" && s.format != "auto"))

private def checkChain (s : Options) (id : Nat) (fs : List FilterDesc) (fmt : String) : Reply Unit := do
  if fmt == "xz" && fs.any (fun f => f.name == "lzma1") then
    throw (diag "LZMA1 cannot be used with the .xz format")
  if fmt == "lzma" && !fs.isEmpty && !(fs.length == 1 && (fs.head?.map (·.name)) == some "lzma1") then
    throw (diag "The .lzma format supports only the LZMA1 filter")
  let debug := if s.verb >= 4 && id == 0 then
    diag ("Filter chain: " ++ Display.filterChainText (asConfig fallbackRamBytes s)) else ""
  let flush := s.mode == "compress" && s.flushTimeout != 0
  if flush && (fmt == "lzma" || fs.any (fun f => f.name != "delta" && f.name != "lzma2")) then
    throw (debug ++ diag s!"Filter chain {id} is incompatible with --flush-timeout")
  let some last := fs.getLast? | return ()
  if !(fs.any fun f => isLz f.name) && fmt == "xz" && !s.forceSingle && !flush then
    throw (debug ++ diag s!"Unsupported options in filter chain {id}")
  if !isLz last.name || fs.dropLast.any (fun f => isLz f.name) then
    let note := if flush && !s.forceSingle && s.verb >= 2 then
      diag "Switching to single-threaded mode due to --flush-timeout" else ""
    throw (debug ++ note ++ diag "Unsupported filter chain or filter options")

private def finish (s : Options) : Reply Options := do
  if s.info != "" then return s
  let s := if ignoreList s then { s with blockList := [] } else s
  if s.mode != "list" && s.robot then
    throw (diag "Compression and decompression with --robot are not supported yet.")
  if s.mode == "list" && !(s.format == "auto" || s.format == "xz") then
    throw (diag "--list works only on .xz files (--format=xz or --format=auto)" ++
      (if s.format == "lzma" then diag "Try 'lzmainfo' with .lzma files." else ""))
  if s.mode == "compress" && s.format == "lzip" then
    throw (diag "Compression of lzip files (.lz) is not supported")
  if s.format == "raw" && !s.stdout && s.suffix.isNone &&
      (s.mode == "compress" || s.mode == "decompress") &&
      (s.fileSource.isSome || s.revFiles.any (· != "-")) then
    throw (diag "With --format=raw, --suffix=.SUF is required unless writing to stdout")
  if s.mode == "compress" || s.format == "raw" then
    let fmt := if s.format == "auto" then "xz" else s.format
    for (id, _) in s.blockList do
      if id != 0 && !s.numbered.any (fun p => p.1 == id) then
        throw (diag ("filter chain " ++ toString id ++
           " used by --block-list but not specified with --filters" ++ toString id ++ "="))
    if s.blockList.isEmpty || s.blockList.any (·.1 == 0) then checkChain s 0 s.filters fmt
    for (id, fs) in s.numbered do
      if s.blockList.any (·.1 == id) then checkChain s id fs fmt
  return s

private def finishConfig (ramBytes : Nat) (s : Options) : Reply Config :=
  let note := ignoreList s && s.verb >= 2
  match finish s with
  | .error msg => .error (if s.verb == 0 then "" else (if note then blockNote else "") ++ msg)
  | .ok t => .ok { asConfig ramBytes t with ignoredBlocks := note }

-- A --files option opens its source *at that point in argv*, not after
-- validating the rest of the command line. At most one such source is legal.
-- Parsing has no filesystem effects: the driver can perform the open, then
-- resume with .ok () or .error <reason without program/path prefix>.
inductive ParseStep where
  | done (result : Except String Config)
  | openFiles (path : Option String) (nul : Bool)
      (resume : Except String Unit → Except String Config)

def plan (argv : List String) (ramBytes : Nat := fallbackRamBytes) : ParseStep :=
  let first := {actions with finished := fun s => s.fileSource.isSome || actions.finished s}
  match scan first {} argv with
  | .error msg => .done (.error msg)
  | .ok (s, rest) =>
    match s.fileSource with
    | none => .done (finishConfig ramBytes s)
    | some (path, nul) => .openFiles path nul fun
      | .error reason =>
        .error (if s.verb == 0 then "" else diag (path.getD "(stdin)" ++ ": " ++ reason))
      | .ok () => do
        let (t, _) ← scan actions s rest
        finishConfig ramBytes t

-- Pure interpreter of the file-open boundary; useful with a known snapshot.
def parseWith (argv : List String) (ramBytes : Nat)
    (openList : Option String → Bool → Except String Unit) : Except String Config :=
  match plan argv ramBytes with
  | .done r => r
  | .openFiles path nul resume => resume (openList path nul)

-- argv excludes argv[0]. Files remain in operand order; [] means there
-- were no explicit operands. Errors are complete, newline-terminated stderr
-- text (or "" for a silent failure). Named list sources are assumed available.
def parseArgs (argv : List String) : Except String Config :=
  parseWith argv fallbackRamBytes (fun _ _ => .ok ())

abbrev parse := parseArgs

private def parseOptions (argv : List String) : Reply Options := do
  let (s, _) ← scan actions {} argv
  (finish s).mapError (fun msg => if s.verb == 0 then "" else msg)


private def accepts (args : List String) (f : Options → Bool) : Bool :=
  match parseOptions args with | .ok s => f s | .error _ => false

def scannerProbe : List Bool := [
  accepts ["one", "-kvdc", "two", "--", "-v", "-"] (fun s =>
    s.revFiles.reverse == ["one","two","-v","-"] && s.keep && s.mode == "decompress" && s.stdout && s.verb == 3),
  accepts ["--uncomp", "--to-std", "-T+1"] (fun s => s.mode == "decompress" && s.stdout && !s.forceSingle && s.threads == 1),
  accepts ["-T", "1", "-"] (fun s => s.forceSingle && s.revFiles == ["-"]),
  accepts ["--help", "--BAD"] (fun s => s.info == "help"),
  accepts ["--format", "alone", "--lzma1=lc=0,lp=4"] (fun s => s.format == "lzma" && s.cod.lp == 4),
  accepts ["-9e","--filters1=x86--lzma2:dict=10MiB","--filters=2e","--block-list=1:1k,,20,0"] (fun s =>
    s.cod.level == 2 && s.cod.extreme && s.numbered.length == 1 && s.blockList == [(1,1024),(1,1024),(0,20),(0,0)]),
  accepts ["-7","--filters=3e","--delta","--lzma2"] (fun s =>
    s.cod.level == 6 && !s.cod.extreme && s.filters.map (·.name) == ["delta","lzma2"]),
  accepts ["--lzma2=preset=9,dict=65536", "--fast"] (fun s =>
    s.filters.isEmpty && s.cod.level == 0 && s.cod.dict == 0),
  accepts ["--files","in","-vvq"] (fun s => s.fileSource == some (none, false) && s.revFiles == ["in"] && s.verb == 3),
  !(accepts ["--block-list=9:1MiB"] (fun _ => true)),
  !(accepts ["--lzma2", "--delta"] (fun _ => true)),
  !(accepts ["--delta=dist=257","-h"] (fun _ => true))]


-- Parse the environment options as two separate option strings. Positional
-- words in them are not input filenames and '--' terminates only that string.
private abbrev Group := Bool × List String

private def groupActions (useNames : Bool) : Scanner Options :=
  if useNames then actions else { actions with operand := fun s _ => s }

private def finishGroups (ram : Nat) (s : Options) : List Group → Except String Config
  | [] => finishConfig ram s
  | (useNames, xs)::rest => do
    if actions.finished s then return ← finishConfig ram s
    let (s', _) ← scan (groupActions useNames) s xs
    finishGroups ram s' rest

private def planGroups (ram : Nat) (s : Options) : List Group → ParseStep
  | [] => .done (finishConfig ram s)
  | (useNames, xs)::rest =>
    let acts := groupActions useNames
    let first := {acts with finished := fun t => t.fileSource.isSome || acts.finished t}
    match scan first s xs with
    | .error msg => .done (.error msg)
    | .ok (t,left) =>
      match t.fileSource with
      | none => if acts.finished t then .done (finishConfig ram t) else planGroups ram t rest
      | some (path,nul) => .openFiles path nul fun
        | .error reason => .error (if t.verb == 0 then "" else diag (path.getD "(stdin)" ++ ": " ++ reason))
        | .ok () => finishGroups ram t ((useNames,left)::rest)

def planEnv (defaults opts argv : List String) (ram : Nat) : ParseStep :=
  planGroups ram {} [(false,defaults),(false,opts),(true,argv)]

end Xz.Args
