import Ztool.Types
import Ztool.Help
namespace Ztool.Cli

open Ztool.Types

private abbrev Result (α : Type) := Except Message α

private structure Acc extends Options where
  patchRef : Option String := none
  explicitMulti : Bool := false
  showParams : Bool := false
  adaptLo : Int := -131072
  adaptHi : Int := 22

private def failAt {α : Type} (s : Acc) (msg : String) : Result α :=
  .error { code := 1, err := s.notices ++ (if s.verbosity ≥ 1 then msg else "") }

private def bad {α : Type} (s : Acc) (arg : String) : Result α :=
  failAt s ("Incorrect parameter: " ++ arg ++ " \n" ++
    (if s.verbosity ≥ 2 then Ztool.Help.brief else ""))

private def display {α : Type} (s : Acc) (msg : String) : Result α :=
  .error { out := msg, err := s.notices }

private def version (v : Int) : String :=
  if v < 2 then "1.6.0\n" else if v == 2 then Ztool.Help.banner
  else if v == 3 then Ztool.Help.versionMore else Ztool.Help.versionFull

private def u32Max : Nat := 4294967295
private def sizeMax : Nat := 18446744073709551615

-- Everything after the consumed numeric prefix is available to the short-option
-- scanner. The length bound witnesses progress even for an empty numeric field.
private structure NumPrefix (input : List Char) where
  value : Nat
  rest : List Char
  bound : rest.length ≤ input.length

private def afterUnit : (cs : List Char) → { xs : List Char // xs.length ≤ cs.length }
  | 'i' :: 'B' :: xs => ⟨xs, Nat.le.step (Nat.le_succ _)⟩
  | 'i' :: xs | 'B' :: xs => ⟨xs, by simp⟩
  | xs => ⟨xs, Nat.le_refl _⟩

private def digit (c : Char) : Nat := c.toNat - '0'.toNat

private def unitScale : Char → Nat
  | 'K' => 1024
  | 'M' => 1048576
  | _ => 1

-- Saturating arbitrary-length decimal text after conversion would require
-- constructing an unbounded bignum. Stop as soon as the target type overflows.
private def numericLoop {input : List Char} (limit n : Nat) :
    (cs : List Char) → cs.length ≤ input.length → Option (NumPrefix input)
  | [], h => some ⟨n, [], h⟩
  | c :: xs, h =>
    let hs := Nat.le_trans (Nat.le_succ xs.length) h
    if c.isDigit then
      let m := 10*n + digit c
      if m > limit then none else numericLoop limit m xs hs
    else
      let scale := unitScale c
      if scale == 1 then some ⟨n, c :: xs, h⟩
      else if n*scale > limit then none
      else let rest := afterUnit xs
           some ⟨n*scale, rest.val, Nat.le_trans rest.property hs⟩

private def numeric (limit n : Nat) (cs : List Char) : Option (NumPrefix cs) :=
  numericLoop limit n cs (Nat.le_refl _)

private def asInt32 (n : Nat) : Int :=
  if n < 2147483648 then Int.ofNat n else Int.ofNat n - 4294967296

private def readNum (s : Acc) (limit n : Nat) (cs : List Char) : Result (NumPrefix cs) :=
  match numeric limit n cs with
  | some p => .ok p
  | none => failAt s (if limit == u32Max then "error: numeric value overflows 32-bit unsigned int \n"
                       else "error: numeric value overflows size_t \n")

private def quantity (s : Acc) (limit : Nat) (v : String) : Result Nat := do
  let p ← readNum s limit 0 v.toList
  if p.rest.isEmpty then return p.value
  failAt s "error: only numeric values with optional suffixes K, KB, KiB, M, MB, MiB are allowed \n"

private def envValue (env : List (String × String)) (key : String) : Option String :=
  (env.find? fun kv => kv.1 == key).map Prod.snd

private def envSetting (s : Acc) (isLevel : Bool) (env : List (String × String)) : Acc := Id.run do
  let key := if isLevel then "ZSTD_CLEVEL" else "ZSTD_NBTHREADS"
  let some v := envValue env key | return s
  let (negative, cs) := match isLevel, v.toList with
    | true, '-' :: xs => (true, xs)
    | true, '+' :: xs => (false, xs)
    | _, xs => (false, xs)
  let warn := fun detail => { s with notices := s.notices ++
    "Ignore environment variable setting " ++ key ++ "=" ++ v ++ ": " ++ detail ++ " \n" }
  if let c :: _ := cs then
    if c.isDigit then
      let some p := numeric u32Max 0 cs | return warn "numeric value too large"
      if p.rest.isEmpty then
        if isLevel then return { s with level := if negative then -(asInt32 p.value) else asInt32 p.value }
        return { s with threads := p.value }
  return warn (if isLevel then "not a valid integer value" else "not a valid unsigned value")

private def initial (args : List String) (env : List (String × String)) : Acc :=
  envSetting (envSetting { args } true env) false env

-- Paths can contain '='. Split on just the first one, preserving even an empty
-- attached field (which is different from requesting the following argument).
private def splitEq (s : String) : String × Option String :=
  let cs := s.toList
  (String.ofList (cs.takeWhile (· != '=')), match cs.dropWhile (· != '=') with
    | [] => none
    | _ :: xs => some (String.ofList xs))

private inductive Field where
  | output | dict | patch | applyPatch | flatDir | mirrorDir | filelist
  | threads | memory | streamSize | count32 | size64 | threadKind | trace

private def longField : String → Option Field
  | "--threads" => some .threads
  | "--memory" | "--memlimit" | "--memlimit-decompress" => some .memory
  | "--maxdict" | "--dictID" => some .count32
  | "--stream-size" => some .streamSize
  | "--split" | "--jobsize" | "--block-size" | "--size-hint" | "--target-compressed-block-size" => some .size64
  | "--patch-from" => some .patch
  | "--patch-apply" => some .applyPatch
  | "--filelist" => some .filelist
  | "--output-dir-flat" => some .flatDir
  | "--output-dir-mirror" => some .mirrorDir
  | "--trace" => some .trace
  | "--auto-threads" => some .threadKind
  | _ => none

private def setDir (s : Acc) (v : String) (mirror : Bool) : Result Acc :=
  if v.isEmpty then failAt s "error: output dir cannot be empty string (did you mean to pass '.' instead?)\n"
  else .ok { s with outDir := some v, mirror }

private def setField (s : Acc) (f : Field) (v : String) : Result Acc := do
  match f with
  | .output => return { s with output := some v, stdout := false }
  | .dict => return { s with dict := some v }
  | .patch => return { s with patchRef := some v, patch := true, ultra := true }
  | .applyPatch => return { s with patchRef := some v, patch := true, mode := "decompress", memLimit := 2147483648 }
  | .filelist => return { s with filelists := v :: s.filelists }
  | .flatDir => setDir s v false
  | .mirrorDir => setDir s v true
  | .threads =>
    let n ← quantity s u32Max v
    return { s with threads := n, explicitMulti := n != 1 }
  | .memory => return { s with memLimit := ← quantity s u32Max v }
  | .streamSize => return { s with streamSize := some (← quantity s sizeMax v) }
  | .count32 => let _ ← quantity s u32Max v; return s
  | .size64 => let _ ← quantity s sizeMax v; return s
  | .trace | .threadKind => return s

-- A short cluster can suspend to consume the *next* argv element, then resume
-- after its option character. Thus '-oV out' is not '-o=V out'.
private inductive Next where
  | ready (s : Acc)
  | need (s : Acc) (field : Field) (resumeAt : List Char)

private def requestField (s : Acc) (f : Field) (cs : List Char) : Result Next := do
  match cs with
  | '=' :: value => return .ready (← setField s f (String.ofList value))
  | _ => return .need s f cs

private def shortFlag (s : Acc) : Char → Result Acc
  | 'h' => display s Ztool.Help.brief
  | 'H' => display s Ztool.Help.full
  | 'V' => display s (version s.verbosity)
  | 'z' => .ok { s with mode := "compress" }
  | 'd' => .ok { s with mode := if s.mode == "bench" then "bench" else "decompress" }
  | 't' => .ok { s with mode := "test" }
  | 'l' => .ok { s with mode := "list" }
  | 'b' => .ok { s with mode := "bench" }
  | 'c' => .ok { s with stdout := true, output := none }
  | 'f' => .ok { s with force := true }
  | 'k' => .ok { s with remove := false }
  | 'C' => .ok { s with check := true }
  | 'q' => .ok { s with verbosity := s.verbosity - 1 }
  | 'v' => .ok { s with verbosity := s.verbosity + 1 }
  | 'r' => .ok { s with recursive := true }
  | 'p' | 'n' | 'S' => .ok s
  | c => bad s ("-" ++ String.singleton c)

private def numericOption (c : Char) (tail : List Char) : Bool :=
  c.isDigit || match c with
    | 'T' | 'M' | 'e' | 'i' | 'B' | 'P' | 's' => true
    | 'p' => tail.head?.any Char.isDigit
    | _ => false

private def setShortNum (s : Acc) (c : Char) (n : Nat) : Acc :=
  if c.isDigit then { s with level := asInt32 n }
  else match c with
    | 'T' => { s with threads := n, explicitMulti := n != 1 }
    | 'M' => { s with memLimit := n }
    | _ => s

private def shortWord (s : Acc) (cs : List Char) : Result Next :=
  match cs with
  | [] => .ok (.ready s)
  | c :: tail => do
    if c == 'D' then return ← requestField s .dict tail
    if c == 'o' then return ← requestField s .output tail
    if numericOption c tail then
      let p ← readNum s u32Max (if c.isDigit then digit c else 0) tail
      have hp : p.rest.length < (c :: tail).length := Nat.lt_succ_of_le p.bound
      shortWord (setShortNum s c p.value) p.rest
    else shortWord (← shortFlag s c) tail
termination_by cs.length
decreasing_by all_goals first | assumption | exact Nat.lt_succ_self _

private def shortAlias : String → Option Char
  | "--help" => some 'H'
  | "--version" => some 'V'
  | "--list" => some 'l'
  | "--compress" => some 'z'
  | "--test" => some 't'
  | "--stdout" => some 'c'
  | "--keep" => some 'k'
  | "--force" => some 'f'
  | "--quiet" => some 'q'
  | "--verbose" => some 'v'
  | "--check" => some 'C'
  | _ => none

private def train (s : Acc) : Acc :=
  { s with mode := "train", output := if s.stdout then none else some (s.output.getD "dictionary") }

private inductive Grammar where
  | zstd | cover | fastCover | legacy | adapt
  deriving DecidableEq

private def validKey (g : Grammar) (key : String) : Bool :=
  match g with
  | .zstd =>
    ["windowLog","wlog","chainLog","clog","hashLog","hlog","searchLog","slog",
     "minMatch","mml","targetLength","tlen","strategy","strat","overlapLog","ovlog",
     "ldmHashLog","lhlog","ldmMinMatch","lmml","ldmBucketSizeLog","lblog",
     "ldmHashRateLog","lhrlog"].contains key
  | .cover => ["k","d","steps","split","shrink"].contains key
  | .fastCover => ["k","d","f","steps","split","accel","shrink"].contains key
  | .legacy => key == "s"
  | .adapt => key == "min" || key == "max"

private def parameter (g : Grammar) (arg : String) (s : Acc) (part : String) : Result Acc := do
  let (key, val?) := splitEq part
  if !validKey g key then return ← bad s arg
  let some v := val? | if key == "shrink" then return s else return ← bad s arg
  let (minus, cs) := match g, v.toList with
    | .adapt, '-' :: xs => (true, xs)
    | _, xs => (false, xs)
  let overflow := if g == .adapt then "error: numeric value overflows 32-bit int \n"
                  else "error: numeric value overflows 32-bit unsigned int \n"
  let some p := numeric u32Max 0 cs | return ← failAt s overflow
  if !p.rest.isEmpty then return ← bad s arg
  if g == .adapt then
    if p.value > 2147483647 then return ← failAt s "error: numeric value overflows 32-bit int \n"
    let n := if minus then -(Int.ofNat p.value) else Int.ofNat p.value
    if key == "min" then return { s with adaptLo := n } else return { s with adaptHi := n }
  if g == .zstd && (key == "windowLog" || key == "wlog") then
    return { s with longLog := if p.value == 0 then none else some p.value }
  return s

private def parameters (g : Grammar) (s : Acc) (arg v : String) : Result Acc := do
  let parts := v.splitOn ","
  if g == .legacy && parts.length != 1 then return ← bad s arg
  let t ← parts.foldlM (parameter g arg) s
  if g == .adapt && t.adaptLo > t.adaptHi then return ← bad s arg
  return t

private def exactLong (s : Acc) (arg : String) : Result Acc :=
  if let some c := shortAlias arg then shortFlag s c else
  match arg with
  | "--decompress" | "--uncompress" => .ok { s with mode := "decompress" }
  | "--ultra" => .ok { s with ultra := true }
  | "--rm" => .ok { s with remove := true }
  | "--no-check" => .ok { s with check := false }
  | "--content-size" => .ok { s with contentSize := true }
  | "--no-content-size" => .ok { s with contentSize := false }
  | "--pass-through" => .ok { s with passThrough := some true }
  | "--no-pass-through" => .ok { s with passThrough := some false }
  | "--exclude-compressed" => .ok { s with excludeCompressed := true }
  | "--single-thread" => .ok { s with singleThread := true, threads := 0 }
  | "--train" => .ok (train s)
  | "--show-default-cparams" => .ok { s with showParams := true }
  | "--progress" | "--no-progress" | "--asyncio" | "--no-asyncio" |
    "--sparse" | "--no-sparse" | "--rsyncable" | "--adapt" | "--priority=rt" |
    "--no-dictID" | "--compress-literals" | "--no-compress-literals" |
    "--mmap-dict" | "--no-mmap-dict" | "--row-match-finder" | "--no-row-match-finder" |
    "--fake-stdin-is-console" | "--fake-stdout-is-console" | "--fake-stderr-is-console" => .ok s
  | _ => bad s arg

private def optionalNum (s : Acc) (value : Option String) (dflt : Nat) : Result Nat :=
  match value with
  | some v => (readNum s u32Max 0 v.toList).map (·.value)
  | none => .ok dflt

private def longWord (s : Acc) (arg : String) : Result Next := do
  let (key, val?) := splitEq arg
  if let some f := longField key then
    match val? with
    | some v => return .ready (← setField s f v)
    | none => return .need s f []
  match key with
  | "--format" =>
    match val? with
    | some fmt =>
      if ["zstd","xz","lzma","gzip"].contains fmt then return .ready { s with format := fmt }
      else bad s arg
    | none => bad s arg
  | "--long" =>
    let n ← optionalNum s val? 27
    let w := if s.longLog.getD 0 == 0 then some (if n == 0 then 27 else n) else s.longLog
    return .ready { s with longLog := w, ultra := true }
  | "--fast" =>
    let n ← optionalNum s val? 1
    if n == 0 then return ← bad s arg
    return .ready { s with level := -(Int.ofNat (min n 131072)) }
  | "--train-cover" | "--train-fastcover" | "--train-legacy" =>
    let g := if key == "--train-cover" then Grammar.cover
             else if key == "--train-fastcover" then Grammar.fastCover else Grammar.legacy
    match val? with
    | some v => return .ready (train (← parameters g s arg v))
    | none => return .ready (train s)
  | "--zstd" =>
    let some v := val? | return ← bad s arg
    let t ← parameters .zstd s arg v
    return .ready { t with format := "zstd" }
  | "--adapt" =>
    if let some v := val? then return .ready (← parameters .adapt s arg v)
    return .ready s
  | _ => return .ready (← exactLong s arg)

private def bannerAt (v : Int) : String := if v ≥ 3 then Ztool.Help.banner else ""

-- Downstream format and I/O options must not inspect literal path arguments
-- following "--". Resolve ordered toggles once for all consumers.
private def optionArgs (args : List String) : List String := Id.run do
  let mut xs := args.takeWhile (· != "--")
  for (on, off) in [("--progress","--no-progress"), ("--sparse","--no-sparse"),
      ("--asyncio","--no-asyncio"), ("--compress-literals","--no-compress-literals"),
      ("--mmap-dict","--no-mmap-dict"), ("--row-match-finder","--no-row-match-finder")] do
    if let some last := xs.reverse.find? (fun v => v == on || v == off) then
      xs := xs.filter (fun v => v != (if last == on then off else on))
  return xs

private def finish (s : Acc) (literalTail : List String) : Result Options := do
  let files := s.files.reverse ++ literalTail
  let normal := s.mode != "list" && s.mode != "bench" && s.mode != "train"
  let limit : Int := if s.ultra then 22 else 19
  let reduce := normal && s.level > limit
  let workers := if s.mode == "decompress" && s.explicitMulti && s.verbosity ≥ 2
    then "Warning : decompression does not support multi-threading\n" else ""
  let post := workers ++ (if reduce && s.verbosity ≥ 2 then
    "Warning : compression level higher than max, reduced to " ++ toString limit ++ " \n" else "")
  let problem := if normal && s.showParams && s.mode == "decompress" then
      some "error : can't use --show-default-cparams in decompression mode \n"
    else if normal && s.dict.isSome && s.patch then
      some "error : can't use -D and --patch-from=# at the same time \n"
    else none
  if let some msg := problem then
    return ← .error { code := 1, err := s.notices ++ bannerAt s.verbosity ++ post ++
      (if s.verbosity ≥ 1 then msg else "") }
  let stdinAlone := s.filelists.isEmpty && (files.isEmpty || files == ["-"])
  let toStdout := normal && s.mode != "test" && (s.stdout || (s.output.isNone && stdinAlone))
  let keepNote := if s.remove && toStdout && s.verbosity ≥ 3 then
      "Note: src files are not removed when output is stdout \n" else ""
  let args := optionArgs s.args
  let adaptive := args.any (fun a => a == "--adapt" || a.startsWith "--adapt=")
  let initialLevel := if reduce then limit else s.level
  let initialLevel := if adaptive then max s.adaptLo (min s.adaptHi initialLevel) else initialLevel
  return { s.toOptions with args, adaptRange := if adaptive then some (s.adaptLo,s.adaptHi) else none, files, filelists := s.filelists.reverse
                            level := initialLevel
                            dict := s.patchRef.orElse (fun _ => s.dict)
                            remove := s.remove && !toStdout && s.mode != "test"
                            notices := s.notices ++ post ++ keepNote }

private def walk (cursor : Next) (args : List String) : Result Options :=
  match args with
  | [] => match cursor with
    | .ready s => finish s []
    | .need s _ _ => failAt s "error: missing command argument \n"
  | a :: rest => do
    match cursor with
    | .need s f cs =>
      if a.startsWith "-" then
        return ← failAt s "error: command cannot be separated from its argument by another command \n"
      let s ← setField s f a
      walk (← shortWord s cs) rest
    | .ready s =>
      match a.toList with
      | ['-', '-'] => finish s rest
      | '-' :: '-' :: _ => walk (← longWord s a) rest
      | '-' :: c :: cs => walk (← shortWord s (c :: cs)) rest
      | _ => walk (.ready { s with files := a :: s.files }) rest

/-- Parse argv (excluding the executable name). Successful help/version requests
    return a code-zero Message. No file, console, or codec is consulted here. -/
def parse (args : List String) (env : List (String × String)) : Except Message Options :=
  walk (.ready (initial args env)) args

/-- For a successful parse, render its notices and, if verbose, the normal
    processing banner. Supply the same environment as to `parse`. Using the
    exact env-prefix length avoids splitting on arbitrary text in an env value. -/
def processingPreamble (o : Options) (env : List (String × String)) : String :=
  if o.verbosity < 3 then o.notices else
    let pre := (initial [] env).notices
    pre ++ Ztool.Help.banner ++ String.ofList (o.notices.toList.drop pre.length)

end Ztool.Cli
