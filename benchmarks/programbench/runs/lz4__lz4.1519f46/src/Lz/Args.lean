import Lz.Types
namespace Lz.Args

open Lz.Types

def version : String := "*** lz4 v1.10.0 64-bit multithread, by Yann Collet ***\n"

def shortUsage : String :=
  "Usage : \n" ++
  "      executable [arg] [input] [output] \n" ++
  "\n" ++
  "input   : a filename \n" ++
  "          with no FILE, or when FILE is - or stdin, read standard input\n" ++
  "Arguments : \n" ++
  " -1     : fast compression (default) \n" ++
  " -12    : slowest compression level \n" ++
  " -T#    : use # threads for compression (default:0==auto) \n" ++
  " -d     : decompression (default for .lz4 extension)\n" ++
  " -f     : overwrite output without prompting \n" ++
  " -k     : preserve source files(s)  (default) \n" ++
  "--rm    : remove source file(s) after successful de/compression \n" ++
  " -h/-H  : display help/long help and exit \n"

private def help : String := version ++ shortUsage ++
  "\n" ++
  "Advanced arguments :\n" ++
  " -V     : display Version number and exit \n" ++
  " -v     : verbose mode \n" ++
  " -q     : suppress warnings; specify twice to suppress errors too\n" ++
  " -c     : force write to standard output, even if it is the console\n" ++
  " -t     : test compressed file integrity\n" ++
  " -m     : multiple input files (implies automatic output filenames)\n" ++
  " -r     : operate recursively on directories (sets also -m) \n" ++
  " -l     : compress using Legacy format (Linux kernel compression)\n" ++
  " -z     : force compression \n" ++
  " -D FILE: use FILE as dictionary (compression & decompression)\n" ++
  " -B#    : cut file into blocks of size # bytes [32+] \n" ++
  "                     or predefined block size [4-7] (default: 7) \n" ++
  " -BI    : Block Independence (default) \n" ++
  " -BD    : Block dependency (improves compression ratio) \n" ++
  " -BX    : enable block checksum (default:disabled) \n" ++
  "--no-frame-crc : disable stream checksum (default:enabled) \n" ++
  "--content-size : compressed frame includes original size (default:not present)\n" ++
  "--list FILE : lists information about .lz4 files (useful for files compressed with --content-size flag)\n" ++
  "--[no-]sparse  : sparse mode (default:enabled on file, disabled on stdout)\n" ++
  "--favor-decSpeed: compressed files decompress faster, but are less compressed \n" ++
  "--fast[=#]: switch to ultra fast compression level (default: 1)\n" ++
  "--best  : same as -12\n" ++
  "Benchmark arguments : \n" ++
  " -b#    : benchmark file(s), using # compression level (default : 1) \n" ++
  " -e#    : test all compression levels from -bX to # (default : 1)\n" ++
  " -i#    : minimum evaluation time in seconds (default : 3s) \n"

private def longHelp : String := help ++
  "\n" ++
  "****************************\n" ++
  "***** Advanced comment *****\n" ++
  "****************************\n" ++
  "\n" ++
  "Which values can [output] have ? \n" ++
  "---------------------------------\n" ++
  "[output] : a filename \n" ++
  "          'stdout', or '-' for standard output (pipe mode)\n" ++
  "          'null' to discard output (test mode) \n" ++
  "[output] can be left empty. In this case, it receives the following value :\n" ++
  "          - if stdout is not the console, then [output] = stdout \n" ++
  "          - if stdout is console : \n" ++
  "               + for compression, output to filename.lz4 \n" ++
  "               + for decompression, output to filename without '.lz4'\n" ++
  "                    > if input filename has no '.lz4' extension : error \n" ++
  "\n" ++
  "Compression levels : \n" ++
  "---------------------\n" ++
  "-0  => Default level, identical to -1 \n" ++
  "-1  => Fast compression \n" ++
  "-2 .. -12 => High compression; higher number == more compression but slower\n" ++
  "--best    => Highest available compression level (-12) \n" ++
  "--fast=#  => Faster compression; higher number == faster but compress less\n" ++
  "\n" ++
  "stdin, stdout and the console : \n" ++
  "--------------------------------\n" ++
  "To protect the console from binary flooding (bad argument mistake)\n" ++
  "executable will refuse to read from console, or write to console \n" ++
  "except if '-c' command is specified, to force output to console \n" ++
  "\n" ++
  "Simple example :\n" ++
  "----------------\n" ++
  "1 : compress 'filename' fast, using default output name 'filename.lz4'\n" ++
  "          executable filename\n" ++
  "\n" ++
  "Short arguments can be aggregated. For example :\n" ++
  "----------------------------------\n" ++
  "2 : compress 'filename' in high compression mode, overwrite output if exists\n" ++
  "          executable -9 -f filename \n" ++
  "    is equivalent to :\n" ++
  "          executable -9f filename \n" ++
  "\n" ++
  "executable can be used in 'pure pipe mode'. For example :\n" ++
  "-------------------------------------\n" ++
  "3 : compress data stream from 'generator', send result to 'consumer'\n" ++
  "          generator | executable | consumer \n"

/-- The String field in the shared interface has a closed set of values. -/
inductive ValidMode : String → Prop where
  | auto : ValidMode "auto"
  | compress : ValidMode "compress"
  | decompress : ValidMode "decompress"
  | test : ValidMode "test"
  | bench : ValidMode "bench"
  | list : ValidMode "list"

def ValidResult : ParseResult → Prop
  | .run c => ValidMode c.mode
  | .done .. => True

private structure State extends Config where
  modeOK : ValidMode mode
  singleInput : Option String := none
  pause : Bool := false

private def initial : State := { toConfig := {}, modeOK := .auto }
private structure Checked where
  val : ParseResult
  property : ValidResult val
  trailer : String

private def trailer (c : State) : String :=
  if c.pause then "Press enter to continue...\n" else ""

/-- Only the outer scanner consumes argv words, including detached values. -/
private inductive Step where
  | more (c : State)
  | needDict (c : State)
  | needThreads (c : State)
  | stop (r : Checked)

private def done (c : State) (code : UInt32) (out err : String) : Checked :=
  ⟨.done code out (c.notes ++ err ++ trailer c), True.intro, ""⟩

private def diag (c : State) (s : String) : String :=
  if c.displayLevel == 0 then "" else s

private def bad (c : State) : Checked :=
  done c 1 "" (diag c ("Incorrect parameters\n" ++ shortUsage))

private def stdout (c : State) : State :=
  { c with output := some "stdout", toStdout := true }

-- Switching from single to multi discards the old input slot, not the
-- output selection. Repeating a multi option does not restart the list.
private def enableMulti (c : State) : State :=
  if c.multi then c else { c with multi := true, singleInput := none }

-- The single-input slot is separate from multi's (reversed) list. A dash
-- uses the single slots even in multi mode; it is never a list entry.
private def dash (c : State) : Step :=
  if c.singleInput.isNone then .more { c with singleInput := some "stdin" }
  else if c.output.isNone then .more { c with output := some "stdout" }
  else .more c

-- No filename normalization here: after --, even "-" is a literal path.
private def positional (c : State) (word : String) : Step :=
  if c.multi then .more { c with inputs := word :: c.inputs }
  else if c.singleInput.isNone then .more { c with singleInput := some word }
  else if c.output.isNone then .more { c with output := some word }
  else
    .stop (done c 1 "" (diag c
      ("Error : " ++ word ++ " won't be used ! Do you want multiple input files (-m) ? \n")))

-- Each number scanner returns the unconsumed suffix, with a size bound.
-- Thus scanning a grouped option needs neither fuel nor rescanning from
-- the beginning of the word.
private structure Prefix (cs : List Char) where
  n : Nat
  rest : List Char
  bound : rest.length ≤ cs.length

private def Prefix.extend {cs : List Char} (p : Prefix cs) (x : Char) : Prefix (x :: cs) :=
  ⟨p.n, p.rest, Nat.le_trans p.bound (Nat.le_succ _)⟩

private def unitTail (n : Nat) : (cs : List Char) → Prefix cs
  | 'i' :: 'B' :: cs => ⟨n, cs, Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)⟩
  | 'B' :: cs => ⟨n, cs, by simp⟩
  | cs => ⟨n, cs, Nat.le_refl _⟩

private def scale (n : Nat) : (cs : List Char) → Prefix cs
  | 'K' :: cs => (unitTail (n * 1024) cs).extend 'K'
  | 'M' :: cs => (unitTail (n * 1048576) cs).extend 'M'
  | cs => ⟨n, cs, Nat.le_refl _⟩

private def maxNumber : Nat := 4294967295
private def digit (d : Char) : Nat := d.toNat - '0'.toNat

private def number (n : Nat) : (cs : List Char) → Prefix cs
  | [] => ⟨n, [], Nat.le_refl _⟩
  | d :: ds =>
    if d.isDigit then
      (number (min (maxNumber+1) (10*n + digit d)) ds).extend d
    else scale n (d :: ds)

-- 'B' switches the short-option scanner into a block-property group.
-- An ordinary short option ends the group and is processed normally.
private inductive Piece (cs : List Char) where
  | cont (c : State) (block : Bool) (rest : List Char) (h : rest.length ≤ cs.length)
  | exit (s : Step)

private def more {cs : List Char} (c : State) (block := false) : Piece cs :=
  .cont c block cs (Nat.le_refl _)

private def blockSize (c : State) (n : Nat) : Option State := Id.run do
  let bytes ←
    if 4 ≤ n && n ≤ 7 then pure (65536 * 4 ^ (n-4))
    else if n ≥ 32 then pure (min n 4194304)
    else return none
  let unitMsg := if bytes < 1024 then toString bytes ++ " bytes"
    else toString (bytes / 1024) ++ " KB"
  let notes := if c.displayLevel ≥ 2 then
      c.notes ++ "using blocks of size " ++ unitMsg ++ " \n"
    else c.notes
  return some { c with blockSize := bytes, benchBlockSize := bytes, notes := notes }

private def numeric (c : State) (block : Bool) {cs : List Char} (p : Prefix cs) : Piece cs :=
  if p.n > maxNumber then .exit (.stop (bad c))
  else if block then
    match blockSize c p.n with
    | none => .exit (.stop (bad c))
    | some c' => .cont c' true p.rest p.bound
  else .cont { c with level := Int.ofNat p.n } false p.rest p.bound

private def numericArg (c : State) (set : Nat → State) : (cs : List Char) → Piece cs
  | [] => more (set 0)
  | d :: ds =>
    if d.isDigit then
      let p := (number (digit d) ds).extend d
      if p.n > maxNumber then .exit (.stop (bad c))
      else .cont (set p.n) false p.rest p.bound
    else more (set 0)

private def setTime (c : State) (n : Nat) : State :=
  let notes := if c.displayLevel ≥ 3 then
      c.notes ++ "- test >= " ++ toString n ++ " seconds per compression / decompression -\n"
    else c.notes
  { c with benchTime := n, notes := notes }

private def flag (c : State) (block : Bool) (x : Char) (cs : List Char) : Piece cs :=
  if x.isDigit then numeric c block (number (digit x) cs)
  else match block, x with
  | true, 'X' => more { c with blockCrc := true } true
  | true, 'I' => more { c with independent := true } true
  | true, 'D' => more { c with independent := false } true
  | _, 'B' => more c true
  | _, 'h' => .exit (.stop (done c 0 "" help))
  | _, 'H' => .exit (.stop (done c 0 "" longHelp))
  | _, 'V' => .exit (.stop (done c 0 version ""))
  | _, 'q' => more { c with displayLevel := c.displayLevel - 1 }
  | _, 'v' => more { c with displayLevel := c.displayLevel + 1 }
  | _, 'd' => more { c with mode := "decompress", modeOK := .decompress }
  | _, 't' => more { c with mode := "test", modeOK := .test }
  | _, 'z' => more { c with mode := "compress", modeOK := .compress }
  | _, 'f' => more { c with force := true }
  | _, 'k' => more { c with removeSrc := false }
  | _, 'S' => more {c with benchSeparate := true}
  | _, 'p' => more { c with pause := true }
  | _, 'l' => more { c with legacy := true }
  | _, 'c' => more { (stdout c) with passThrough := true }
  | _, 'm' => more (enableMulti c)
  | _, 'r' => more { (enableMulti c) with recursive := true }
  | _, 'b' => more { (enableMulti c) with mode := "bench", modeOK := .bench }
  | _, 'e' => numericArg c (fun n => { c with benchEnd := n, benchEndSet := true }) cs
  | _, 'i' => numericArg c (setTime c) cs
  | _, 'T' => numericArg c (fun n => { c with threads := n }) cs
  | _, 'D' =>
    match cs with
    | [] => .exit (.needDict c)
    | _ :: _ => .exit (.more { c with dict := some (String.ofList cs) })
  | _, _ => .exit (.stop (bad c))

private def shorts (c : State) (block : Bool) (xs : List Char) : Step :=
  match xs with
  | [] => .more c
  | x :: cs =>
    match flag c block x cs with
    | .cont c' b' rest h => shorts c' b' rest
    | .exit s => s
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le h

private def fast (c : State) (val : List Char) : Step :=
  match val with
  | [] => .stop (bad c)
  | d :: ds =>
    if d.isDigit then
      let p := number (digit d) ds
      if 0 < p.n && p.n ≤ 2147483647 then
        .more { c with level := -(Int.ofNat p.n) }
      else .stop (bad c)
    else .stop (bad c)

-- Unlike --fast=, a thread count must consume the whole value.
private def threadValue (c : State) (val : String) : Except Checked State :=
  let invalid := done c 1 ""
    "error: only numeric values with optional suffixes K, KB, KiB, M, MB, MiB are allowed \n"
  match val.toList with
  | [] => .ok { c with threads := 0 }
  | d :: ds =>
    if !d.isDigit then .error invalid else
      let p := number (digit d) ds
      if p.rest.isEmpty && p.n ≤ maxNumber then .ok { c with threads := p.n }
      else .error invalid

private def long (c : State) (w : String) : Step :=
  match w with
  | "--help"    => .stop (done c 0 "" help)
  | "--version" => .stop (done c 0 version "")
  | "--compress"   => .more { c with mode := "compress", modeOK := .compress }
  | "--decompress" | "--uncompress" => .more { c with mode := "decompress", modeOK := .decompress }
  | "--test"       => .more { c with mode := "test", modeOK := .test }
  | "--list"       => .more { (enableMulti c) with mode := "list", modeOK := .list }
  | "--multiple"   => .more (enableMulti c)
  | "--stdout" | "--to-stdout" => .more (stdout c)
  | "--force"      => .more { c with force := true }
  | "--keep"       => .more { c with removeSrc := false }
  | "--rm"         => .more { c with removeSrc := true }
  | "--quiet"      => .more { c with displayLevel := c.displayLevel - 1 }
  | "--verbose"    => .more { c with displayLevel := c.displayLevel + 1 }
  | "--best"       => .more { c with level := 12 }
  | "--fast"       => .more { c with level := -1 }
  | "--frame-crc"       => .more { c with frameCrc := true }
  | "--no-crc" | "--no-frame-crc" => .more { c with frameCrc := false }
  | "--content-size"    => .more { c with contentSize := true }
  | "--no-content-size" => .more { c with contentSize := false }
  | "--sparse"     => .more { c with sparse := some true }
  | "--no-sparse"  => .more { c with sparse := some false }
  | "--favor-decSpeed"  => .more { c with favorDec := true }
  | _ =>
    if w.startsWith "--fast=" then fast c (w.toList.drop 7)
    else if w.startsWith "--threads=" then
      match threadValue c (String.ofList (w.toList.drop 10)) with
      | .ok c' => .more c'
      | .error r => .stop r
    else if w.startsWith "--threads" then .needThreads c
    else .stop (bad c)

private def word (c : State) (w : String) : Step :=
  match w.toList with
  | ['-'] => dash c
  | '-' :: '-' :: _ => long c w
  | '-' :: x :: cs => shorts c false (x :: cs)
  | _ => positional c w

private def scan (c : State) (filesOnly : Bool) : List String → Checked
  | [] =>
    let files := if c.multi then c.inputs.reverse else c.singleInput.toList
    ⟨.run { c.toConfig with inputs := files }, c.modeOK, trailer c⟩
  | w :: ws =>
    if !filesOnly && w == "--" then scan c true ws
    else match (if filesOnly then positional c w else word c w) with
      | .stop r => r
      | .more c' => scan c' filesOnly ws
      | .needDict c' =>
        match ws with
        | [] => bad c'
        | name :: rest => scan { c' with dict := some name } filesOnly rest
      | .needThreads c' =>
        match ws with
        | [] => done c' 1 "" "error: missing command argument \n"
        | val :: rest =>
          if val.startsWith "-" then
            done c' 1 "" "error: command cannot be separated from its argument by another command \n"
          else match threadValue c' val with
            | .error r => r
            | .ok next => scan next filesOnly rest

/-- Interpret words after argv[0]. File selection is interleaved with flag
    parsing; no implicit filenames, terminal policy, or filesystem effects. -/
def parse (args : List String) : ParseResult := (scan initial false args).val

/-- Same parse, plus stderr text Driver must emit *after* a run. For an
    early exit, err already includes the pause prompt and the trailer is empty. -/
def parseWithTrailer (args : List String) : ParseResult × String :=
  let r := scan initial false args
  (r.val, r.trailer)

theorem parseWithTrailer_fst (args : List String) : (parseWithTrailer args).1 = parse args := rfl

theorem parse_valid (args : List String) : ValidResult (parse args) :=
  (scan initial false args).property

private theorem scan_literal_multi (files : List String) (c : State) (h : c.multi = true) :
    (scan c true files).val =
      .run { c.toConfig with inputs := c.inputs.reverse ++ files } := by
  induction files generalizing c with
  | nil => simp [scan, h]
  | cons w ws ih =>
    let c' := { c with inputs := w :: c.inputs }
    have step : scan c true (w :: ws) = scan c' true ws := by
      simp [scan, positional, h, c']
    rw [step, ih c' h]
    simp [c', List.reverse_cons, List.append_assoc]

/-- After -m and --, all remaining words are inputs, even `--` and flags. -/
theorem parse_multi_after_end (files : List String) :
    parse ("-m" :: "--" :: files) =
      .run { ({} : Config) with
        multi := true
        inputs := files } := by
  let c := { initial with multi := true }
  have hm : word initial "-m" = .more c := by
    change shorts initial false ['m'] = _
    rw [shorts]
    change shorts c false [] = _
    rw [shorts]
  have head : parse ("-m" :: "--" :: files) = (scan c true files).val := by
    simp [parse, scan, hm]
  rw [head, scan_literal_multi files c rfl]
  rfl

/-- With options disabled and no multi mode, a third name ends the scan:
    no subsequent flag can reinterpret it or silence this error. -/
theorem parse_third_after_end (a b x : String) (rest : List String) :
    parse ("--" :: a :: b :: x :: rest) =
      .done 1 "" ("Error : " ++ x ++ " won't be used ! Do you want multiple input files (-m) ? \n") := by
  simp [parse, scan, initial, positional, done, diag, trailer]

theorem parse_version_early (rest : List String) :
    parse ("--version" :: rest) = .done 0 version "" := by
  rfl

end Lz.Args
