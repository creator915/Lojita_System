import Br.Types
namespace Br.Args

open Br.Types

def usage : String :=
  String.join [
    "Usage: executable [OPTION]... [FILE]...\n",
    "Options:\n",
    "  -#                          compression level (0-9)\n",
    "  -c, --stdout                write on standard output\n",
    "  -d, --decompress            decompress\n",
    "  -f, --force                 force output file overwrite\n",
    "  -h, --help                  display this help and exit\n",
    "  -j, --rm                    remove source file(s)\n",
    "  -s, --squash                remove destination file if larger than source\n",
    "  -k, --keep                  keep source file(s) (default)\n",
    "  -n, --no-copy-stat          do not copy source file(s) attributes\n",
    "  -o FILE, --output=FILE      output file (only if 1 input file)\n",
    "  -q NUM, --quality=NUM       compression level (0-11)\n",
    "  -t, --test                  test compressed file integrity\n",
    "  -v, --verbose               verbose mode\n",
    "  -w NUM, --lgwin=NUM         set LZ77 window size (0, 10-24)\n",
    "                              window size = 2**NUM - 16\n",
    "                              0 lets compressor choose the optimal value\n",
    "  --large_window=NUM          use incompatible large-window brotli\n",
    "                              bitstream with window size (0, 10-30)\n",
    "                              WARNING: this format is not compatible\n",
    "                              with brotli RFC 7932 and may not be\n",
    "                              decodable with regular brotli decoders\n",
    "  -C B64, --comment=B64       set comment; argument is base64-decoded first;\n",
    "                              (maximal decoded length: 80)\n",
    "                              when decoding: check stream comment;\n",
    "                              when encoding: embed comment (fingerprint)\n",
    "  -D FILE, --dictionary=FILE  use FILE as raw (LZ77) dictionary\n",
    "  -K, --concatenated          allows concatenated brotli streams as input\n",
    "  -S SUF, --suffix=SUF        output file suffix (default:'.br')\n",
    "  -V, --version               display version and exit\n",
    "  -Z, --best                  use best compression level (11) (default)\n",
    "Simple options could be coalesced, i.e. '-9kf' is equivalent to '-9 -k -f'.\n",
    "With no FILE, or when FILE is -, read standard input.\n",
    "All arguments after '--' are treated as files.\n"]

private def invalid (msg : String) : Parsed :=
  .stop 1 usage (if msg.isEmpty then "" else msg ++ "\n")

private abbrev Step := Except Parsed

private def reject {α : Type} (msg : String) : Step α := .error (invalid msg)

-- Seen bits are needed even for explicit default values (e.g. -k, -Z,
-- -S .br, or a comment that decodes to zero bytes).
private structure Scan where
  opt : Opt := {}
  qualitySet : Bool := false
  keepOrRmSet : Bool := false
  suffixSet : Bool := false
  commentSet : Bool := false
  literal : Bool := false
  nonInputs : Nat := 0
  revFiles : List String := []

private def unique (seen : Bool) (msg : String) (updated : Scan) : Step Scan :=
  if seen then reject msg else .ok updated

private def setQuality (s : Scan) (q : Nat) : Step Scan :=
  unique s.qualitySet "quality already set"
    { s with qualitySet := true, opt := { s.opt with quality := q } }

private def setMode (s : Scan) (spelling : String) (m : Mode) : Step Scan :=
  unique (s.opt.mode != .compress) ("command already set when parsing " ++ spelling)
    { s with opt := { s.opt with mode := m } }

private def flag (s : Scan) (c : Char) (spelling : String) : Step Scan :=
  let o := s.opt
  if c.isDigit then setQuality s (c.toNat - '0'.toNat) else
  match c with
  | 'h' => .error (.stop 0 "" usage)
  | 'V' => .error (.stop 0 "brotli 1.2.0\n" "")
  | 'Z' => setQuality s 11
  | 'd' => setMode s spelling .decompress
  | 't' => setMode s spelling .test
  | 'c' => unique o.stdout "write to standard output already set"
      { s with opt := { o with stdout := true } }
  | 'f' => unique o.force "force output overwrite already set"
      { s with opt := { o with force := true } }
  | 'j' | 'k' => unique s.keepOrRmSet "argument --rm / -j or --keep / -k already set"
      { s with keepOrRmSet := true, opt := { o with remove := c == 'j' } }
  | 's' => unique o.squash "argument --squash / -s already set"
      { s with opt := { o with squash := true } }
  | 'n' => unique (!o.copyStat) "argument --no-copy-stat / -n already set"
      { s with opt := { o with copyStat := false } }
  | 'v' => unique (o.verbose != 0) "argument --verbose / -v already set"
      { s with opt := { o with verbose := 1 } }
  | 'K' => unique o.concat "argument -K / --concatenated already set"
      { s with opt := { o with concat := true } }
  | _ => reject ("invalid argument " ++ spelling)

private def longFlag? : String → Option Char
  | "stdout" => some 'c'
  | "decompress" => some 'd'
  | "force" => some 'f'
  | "help" => some 'h'
  | "rm" => some 'j'
  | "squash" => some 's'
  | "keep" => some 'k'
  | "no-copy-stat" => some 'n'
  | "test" => some 't'
  | "verbose" => some 'v'
  | "concatenated" => some 'K'
  | "version" => some 'V'
  | "best" => some 'Z'
  | _ => none

private def sextet? (c : Char) : Option Nat :=
  if c >= 'A' && c <= 'Z' then some (c.toNat - 'A'.toNat)
  else if c >= 'a' && c <= 'z' then some (c.toNat - 'a'.toNat + 26)
  else if c.isDigit then some (c.toNat - '0'.toNat + 52)
  else if c == '+' || c == '-' then some 62
  else if c == '/' || c == '_' then some 63
  else none

-- acc holds just the bits not yet emitted. The CLI ignores an incomplete
-- final octet and permits up to two trailing pad characters.
private def decode64 (cs : List Char) (acc bits pads : Nat) (out : Octets) : Option Octets :=
  match cs with
  | [] => some out
  | c :: rest =>
    if c == ' ' || c == '\t' || c == '\r' || c == '\n' then
      decode64 rest acc bits pads out
    else if c == '=' then
      if pads < 2 then decode64 rest acc bits (pads+1) out else none
    else if pads != 0 then none
    else match sextet? c with
      | none => none
      | some d =>
        let v := acc * 64 + d
        if bits + 6 < 8 then decode64 rest v (bits+6) 0 out
        else if out.size >= 80 then none
        else
          let k := bits + 6 - 8
          decode64 rest (v % (1 <<< k)) k 0 (out.push (v >>> k).toUInt8)

private inductive Param where
  | quality | window (large : Bool) | comment | dict | output | suffix

private def shortParam? : Char → Option Param
  | 'q' => some .quality
  | 'w' => some (.window false)
  | 'C' => some .comment
  | 'D' => some .dict
  | 'o' => some .output
  | 'S' => some .suffix
  | _ => none

-- Simple long flags require an exact match, but the left side of a
-- key=value argument may be a prefix. The order resolves "" and "l".
private def longParam? (key : String) : Option Param :=
  if "comment".startsWith key then some .comment
  else if "dictionary".startsWith key then some .dict
  else if "lgwin".startsWith key then some (.window false)
  else if "large_window".startsWith key then some (.window true)
  else if "output".startsWith key then some .output
  else if "quality".startsWith key then some .quality
  else if "suffix".startsWith key then some .suffix
  else none

private def decimal? (v : String) (hi : Nat) : Option Nat := do
  -- The two numeric options have upper bounds of at most 30.
  if v.utf8ByteSize > 2 then none else
    let n ← v.toNat?
    if n <= hi && toString n == v then some n else none

private def setParam (s : Scan) (p : Param) (v : String) (long : Bool) : Step Scan :=
  let o := s.opt
  match p with
  | .quality =>
    if s.qualitySet then reject "quality already set" else
    match decimal? v 11 with
    | some q => setQuality s q
    | none => reject ("error parsing quality value [" ++ v ++ "]")
  | .window large =>
    if o.window.isSome then reject "lgwin parameter already set" else
    match decimal? v (if large then 30 else 24) with
    | none => reject ("error parsing lgwin value [" ++ v ++ "]")
    | some n =>
      if n != 0 && n < 10 then reject ("lgwin parameter (" ++ v ++ ") smaller than the minimum (10)")
      else .ok { s with opt := { o with window := some n, largeWindow := large } }
  | .comment =>
    if s.commentSet then reject "comment already set" else
    match decode64 v.toList 0 0 0 #[] with
    | none => reject "invalid base64-encoded comment"
    | some data => .ok { s with commentSet := true, opt := { o with comment := data } }
  | .dict => unique o.dictionary.isSome "dictionary path already set"
      { s with opt := { o with dictionary := some v } }
  | .output =>
    if o.stdout then reject ("write to standard output already set (" ++
        (if long then "--output" else "-o") ++ ")")
    else .ok { s with opt := { o with output := some v } }
  | .suffix => unique s.suffixSet "suffix already set"
      { s with suffixSet := true, opt := { o with suffix := v } }

private def scanLong (s : Scan) (cs : List Char) : Step Scan :=
  let body := String.ofList cs
  match longFlag? body with
  | some c => flag s c ("--" ++ body)
  | none =>
    let (ks, tail) := cs.span (· != '=')
    match tail with
    | '=' :: c :: rest =>
      match longParam? (.ofList ks) with
      | some p => setParam s p (.ofList (c :: rest)) true
      | none => reject ("invalid parameter: [" ++ body ++ "]")
    | _ => reject ("must pass the parameter as --" ++ body ++ "=value")

private def expected (c : Char) : String := "expected parameter for argument -" ++ String.singleton c

-- The only short option allowed to consume the next argv element is
-- the last letter of its group; "-vq 1" is valid and "-vq1" is not.
private def scanShort (s : Scan) (cs : List Char) : Step (Scan × Option (Char × Param)) :=
  match cs with
  | [] => .ok (s, none)
  | c :: rest =>
    match shortParam? c with
    | some p => if rest.isEmpty then .ok (s, some (c,p)) else reject (expected c)
    | none => do
      let next ← flag s c ("-" ++ String.singleton c)
      scanShort next rest

private def finish (s : Scan) : Parsed :=
  let o := s.opt
  if (o.stdout && (o.squash || s.revFiles.length > 1)) ||
      (o.mode == .test && (o.stdout || o.output.isSome)) ||
      (o.concat && (o.mode != .decompress || !o.comment.isEmpty)) ||
      o.suffix.contains '/' || o.suffix.contains '\\' then invalid ""
  else .run { o with files := s.revFiles.reverse }

private def scan (s : Scan) : List String → Parsed
  | [] => finish s
  | arg :: rest =>
    let advanced := { s with nonInputs := s.nonInputs + 1 }
    let withFile := { s with revFiles := arg :: s.revFiles }
    if arg.isEmpty then scan advanced rest
    else if s.nonInputs >= 23 then invalid "too many options passed"
    else if s.literal then scan withFile rest
    else match arg.toList with
      | ['-', '-'] => scan { advanced with literal := true } rest
      | '-' :: '-' :: cs =>
        match scanLong advanced cs with
        | .error stop => stop
        | .ok next => scan next rest
      | '-' :: c :: cs =>
        match scanShort advanced (c :: cs) with
        | .error stop => stop
        | .ok (next, none) => scan next rest
        | .ok (next, some (k,p)) =>
          match rest with
          | [] => invalid (expected k)
          | v :: tail =>
            if v.isEmpty then invalid (expected k) else
            match setParam next p v false with
            | .error stop => stop
            | .ok more => scan { more with nonInputs := more.nonInputs + 1 } tail
      | _ => scan withFile rest

def parse (args : List String) : Parsed := scan {} args

end Br.Args

