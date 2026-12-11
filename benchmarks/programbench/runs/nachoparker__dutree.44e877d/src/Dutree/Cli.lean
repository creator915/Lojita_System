import Dutree.Types
namespace Dutree.Cli
open Dutree.Types

private inductive Arity where
  | switch
  | optional
  | required
  deriving BEq

private structure OptionSpec where
  short : Char
  long : String
  arity : Arity := .switch
  repeatable : Bool := false

private def specs : List OptionSpec := [
  ⟨'d', "depth", .optional, false⟩,
  ⟨'a', "aggr", .optional, false⟩,
  { short := 's', long := "summary" },
  { short := 'u', long := "usage" },
  { short := 'b', long := "bytes" },
  { short := 'f', long := "files-only" },
  ⟨'x', "exclude", .required, true⟩,
  { short := 'H', long := "no-hidden" },
  { short := 'A', long := "ascii" },
  { short := 'h', long := "help" },
  { short := 'v', long := "version" }
]

private structure Raw where
  flags : List (Char × Option String) := []
  pathsRev : List String := []

private def Raw.add (r : Raw) (opt : OptionSpec) (v : Option String) : Raw :=
  { r with flags := (opt.short, v) :: r.flags }

private def Raw.present (r : Raw) (k : Char) : Bool :=
  r.flags.any (fun f => f.1 == k)

private def Raw.value (r : Raw) (k : Char) : Option String :=
  (r.flags.find? (fun f => f.1 == k)).bind Prod.snd

private def Raw.values (r : Raw) (k : Char) : List String :=
  r.flags.reverse.filterMap (fun f => if f.1 == k then f.2 else none)

private structure Pending where
  spec : OptionSpec
  spelling : String
  longForm : Bool

private def unknown (name : String) := "Unrecognized option: '" ++ name ++ "'"
private def missing (name : String) := "Argument to option '" ++ name ++ "' missing"

-- A short option that takes a value ends its cluster: the suffix, if any,
-- is its value, not more switches.
private def cluster (r : Raw) : List Char → Except String (Raw × Option Pending)
  | [] => .ok (r, none)
  | c :: cs => do
    let name := String.singleton c
    let some opt := specs.find? (fun o => o.short == c) | throw (unknown name)
    if opt.arity == .switch then
      cluster (r.add opt none) cs
    else if cs.isEmpty then
      pure (r, some ⟨opt, name, false⟩)
    else
      pure (r.add opt (some (String.ofList cs)), none)

private def longOption (r : Raw) (cs : List Char) : Except String (Raw × Option Pending) := do
  let name := String.ofList (cs.takeWhile (· != '='))
  let arg := match cs.dropWhile (· != '=') with
    | [] => none
    | _ :: chars => some (String.ofList chars)
  -- A one-character alias also works after "--", with long-form value rules.
  let some opt := specs.find? (fun o => o.long == name || String.singleton o.short == name)
    | throw (unknown name)
  if opt.arity == .switch then
    if arg.isSome then throw ("Option '" ++ name ++ "' does not take an argument")
    else pure (r.add opt none, none)
  else if arg.isSome then pure (r.add opt arg, none)
  else pure (r, some ⟨opt, name, true⟩)

private def isOption (s : String) := s != "-" && s.startsWith "-"

private def scan (r : Raw) : List String → Except String Raw
  | [] => .ok r
  | a :: rest => do
    if a == "--" then
      return { r with pathsRev := rest.reverse ++ r.pathsRev }
    if !isOption a then
      return ← scan { r with pathsRev := a :: r.pathsRev } rest
    let (r', p) ← match a.toList with
      | '-' :: '-' :: cs => longOption r cs
      | _ :: cs => cluster r cs
      | [] => pure (r, none)
    match p with
    | none => scan r' rest
    | some pending =>
      let nextFits := !pending.longForm && rest.head?.any (fun nxt => !isOption nxt)
      if pending.spec.arity == .required || nextFits then
        match rest with
        | [] => throw (missing pending.spelling)
        | nxt :: tail => scan (r'.add pending.spec (some nxt)) tail
      else scan (r'.add pending.spec none) rest

private def validate (r : Raw) : Except String Raw :=
  match specs.find? (fun o =>
      !o.repeatable && (r.flags.filter (fun f => f.1 == o.short)).length > 1) with
  | some o => .error ("Option '" ++ o.long ++ "' given more than once")
  | none => .ok r

private def helpText (prog : String) : String :=
  "Usage: " ++ prog ++ " [options] <path> [<path>..]\n\n" ++
  "Options:\n" ++
  "    -d, --depth [DEPTH] show directories up to depth N (def 1)\n" ++
  "    -a, --aggr [N[KMG]] aggregate smaller than N B/KiB/MiB/GiB (def 1M)\n" ++
  "    -s, --summary       equivalent to -da, or -d1 -a1M\n" ++
  "    -u, --usage         report real disk usage instead of file size\n" ++
  "    -b, --bytes         print sizes in bytes\n" ++
  "    -f, --files-only    skip directories for a fast local overview\n" ++
  "    -x, --exclude NAME  exclude matching files or directories\n" ++
  "    -H, --no-hidden     exclude hidden files\n" ++
  "    -A, --ascii         ASCII characters only, no colors\n" ++
  "    -h, --help          show help\n" ++
  "    -v, --version       print version number\n"

private def modulus : Nat := 18446744073709551616
private def oneMiB : Nat := 1048576

-- Read an unsigned 64-bit decimal without accumulating unbounded bignums.
private def decimal? (cs : List Char) : Option Nat :=
  if cs.isEmpty then none
  else cs.foldlM (fun n c =>
    if !c.isDigit then none else
      let v := n * 10 + (c.toNat - '0'.toNat)
      if v < modulus then some v else none) 0

private def depthValue? (s : String) : Option Nat :=
  match s.toList with
  | '+' :: cs => decimal? cs
  | cs => decimal? cs

private def unitFactor : Char → Nat
  | 'K' | 'k' => 1024
  | 'M' | 'm' => oneMiB
  | 'G' | 'g' => 1073741824
  | 'T' | 't' => 1099511627776
  | _ => 1

private def badNumber (pid : Nat) (kind : String) : Output := {
  code := 101
  err := "\nthread 'main' (" ++ toString pid ++ ") panicked at src/lib.rs:175:56:\n" ++
         "called `Result::unwrap()` on an `Err` value: ParseIntError { kind: " ++ kind ++ " }\n" ++
         "note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n"
}

private def decimalRanges : List (Nat × Nat) := [
  (0x660,0x669), (0x6f0,0x6f9), (0x7c0,0x7c9), (0x966,0x96f), (0x9e6,0x9ef), (0xa66,0xa6f),
  (0xae6,0xaef), (0xb66,0xb6f), (0xbe6,0xbef), (0xc66,0xc6f), (0xce6,0xcef), (0xd66,0xd6f),
  (0xde6,0xdef), (0xe50,0xe59), (0xed0,0xed9), (0xf20,0xf29), (0x1040,0x1049), (0x1090,0x1099),
  (0x17e0,0x17e9), (0x1810,0x1819), (0x1946,0x194f), (0x19d0,0x19d9), (0x1a80,0x1a89), (0x1a90,0x1a99),
  (0x1b50,0x1b59), (0x1bb0,0x1bb9), (0x1c40,0x1c49), (0x1c50,0x1c59), (0xa620,0xa629), (0xa8d0,0xa8d9),
  (0xa900,0xa909), (0xa9d0,0xa9d9), (0xa9f0,0xa9f9), (0xaa50,0xaa59), (0xabf0,0xabf9), (0xff10,0xff19),
  (0x104a0,0x104a9), (0x10d30,0x10d39), (0x10d40,0x10d49), (0x11066,0x1106f), (0x110f0,0x110f9), (0x11136,0x1113f),
  (0x111d0,0x111d9), (0x112f0,0x112f9), (0x11450,0x11459), (0x114d0,0x114d9), (0x11650,0x11659), (0x116c0,0x116c9),
  (0x116d0,0x116e3), (0x11730,0x11739), (0x118e0,0x118e9), (0x11950,0x11959), (0x11bf0,0x11bf9), (0x11c50,0x11c59),
  (0x11d50,0x11d59), (0x11da0,0x11da9), (0x11de0,0x11de9), (0x11f50,0x11f59), (0x16130,0x16139), (0x16a60,0x16a69),
  (0x16ac0,0x16ac9), (0x16b50,0x16b59), (0x16d70,0x16d79), (0x1ccf0,0x1ccf9), (0x1d7ce,0x1d7ff), (0x1e140,0x1e149),
  (0x1e2f0,0x1e2f9), (0x1e4f0,0x1e4f9), (0x1e5f1,0x1e5fa), (0x1e950,0x1e959), (0x1fbf0,0x1fbf9)]

private def otherNumerals : List (Nat × Nat) := [
  (0xb2,0xb3), (0xb9,0xb9), (0xbc,0xbe), (0x9f4,0x9f9), (0xb72,0xb77), (0xbf0,0xbf2),
  (0xc78,0xc7e), (0xd58,0xd5e), (0xd70,0xd78), (0xf2a,0xf33), (0x1369,0x137c), (0x16ee,0x16f0),
  (0x17f0,0x17f9), (0x19da,0x19da), (0x2070,0x2070), (0x2074,0x2079), (0x2080,0x2089), (0x2150,0x2182),
  (0x2185,0x2189), (0x2460,0x249b), (0x24ea,0x24ff), (0x2776,0x2793), (0x2cfd,0x2cfd), (0x3007,0x3007),
  (0x3021,0x3029), (0x3038,0x303a), (0x3192,0x3195), (0x3220,0x3229), (0x3248,0x324f), (0x3251,0x325f),
  (0x3280,0x3289), (0x32b1,0x32bf), (0xa6e6,0xa6ef), (0xa830,0xa835), (0x10107,0x10133), (0x10140,0x10178),
  (0x1018a,0x1018b), (0x102e1,0x102fb), (0x10320,0x10323), (0x10341,0x10341), (0x1034a,0x1034a), (0x103d1,0x103d5),
  (0x10858,0x1085f), (0x10879,0x1087f), (0x108a7,0x108af), (0x108fb,0x108ff), (0x10916,0x1091b), (0x109bc,0x109bd),
  (0x109c0,0x109cf), (0x109d2,0x109ff), (0x10a40,0x10a48), (0x10a7d,0x10a7e), (0x10a9d,0x10a9f), (0x10aeb,0x10aef),
  (0x10b58,0x10b5f), (0x10b78,0x10b7f), (0x10ba9,0x10baf), (0x10cfa,0x10cff), (0x10e60,0x10e7e), (0x10f1d,0x10f26),
  (0x10f51,0x10f54), (0x10fc5,0x10fcb), (0x11052,0x11065), (0x111e1,0x111f4), (0x1173a,0x1173b), (0x118ea,0x118f2),
  (0x11c5a,0x11c6c), (0x11fc0,0x11fd4), (0x12400,0x1246e), (0x16b5b,0x16b61), (0x16e80,0x16e96), (0x16ff4,0x16ff6),
  (0x1d2c0,0x1d2d3), (0x1d2e0,0x1d2f3), (0x1d360,0x1d378), (0x1e8c7,0x1e8cf), (0x1ec71,0x1ecab), (0x1ecad,0x1ecaf),
  (0x1ecb1,0x1ecb4), (0x1ed01,0x1ed2d), (0x1ed2f,0x1ed3d), (0x1f100,0x1f10c)]

private def matchesRange (rs : List (Nat × Nat)) (c : Char) : Bool :=
  c.toNat >= 128 && rs.any (fun (lo, hi) => lo <= c.toNat && c.toNat <= hi)

private def decimalChar (c : Char) := c.isDigit || matchesRange decimalRanges c

private def aggrValue (pid : Nat) (s : String) : Except Output Nat := do
  let cs := s.toList
  let ds := cs.takeWhile decimalChar
  let invalid : Output := { code := 1, err := "invalid argument '" ++ s ++ "'\n" }
  if ds.isEmpty then throw invalid
  let factor ← match cs.dropWhile decimalChar with
    | [] => pure 1
    | [u] => if matchesRange otherNumerals u then throw (badNumber pid "InvalidDigit") else pure (unitFactor u)
    | _ => throw invalid
  if ds.any (fun c => !c.isDigit) then throw (badNumber pid "InvalidDigit")
  let some n := decimal? ds | throw (badNumber pid "PosOverflow")
  -- Conversion of the literal is checked; scaling uses 64-bit arithmetic.
  return (n * factor) % modulus

private def runOptions (pid : Nat) (r : Raw) : Except Output Options := do
  let depth := if r.present 'd' then some ((((r.value 'd').bind depthValue?).filter (· < 256)).getD 1) else none
  let aggr ← match r.value 'a' with
    | some s => some <$> aggrValue pid s
    | none => pure (if r.present 'a' then some oneMiB else none)
  let summary := r.present 's'
  return {
    depth := if summary then some 1 else depth
    aggr := if summary then some oneMiB else aggr
    usage := r.present 'u'
    bytes := r.present 'b'
    filesOnly := r.present 'f'
    exclude := r.values 'x'
    noHidden := r.present 'H'
    ascii := r.present 'A'
    paths := r.pathsRev.reverse
  }

/-- Parse argv after the program name. Syntax/occurrence errors take priority
    over help and version; only a run interprets the numeric option values. -/
def parse (prog : String) (args : List String) (pid : Nat := 1) : Command :=
  match (scan {} args).bind validate with
  | .error msg => .exit { code := 1, out := helpText prog, err := msg ++ "\n" }
  | .ok r =>
    if r.present 'h' then .exit { out := helpText prog }
    else if r.present 'v' then .exit { out := "dutree version 0.2.18\n" }
    else match runOptions pid r with
      | .error output => .exit output
      | .ok opts => .run opts

end Dutree.Cli
