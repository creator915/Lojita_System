import Dutree.Types
namespace Dutree.Cli

open Dutree.Types

private def helpText (program : String) : String :=
  "Usage: " ++ program ++ " [options] <path> [<path>..]\n\nOptions:\n" ++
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

private inductive Key where
  | depth | aggr | summary | usage | bytes | filesOnly
  | exclude | noHidden | ascii | help | version
  deriving BEq

private inductive Arity where
  | flag | optional | required

private structure Decl where
  key : Key
  short : Char
  long : String
  arity : Arity

-- Declaration order is also the priority order for duplicate diagnostics.
private def decls : List Decl := [
  ⟨.depth, 'd', "depth", .optional⟩,
  ⟨.aggr, 'a', "aggr", .optional⟩,
  ⟨.summary, 's', "summary", .flag⟩,
  ⟨.usage, 'u', "usage", .flag⟩,
  ⟨.bytes, 'b', "bytes", .flag⟩,
  ⟨.filesOnly, 'f', "files-only", .flag⟩,
  ⟨.exclude, 'x', "exclude", .required⟩,
  ⟨.noHidden, 'H', "no-hidden", .flag⟩,
  ⟨.ascii, 'A', "ascii", .flag⟩,
  ⟨.help, 'h', "help", .flag⟩,
  ⟨.version, 'v', "version", .flag⟩
]

private structure Raw where
  optsRev : List (Key × Option String) := []
  pathsRev : List String := []

private def Raw.note (s : Raw) (k : Key) (v : Option String) : Raw :=
  { s with optsRev := (k, v) :: s.optsRev }

private def Raw.lookup (s : Raw) (k : Key) : Option (Option String) :=
  (s.optsRev.find? (fun kv => kv.1 == k)).map Prod.snd

private def Raw.has (s : Raw) (k : Key) : Bool := (s.lookup k).isSome

private inductive Next where
  | more (s : Raw)
  | stop
  | requireWord (s : Raw) (k : Key) (spelling : String)
  | optionalWord (s : Raw) (k : Key)

private def unknown (name : String) : String := "Unrecognized option: '" ++ name ++ "'"

private def shortCluster (s : Raw) (chars : List Char) : Except String Next :=
  match chars with
  | [] => .ok (.more s)
  | c :: cs =>
    let name := String.singleton c
    match decls.find? (fun d => d.short == c) with
    | none => .error (unknown name)
    | some d =>
      match d.arity, cs with
      | .flag, _ => shortCluster (s.note d.key none) cs
      | .optional, [] => .ok (.optionalWord s d.key)
      | .required, [] => .ok (.requireWord s d.key name)
      | _, _ :: _ => .ok (.more (s.note d.key (some (String.ofList cs))))
termination_by structural chars

private def longOption (s : Raw) (chars : List Char) : Except String Next :=
  let name := String.ofList (chars.takeWhile (· != '='))
  let value := match chars.dropWhile (· != '=') with
    | [] => none
    | _ :: cs => some (String.ofList cs)
  match decls.find? (fun d => name == d.long || name == String.singleton d.short) with
  | none => .error (unknown name)
  | some d =>
    match d.arity, value with
    | .flag, some _ => .error ("Option '" ++ name ++ "' does not take an argument")
    | .required, none => .ok (.requireWord s d.key name)
    | _, _ => .ok (.more (s.note d.key value))

private def token (s : Raw) (word : String) : Except String Next :=
  match word.toList with
  | ['-', '-'] => .ok .stop
  | '-' :: '-' :: cs => longOption s cs
  | '-' :: c :: cs => shortCluster s (c :: cs)
  | _ => .ok (.more { s with pathsRev := word :: s.pathsRev })

private def isOptionWord (w : String) : Bool := w.startsWith "-" && w != "-"

private def scan (s : Raw) (args : List String) : Except String Raw :=
  match args with
  | [] => .ok s
  | w :: ws => do
    match ← token s w with
    | .stop => return { s with pathsRev := ws.foldl (fun ps p => p :: ps) s.pathsRev }
    | .more t => scan t ws
    | .requireWord t k name =>
      match ws with
      | [] => .error ("Argument to option '" ++ name ++ "' missing")
      | x :: xs => scan (t.note k (some x)) xs
    | .optionalWord t k =>
      if ws.head?.any isOptionWord then scan (t.note k none) ws
      else
        match ws with
        | [] => .ok (t.note k none)
        | x :: xs => scan (t.note k (some x)) xs
termination_by structural args

private def wordLimit : Nat := 2^64
private def mebi : Nat := 1024^2

-- Bound the accumulator during conversion, independently of the operand length.
private def decimal64 (ds : List Char) : Option Nat :=
  if ds.isEmpty then none else
    ds.foldlM (fun n c =>
      let v := n * 10 + (c.toNat - '0'.toNat)
      if c.isDigit && v < wordLimit then some v else none) 0

private def depthValue (s : String) : Nat :=
  let ds := match s.toList with
    | '+' :: cs => cs
    | cs => cs
  let depth := (decimal64 ds).getD 1
  if depth ≤ 255 then depth else 1

private def factor (suffix : Char) : Nat :=
  match suffix.toLower with
  | 'k' => 1024
  | 'm' => mebi
  | 'g' => 1024^3
  | 't' => 1024^4
  | _ => 1

-- Non-ASCII decimal digits match the numeric part of the option syntax,
-- but cannot be converted by the ASCII unsigned-integer reader.
private def unicodeDigit (c : Char) : Bool :=
  let n := c.toNat
  if n < 128 then c.isDigit
  else (#[
    (1632, 1641), (1776, 1785), (1984, 1993), (2406, 2415), (2534, 2543), 
    (2662, 2671), (2790, 2799), (2918, 2927), (3046, 3055), (3174, 3183), 
    (3302, 3311), (3430, 3439), (3558, 3567), (3664, 3673), (3792, 3801), 
    (3872, 3881), (4160, 4169), (4240, 4249), (6112, 6121), (6160, 6169), 
    (6470, 6479), (6608, 6617), (6784, 6793), (6800, 6809), (6992, 7001), 
    (7088, 7097), (7232, 7241), (7248, 7257), (42528, 42537), (43216, 43225), 
    (43264, 43273), (43472, 43481), (43504, 43513), (43600, 43609), (44016, 44025), 
    (65296, 65305), (66720, 66729), (68912, 68921), (68928, 68937), (69734, 69743), 
    (69872, 69881), (69942, 69951), (70096, 70105), (70384, 70393), (70736, 70745), 
    (70864, 70873), (71248, 71257), (71360, 71369), (71376, 71395), (71472, 71481), 
    (71904, 71913), (72016, 72025), (72688, 72697), (72784, 72793), (73040, 73049), 
    (73120, 73129), (73184, 73193), (73552, 73561), (90416, 90425), (92768, 92777), 
    (92864, 92873), (93008, 93017), (93552, 93561), (118000, 118009), (120782, 120831), 
    (123200, 123209), (123632, 123641), (124144, 124153), (124401, 124410), (125264, 125273), 
    (130032, 130041)] : Array (Nat × Nat)).any fun (a,b) => a ≤ n && n ≤ b

private def intError (pid : Nat) (kind : String) : Reply := {
  code := 101
  stderr := "\nthread 'main' (" ++ toString pid ++ ") panicked at src/lib.rs:175:56:\n" ++
    "called `Result::unwrap()` on an `Err` value: ParseIntError { kind: " ++ kind ++ " }\n" ++
    "note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n"
}

private def sizeValue (pid : Nat) (s : String) : Except Reply Nat := do
  let bad : Reply := { code := 1, stderr := "invalid argument '" ++ s ++ "'\n" }
  let cs := s.toList
  let digits := cs.takeWhile unicodeDigit
  if digits.isEmpty then throw bad
  let scale ← match cs.dropWhile unicodeDigit with
    | [] => pure 1
    | [c] => pure (factor c)
    | _ => throw bad
  if !digits.all Char.isDigit then throw (intError pid "InvalidDigit")
  let some n := decimal64 digits | throw (intError pid "PosOverflow")
  return (n * scale) % wordLimit

private def aggregation (pid : Nat) : Option (Option String) → Except Reply (Option Nat)
  | none => .ok none
  | some none => .ok (some mebi)
  | some (some s) => (sizeValue pid s).map some

private def syntaxError (program msg : String) : Command :=
  .finish { code := 1, stdout := helpText program, stderr := msg ++ "\n" }

private def interpret (pid : Nat) (program : String) (s : Raw) : Command := Id.run do
  if let some d := decls.find? (fun d =>
      d.key != .exclude && s.optsRev.countP (fun kv => kv.1 == d.key) > 1) then
    return syntaxError program ("Option '" ++ d.long ++ "' given more than once")
  if s.has .help then return .finish { stdout := helpText program }
  if s.has .version then return .finish { stdout := "dutree version 0.2.18\n" }
  match aggregation pid (s.lookup .aggr) with
  | .error r => return .checkedError s.pathsRev.reverse r
  | .ok aggr =>
    let summary := s.has .summary
    let opts : Options := {
      depth := if summary then some 1 else
        (s.lookup .depth).map (fun v => (v.map depthValue).getD 1)
      aggr := if summary then some mebi else aggr
      usage := s.has .usage
      bytes := s.has .bytes
      filesOnly := s.has .filesOnly
      excludes := s.optsRev.foldl (fun xs kv => match kv with
        | (.exclude, some x) => x :: xs
        | _ => xs) []
      noHidden := s.has .noHidden
      ascii := s.has .ascii
    }
    return .run opts (if s.pathsRev.isEmpty then ["."] else s.pathsRev.reverse)

/-- Parse only argv[1..]; argv[0] is used verbatim in usage text. -/
def parse (program : String) (args : List String) (pid : Nat := 0) : Command :=
  match scan {} args with
  | .error msg => syntaxError program msg
  | .ok s => interpret pid program s

end Dutree.Cli
