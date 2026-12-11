import Std.Data
namespace Htmlq.Cli

structure Config where
  sels : List String := ["html"]
  remove : List String := []
  base : Option String := none
  detectBase : Bool := false
  attr : Option String := none
  filename : Option String := none
  output : Option String := none
  pretty : Bool := false
  text : Bool := false
  ignoreWhitespace : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Attribute requested for extraction, if any. -/
abbrev Config.attribute (c : Config) : Option String := c.attr

private inductive ValueKey where
  | attr | base | filename | output | removeNodes
  deriving BEq

private inductive Key where
  | detectBase | help | ignoreWhitespace | pretty | text | version
  | value (k : ValueKey)
  deriving BEq

private structure Spelling where
  long : String
  short : Char
  metavar : String := ""

private def spelling : Key → Spelling
  | .detectBase         => ⟨"detect-base", 'B', ""⟩
  | .help               => ⟨"help", 'h', ""⟩
  | .ignoreWhitespace   => ⟨"ignore-whitespace", 'w', ""⟩
  | .pretty             => ⟨"pretty", 'p', ""⟩
  | .text               => ⟨"text", 't', ""⟩
  | .version            => ⟨"version", 'V', ""⟩
  | .value .attr   => ⟨"attribute", 'a', " <attribute>"⟩
  | .value .base        => ⟨"base", 'b', " <base>"⟩
  | .value .filename    => ⟨"filename", 'f', " <FILE>"⟩
  | .value .output      => ⟨"output", 'o', " <FILE>"⟩
  | .value .removeNodes => ⟨"remove-nodes", 'r', " <SELECTOR>..."⟩

private def keys : List Key :=
  [.value .attr, .value .base, .detectBase, .value .filename, .help,
   .ignoreWhitespace, .value .output, .pretty, .value .removeNodes, .text, .version]

private def display (k : Key) : String :=
  let sp := spelling k
  "--" ++ sp.long ++ sp.metavar

private def fullUsage (prog : String) : String :=
  prog ++ " [FLAGS] [OPTIONS] [--] [selector]..."

private def versionLine := "htmlq 0.4.0"

private def helpMessage (prog : String) : String :=
  String.intercalate "\n"
    [versionLine, "Michael Maclean <michael@mgdm.net>", "Runs CSS selectors on HTML", "",
     "USAGE:", "    " ++ fullUsage prog, "", "FLAGS:",
     "    -B, --detect-base          Try to detect the base URL from the <base> tag in the document. If not found, default to",
     "                               the value of --base, if supplied",
     "    -h, --help                 Prints help information",
     "    -w, --ignore-whitespace    When printing text nodes, ignore those that consist entirely of whitespace",
     "    -p, --pretty               Pretty-print the serialised output",
     "    -t, --text                 Output only the contents of text nodes inside selected elements",
     "    -V, --version              Prints version information", "", "OPTIONS:",
     "    -a, --attribute <attribute>         Only return this attribute (if present) from selected elements",
     "    -b, --base <base>                   Use this URL as the base for links",
     "    -f, --filename <FILE>               The input file. Defaults to stdin",
     "    -o, --output <FILE>                 The output file. Defaults to stdout",
     "    -r, --remove-nodes <SELECTOR>...    Remove nodes matching this expression before output. May be specified multiple",
     "                                        times", "", "ARGS:",
     "    <selector>...    The CSS expression to select [default: html]", ""]

private abbrev Result (α : Type) := Except (UInt32 × String × String) α

private def problem {α : Type} (prog : String) (seen : List Key) (msg : String) : Result α :=
  let used := (keys.filter (fun k => seen.contains k)).map display
  let usage := if used.isEmpty then fullUsage prog else String.intercalate " " (prog :: used)
  .error (1, "", "error: " ++ msg ++ "\n\nUSAGE:\n    " ++ usage ++
    "\n\nFor more information try --help\n")

-- Fixed-point Jaro-Winkler similarity for long option suggestions. Match each
-- character at most once, then compare the two orders of the matched characters.
private def similarity (xs ys : List Char) : Nat := Id.run do
  if xs.isEmpty || ys.isEmpty then return 0
  let window := max xs.length ys.length / 2 - 1
  let indexed := ys.zipIdx
  let mut used : List Nat := []
  let mut revChars : List Char := []
  for (x, i) in xs.zipIdx do
    if let some (_, j) := indexed.find? (fun (y, j) =>
        x == y && decide (i ≤ j + window ∧ j ≤ i + window) && !used.contains j) then
      used := j :: used
      revChars := x :: revChars
  let m := used.length
  if m == 0 then return 0
  let inOrder := (indexed.filter fun p => used.contains p.2).map Prod.fst
  let wrong := ((revChars.reverse.zip inOrder).filter (fun p => p.1 != p.2)).length
  let scale := 100000
  let j := (scale * m / xs.length + scale * m / ys.length +
    scale * (2*m - wrong) / (2*m)) / 3
  let common := (((xs.take 4).zip ys).takeWhile (fun p => p.1 == p.2)).length
  return if j > 70000 then j + common * (scale - j) / 10 else j

private def suggestion (name : String) : Option Key := Id.run do
  let xs := name.toList
  let mut best := 80000
  let mut guess := none
  for k in keys do
    let score := similarity xs (spelling k).long.toList
    if score > best then
      best := score
      guess := some k
  return guess

private def unexpected {α : Type} (prog : String) (seen : List Key) (token : String)
    (guess : Option Key := none) : Result α :=
  let msg := "Found argument '" ++ token ++ "' which wasn't expected, or isn't valid in this context"
  match guess with
  | none   => problem prog seen msg
  | some k => problem prog (k :: seen) (msg ++ "\n\tDid you mean \x1b[32m--\x1b[0m\x1b[32m" ++
      (spelling k).long ++ "\x1b[0m?")

private structure Scan where
  -- Accumulate both ordered lists backwards until the final configuration.
  cfg : Config := { sels := [] }
  seen : List Key := []
  pending : Option ValueKey := none
  missing : Option ValueKey := none
  duplicate : Option Key := none

private def interrupt (s : Scan) : Scan :=
  { s with pending := none, missing := s.missing.orElse (fun _ => s.pending) }

private def remember (s : Scan) (k : Key) : Scan :=
  if s.seen.contains k then
    if k == .value .removeNodes then s
    else { s with duplicate := s.duplicate.orElse (fun _ => some k) }
  else { s with seen := k :: s.seen }

private def setValue (cfg : Config) (v : String) : ValueKey → Config
  | .attr   => { cfg with attr := some v }
  | .base        => { cfg with base := some v }
  | .filename    => { cfg with filename := some v }
  | .output      => { cfg with output := some v }
  | .removeNodes => { cfg with remove := v :: cfg.remove }

private def acceptKey (prog : String) (s : Scan) (k : Key) (attached : Option String) : Result Scan :=
  let s := remember s k
  match k with
  | .help             => .error (0, helpMessage prog, "")
  | .version          => .error (0, versionLine ++ "\n", "")
  | .detectBase       => .ok { s with cfg := { s.cfg with detectBase := true } }
  | .ignoreWhitespace => .ok { s with cfg := { s.cfg with ignoreWhitespace := true } }
  | .pretty           => .ok { s with cfg := { s.cfg with pretty := true } }
  | .text             => .ok { s with cfg := { s.cfg with text := true } }
  | .value opt        =>
    match attached with
    | some v => .ok { s with cfg := setValue s.cfg v opt }
    | none   => .ok { s with pending := some opt }

private def shorts (prog : String) (s : Scan) : List Char → Result Scan
  | [] => .ok s
  | c :: cs => do
    let some k := keys.find? (fun key => (spelling key).short == c)
      | unexpected prog s.seen ("-" ++ String.singleton c)
    match k with
    | .value _ =>
      let v := match cs with
        | []        => none
        | '=' :: vs => some (String.ofList vs)
        | vs        => some (String.ofList vs)
      acceptKey prog s k v
    | _ =>
      let s' ← acceptKey prog s k none
      shorts prog s' cs

private def longOpt (prog : String) (s : Scan) (cs : List Char) : Result Scan :=
  let name := String.ofList (cs.takeWhile (· != '='))
  match keys.find? (fun k => (spelling k).long == name) with
  | none   => unexpected prog s.seen ("--" ++ name) (suggestion name)
  | some k =>
    let v := match cs.dropWhile (· != '=') with
      | []      => none
      | _ :: vs => some (String.ofList vs)
    acceptKey prog s k v

private def finishScan (prog : String) (s : Scan) (trailing : List String) : Result Config :=
  let lacks := fun (k : ValueKey) => match k with
    | .attr => s.cfg.attr.isNone
    | .base => s.cfg.base.isNone
    | .filename => s.cfg.filename.isNone
    | .output => s.cfg.output.isNone
    | .removeNodes => s.cfg.remove.isEmpty
  let missing := (s.pending.filter lacks).orElse fun _ => s.seen.reverse.findSome? (fun k =>
    match k with | .value v => if lacks v then some v else none | _ => none)
  match missing, s.duplicate with
  | some k, _ => problem prog s.seen
      ("The argument '" ++ display (.value k) ++ "' requires a value but none was supplied")
  | _, some k => problem prog s.seen
      ("The argument '" ++ display k ++ "' was provided more than once, but cannot be used multiple times")
  | none, none =>
    let sels := s.cfg.sels.reverse ++ trailing
    .ok { s.cfg with sels := if sels.isEmpty then ["html"] else sels, remove := s.cfg.remove.reverse }

private def scanArgs (prog : String) (s : Scan) : List String → Result Config
  | [] => finishScan prog s []
  | arg :: rest => do
    match arg.toList with
    | ['-', '-'] => finishScan prog s rest
    | '-' :: '-' :: cs =>
      let s' ← longOpt prog (interrupt s) (cs.dropWhile (· == '-'))
      scanArgs prog s' rest
    | '-' :: c :: cs =>
      let s' ← shorts prog (interrupt s) (c :: cs)
      scanArgs prog s' rest
    | _ =>
      let cfg := match s.pending with
        | some opt => setValue s.cfg arg opt
        | none     => { s.cfg with sels := arg :: s.cfg.sels }
      scanArgs prog { s with pending := none, cfg := cfg } rest

/-- Parse argv excluding argv[0]. An early exit carries (status, stdout, stderr);
    selectors and removal expressions are returned verbatim for the query stage. -/
def parse (args : List String) (programName : String) : Except (UInt32 × String × String) Config :=
  let prog := (programName.splitOn "/").foldl (fun p part => if part.isEmpty then p else part) "htmlq"
  scanArgs prog {} args

end Htmlq.Cli


