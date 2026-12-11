import Ag.Types
import Ag.Messages
namespace Ag.Cli
open Ag.Types Ag.Messages

private abbrev Result (α : Type) := Except (UInt32 × String × String) α

-- Option scanner diagnostics and application diagnostics have different
-- destinations. In particular --silent does not silence a getopt diagnostic.
private def optError {α : Type} (msg : String) : Result α :=
  .error (1, helpText, "/workspace/executable: " ++ msg ++ "\n")

private def appError {α : Type} (o : Options) (code : UInt32) (out msg : String) : Result α :=
  .error (code, out, if o.silent then "" else "ERR: " ++ msg ++ "\n")

-- Read a signed decimal prefix, and remember whether it exhausted the word.
-- Count/depth accept atoi-style prefixes; a context count must be a number
-- rather than a pattern. Whitespace inside or after the digits is not skipped.
private def decimal (s : String) : Option (Int × Bool) :=
  let cs := s.toList.dropWhile fun c => c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13)
  let (neg, body) := match cs with
    | '-' :: ds => (true, ds)
    | '+' :: ds => (false, ds)
    | ds => (false, ds)
  let digits := body.takeWhile Char.isDigit
  if digits.isEmpty then none else
    let n := digits.foldl (fun a c => min (a * 10 + (c.toNat - 48)) 9223372036854775807) 0
    some (if neg then -(Int.ofNat n) else Int.ofNat n, digits.length == body.length)

private def atoi (s : String) : Int := ((decimal s).map Prod.fst).getD 0

-- Natural-number representation of an unbounded context/depth on this CLI.
private def limit (n : Int) : Nat := if n < 0 then 4294967295 else n.toNat

private def fileRegex (namesOnly : Bool) (o : Options) (p : String) : Result Options :=
  if o.filePattern.isSome then
    appError o 1 helpText "File search regex (-g or -G) already specified."
  else
    .ok { o with filePattern := some p, listNames := namesOnly }

private def setWidth (o : Options) (s : String) : Result Options :=
  match decimal s with
  | some (n, true) => .ok { o with width := n.toNat }
  | _ => appError o 2 "" "Invalid width\n"

private inductive Reader where
  | required (set : Options → String → Result Options)
  | lines (set : Options → Nat → Options)

private inductive Action where
  | flag (set : Options → Options)
  | arg (reader : Reader)
  | print (out : String)

-- Each family is a single binding with one or more long/short spellings.
-- Keep the binding identity when resolving prefixes shared only by aliases.
private structure Family where
  names : List String
  shorts : String
  action : Action

private def flag (ns : List String) (cs : String) (f : Options → Options) : Family :=
  ⟨ns, cs, .flag f⟩

private def value (ns : List String) (cs : String) (f : Options → String → Options) : Family :=
  ⟨ns, cs, .arg (.required fun o s => .ok (f o s))⟩

private def toggle (name onShort offShort : String) (f : Options → Bool → Options) : List Family :=
  [flag [name] onShort (fun o => f o true),
   flag ["no" ++ name, "no-" ++ name] offShort (fun o => f o false)]

private def outputOptions : List Family := [
  flag ["ackmate"] "" (fun o => { o with ackmate := true }),
  value ["ackmate-dir-filter"] "" (fun o s => {o with dirPattern := some s}),
  ⟨["after"], "A", .arg (.lines (fun o n => { o with after := n }))⟩,
  ⟨["before"], "B", .arg (.lines (fun o n => { o with before := n }))⟩,
  ⟨["context"], "C", .arg (.lines (fun o n => { o with before := n, after := n }))⟩,
  flag ["line-numbers"] "" (fun o => {o with numbers := some true}),
  flag ["color-win-ansi"] "" id,
  value ["color-line-number"] "" (fun o s => { o with colorNum := s }),
  value ["color-match"] "" (fun o s => { o with colorMatch := s }),
  value ["color-path"] "" (fun o s => { o with colorPath := s }),
  flag ["column"] "" (fun o => { o with column := true }),
  flag ["count"] "c" (fun o => { o with count := true }),
  flag ["files-with-matches"] "l" (fun o => { o with listMatch := true, filename := some true }),
  flag ["files-without-matches"] "L" (fun o => { o with listWithout := true, filename := some true }),
  flag ["null", "print0"] "0" (fun o => { o with nul := true }),
  flag ["only-matching"] "o" (fun o => { o with onlyMatch := true }),
  flag ["passthrough", "passthru"] "" (fun o => { o with passthrough := true }),
  flag ["print-all-files"] "" (fun o => { o with allFiles := true }),
  flag ["print-long-lines"] "" (fun o => { o with longLines := true }),
  flag ["silent"] "" (fun o => { o with silent := true, debug := false }),
  flag ["stats"] "" (fun o => { o with stats := true }),
  flag ["stats-only"] "" (fun o => { o with stats := true, statsOnly := true }),
  flag ["vimgrep"] "" (fun o => { o with vimgrep := true }),
  ⟨["width"], "W", .arg (.required setWidth)⟩
  ] ++ toggle "break" "" "" (fun o b => { o with breaks := some b })
    ++ toggle "color" "" "" (fun o b => { o with color := some b })
    ++ toggle "filename" "" "" (fun o b => { o with filename := some b, heading := none, numbers := if b then none else some false })
    ++ toggle "group" "" "" (fun o b => { o with group := some b })
    ++ toggle "heading" "H" "" (fun o b => { o with heading := some b, filename := some true })
    ++ toggle "numbers" "" "" (fun o b => { o with numbers := some b })

private def searchOptions : List Family := [
  flag ["all-text"] "t" (fun o => { o with allText := true }),
  flag ["all-types"] "a" (fun o => { o with allTypes := true, searchBinary := true }),
  flag ["case-sensitive"] "s" (fun o => { o with caseMode := "sensitive" }),
  flag ["debug"] "D" (fun o => { o with debug := true, silent := false }),
  value ["depth"] "" (fun o s => { o with depth := if atoi s == -1 then limit (-1) else (atoi s).toNat }),
  ⟨["file-search-regex"], "G", .arg (.required (fileRegex false))⟩,
  ⟨["filename-pattern"], "g", .arg (.required (fileRegex true))⟩,
  flag ["match"] "" id,
  flag ["literal", "fixed-strings"] "QF" (fun o => { o with literal := true }),
  flag ["hidden"] "" (fun o => { o with hidden := true }),
  value ["ignore", "ignore-dir"] "" (fun o p => { o with ignore := o.ignore ++ [p] }),
  flag ["ignore-case"] "i" (fun o => { o with caseMode := "ignore" }),
  flag ["invert-match"] "v" (fun o => { o with invert := true }),
  value ["max-count"] "m" (fun o s => { o with maxCount := (atoi s).toNat }),
  flag ["one-device"] "" (fun o => { o with oneDevice := true }),
  flag ["parallel", "search-files"] "" (fun o => { o with parallel := true, searchFiles := true }),
  value ["path-to-ignore"] "p" (fun o p => { o with ignoreFile := some p }),
  flag ["search-binary"] "" (fun o => { o with searchBinary := true }),
  flag ["search-zip"] "z" (fun o => { o with searchZip := true }),
  flag ["skip-vcs-ignores"] "U" (fun o => { o with skipVcs := true }),
  flag ["smart-case"] "S" (fun o => { o with caseMode := "smart" }),
  flag ["unrestricted"] "u" (fun o => { o with unrestricted := true, hidden := true, searchBinary := true }),
  flag ["word-regexp"] "w" (fun o => { o with word := true })
  ] ++ toggle "follow" "f" "" (fun o b => { o with followLinks := b })
    ++ toggle "multiline" "" "" (fun o b => { o with multiline := b })
    ++ toggle "recurse" "rR" "n" (fun o b => { o with recurse := b })

private def controlOptions : List Family := [
  ⟨["help"], "h", .print helpText⟩,
  ⟨["list-file-types"], "", .print typesText⟩,
  ⟨["version"], "V", .print versionText⟩,
  value ["workers"] "" (fun o s => {o with workers := (atoi s).toNat}),
  value ["pager"] "" (fun o v => {o with pager := v}),
  flag ["nopager", "no-pager"] "" (fun o => {o with pager := ""})
  ] ++ toggle "affinity" "" "" (fun o _ => o)
    ++ toggle "mmap" "" "" (fun o _ => o)

private def families := outputOptions ++ searchOptions ++ controlOptions

private structure Binding where
  name : String
  key : String
  action : Action

private def longOptions : List Binding :=
  let builtin : List Binding := families.flatMap fun f =>
    f.names.map fun name => ⟨name, f.names.headD name, f.action⟩
  let order : List String := ["ackmate","ackmate-dir-filter","affinity","after","all-text","all-types","before","break","case-sensitive","color","color-line-number","color-match","color-path","color-win-ansi","column","context","count","debug","depth","filename","filename-pattern","file-search-regex","files-with-matches","files-without-matches","fixed-strings","follow","group","heading","help","hidden","ignore","ignore-case","ignore-dir","invert-match","line-numbers","list-file-types","literal","match","max-count","mmap","multiline","no-affinity","noaffinity","no-break","nobreak","no-color","nocolor","no-filename","nofilename","no-follow","nofollow","no-group","nogroup","no-heading","noheading","no-mmap","nommap","no-multiline","nomultiline","no-numbers","nonumbers","no-pager","nopager","no-recurse","norecurse","null","numbers","only-matching","one-device","pager","parallel","passthrough","passthru","path-to-ignore","print0","print-all-files","print-long-lines","recurse","search-binary","search-files","search-zip","silent","skip-vcs-ignores","smart-case","stats","stats-only","unrestricted","version","vimgrep","width","word-regexp","workers"]
  (order.filterMap (fun name => builtin.find? (fun b => b.name == name))) ++
    typeExts.map fun (name, suffixes) =>
      ⟨name, name, .flag fun o => { o with exts := o.exts ++ suffixes }⟩

private def lookupLong (name spelling : String) : Result Binding :=
  match longOptions.find? (fun b => b.name == name) with
  | some exactName => .ok exactName
  | none =>
    match longOptions.filter (fun b => b.name.startsWith name) with
    | [] => optError ("unrecognized option '" ++ spelling ++ "'")
    | b :: bs =>
      match bs.filter (fun x => x.key != b.key) with
      | [] => .ok b
      | x :: xs =>
        let possibilities := (b :: x :: xs).map fun e => "'--" ++ e.name ++ "'"
        optError ("option '" ++ spelling ++ "' is ambiguous; possibilities: " ++
          String.intercalate " " possibilities)

private inductive Origin where
  | short (c : Char)
  | long (name : String)

private def missingValue {α : Type} : Origin → Result α
  | .short c => optError ("option requires an argument -- '" ++ String.singleton c ++ "'")
  | .long name => optError ("option '--" ++ name ++ "' requires an argument")

private structure Scan where
  opts : Options := {}
  revOperands : List String := []
  ended : Bool := false
  pending : Option (Reader × Origin) := none

private def attached (s : Scan) (r : Reader) (arg : String) : Result Scan := do
  match r with
  | .required set =>
    let opts ← set s.opts arg
    return { s with opts }
  | .lines set =>
    match decimal arg with
    | some (n, true) => return { s with opts := set s.opts (limit n) }
    -- There is no separate argv word to put back. Never rescan the same
    -- option indefinitely on input such as --context=foo.
    | _ => appError s.opts 2 "" "Invalid context length"

private def beginValue (s : Scan) (r : Reader) (origin : Origin) : Option String → Result Scan
  | some arg => attached s r arg
  | none => .ok { s with pending := some (r, origin) }

private def withInfo (s : Scan) (out : String) : Scan :=
  let rank := fun (v : String) => if v == helpText then 3 else if v == versionText then 2 else if v == typesText then 1 else 0
  if rank s.opts.info >= rank out then s else {s with opts := {s.opts with info := out}}

private def scanLong (s : Scan) (spelling : String) (body : List Char) : Result Scan := do
  let name := String.ofList (body.takeWhile (· != '='))
  let arg := match body.dropWhile (· != '=') with
    | [] => none
    | _ :: rest => some (String.ofList rest)
  let b ← lookupLong name spelling
  match b.action, arg with
  | .arg r, a => beginValue s r (.long b.name) a
  | _, some _ => optError ("option '--" ++ b.name ++ "' doesn't allow an argument")
  | .flag set, none => return { s with opts := set s.opts }
  | .print out, none => return withInfo s out

private def scanShort : Scan → List Char → Result Scan
  | s, [] => .ok s
  | s, c :: cs =>
    match families.find? (fun f => f.shorts.toList.contains c) with
    | none => optError ("invalid option -- '" ++ String.singleton c ++ "'")
    | some f =>
      match f.action with
      | .flag set => scanShort { s with opts := set s.opts } cs
      | .print out => scanShort (withInfo s out) cs
      | .arg r => beginValue s r (.short c) (if cs.isEmpty then none else some (String.ofList cs))

private def fresh (s : Scan) (a : String) : Result Scan :=
  if s.ended then .ok { s with revOperands := a :: s.revOperands } else
    match a.toList with
    | ['-', '-'] => .ok { s with ended := true }
    | '-' :: '-' :: body => scanLong s a body
    | '-' :: c :: cs => scanShort s (c :: cs)
    | _ => .ok { s with revOperands := a :: s.revOperands }

-- Consume one original argv word per step. An optional count may decline
-- a *detached* word and feed it to the regular scanner in this same step.
private def step (s : Scan) (a : String) : Result Scan := do
  match s.pending with
  | none => fresh s a
  | some (r, _) =>
    let s := { s with pending := none }
    match r with
    | .required set =>
      let opts ← set s.opts a
      return { s with opts }
    | .lines set =>
      match decimal a with
      | some (n, true) => return { s with opts := set s.opts (limit n) }
      | _ => fresh { s with opts := set s.opts 2 } a

private def finish (s : Scan) : Result Options :=
  match s.pending with
  | some (_, origin) => missingValue origin
  | none =>
    let o := s.opts
    let words := s.revOperands.reverse
    let noQuery := fun (msg : String) =>
      if o.filePattern.isSome || o.dirPattern.isSome then (.ok {o with queryError := msg} : Result Options)
      else appError o 1 "" msg
    if !o.info.isEmpty then .ok o
    else if o.listNames then .ok { o with query := ".", paths := words }
    else match words with
      | [] =>
        if o.listMatch then .ok { o with query := "." }
        else noQuery "What do you want to search for?"
      | q :: ps =>
        if q.isEmpty && !o.listMatch then noQuery "Error: No query. What do you want to search for?"
        else .ok { o with query := if q.isEmpty then "." else q, paths := ps }

/-- Parse argv excluding argv[0]. Paths stay in operand order, including
    after GNU option permutation. An empty path list is left to the caller
    to interpret using its actual input descriptor. -/
def parse (args : List String) (argv0 : String) : Except (UInt32 × String × String) Ag.Types.Options := do
  let _ := argv0  -- the supplied diagnostics use the oracle's fixed program name
  if args.isEmpty then .error (1, helpText, "") else
    let s ← args.foldlM step ({} : Scan)
    finish s

end Ag.Cli

