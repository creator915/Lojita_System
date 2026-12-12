import Err.Types
namespace Err.Cli
open Err.Types

def usage : String :=
  "Usage of /workspace/executable:\n" ++
  "  -abspath\n" ++
  "    \tprint absolute paths to files\n" ++
  "  -asserts\n" ++
  "    \tif true, check for ignored type assertion results\n" ++
  "  -blank\n" ++
  "    \tif true, check for errors assigned to blank identifier\n" ++
  "  -exclude string\n" ++
  "    \tPath to a file containing a list of functions to exclude from checking\n" ++
  "  -excludeonly\n" ++
  "    \tUse only excludes from -exclude file\n" ++
  "  -ignore value\n" ++
  "    \t[deprecated] comma-separated list of pairs of the form pkg:regex\n" ++
  "    \t            the regex is used to ignore names within pkg.\n" ++
  "  -ignoregenerated\n" ++
  "    \tif true, checking of files with generated code is disabled\n" ++
  "  -ignorepkg string\n" ++
  "    \tcomma-separated list of package paths to ignore\n" ++
  "  -ignoretests\n" ++
  "    \tif true, checking of _test.go files is disabled\n" ++
  "  -mod string\n" ++
  "    \tmodule download mode to use: readonly or vendor. See 'go help modules' for more.\n" ++
  "  -tags value\n" ++
  "    \tcomma or space-separated list of build tags to include\n" ++
  "  -verbose\n" ++
  "    \tproduce more verbose logging\n"

-- A regexp maps a set of starting offsets to all reachable endpoints.
private abbrev Rx := Array Char → List Nat → List Nat
private abbrev Chars := List Char
private abbrev PredC := Char → Bool

private def many (r : Rx) : Rx := fun a ps => Id.run do
  let mut seen := ps
  let mut front := ps
  for _ in [:a.size] do
    front := (r a front).filter fun i => !seen.contains i
    if front.isEmpty then break
    seen := front ++ seen
  return seen

private def word (c : Char) := c.isAlphanum || c == '_'

private def consume (p : PredC) : Rx := fun a ps =>
  ps.filterMap fun i => if a[i]?.any p then some (i+1) else none

private def foldCase (ic : Bool) (p : PredC) : PredC := fun c =>
  p c || (ic && (p c.toLower || p c.toUpper))

private def rxErr (msg s : String) :=
  "error parsing regexp: " ++ msg ++ ": `" ++ s ++ "`"

private def part (xs ys : Chars) := String.ofList (xs.take (xs.length - ys.length))

private def literal (xs : Chars) : Except String (Char × Chars) := do
  match xs with
  | ['\\'] => throw (rxErr "trailing backslash at end of expression" "")
  | '\\'::c::cs =>
    if c == 'x' then
      let mut n := 0
      for d in cs.take 2 do
        let v := "0123456789abcdef".toList.idxOf d.toLower
        if v == 16 then throw (rxErr "invalid escape sequence" ("\\x" ++ String.ofList (cs.take 2)))
        n := 16*n+v
      if cs.length >= 2 then return (Char.ofNat n, cs.drop 2)
    if let some d := [('t','\t'), ('n','\n'), ('r','\r'), ('f','\x0c'),
                       ('v','\x0b'), ('a','\x07'), ('0','\x00')].lookup c then return (d,cs)
    if c.isAlphanum || c.toNat > 127 then throw (rxErr "invalid escape sequence" ("\\".push c))
    return (c,cs)
  | c::cs => return (c,cs)
  | [] => throw (rxErr "missing closing ]" "[")

private def shorthand : Chars → Option PredC
  | '\\'::c::_ =>
    let neg := c.isUpper
    match c.toLower with
    | 'd' => some fun x => x.isDigit != neg
    | 'w' => some fun x => word x != neg
    | 's' => some fun x => " \n\r\t\x0c".toList.contains x != neg
    | _ => none
  | _ => none

private def namedClass : String → Option PredC
  | "alnum" => some Char.isAlphanum
  | "alpha" => some Char.isAlpha
  | "ascii" => some (·.toNat < 128)
  | "blank" => some fun c => c == ' ' || c == '\t'
  | "cntrl" => some fun c => c.toNat < 32 || c.toNat == 127
  | "digit" => some Char.isDigit
  | "graph" => some fun c => 32 < c.toNat && c.toNat < 127
  | "lower" => some Char.isLower
  | "print" => some fun c => 32 <= c.toNat && c.toNat < 127
  | "punct" => some fun c => 32 < c.toNat && c.toNat < 127 && !c.isAlphanum
  | "space" => some fun c => c == ' ' || (9 <= c.toNat && c.toNat <= 13)
  | "upper" => some Char.isUpper
  | "word" => some word
  | "xdigit" => some fun c => "0123456789abcdef".toList.contains c.toLower
  | _ => none

private def bracket (ic : Bool) (start : Chars) : Except String (Rx × Chars) := do
  let neg := start.head? == some '^'
  let mut rest := if neg then start.tail else start
  let mut preds : List PredC := []
  let missing := rxErr "missing closing ]" ("[" ++ String.ofList start)
  for _ in [:start.length] do
    if rest.isEmpty then break
    if !preds.isEmpty && rest.head? == some ']' then
      return (consume (fun c => preds.any (· c) != neg), rest.tail)
    if let '['::':'::ys := rest then
      let cls := ys.takeWhile (· != ':')
      if let ':'::']'::zs := ys.drop cls.length then
        let invert := cls.head? == some '^'
        let some p := namedClass (String.ofList (if invert then cls.tail else cls))
          | throw (rxErr "invalid character class range" (part rest zs))
        preds := (fun c => foldCase ic p c != invert) :: preds
        rest := zs
        continue
    if let some p := shorthand rest then
      preds := p :: preds
      rest := rest.drop 2
    else
      let before := rest
      let (lo,t) ← literal rest
      let mut hi := lo
      rest := t
      if let '-'::d::ds := t then
        if d != ']' then
          let (v,u) ← literal (d::ds)
          if v < lo then throw (rxErr "invalid character class range" (part before u))
          rest := u
          hi := v
      preds := foldCase ic (fun c => lo <= c && c <= hi) :: preds
  throw missing

-- Finish a branch in source order, and union the alternatives.
private def chain (rs : List Rx) : Rx := fun a ps =>
  rs.foldr (fun r qs => r a qs) ps

private structure Frame where
  ic : Bool := false
  terms : List Rx := []
  alts : List Rx := []
  prev : String := ""

private def finish (f : Frame) : Rx := fun a ps =>
  ((chain f.terms :: f.alts).flatMap fun r => r a ps).eraseDups

private def atom (ic : Bool) (xs : Chars) : Except String (Rx × Chars) := do
  match xs with
  | '['::cs => return ← bracket ic cs
  | '.'::cs => return (consume (· != '\n'),cs)
  | '^'::cs | '\\'::'A'::cs => return (fun _ ps => ps.filter (· == 0),cs)
  | '$'::cs | '\\'::'z'::cs => return (fun a ps => ps.filter (· == a.size),cs)
  | '\\'::b::cs =>
    if b == 'b' || b == 'B' then
      return (fun a ps => ps.filter fun i =>
        ((i > 0 && a[i-1]?.any word) != a[i]?.any word) == (b == 'b'),cs)
    if let some p := shorthand xs then return (consume p,cs)
  | _ => pure ()
  let (c,cs) ← literal xs
  return (consume (foldCase ic (· == c)),cs)

private def quant : Chars → Option (String × (Rx → Rx) × Chars)
  | '*'::cs => some ("*",many,cs)
  | '+'::cs => some ("+",fun r a ps => many r a (r a ps),cs)
  | '?'::cs => some ("?",fun r a ps => (ps ++ r a ps).eraseDups,cs)
  | '{'::cs => do
    let ds := cs.takeWhile Char.isDigit
    let n ← (String.ofList ds).toNat?
    guard (ds.length == 1 || ds.head? != some '0')
    let '}'::t := cs.drop ds.length | none
    return ("{" ++ String.ofList ds ++ "}", fun r => chain (List.replicate n r),t)
  | _ => none

private def compileRx (s : String) : Except String Rx := do
  let mut xs := s.toList
  let mut stack : List Frame := []
  let mut f : Frame := {}
  for _ in [:xs.length] do
    if xs.isEmpty then break
    let t := xs.tail
    if let some (q,op,u) := quant xs then
      if q.length > 3 && ((q.drop 1).dropEnd 1 |>.toString.toNat?.getD 0) > 1000 then
        throw (rxErr "invalid repeat count" q)
      let lazyQ := u.head? == some '?'
      let sym := if lazyQ then q ++ "?" else q
      if f.prev != "" then throw (rxErr "invalid nested repetition operator" (f.prev ++ sym))
      let r::rs := f.terms | throw (rxErr "missing argument to repetition operator" sym)
      f := { f with terms := op r :: rs, prev := sym }
      xs := if lazyQ then u.tail else u
    else
      match xs with
      | '|'::_ =>
        f := { ic := f.ic, alts := chain f.terms :: f.alts }
        xs := t
      | '('::_ =>
        let mut ic := f.ic
        let mut group := true
        xs := t
        if t.head? == some '?' then
          let opts := t.tail.takeWhile fun c => "imsU-".toList.contains c
          let u := t.tail.drop opts.length
          if !(u.head? == some ':' || (u.head? == some ')' && !opts.isEmpty)) then
            throw (rxErr "invalid or unsupported Perl syntax" ("(" ++ part xs u.tail))
          group := u.head? == some ':'
          if opts.contains 'i' then ic := (opts.idxOf 'i' < opts.idxOf '-')
          xs := u.tail
        if group then
          stack := f::stack
          f := { ic }
        else f := { f with ic }
      | ')'::_ =>
        let g::gs := stack | throw (rxErr "unexpected )" s)
        stack := gs
        f := { g with terms := finish f :: g.terms, prev := "" }
        xs := t
      | _ =>
        let (r,u) ← atom f.ic xs
        f := { f with terms := r :: f.terms, prev := "" }
        xs := u
  if !stack.isEmpty then throw (rxErr "missing closing )" s)
  return finish f


private def unvendor (p : String) := ((p.splitOn "/vendor/").getLast?).getD p

def ignored (flags : Flags) (pkg name : String) : Bool :=
  let key := unvendor pkg
  (flags.ignorepkg.splitOn ",").any (fun p => p != "" && unvendor p == key) ||
    flags.ignore.any fun (p,s) =>
      (p == "" || unvendor p == key) &&
        match compileRx s with
        | .error _ => false
        | .ok r => !(r name.toList.toArray (List.range (name.length + 1))).isEmpty

private def quoteArg (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    let n := c.toNat
    if let some d := [('"','"'),('\\','\\'),('\t','t'),('\n','n'),('\r','r'),
                        ('\x07','a'),('\x08','b'),('\x0b','v'),('\x0c','f')].lookup c then
      out := (out.push '\\').push d
    else if n < 32 || n == 127 then
      let h := "0123456789abcdef".toList
      out := ((out ++ "\\x").push h[n/16]!).push h[n%16]!
    else out := out.push c
  return out.push '"'

private def failMsg (s : String) := s ++ "\n" ++ usage

private def setValue (f : Flags) (k v : String) : Except String Flags := do
  match k with
  | "ignorepkg" => return { f with ignorepkg := v }
  | "mod" => return { f with mod := v }
  | "exclude" => return { f with exclude := v }
  | "tags" =>
    let tags := ((v.replace " " ",").splitOn ",").filter (· != "")
    return { f with tags := f.tags ++ tags }
  | _ =>
    if v == "" then return f
    let mut rules := f.ignore
    for item in v.splitOn "," do
      let parts := item.splitOn ":"
      let (pkg,re) := if parts.tail.isEmpty then ("",item)
        else (parts.headD "",String.intercalate ":" parts.tail)
      if let .error e := compileRx re then
        throw (failMsg ("invalid value " ++ quoteArg v ++ " for flag -ignore: " ++ e))
      rules := rules.filter (·.1 != pkg) ++ [(pkg,re)]
    return { f with ignore := rules }

private def setBool (f : Flags) (k v : String) : Except String Flags := do
  let b := ["1","t","T","true","TRUE","True"].contains v
  if !b && !["0","f","F","false","FALSE","False"].contains v then
    throw (failMsg ("invalid boolean value " ++ quoteArg v ++ " for -" ++ k ++ ": parse error"))
  match k with
  | "abspath" => return { f with abspath := b }
  | "asserts" => return { f with asserts := b }
  | "blank" => return { f with blank := b }
  | "excludeonly" => return { f with excludeonly := b }
  | "ignoregenerated" => return { f with ignoregenerated := b }
  | "ignoretests" => return { f with ignoretests := b }
  | _ => return { f with verbose := b }

def parse (args : List String) : Except String Flags := do
  let mut f : Flags := {}
  let mut rest := args
  for _ in args do
    let arg::tail := rest | break
    if arg == "-" || !arg.startsWith "-" then break
    rest := tail
    if arg == "--" then break
    let raw := (arg.drop (if arg.startsWith "--" then 2 else 1)).toString
    if raw.startsWith "-" || raw.startsWith "=" then
      throw (failMsg ("bad flag syntax: " ++ arg))
    let fields := raw.splitOn "="
    let k := fields.headD ""
    let inlineVal := !fields.tail.isEmpty
    let v := String.intercalate "=" fields.tail
    if k == "h" || k == "help" then throw usage
    if ["blank","asserts","verbose","abspath","ignoretests","ignoregenerated","excludeonly"].contains k then
      f ← setBool f k (if inlineVal then v else "true")
    else if ["exclude","mod","tags","ignore","ignorepkg"].contains k then
      if inlineVal then f ← setValue f k v
      else
        let val::ts := rest | throw (failMsg ("flag needs an argument: -" ++ k))
        rest := ts
        f ← setValue f k val
    else throw (failMsg ("flag provided but not defined: -" ++ k))
  return { f with args := if rest.isEmpty then ["."] else rest }

end Err.Cli
