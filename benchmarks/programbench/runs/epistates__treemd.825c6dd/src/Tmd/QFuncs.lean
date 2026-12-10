import Std
import Tmd.Types
import Tmd.Unicode
namespace Tmd.QFuncs
open Tmd.Types

abbrev Result := Except String (List V)

private def one (v : V) : Result := .ok [v]
private def err (s : String) : String := "error: " ++ s ++ "\n\n"

private def space (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 0x85 || n == 0xa0 || n == 0x1680 ||
    (0x2000 ≤ n && n ≤ 0x200a) || n == 0x2028 || n == 0x2029 || n == 0x202f ||
    n == 0x205f || n == 0x3000

private def trimSpace (s : String) : String :=
  String.ofList (((s.toList.dropWhile space).reverse.dropWhile space).reverse)

private def wordCount (s : String) : Nat := Id.run do
  let mut inWord := false
  let mut n := 0
  for c in s.toList do
    if space c then inWord := false
    else if !inWord then
      inWord := true
      n := n + 1
  return n

private def lineCount (s : String) : Nat :=
  if s.isEmpty then 0 else s.toList.count '\n' + (if s.endsWith "\n" then 0 else 1)

-- Object-as-text serializes the values carried in the object, rather than
-- the CLI's shorter, type-tagged output projections. Heading offsets in this
-- representation are UTF-8 byte offsets, independent of display columns.
private def lineOffsets (source : String) : Array Nat := Id.run do
  if source.isEmpty then return #[]
  let mut starts := #[]
  let mut off := 0
  for ln in source.splitOn "\n" do
    starts := starts.push off
    off := off + ln.utf8ByteSize + 1
  return starts

private def innerJson (offsets : Thunk (Array Nat)) : Nat → V → J
  | 0, _ => .null
  | _+1, v@(.atom j@(.obj fields) ..) =>
    if v.kind == "heading" then
      let line := j.field "line"
      let pos := line.asStr.toNat?.bind fun n =>
        if n == 0 then none else offsets.get[n-1]?
      let offset := match j.field "offset" with
        | o@(.num _) => o
        | _ => J.nat (pos.getD v.start)
      .obj [("level",j.field "level"),("text",.str v.text),("offset",offset),
            ("line",line),("content",.str v.content)]
    else .obj (fields.filter fun (key,_) => key != "type")
  | _+1, .atom j .. => j
  | n+1, .array xs => .arr (xs.map (innerJson offsets n))
  | n+1, .object xs => .obj (xs.map fun (k,x) => (k,innerJson offsets n x))

private def textAt (offsets : Thunk (Array Nat)) : Nat → V → String
  | 0, _ => ""
  | _+1, .atom .null .. => ""
  | _+1, v@(.atom ..) => v.text
  | n+1, .array xs => String.intercalate "\n" (xs.map (textAt offsets n))
  | n+1, v@(.object _) => (innerJson offsets (n+1) v).render

private def txt := textAt (Thunk.mk fun _ => #[]) 512
private def textOf (doc : QDoc) := textAt (Thunk.mk fun _ => lineOffsets doc.root.content) 512

-- Numeric values carry JSON spelling separately from their plain spelling.
-- Decimal arithmetic avoids making integer sums pass through machine floats.
private structure Decimal where
  m : Int
  places : Nat
  deriving Inhabited

private def decimal? (s : String) : Option Decimal := do
  let neg := s.startsWith "-"
  let u := if neg || s.startsWith "+" then (s.drop 1).toString else s
  let (mant, ex) ← match (u.replace "E" "e").splitOn "e" with
    | [a] => some (a, (0 : Int))
    | [a,b] => do
      let e ← (if b.startsWith "+" then (b.drop 1).toString else b).toInt?
      guard (e.natAbs ≤ 1024)
      pure (a,e)
    | _ => none
  let (a,b) ← match mant.splitOn "." with
    | [x] => some (x, "")
    | [x,y] => some (x,y)
    | _ => none
  let mag ← (a ++ b).toNat?
  let m := if neg then -(mag : Int) else (mag : Int)
  let p := (b.length : Int) - ex
  if p < 0 then return ⟨m * 10 ^ p.natAbs, 0⟩
  else return ⟨m, p.toNat⟩

private def asDec : V → Option Decimal
  | .atom (.num s) .. => decimal? s
  | _ => none

private def Decimal.atPlaces (n : Decimal) (p : Nat) : Int :=
  n.m * 10 ^ (p - n.places)

private def Decimal.plus (a b : Decimal) : Decimal :=
  let p := max a.places b.places
  ⟨a.atPlaces p + b.atPlaces p, p⟩

private def Decimal.le (a b : Decimal) : Bool :=
  let p := max a.places b.places
  a.atPlaces p ≤ b.atPlaces p

private def Decimal.plain (n : Decimal) : String := Id.run do
  if n.places == 0 then return toString n.m
  let ds := (toString n.m.natAbs).toList
  let ds := List.replicate (n.places + 1 - ds.length) '0' ++ ds
  let pos := ds.length - n.places
  let frac := (((ds.drop pos).reverse.dropWhile (· == '0')).reverse)
  return (if n.m < 0 then "-" else "") ++ String.ofList (ds.take pos) ++
    (if frac.isEmpty then "" else "." ++ String.ofList frac)

private def numVal (n : Decimal) : V :=
  let s := n.plain
  .atom (.num (if s.contains '.' then s else s ++ ".0")) s s s s 0 0

private def asIndex (v : V) (fallback : Nat := 0) : Nat :=
  match asDec v with
  | some n => n.m.toNat / 10 ^ n.places
  | none => fallback

private def valueOfJ : Nat → J → V
  | 0, _ => V.null
  | _+1, .null => V.null
  | _+1, .bool b => V.bool b
  | _+1, .num s => match decimal? s with
    | some n => numVal n
    | none => .atom (.num s) s s s s 0 0
  | _+1, .str s => V.str s
  | n+1, .obj xs => .object (xs.map fun (k,j) => (k, valueOfJ n j))
  | n+1, .arr xs => .array (xs.map (valueOfJ n))

private def objField? (xs : List (String × α)) (key : String) : Option α :=
  (xs.find? (fun (k,_) => k == key)).map Prod.snd

private def field? (v : V) (key : String) : Option V :=
  match v with
  | .atom (.obj xs) .. => (objField? xs key).map (valueOfJ 512)
  | .object xs => objField? xs key
  | _ => none

private def langVal (v : V) : V :=
  if v.kind == "code" then ((field? v "language").orElse fun _ => field? v "lang").getD V.null
  else V.null

private def urlVal (v : V) : V :=
  if ["link","image","img"].contains v.kind then
    ((field? v "url").orElse fun _ => (field? v "src").orElse fun _ => field? v "href").getD V.null
  else V.null

private def truth (v : V) : Bool := match v with
  | .atom .null .. => false
  | .atom (.bool b) .. => b
  | .atom (.num s) .. => (decimal? s).any (fun n => n.m != 0)
  | .atom (.str s) .. => !s.isEmpty
  | .array xs => !xs.isEmpty
  | .object xs => !xs.isEmpty
  | _ => true

private def langKey (v : V) : String :=
  let k := langVal v
  if k.kind == "null" || (txt k).isEmpty then "unknown" else txt k

private def levelKey (v : V) : String :=
  "h" ++ txt ((field? v "level").getD (V.num 1))

-- The aggregation functions see the entire query document, not the value
-- arriving on the current pipe. Preserve first-seen order for frequency maps.
private def freqKeys (keys : List String) : V := Id.run do
  let mut counts : Std.HashMap String Nat := {}
  let mut order : List String := []
  for k in keys do
    if !counts.contains k then order := k :: order
    counts := counts.insert k (counts.getD k 0 + 1)
  return .object (order.reverse.map fun k => (k, V.num (counts.getD k 0)))

private def stats (doc : QDoc) : V := Id.run do
  let words := match field? doc.root "word_count" with
    | some n => (asDec n).map numVal |>.getD (V.num (wordCount doc.root.content))
    | none => V.num (wordCount doc.root.content)
  let n (tag : String) := V.num (doc.elems.countP (fun v => v.kind == tag))
  return .object [("headings", n "heading"), ("code_blocks", n "code"),
    ("links", n "link"), ("images", V.num (doc.elems.countP fun v => ["image","img"].contains v.kind)),
    ("tables", n "table"), ("lists", n "list"), ("words", words)]

private def levels (doc : QDoc) : V :=
  freqKeys ((doc.elems.filter (fun v => v.kind == "heading")).map levelKey)

private def langs (doc : QDoc) : V :=
  freqKeys ((doc.elems.filter (fun v => v.kind == "code")).map langKey)

private def types (doc : QDoc) : V :=
  freqKeys ((doc.elems.filter (fun v => v.kind == "link")).map fun v =>
    txt ((field? v "link_type").getD (V.str "relative")))

private def uniq (render : V → String) (xs : List V) : List V := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut ys := []
  for x in xs do
    let k := render x
    if !seen.contains k then
      seen := seen.insert k
      ys := x :: ys
  return ys.reverse

private def groupKey (render : V → String) (key : String) (v : V) : String :=
  match v.kind with
  | "heading" => levelKey v
  | "code" => langKey v
  | "object" => ((field? v key).map render).getD (render v)
  | _ => render v

private def groupVals (render : V → String) (key : String) (xs : List V) : V := Id.run do
  let mut order : List String := []
  let mut map : Std.HashMap String (List V) := {}
  for x in xs do
    let k := groupKey render key x
    if !map.contains k then order := k :: order
    map := map.insert k (x :: map.getD k [])
  return .object (order.reverse.map fun k => (k, .array (map.getD k []).reverse))

private def sortKey (k : String) (x : V) : V :=
  ((field? x k).orElse fun _ => if k == "lang" then field? x "language" else none).getD x

private def sortLe (render : V → String) (a b : V) : Bool :=
  match asDec a, asDec b with
  | some x, some y => x.le y
  | _, _ => render a ≤ render b

private def extremum (hi : Bool) (xs : List V) : V :=
  let nums := xs.filterMap asDec
  match nums with
  | [] => V.null
  | n :: ns => numVal (ns.foldl (fun best x =>
      if (if hi then best.le x else x.le best) then x else best) n)

private def addVals (render : V → String) (xs : List V) : V :=
  if xs.isEmpty then .atom (.num "-0.0") "-0" "-0" "-0" "-0" 0 0 else
  match xs.mapM asDec with
  | some ns => numVal (ns.foldl Decimal.plus ⟨0,0⟩)
  | none => V.str (String.join (xs.map render))

private def countVal (v : V) : Nat := match v with
  | .array xs => xs.length
  | .object xs => xs.length
  | .atom (.str s) .. => s.length
  | .atom .null .. => 0
  | _ => 1

private def mapArray (f : List V → List V) (v : V) : V := match v with
  | .array xs => .array (f xs)
  | _ => v

private def scalarList (v : V) : List V := match v with
  | .array xs => xs
  | _ => [v]

private def arrayItems : V → List V
  | .array xs => xs
  | _ => []

private def takeDrop (v : V) (count : Nat) (drop : Bool) : V := match v with
  | .array xs => .array (if drop then xs.drop count else xs.take count)
  | .atom (.str s) .. => V.str (if drop then (s.drop count).toString else (s.take count).toString)
  | _ => v

private def signedIndex (v : V) : Int :=
  match asDec v with
  | none => 0
  | some x =>
    let i : Int := ↑(x.m.natAbs / 10 ^ x.places)
    if x.m < 0 then -i else i

private def atSigned? (xs : List α) (i : Int) : Option α :=
  if i < 0 then
    let n := xs.length
    if i.natAbs ≤ n then xs[n-i.natAbs]? else none
  else xs[i.toNat]?

private def nthValue (v : V) (i : Int) : List V := match v with
  | .array xs => (atSigned? xs i).toList
  | .atom (.str s) .. => ((atSigned? s.toList i).map (V.str ∘ String.singleton)).toList
  | _ => if i == 0 then [v] else []

private def endItem (v : V) (last : Bool) : List V := match v with
  | .array _ | .atom (.str _) .. => nthValue v (if last then -1 else 0)
  | _ => [v]

private def splitStr (s sep : String) : List String :=
  if sep.isEmpty then [""] ++ (s.toList.map String.singleton) ++ [""] else s.splitOn sep

private def replaceStr (s a b : String) : String :=
  if a.isEmpty then String.intercalate b (splitStr s a) else s.replace a b

private def chr (n : Nat) := Char.ofNat n

private abbrev lower := Unicode.lower
private abbrev upper := Unicode.upper
private def lowChar (c : Char) := (lower (String.singleton c)).toList.headD c
private def upChar (c : Char) := (upper (String.singleton c)).toList.headD c
private abbrev uAlpha := Unicode.alphabetic
private abbrev uDigit := Unicode.decimal

private def wordChar (c : Char) : Bool :=
  c == '_' || uAlpha c || uDigit c || (0x300 ≤ c.toNat && c.toNat ≤ 0x36f)

private abbrev slug := Unicode.slug

private def distance (a b : String) : Nat := Id.run do
  let bs := b.toList
  let mut row := (List.range (bs.length+1)).toArray
  for ca in a.toList do
    let mut out := #[row[0]! + 1]
    let mut j := 0
    for cb in bs do
      out := out.push (min (row[j]! + if ca == cb then 0 else 1)
        (min (row[j+1]! + 1) (out[j]! + 1)))
      j := j+1
    row := out
  return row[bs.length]!

private def names0 : List String :=
  ["count","first","last","reverse","sort","unique","flatten","min","max","add","text",
   "upper","lower","trim","slugify","lines","words","chars","content","md","url","lang",
   "stats","levels","langs","types","type","keys","values","empty"]

private def names1 : List String :=
  ["limit","skip","nth","sort_by","group_by","split","join","select","contains","startswith",
   "endswith","matches","has","any","all","not"]

private def canonical : String → String
  | "length" | "len" | "size" => "count"
  | "head" => "first"
  | "take" => "limit"
  | "drop" => "skip"
  | "includes" => "contains"
  | "where" | "filter" => "select"
  | "href" | "src" => "url"
  | s => s

private def unknown (name : String) : String := Id.run do
  -- Rank by edit distance. Use a stable priority for equally close words,
  -- including when a tie straddles the three-suggestion cutoff.
  let priority := ["not","any","all","min","has"]
  let rest := names0 ++ names1 ++ ["length","replace","null"]
  let candidates := priority ++ rest.filter (fun k => !priority.contains k)
  let len := name.length
  let cutoff := min 3 (max 2 ((len + 2) / 3))
  let mut hits : List (Nat × String) := []
  for k in candidates do
    if max len k.length - min len k.length ≤ cutoff then
      let d := distance name k
      if d ≤ cutoff then hits := (d,k)::hits
  let sorted := hits.reverse.mergeSort (fun x y => x.1 ≤ y.1)
  let words := (sorted.take 3).map fun (_,k) => "'" ++ k ++ "'"
  let msg := "Unknown function '" ++ name ++ "'"
  if words.isEmpty then return err msg
  return err (msg ++ "\n  |\n  = help: did you mean " ++ String.intercalate " or " words ++ "?")

private def checkArity (name : String) (got : Nat) : Except String Unit := do
  let k := canonical name
  let n ← if names0.contains k then pure 0 else if names1.contains k then pure 1
    else if k == "replace" then pure 2 else throw (unknown name)
  if n != got then
    throw (err ("Function '" ++ name ++ "' expects " ++ toString n ++ "..=" ++
      toString n ++ " arguments, got " ++ toString got))

private def syntaxErr (q : String) (atPos : Nat) (msg : String) (label := "unexpected token") : String :=
  let before := (q.take atPos).toString.splitOn "\n"
  let n := before.length
  let ln := toString n
  let line := ((q.splitOn "\n")[n-1]?).getD ""
  "error: " ++ msg ++ "\n" ++ rep (ln.length+1) ' ' ++ "--> query\n" ++
    rep (ln.length+1) ' ' ++ "|\n" ++ ln ++ " | " ++ line ++ "\n" ++
    rep (ln.length+3+(before.getLast?.getD "").length) ' ' ++ "^  " ++ label ++ "\n\n"

private structure ArgsState where
  pos : Nat
  closers : List Char := []
  quote : Option Char := none
  escape : Bool := false
  token : List Char := []
  args : List String := []

private def getArgs (query : String) : List Char → ArgsState → Except String (List String)
  | [], st => .error (syntaxErr query st.pos (if st.quote.isSome then "Unterminated string"
      else "Expected ')', found end of input"))
  | c::cs, st => Id.run do
    let next := {st with pos := st.pos+1, token := c::st.token}
    if let some q := st.quote then
      if st.escape then return getArgs query cs {next with escape := false}
      if c == '\\' then return getArgs query cs {next with escape := true}
      return getArgs query cs {next with quote := if q == c then none else some q}
    if c == '"' || c == '\'' then return getArgs query cs {next with quote := some c}
    if let some close := (if c == '(' then some ')' else if c == '[' then some ']' else if c == '{' then some '}' else none) then
      return getArgs query cs {next with closers := close :: st.closers}
    if [')',']','}'].contains c then
      if let k::ks := st.closers then
        if c != k then return .error (syntaxErr query st.pos ("Expected '" ++ String.singleton k ++ "'"))
        return getArgs query cs {next with closers := ks}
      if c == ')' then
        let v := strip (String.ofList st.token.reverse)
        if v.isEmpty && !st.args.isEmpty then
          return .error (syntaxErr query st.pos "Expected expression, found ')'")
        if !(cs.all space) then
          return .error (syntaxErr query (st.pos+1) "Expected end of input")
        return .ok (if v.isEmpty then [] else (v::st.args).reverse)
      return .error (syntaxErr query st.pos "Expected ')'")
    if c == ',' && st.closers.isEmpty then
      let v := strip (String.ofList st.token.reverse)
      if v.isEmpty then return .error (syntaxErr query st.pos "Expected expression, found ','")
      return getArgs query cs {next with token := [], args := v :: st.args}
    return getArgs query cs next

private def parseCall (term : String) : Except String (String × List String) := do
  let q := strip term
  let cs := q.toList
  let name := String.ofList (cs.takeWhile (fun c => c.isAlphanum || c == '_'))
  if name.isEmpty then throw (syntaxErr q 0 (if cs.isEmpty then "Expected expression, found end of input"
    else "Expected function name"))
  let rest := (cs.drop name.length).dropWhile space
  match rest with
  | [] =>
    if name == "not" then throw (syntaxErr q q.length "Expected expression, found end of input")
    return (name, [])
  | '(' :: tail => return (name, ← getArgs q tail {pos := q.length - tail.length})
  | _ => throw (syntaxErr q (q.length-rest.length) "Expected end of input")

private def hexVal? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then some (c.toLower.toNat - 'a'.toNat + 10)
  else none

private def hex? (cs : List Char) : Option Nat := do
  guard (!cs.isEmpty)
  let ds ← cs.mapM hexVal?
  return ds.foldl (fun n k => n*16+k) 0

private def unescape : List Char → List Char
  | '\\' :: 'u' :: a :: b :: c :: d :: rest =>
      match hex? [a,b,c,d] with
      | some n => chr n :: unescape rest
      | none => ['\\','u',a,b,c,d] ++ unescape rest
  | '\\' :: x :: rest =>
    (match x with
      | 'n' => ['\n'] | 'r' => ['\r'] | 't' => ['\t'] | 'b' => [chr 8] | 'f' => [chr 12]
      | '\\' | '"' | '\'' | '/' => [x]
      | _ => ['\\',x]) ++ unescape rest
  | c :: cs => c :: unescape cs
  | [] => []

private def stringLit? (s : String) : Option String := do
  let q :: rest := s.toList | none
  guard (q == '"' || q == '\'')
  let e :: rev := rest.reverse | none
  guard (q == e)
  return String.ofList (unescape rev.reverse)

-- A small search matcher. A subexpression transforms a set of input offsets
-- into its reachable offsets; repetition computes a bounded worklist closure.
private inductive CTest where
  | range (lo hi : Char)
  | prop (tag : String) (positive : Bool)
  deriving Inhabited

private def property (tag : String) (c : Char) : Bool :=
  match tag with
  | "d" | "Nd" | "Decimal_Number" => uDigit c
  | "N" | "Number" => Unicode.numeric c
  | "w" => wordChar c
  | "s" | "Z" | "White_Space" => space c
  | "L" | "Letter" | "Alphabetic" => uAlpha c
  | "Lu" | "Uppercase_Letter" => lowChar c != c
  | "Ll" | "Lowercase_Letter" => upChar c != c || c == 'ß'
  | "Greek" => 0x370 ≤ c.toNat && c.toNat ≤ 0x3ff
  | "ASCII" => c.toNat < 128
  | _ => false

private def ctest (foldCase : Bool) (c : Char) : CTest → Bool
  | .range a b => (a ≤ c && c ≤ b) ||
      (foldCase && ((a ≤ lowChar c && lowChar c ≤ b) || (a ≤ upChar c && upChar c ≤ b)))
  | .prop tag pos => pos == property tag c

private def regexEscape : List Char → Except String (CTest × List Char)
  | [] => .error "incomplete escape sequence, reached end of pattern prematurely"
  | p :: cs => do
    if ['p','P','x','u'].contains p then
      if let '{' :: body := cs then
        let key := body.takeWhile (· != '}')
        let '}' :: tail := body.drop key.length | throw "unclosed escape sequence"
        if p == 'p' || p == 'P' then return (.prop (String.ofList key) (p == 'p'), tail)
        let some v := hex? key | throw "invalid hexadecimal digit"
        return (.range (chr v) (chr v), tail)
      if p == 'p' || p == 'P' then
        let c::tail := cs | throw "incomplete Unicode character class"
        return (.prop (String.singleton c) (p == 'p'), tail)
      let digits := if p == 'u' then 4 else 2
      if cs.length < digits then throw "incomplete escape sequence, reached end of pattern prematurely"
      let some v := hex? (cs.take digits) | throw "invalid hexadecimal digit"
      return (.range (chr v) (chr v), cs.drop digits)
    if ['d','w','s','D','W','S'].contains p then
      return (.prop (String.singleton p.toLower) (p == p.toLower), cs)
    if p.isDigit then throw "backreferences are not supported"
    let x := match p with
      | 't' => '\t' | 'r' => '\r' | 'n' => '\n' | 'f' => chr 12 | 'a' => chr 7
      | 'v' => chr 11 | _ => p
    return (.range x x, cs)

private inductive CPiece where | dash | val (t : CTest)

private def ranges : List CPiece → Except String (List CTest)
  | .val (.range a _) :: .dash :: .val (.range _ b) :: rest => do
      if a > b then throw "invalid character class range, the start must be <= the end"
      return .range a b :: (← ranges rest)
  | .val t :: rest => return t :: (← ranges rest)
  | .dash :: rest => return .range '-' '-' :: (← ranges rest)
  | [] => .ok []

private def classBody : Nat → List Char → List CPiece → Except String (List CTest × List Char)
  | 0, _, _ | _, [], _ => .error "unclosed character class"
  | fuel+1, c::cs, rev => do
    if c == ']' && !rev.isEmpty then return (← ranges rev.reverse, cs)
    if c == '\\' then
      let (t,tail) ← regexEscape cs
      classBody fuel tail (.val t :: rev)
    else classBody fuel cs ((if c == '-' then .dash else .val (.range c c)) :: rev)

private inductive Rx where
  | eps
  | atom (foldCase negated : Bool) (tests : List CTest)
  | dot (inclNL : Bool)
  | anchor (start multi : Bool)
  | boundary (positive : Bool)
  | seq (a b : Rx)
  | alt (a b : Rx)
  | times (a : Rx) (lo : Nat) (hi : Option Nat)
  deriving Inhabited

private structure Mode where
  foldCase : Bool := false
  multi : Bool := false
  inclNL : Bool := false
  verbose : Bool := false
  deriving Inhabited

private structure Frame where
  atoms : List Rx := []
  alts : List Rx := []
  mode : Mode := {}
  deriving Inhabited

private def branch (fr : Frame) : Rx := match fr.atoms with
  | [] => .eps
  | a :: as => as.foldl (fun x y => .seq y x) a

private def finishRx (fr : Frame) : Rx :=
  fr.alts.foldl (fun x y => .alt y x) (branch fr)

private def flags (m : Mode) (cs : List Char) : Mode := Id.run do
  let mut r := m
  let mut on := true
  for c in cs do
    match c with
    | '-' => on := false
    | 'i' => r := {r with foldCase := on}
    | 's' => r := {r with inclNL := on}
    | 'm' => r := {r with multi := on}
    | 'x' => r := {r with verbose := on}
    | _ => pure ()
  return r

private def bounds (cs : List Char) : Except String (Nat × Option Nat × List Char) := do
  let a := cs.takeWhile Char.isDigit
  let some lo := (String.ofList a).toNat? | throw "repetition quantifier expects a valid decimal"
  match cs.drop a.length with
  | '}' :: rest => return (lo, some lo, rest)
  | ',' :: '}' :: rest => return (lo, none, rest)
  | ',' :: tail =>
    let b := tail.takeWhile Char.isDigit
    let some hi := (String.ofList b).toNat? | throw "repetition quantifier expects a valid decimal"
    if hi < lo then throw "invalid repetition count range, the start must be <= the end"
    let '}' :: rest := tail.drop b.length | throw "unclosed counted repetition"
    return (lo, some hi, rest)
  | _ => throw "unclosed counted repetition"

private def readRx : Nat → List Char → Frame → List Frame → Except String Rx
  | 0, _, _, _ => .error "incomplete pattern"
  | _+1, [], fr, parents =>
    if parents.isEmpty then .ok (finishRx fr) else .error "unclosed group"
  | n+1, c::cs, fr, parents => do
    let add (a : Rx) (tail : List Char) := readRx n tail {fr with atoms := a :: fr.atoms} parents
    let push (m : Mode) (tail : List Char) := readRx n tail {mode := m} (fr :: parents)
    if fr.mode.verbose && space c then return ← readRx n cs fr parents
    if fr.mode.verbose && c == '#' then return ← readRx n (cs.dropWhile (· != '\n')) fr parents
    match c with
    | '(' =>
      match cs with
      | '?'::tail =>
        let opts := tail.takeWhile (fun f => ['i','m','s','x','u','U','R','-'].contains f)
        let m := flags fr.mode opts
        match tail.drop opts.length with
        | ':' :: rest => push m rest
        | ')' :: rest => readRx n rest {fr with mode := m} parents
        | more =>
          let named := match more with
            | 'P'::'<'::r | '<'::r => some r
            | _ => none
          if let some nm := named then
            let name := nm.takeWhile (fun t => t.isAlphanum || t == '_')
            if let '>' :: rest := nm.drop name.length then return ← push m rest
          throw "unrecognized group or unsupported look-around"
      | _ => push fr.mode cs
    | ')' =>
      let parent :: ps := parents | throw "unopened group"
      readRx n cs {parent with atoms := finishRx fr :: parent.atoms} ps
    | '|' => readRx n cs {fr with alts := branch fr :: fr.alts, atoms := []} parents
    | '[' =>
      let neg := cs.head? == some '^'
      let (ts,tail) ← classBody (cs.length+1) (if neg then cs.drop 1 else cs) []
      add (.atom fr.mode.foldCase neg ts) tail
    | '\\' =>
      match cs with
      | 'b'::tail => add (.boundary true) tail
      | 'B'::tail => add (.boundary false) tail
      | 'A'::tail => add (.anchor true false) tail
      | 'z'::tail => add (.anchor false false) tail
      | _ =>
        let (t,tail) ← regexEscape cs
        add (.atom fr.mode.foldCase false [t]) tail
    | '.' => add (.dot fr.mode.inclNL) cs
    | '^' => add (.anchor true fr.mode.multi) cs
    | '$' => add (.anchor false fr.mode.multi) cs
    | '*' | '+' | '?' | '{' =>
      let a :: as := fr.atoms | throw "repetition operator missing expression"
      let (lo,hi,tail) ← if c == '{' then bounds cs
        else pure (if c == '+' then 1 else 0, if c == '?' then some 1 else none, cs)
      readRx n (if tail.head? == some '?' then tail.drop 1 else tail)
        {fr with atoms := .times a lo hi :: as} parents
    | _ => add (.atom fr.mode.foldCase false [.range c c]) cs

private def exactSteps (f : List Nat → List Nat) : Nat → List Nat → List Nat
  | 0, xs => xs
  | _+1, [] => []
  | n+1, xs =>
    let ys := f xs
    if xs == ys then ys else exactSteps f n ys

private def closure (f : List Nat → List Nat) : Nat → List Nat → Std.HashSet Nat → List Nat
  | 0, _, acc | _, [], acc => acc.toList
  | n+1, xs, acc =>
    let fresh := (f xs).filter (fun i => !acc.contains i)
    closure f n fresh (fresh.foldl (fun s x => s.insert x) acc)

private def advance (s : Array Char) (p : Char → Bool) (xs : List Nat) : List Nat :=
  xs.filterMap fun i => if s[i]?.any p then some (i+1) else none

private def rxSteps (s : Array Char) : Rx → List Nat → List Nat
  | .eps, xs => xs
  | .dot inc, xs => advance s (fun c => inc || c != '\n') xs
  | .atom ic neg ts, xs => advance s (fun c => ts.any (ctest ic c) != neg) xs
  | .anchor true multi, xs => xs.filter (fun i => i == 0 || (multi && s[i-1]? == some '\n'))
  | .anchor false multi, xs => xs.filter (fun i => i == s.size || (multi && s[i]? == some '\n'))
  | .boundary pos, xs => xs.filter fun i =>
    let prev := i > 0 && s[i-1]?.any wordChar
    pos == (prev != s[i]?.any wordChar)
  | .seq a b, xs => rxSteps s b (rxSteps s a xs)
  | .alt a b, xs => ((rxSteps s a xs ++ rxSteps s b xs).foldl
      (fun (seen : Std.HashSet Nat) i => seen.insert i) {}).toList
  | .times a lo hi, xs =>
    let f := rxSteps s a
    let base := exactSteps f (min (s.size+1) lo) xs
    let more := hi.map (· - lo) |>.getD (s.size+1)
    if more == 0 then base else
    closure f (min (s.size+1) more) base (base.foldl (fun set i => set.insert i) {})

private def matchesVal (s pattern : String) : Result := do
  let .ok rx := readRx (pattern.length+1) pattern.toList {} [] | return [V.bool false]
  let chars := s.toList.toArray
  one (V.bool (!(rxSteps chars rx (List.range (chars.size+1))).isEmpty))

private def keysVal (v : V) : V := match v with
  | .object xs => .array (xs.map (fun (k,_) => V.str k))
  | .array xs => .array ((List.range xs.length).map V.num)
  | _ => .array []

private def hasKey (render : V → String) (v key : V) : Bool := match v with
  | .object xs => xs.any (fun (k,_) => k == render key)
  | .array xs => (asDec key).any (fun n => n.m ≥ 0 && asIndex key < xs.length)
  | _ => false

private def dispatch (doc : QDoc) (v : V) (name : String) (args : List V) : Result := Id.run do
  let render := textOf doc
  let a := args.head?.getD V.null
  let arg := fun _ : Unit => render a
  match name with
  | "count" => return one (V.num (countVal v))
  | "empty" => return one (V.bool (countVal v == 0))
  | "first" | "last" => return .ok (endItem v (name == "last"))
  | "limit" | "skip" => return one (takeDrop v (asIndex a) (name == "skip"))
  | "nth" => return .ok (nthValue v (signedIndex a))
  | "reverse" =>
    if let .atom (.str s) .. := v then return one (V.str (String.ofList s.toList.reverse))
    return one (mapArray List.reverse v)
  | "sort" => return one (mapArray (fun xs => xs.mergeSort (fun x y => render x ≤ render y)) v)
  | "sort_by" =>
    let k := arg ()
    return one (mapArray (fun xs => xs.mergeSort (fun x y => sortLe render (sortKey k x) (sortKey k y))) v)
  | "unique" => return one (mapArray (uniq render) v)
  | "flatten" => return one (mapArray (List.flatMap scalarList) v)
  | "group_by" =>
    if let .array xs := v then return one (groupVals render (arg ()) xs)
    return one v
  | "min" | "max" => return one (extremum (name == "max") (scalarList v))
  | "add" =>
    if let .array xs := v then return one (addVals render xs)
    return one v
  | "text" => return one (V.str (render v))
  | "md" => return one (V.str (match v.kind with
      | "heading" => v.md | "document" => v.content | _ => render v))
  | "content" => return one (V.str (match v with
      | .atom .null .. => "" | .atom .. => v.content | _ => render v))
  | "upper" => return one (V.str (upper (render v)))
  | "lower" => return one (V.str (lower (render v)))
  | "trim" => return one (V.str (trimSpace (render v)))
  | "slugify" => return one (V.str (slug (render v)))
  | "chars" => return one (V.num (render v).length)
  | "lines" => return one (V.num (lineCount (render v)))
  | "words" => return one (V.num (wordCount (render v)))
  | "split" => return one (.array ((splitStr (render v) (arg ())).map V.str))
  | "join" => return one (V.str (String.intercalate (arg ()) ((scalarList v).map render)))
  | "replace" =>
    return one (V.str (replaceStr (render v) (arg ()) (render (args[1]?.getD V.null))))
  | "contains" => return one (V.bool ((lower (render v)).contains (lower (arg ()))))
  | "startswith" => return one (V.bool ((lower (render v)).startsWith (lower (arg ()))))
  | "endswith" => return one (V.bool ((lower (render v)).endsWith (lower (arg ()))))
  | "matches" => return matchesVal (render v) (arg ())
  | "has" => return one (V.bool (hasKey render v a))
  | "type" => return one (V.str v.kind)
  | "keys" => return one (keysVal v)
  | "values" => return one (match v with
      | .array xs => .array xs | .object xs => .array (xs.map Prod.snd) | _ => .array [])
  | "url" => return one (urlVal v)
  | "lang" => return one (langVal v)
  | "stats" => return one (stats doc)
  | "levels" => return one (levels doc)
  | "langs" => return one (langs doc)
  | "types" => return one (types doc)
  | "not" => return one (V.bool (!truth a))
  | "select" => return .ok (if truth a then [v] else [])
  | "any" | "all" =>
    let xs := arrayItems v
    return one (V.bool (if name == "any" then xs.any truth else xs.all truth))
  | _ => return .error (unknown name)

-- Optional preflight for evaluators that diagnose bad function names or
-- argument counts before evaluating expressions in those argument slots.
def validateCall (name : String) (argc : Nat) : Except String Unit :=
  checkArity name argc

-- Entry for callers that have already evaluated the arguments.
def applyArgs (doc : QDoc) (v : V) (name : String) (args : List V) : Result := do
  checkArity name args.length
  dispatch doc v (canonical name) args

-- Calling convention for a full query evaluator. The evaluator may supply its
-- own argument evaluation so that selectors and expressions in arguments keep
-- exactly the same meaning as in the enclosing query.
def runWith (doc : QDoc) (v : V) (term : String)
    (evalArg : V → String → Result) : Result := do
  let (name,raw) ← parseCall term
  checkArity name raw.length
  let k := canonical name
  let args ← raw.mapM fun s => do
    let xs ← evalArg v s
    return xs.head?.getD V.null
  dispatch doc v k args

private def lookupProp (v : V) (k : String) : Except String V := do
  if let some x := field? v k then return x
  match k with
  | "type" => return V.str v.kind
  | "text" => if v.kind != "array" && v.kind != "object" then return V.str (txt v)
  | "content" => if ["heading","document","code"].contains v.kind then return V.str v.content
  | "lang" => if v.kind == "code" then return langVal v
  | "src" | "href" => if ["image","img","link"].contains v.kind then return urlVal v
  | _ => pure ()
  throw (err ("Property '" ++ k ++ "' not found on " ++ v.kind))

-- The standalone entry evaluates literals, property paths and nested function
-- calls. Pipes, selector expansion, and other syntax belong to the caller.
private def localEval : Nat → QDoc → V → String → Result
  | 0, _, _, _ => .error (err "Expression nesting limit reached")
  | n+1, doc, v, term => do
    let s := strip term
    if s == "." then return [v]
    if s == "true" || s == "false" then return [V.bool (s == "true")]
    if s == "null" then return [V.null]
    if let some lit := stringLit? s then return [V.str lit]
    if let some d := decimal? s then return [numVal d]
    if s.startsWith "." then
      let path := ((s.drop 1).toString).splitOn "."
      return [← path.foldlM lookupProp v]
    if s.startsWith "(" && s.endsWith ")" then
      return ← localEval n doc v (((s.drop 1).dropEnd 1).toString)
    runWith doc v s (localEval n doc)

def run (doc : QDoc) (v : V) (term : String) : Except String (List V) :=
  localEval (term.length+1) doc v term

end Tmd.QFuncs


