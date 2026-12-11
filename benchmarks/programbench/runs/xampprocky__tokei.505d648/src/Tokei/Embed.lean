import Tokei.Types
import Tokei.Catalog
namespace Tokei.Embed

open Tokei.Types

/- A plain span stays in the current language. Markers belong to that
   language as well, but are counted separately from either adjacent span.
   Embedded spans start with fresh lexical state. -/
private inductive Span where
  | plain (s : String)
  | marks (value : Counts)
  | child (lang source : String)

private abbrev Chars := Array Char
private abbrev Lex := String → String → Bool → Counts

private def atC (a : Chars) (i : Nat) : Char := a[i]?.getD '\x00'
private def slice (a : Chars) (lo hi : Nat) : String :=
  String.ofList (a.extract lo hi).toList

private def matchAt (a : Chars) (i : Nat) : List Char → Bool
  | [] => true
  | c :: cs => i < a.size && atC a i == c && matchAt a (i+1) cs

private def has (a : Chars) (i : Nat) (s : String) := matchAt a i s.toList

private def seekAux (p : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => i
  | n+1 => if p i then i else seekAux p (i+1) n

private def seek (i stop : Nat) (p : Nat → Bool) : Nat :=
  seekAux p i (stop-i)

private def eol (a : Chars) (i : Nat) : Nat :=
  seek i a.size (fun j => atC a j == '\n')

private def nextLine (a : Chars) (lineEnd : Nat) := min a.size (lineEnd+1)

private def hspace (c : Char) := c == ' ' || c == '\t' || c == '\r' ||
  c == '\x0b' || c == '\x0c'
private def white (c : Char) := c == '\n' || hspace c

private def trimEndH (a : Chars) (lo hi : Nat) : Nat :=
  let rec go (i : Nat) : Nat → Nat
    | 0 => i
    | n+1 => if hspace (atC a (i-1)) then go (i-1) n else i
  go hi (hi-lo)

private def savePlain (a : Chars) (lo hi : Nat) (rev : List Span) :=
  if lo < hi then Span.plain (slice a lo hi) :: rev else rev

private def finish (a : Chars) (lo : Nat) (rev : List Span) :=
  (savePlain a lo a.size rev).reverse

private def put (name : String) (value : Stats) (f : Stats → Stats) : List (String × Stats) → List (String × Stats)
  | [] => [(name, value)]
  | kv :: rest =>
    if name == kv.1 then (name, f kv.2) :: rest
    else if Tokei.Catalog.rank name < Tokei.Catalog.rank kv.1 then
      (name, value) :: kv :: rest
    else kv :: put name value f rest

/- Addition recurses into an incoming blob only when adding its subtree. -/
private def plus (src dst : Stats) : Stats :=
  { counts := dst.counts.add src.counts
    blobs := src.blobs.attach.foldl (fun xs ent =>
      put ent.val.1 ent.val.2 (plus ent.val.2) xs) dst.blobs }
termination_by sizeOf src
decreasing_by
  have h := List.sizeOf_lt_of_mem ent.property
  cases src with
  | mk c b =>
    rcases ent with ⟨⟨s, v⟩, he⟩
    simp_all +arith <;> omega

private def tagged (lang : String) (v dst : Stats) : Stats :=
  {dst with blobs := put lang v (plus v) dst.blobs}


/- Notebook decoder. Validate the JSON document, but retain only metadata
   for language selection and source arrays. Outputs and attachments need
   not be materialized (and often dwarf the code in the notebook). -/
private inductive NWant where
  | book | cells | cell | source | info | kernelSpec | langInfo | cellType | leaf | check | skip
  deriving BEq

private inductive NVal where
  | obj (fields : List (String × NVal))
  | arr (entries : List NVal)
  | str (value : String)
  | other

private def fieldWant : NWant → String → NWant
  | .book, "cells" => .cells
  | .book, "metadata" => .info
  | .info, "kernelspec" => .kernelSpec
  | .info, "language_info" => .langInfo
  | .kernelSpec, "language" => .leaf
  | .langInfo, "file_extension" => .leaf
  | .cell, "cell_type" => .cellType
  | .cell, "source" => .source
  | .kernelSpec, _ | .langInfo, _ | .check, _ | .leaf, _ => .check
  | _, _ => .skip

private def byte (a : ByteArray) (i : Nat) : UInt8 := a[i]?.getD 0
private def jWs (a : ByteArray) (i : Nat) :=
  seek i a.size (fun j =>
    let c := byte a j
    !(c == 32 || c == 9 || c == 10 || c == 13))

private def hexDigit (b : UInt8) : Option Nat :=
  if 48 <= b && b <= 57 then some (b.toNat - 48)
  else if 65 <= b && b <= 70 then some (b.toNat - 55)
  else if 97 <= b && b <= 102 then some (b.toNat - 87)
  else none

private def hexUnit (a : ByteArray) (i : Nat) : Option Nat := do
  let w ← hexDigit (byte a i)
  let x ← hexDigit (byte a (i+1))
  let y ← hexDigit (byte a (i+2))
  let z ← hexDigit (byte a (i+3))
  return 4096*w + 256*x + 16*y + z

private def jEscape (a : ByteArray) (i : Nat) (strict : Bool) : Option (Char × Nat) := do
  match byte a i with
  | 34 | 47 | 92 => return (Char.ofNat (byte a i).toNat, i+1)
  | 98 => return ('\x08', i+1)
  | 102 => return ('\x0c', i+1)
  | 110 => return ('\n', i+1)
  | 114 => return ('\r', i+1)
  | 116 => return ('\t', i+1)
  | 117 =>
    let hi ← hexUnit a (i+1)
    if !strict then return (' ', i+5)
    if hi < 0xd800 || hi >= 0xe000 then return (Char.ofNat hi, i+5)
    guard (hi <= 0xdbff && byte a (i+5) == 92 && byte a (i+6) == 117)
    let lo ← hexUnit a (i+7)
    guard (0xdc00 <= lo && lo < 0xe000)
    return (Char.ofNat (0x10000 + 1024*(hi-0xd800) + (lo-0xdc00)), i+11)
  | _ => none

private def jString (a : ByteArray) (start : Nat) (keep : Bool) (strict : Bool := true) : Option (String × Nat) := do
  guard (byte a start == 34)
  let rec consume (i : Nat) (rev : List String) : Nat → Option (String × Nat)
    | 0 => none
    | n+1 => do
      let j := seek i a.size (fun k =>
        let b := byte a k
        b < 32 || b == 34 || b == 92)
      let rev := if keep && i < j then ((String.fromUTF8? (a.extract i j)).getD "") :: rev else rev
      if byte a j == 34 then return (String.join rev.reverse, j+1)
      guard (byte a j == 92)
      let (c, after) ← jEscape a (j+1) strict
      consume after (if keep then String.singleton c :: rev else rev) n
  consume (start+1) [] (a.size-start+1)

private def jDigit (b : UInt8) := 48 <= b && b <= 57
private def jNumber (a : ByteArray) (start : Nat) : Option Nat := do
  let ni := if byte a start == 45 then start+1 else start
  guard (jDigit (byte a ni))
  let i := if byte a ni == 48 then ni+1
           else seek (ni+1) a.size (fun k => !jDigit (byte a k))
  let i ← if byte a i == 46 then do
    guard (jDigit (byte a (i+1)))
    pure (seek (i+2) a.size (fun k => !jDigit (byte a k)))
  else pure i
  if byte a i == 69 || byte a i == 101 then
    let j := if byte a (i+1) == 43 || byte a (i+1) == 45 then i+2 else i+1
    guard (jDigit (byte a j))
    return seek (j+1) a.size (fun k => !jDigit (byte a k))
  return i

private abbrev ReadVal := NWant → Nat → Option (NVal × Nat)

private def jArray (a : ByteArray) (parse : ReadVal) (want : NWant) (lo : Nat) : Option (NVal × Nat) := do
  let w := match want with
    | .cells => NWant.cell | .source => .leaf | .skip => .skip | _ => .check
  let collect := w != .skip && w != .check
  let start := jWs a lo
  if byte a start == 93 then return (.arr [], start+1)
  let rec items (i : Nat) (rev : List NVal) : Nat → Option (NVal × Nat)
    | 0 => none
    | n+1 => do
      let (v, tailStart) ← parse w i
      let j := jWs a tailStart
      let rev := if collect then v :: rev else rev
      if byte a j == 93 then return (.arr rev.reverse, j+1)
      guard (byte a j == 44)
      items (jWs a (j+1)) rev n
  items start [] (a.size-start+1)

private def jObject (a : ByteArray) (parse : ReadVal) (want : NWant) (lo : Nat) : Option (NVal × Nat) := do
  let keep := want == .book || want == .info || want == .cell || want == .kernelSpec || want == .langInfo
  let start := jWs a lo
  if byte a start == 125 then return (.obj [], start+1)
  let rec fields (i : Nat) (fs : List (String × NVal)) : Nat → Option (NVal × Nat)
    | 0 => none
    | n+1 => do
      let (key, afterKey) ← jString a i keep (want != .skip)
      let w := fieldWant want key
      let colon := jWs a afterKey
      guard (byte a colon == 58)
      let (v, tailStart) ← parse w (jWs a (colon+1))
      let j := jWs a tailStart
      if w != .skip && w != .check && want != .kernelSpec && want != .langInfo then
        guard (!fs.any (fun p => p.1 == key))
      let fs := if w == .skip || w == .check then fs else (key,v) :: fs
      if byte a j == 125 then return (.obj fs, j+1)
      guard (byte a j == 44)
      fields (jWs a (j+1)) fs n
  fields start [] (a.size-start+1)

private def jFieldsPair (a : ByteArray) (parse : ReadVal) (i : Nat) (want : NWant)
    (fstKey sndKey : String) : Option (NVal × Nat) := do
  let (first, after) ← parse (fieldWant want fstKey) (jWs a (i+1))
  let comma := jWs a after
  guard (byte a comma == 44)
  let (second, tailStart) ← parse (fieldWant want sndKey) (jWs a (comma+1))
  let j := jWs a tailStart
  guard (byte a j == 93)
  return (.obj [(fstKey, first), (sndKey, second)], j+1)

private def jCellTypeObj (a : ByteArray) (i : Nat) : Option (NVal × Nat) := do
  let (name, after) ← jString a (jWs a (i+1)) true
  guard (name == "code" || name == "markdown")
  let colon := jWs a after
  guard (byte a colon == 58)
  let start := jWs a (colon+1)
  guard (a.extract start (start+4) == "null".toUTF8)
  let j := jWs a (start+4)
  guard (byte a j == 125)
  return (.str name,j+1)

private def jRead (a : ByteArray) : Nat → ReadVal
  | 0, _, _ => none
  | n+1, w, i => do
    match byte a i with
    | 34 =>
      let (s,j) ← jString a i (w == .leaf || w == .cellType) (w != .skip)
      return (.str s,j)
    | 91 =>
      match w with
      | .book => jFieldsPair a (jRead a n) i w "cells" "metadata"
      | .info => jFieldsPair a (jRead a n) i w "kernelspec" "language_info"
      | .cell => jFieldsPair a (jRead a n) i w "cell_type" "source"
      | _ => jArray a (jRead a n) w (i+1)
    | 123 =>
      if w == .cellType then jCellTypeObj a i
      else jObject a (jRead a n) w (i+1)
    | b =>
      let lit := if b == 110 then "null" else if b == 102 then "false" else if b == 116 then "true" else ""
      if !lit.isEmpty then
        guard (a.extract i (i+lit.length) == lit.toUTF8)
        return (.other, i+lit.length)
      let j ← jNumber a i
      return (.other,j)

private def nGet (key : String) : NVal → Option NVal
  | .obj fields => (fields.find? (fun p => p.1 == key)).map Prod.snd
  | _ => none

private def nStr : NVal → Option String | .str s => some s | _ => none

private def parseCells (s : String) : Option (List (String × String)) := do
  let a := s.toUTF8
  let (j, tailStart) ← jRead a (a.size+1) .book (jWs a 0)
  guard (jWs a tailStart == a.size)
  let md ← nGet "metadata" j
  let ks ← nGet "kernelspec" md
  let li ← nGet "language_info" md
  let name? := (nGet "language" ks).bind nStr >>= Tokei.Catalog.byName
  let ext? := ((nGet "file_extension" li).bind nStr).bind fun ext =>
    (Tokei.Catalog.entries.find? (fun e => e.2.contains ext)).map Prod.fst
  let lang := (name?.orElse fun _ => ext?).getD "Python"
  let .arr cells ← nGet "cells" j | none
  cells.mapM fun c => do
    let ty ← (nGet "cell_type" c).bind nStr
    let cellLang ← match ty with
      | "code" => some lang
      | "markdown" => some "Markdown"
      | _ => none
    let .arr src ← nGet "source" c | none
    let parts ← src.mapM nStr
    return (cellLang, String.join parts)

/- Fences are identified by a display-name word (possibly a comma-list of
   alternatives). The delimiter can occur in the middle of a physical line. -/
private def mdSpans (a : Chars) : List Span := Id.run do
  let rec loop (atLine host : Nat) (rev : List Span) : Nat → List Span
    | 0 => finish a host rev
    | fuel+1 => Id.run do
      if atLine >= a.size then return finish a host rev
      let stop := eol a atLine
      let fence := seek atLine stop (fun j => has a j "```" && !white (atC a (j+3)))
      if fence == stop then return loop (nextLine a stop) host rev fuel
      let wordStart := fence+3
      let wordEnd := seek wordStart a.size (fun j => white (atC a j))
      let word := slice a wordStart wordEnd
      let some lang := (word.splitOn ",").findSome? Tokei.Catalog.byName
        | return loop (nextLine a stop) host rev fuel
      if wordEnd == a.size then return loop (nextLine a stop) host rev fuel
      let closeIdx := seek wordEnd a.size (fun j => has a j "```")
      let body := (slice a wordEnd closeIdx).trimAscii.toString
      let closed := closeIdx < a.size
      let marks : Counts := { comments := if closed then 2 else 1 }
      let rev := Span.child lang body :: Span.marks marks :: savePlain a host atLine rev
      let after := min a.size (closeIdx + 3)
      let resumeAt := if atC a after == '\n' then after+1 else after
      return loop resumeAt resumeAt rev fuel
  return loop 0 0 [] (a.size+1)

private inductive RState where
  | normal
  | block (depth : Nat)
  | quoted
  | raw (hashes : Nat)
  deriving BEq

private structure RLine where
  state : RState := .normal
  marker : Option Nat := none
  -- The lexical slow path may discover a leading doc marker across a
  -- whitespace suffix before committing its final host line.
  pending : Bool := false

private def rustLine (a : Chars) (lo stop : Nat) (init : RState) : RLine :=
  let rec line (i : Nat) (st : RState) (slow : Bool) : Nat → RLine
    | 0 => { state := st, pending := slow && st == .normal }
    | n+1 => Id.run do
      if i >= stop then return { state := st, pending := slow && st == .normal }
      let c := atC a i
      match st with
      | .normal =>
        if c == '/' then
          if has a i "///" || has a i "//!" then return { marker := some i }
          if has a i "//" then return {}
          if has a i "/*" then return line (i+2) (.block 1) true n
        if c == 'r' then
          let q := seek (i+1) stop (fun j => atC a j != '#')
          if atC a q == '"' then return line (q+1) (.raw (q-i-1)) true n
        if c == '"' then return line (i+1) .quoted true n
        return line (i+1) .normal slow n
      | .quoted =>
        if c == '\\' then return line (i+2) .quoted slow n
        return line (i+1) (if c == '"' then .normal else .quoted) true n
      | .raw k =>
        if c == '"' then
          let tailEnd := seek (i+1) stop (fun j => atC a j != '#')
          if i+1+k <= tailEnd then return line (i+1+k) .normal true n
        return line (i+1) st slow n
      | .block depth =>
        if has a i "*/" then
          return line (i+2) (if depth == 1 then .normal else .block (depth-1)) true n
        if has a i "/*" then return line (i+2) (.block (depth+1)) true n
        return line (i+1) st slow n
  line lo init (init != .normal) (stop-lo+1)

private def readDoc (a : Chars) (marker : Nat) : String × Nat :=
  let third := atC a (marker+2)
  let rec group (i : Nat) (rev : List String) : Nat → String × Nat
    | 0 => ((String.join rev.reverse).trimAscii.toString, i)
    | n+1 => Id.run do
      let after := nextLine a (eol a i)
      let rev := slice a (i+3) after :: rev
      let j := seek after a.size (fun k => !white (atC a k))
      if has a j "//" && atC a (j+2) == third then
        return group j rev n
      return ((String.join rev.reverse).trimAscii.toString, after)
  group marker [] (a.size-marker+1)

private def rustSpans (a : Chars) : List Span :=
  let rec loop (i host : Nat) (st : RState) (pending : Option Nat) (rev : List Span) : Nat → List Span
    | 0 => finish a host rev
    | n+1 => Id.run do
      if i >= a.size then return finish a host rev
      let stop := eol a i
      let first := seek i stop (fun j => !hspace (atC a j))
      let after := nextLine a stop
      if first == stop then return loop after host st pending rev n
      let info := rustLine a i stop st
      match info.marker with
      | none =>
        let pend := if info.pending then some i else none
        return loop after host info.state pend rev n
      | some doc =>
        let (body, resumeAt) := readDoc a doc
        let hEnd := if doc == first then pending.getD i else i
        let rev := Span.child "Markdown" body :: savePlain a host hEnd rev
        return loop resumeAt resumeAt .normal none rev n
  loop 0 0 .normal none [] (a.size+1)

private inductive HState where
  | normal
  | xmlComment
  | cComment
  | quoted (q : Char)
  deriving BEq

private def otherSlowHtml (a : Chars) (lo hi : Nat) : Bool :=
  seek lo hi (fun i => atC a i == '"' || atC a i == '\'' || has a i "<!--" ||
                      has a i "<script" || has a i "<style") < hi

/-- Scan only for *openers* in unquoted, uncommented host code. Closers
    are found in the raw embedded text, independent of the child lexer. -/
private def tagOnLine (a : Chars) (jsLike glimmer : Bool) (start scan stop : Nat) (init : HState)
    (ignored : List String) : HState × Option (String × Nat) :=
  let rec findTag (i : Nat) (st : HState) : Nat → HState × Option (String × Nat)
    | 0 => (st, none)
    | n+1 => Id.run do
      if i >= stop then return (st, none)
      let c := atC a i
      match st with
      | .xmlComment =>
        if has a i "-->" then return findTag (i+3) .normal n
        return findTag (i+1) st n
      | .cComment =>
        if has a i "*/" then return findTag (i+2) .normal n
        return findTag (i+1) st n
      | .quoted q =>
        if c == '\\' then return findTag (i+2) st n
        return findTag (i+1) (if c == q then .normal else st) n
      | .normal =>
        if c == '<' then
          if has a i "<!--" then return findTag (i+4) .xmlComment n
          if has a i "<script" && !ignored.contains "script" && (!glimmer || init != .normal ||
              seek start stop (fun k => atC a k == '"' || atC a k == '\'' || atC a k == '`' ||
                has a k "/*" || has a k "<!--" || has a k "<template" || has a k "<style") < stop) then
            return (.normal, some ("script",i))
          if has a i "<style" && !ignored.contains "style" then
            return (.normal, some ("style",i))
          if has a i "<template" && !ignored.contains "template" &&
             (jsLike || init != .normal || otherSlowHtml a start stop) then
            return (.normal, some ("template",i))
        if jsLike && has a i "//" then return (.normal, none)
        if jsLike && has a i "/*" then return findTag (i+2) .cComment n
        if c == '"' || c == '\'' || (jsLike && c == '`') then return findTag (i+1) (.quoted c) n
        return findTag (i+1) st n
  findTag scan init (stop-scan+1)

private def lastInAux (p : Nat → Bool) (i : Nat) : Nat → Option Nat
  | 0 => none
  | n+1 => if p (i-1) then some (i-1) else lastInAux p (i-1) n

private structure TagAttr where
  index : Nat
  endOfTag : Nat
  value : String

private structure TagAttrs where
  script : Option TagAttr := none
  other : Option TagAttr := none

/-- An attribute-bearing opener uses a greedy double-quoted capture,
    confined to the physical line. Cache it for successive inline tags. -/
private def lineAttrs (a : Chars) (lo hi : Nat) : TagAttrs := Id.run do
  let some gt := lastInAux (fun k => atC a k == '>') hi (hi-lo) | return {}
  let some q := lastInAux (fun k => atC a k == '"') gt (gt-lo) | return {}
  let stop := seek (q+1) hi (fun k => atC a k == '>')
  let capture := fun (key : String) => Id.run do
    let k := key.length
    if q < lo + k then return (none : Option TagAttr)
    let fromPos := q-k+1
    let some i := lastInAux (fun j => has a j key) fromPos (fromPos-lo) | return none
    return some {index := i, endOfTag := stop, value := (slice a (i+k) q).trimAscii.toString}
  return {script := capture "type=\"", other := capture "lang=\""}

private def scriptMime : String → String
  | "application/json" => "JSON"
  | "image/svg+xml" => "SVG"
  | "text/css" => "CSS"
  | "text/html" => "HTML"
  | "text/plain" => "Plain Text"
  | "text/x-python" => "Python"
  | _ => "JavaScript"

private def tagLang (k val : String) :=
  if k == "script" then scriptMime val
  else (Tokei.Catalog.byName val).getD (if k == "style" then "CSS" else "HTML")

private def lastIdx (p : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | n+1 => if p n then some n else lastIdx p n

private def betweenTags (a : Chars) (lo hi : Nat) : String :=
  let i := seek lo hi (fun j => !hspace (atC a j))
  -- Advancing over the opening delimiter consumes the first non-horizontal
  -- separator (normally its newline). Interior empty lines must survive.
  let i := if i+1 < hi && (atC a i).toNat < 128 then i+1 else i
  slice a i (trimEndH a i hi)

private def htmlSpans (a : Chars) (jsLike glimmer : Bool) : List Span :=
  let scriptEnd := lastIdx (fun j => has a j "</script>") a.size
  let styleEnd := lastIdx (fun j => has a j "</style>") a.size
  let templateEnd := lastIdx (fun j => has a j "</template>") a.size
  let rec loop (host start scan stop : Nat) (st : HState) (ignored : List String)
      (attrs : Option TagAttrs) (rev : List Span) : Nat → List Span
    | 0 => finish a host rev
    | n+1 => Id.run do
      if start >= a.size then return finish a host rev
      let (nextState, found) := tagOnLine a jsLike glimmer start scan stop st ignored
      let some (tag, i) := found | do
        let next := nextLine a stop
        return loop host next next (eol a next) nextState [] none rev n
      let attrs := match attrs with | some v => v | none => lineAttrs a start stop
      let attr? := (if tag == "script" then attrs.script else attrs.other).filter (fun v => i <= v.index)
      let gt := match attr? with
        | some v => v.endOfTag
        | none => seek i stop (fun p => atC a p == '>')
      let lastClose := if tag == "script" then scriptEnd else if tag == "style" then styleEnd else templateEnd
      let some last := lastClose.filter (fun pos => gt < stop && gt < pos) | do
        return loop host start (i+1) stop .normal (tag::ignored) (some attrs) rev n
      let closer := ("</" ++ tag ++ ">").toList
      let endAt := seek (gt+1) last (fun j => matchAt a j closer)
      if seek (gt+1) endAt (fun j => !white (atC a j)) == endAt then
        return loop host start (i+1) stop .normal (tag::ignored) (some attrs) rev n
      let child := tagLang tag ((attr?.map TagAttr.value).getD "")
      let body := betweenTags a (gt+1) endAt
      let rev := Span.child child body :: Span.marks {code := 1} :: savePlain a host start rev
      let newStop := if endAt <= stop then stop else eol a endAt
      return loop endAt endAt endAt newStop .normal [] (if endAt <= stop then some attrs else none) rev n
  loop 0 0 0 (eol a 0) .normal [] none [] (a.size+1)

private def identCh (c : Char) := c.isAlphanum || c == '_'

private def lfName (s : String) : String :=
  match s with
  | "CCpp" | "C" => "C"
  | "Cpp" => "C++"
  | "CSharp" => "C#"
  | "FSharp" => "F#"
  | "Text" => "Plain Text"
  | _ => (Tokei.Catalog.names.find? fun n =>
      let glued := n.replace " " ""
      s == glued || (n.toUpper == n && s == n.toLower.capitalize)).getD "Lingua Franca"

private def lfTarget (a : Chars) : String :=
  let rec loop (i : Nat) : Nat → String
    | 0 => "Lingua Franca"
    | n+1 => Id.run do
      let j := seek i a.size (fun k => has a k "target" && (k == 0 || !identCh (atC a (k-1))) &&
                                         white (atC a (k+6)))
      if j == a.size then return "Lingua Franca"
      let lo := seek (j+6) a.size (fun k => !white (atC a k))
      let hi := seek lo a.size (fun k => !identCh (atC a k))
      let after := seek hi a.size (fun k => !hspace (atC a k))
      if lo < hi && (after == a.size || ['\n', ';', '{'].contains (atC a after)) then
        return lfName (slice a lo hi)
      return loop (j+6) n
  loop 0 (a.size+1)

private def lfMarkOnLine (a : Chars) (lo hi : Nat) (s : HState) : HState × Option Nat :=
  let rec findMark (i : Nat) (st : HState) : Nat → HState × Option Nat
    | 0 => (st, none)
    | n+1 => Id.run do
      if i >= hi then return (st, none)
      let c := atC a i
      match st with
      | .cComment =>
        if has a i "*/" then return findMark (i+2) .normal n
        return findMark (i+1) st n
      | .quoted q =>
        if c == '\\' then return findMark (i+2) st n
        return findMark (i+1) (if c == q then .normal else st) n
      | _ =>
        if c == '#' || has a i "//" then return (.normal, none)
        if c == '"' then return findMark (i+1) (.quoted c) n
        if has a i "/*" then return findMark (i+2) .cComment n
        if has a i "{=" then return (.normal, some i)
        return findMark (i+1) st n
  findMark lo s (hi-lo+1)

private def lfSpans (a : Chars) : List Span :=
  let lang := lfTarget a
  let rec loop (host start stop : Nat) (st : HState) (rev : List Span) : Nat → List Span
    | 0 => finish a host rev
    | n+1 => Id.run do
      if start >= a.size then return finish a host rev
      let (nextState, found) := lfMarkOnLine a start stop st
      let some i := found | do
        let after := nextLine a stop
        return loop host after (eol a after) nextState rev n
      let lo := i+2
      let endAt := seek lo a.size (fun j => has a j "=}")
      let body := if lo < endAt && seek lo endAt (fun k => !hspace (atC a k)) == endAt then " "
                  else if endAt == lo+2 && has a lo "\r\n" then ""
                  else betweenTags a lo endAt
      let rev := Span.child lang body :: savePlain a host start rev
      return loop endAt endAt (if endAt <= stop then stop else eol a endAt) .normal rev n
  loop 0 0 (eol a 0) .normal [] (a.size+1)

private def segments (lang s : String) : Option (List Span) := Id.run do
  if lang == "Rust" && (s.contains "///" || s.contains "//!") then
    return some (rustSpans s.toList.toArray)
  if (lang == "Markdown" || lang == "Unreal Markdown") && s.contains "```" then
    return some (mdSpans s.toList.toArray)
  let glimmer := lang == "Glimmer JS" || lang == "Glimmer TS"
  if (lang == "HTML" || lang == "Vue" || lang == "Svelte" || lang == "Ruby HTML" || glimmer) &&
      (s.contains "<script" || s.contains "<style" || s.contains "<template") then
    return some (htmlSpans s.toList.toArray (lang == "Vue" || glimmer) glimmer)
  if lang == "Lingua Franca" && s.contains "{=" then
    return some (lfSpans s.toList.toArray)
  return none

private def run (lex : Lex) (docStrings : Bool) : Nat → String → String → Stats
  | 0, lang, s => {counts := lex lang s docStrings}
  | fuel+1, lang, s => Id.run do
    if s.isEmpty then return {}
    if lang == "Jupyter Notebooks" then
      let cells := (parseCells s).getD []
      return cells.foldl (init := ({} : Stats)) fun acc (l, body) =>
        let cell := run lex docStrings fuel l body
        tagged l cell (plus cell acc)
    let some parts := segments lang s | return {counts := lex lang s docStrings}
    return parts.foldl (init := ({} : Stats)) fun acc part =>
      match part with
      | .plain v => {acc with counts := acc.counts.add (lex lang v docStrings)}
      | .marks c => {acc with counts := acc.counts.add c}
      | .child l body => tagged l (run lex docStrings fuel l body) acc

/-- Count host and embedded spans independently. The original byte length
    bounds nesting: every child excludes delimiters or cell framing. -/
def countDecoded (lex : String → String → Bool → Counts) (lang src : String) (docStrings : Bool) : Stats :=
  run lex docStrings (src.utf8ByteSize+1) lang src

def count (lex : String → String → Bool → Counts) (lang content : String) (docStrings : Bool) : Stats :=
  let src := if content.startsWith "\uFEFF" then (content.drop 1).toString else content
  run lex docStrings (src.utf8ByteSize+1) lang src

end Tokei.Embed
