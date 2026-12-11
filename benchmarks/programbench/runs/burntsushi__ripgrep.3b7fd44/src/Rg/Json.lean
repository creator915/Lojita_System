import Rg.Types
import Rg.RenderLines
import LojitaCtx.Posix.Types
namespace Rg.Json

open LojitaCtx.Posix Rg.Types

-- Only fixed ASCII field names are passed to obj. Its values are serialized JSON.
private def obj (fields : List (String × String)) : String :=
  "{" ++ String.intercalate "," (fields.map fun (k,v) => "\"" ++ k ++ "\":" ++ v) ++ "}"

private def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 87 + n)

private def quote (s : String) : String :=
  let body := s.foldl (fun (acc : String) c =>
    match c with
    | '"' => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | _ =>
      let n := c.toNat
      if n == 8 then acc ++ "\\b"
      else if n == 12 then acc ++ "\\f"
      else if n < 32 then ((acc ++ "\\u00").push (hexDigit (n / 16))).push (hexDigit (n % 16))
      else acc.push c) "\""
  body.push '"'

private def digit64 (n : Nat) : Char :=
  if n < 26 then Char.ofNat (65+n)
  else if n < 52 then Char.ofNat (97+(n-26))
  else if n < 62 then Char.ofNat (48+(n-52))
  else if n == 62 then '+' else '/'

private def b64 : Bytes → String → String
  | x::y::z::xs, s =>
    let a := x.toNat
    let b' := y.toNat
    let c := z.toNat
    let s := s.push (digit64 (a / 4))
    let s := s.push (digit64 ((a % 4) * 16 + b' / 16))
    let s := s.push (digit64 ((b' % 16) * 4 + c / 64))
    b64 xs (s.push (digit64 (c % 64)))
  | [x,y], s =>
    let a := x.toNat
    let b' := y.toNat
    let s := s.push (digit64 (a / 4))
    let s := s.push (digit64 ((a % 4) * 16 + b' / 16))
    (s.push (digit64 ((b' % 16) * 4))).push '='
  | [x], s =>
    let a := x.toNat
    ((s.push (digit64 (a / 4))).push (digit64 ((a % 4) * 16))) ++ "=="
  | [], s => s

private def textField (s : String) : String := obj [("text", quote s)]

-- Validate independently for every data value, not once for the whole input.
private def dataField (bs : ByteArray) : String :=
  match String.fromUTF8? bs with
  | some s => textField s
  | none => obj [("bytes", (b64 bs.data.toList "\"").push '"')]

private def seconds (ns : Nat) : String :=
  let us := (ns + 500) / 1000
  let frac := toString (us % 1000000)
  toString (us / 1000000) ++ "." ++ String.ofList (List.replicate (6 - frac.length) '0') ++ frac

private def duration (sorted : Bool) (ns : Nat) : String :=
  let secs := toString (ns / 1000000000)
  let nanos := toString (ns % 1000000000)
  let human := "\"" ++ seconds ns ++ "s\""
  if sorted then obj [("human",human), ("nanos",nanos), ("secs",secs)]
  else obj [("secs",secs), ("nanos",nanos), ("human",human)]

private structure Counters where
  searches : Nat
  hits : Nat
  lines : Nat
  filesWith : Nat
  searched : Nat
  printed : Nat

private def stats (sorted : Bool) (t : Nat) (c : Counters) : String :=
  let s := ("searches", toString c.searches)
  let m := ("matches", toString c.hits)
  let l := ("matched_lines", toString c.lines)
  let w := ("searches_with_match", toString c.filesWith)
  let n := ("bytes_searched", toString c.searched)
  let p := ("bytes_printed", toString c.printed)
  let e := ("elapsed", duration sorted t)
  if sorted then obj [p,n,e,l,m,s,w] else obj [e,s,w,n,p,l,m]

def summary (isJson : Bool) (searches hits lines filesWith bytesSearched bytesPrinted
    elapsedNanos searchNanos : Nat) : Bytes :=
  if isJson then
    let c : Counters := ⟨searches, hits, lines, filesWith, bytesSearched, bytesPrinted⟩
    let d := obj [("elapsed_total", duration true elapsedNanos), ("stats", stats true searchNanos c)]
    b (obj [("data",d), ("type","\"summary\"")] ++ "\n")
  else
    b (String.intercalate "\n" ["", toString hits ++ " matches", toString lines ++ " matched lines",
      toString filesWith ++ " files contained matches", toString searches ++ " files searched",
      toString bytesPrinted ++ " bytes printed", toString bytesSearched ++ " bytes searched",
      seconds searchNanos ++ " seconds spent searching", seconds elapsedNanos ++ " seconds", ""])

private def countBeforeLast : Bytes → Nat → Nat → Nat → Nat
  | [], pos, lo, prev => if pos == lo then prev else lo
  | x::xs, pos, lo, prev =>
    if x == 10 then countBeforeLast xs (pos+1) (pos+1) lo
    else countBeforeLast xs (pos+1) lo prev

-- Supply a single FileResult.out from search. The end message reports the
-- printer's byte count *before* it writes that message. JSON strings never
-- contain raw LF, so the beginning of the last record gives the same count.
def bytesPrinted (out : Bytes) : Nat := countBeforeLast out 0 0 0


-- These half-open ranges refer to the search buffer, including a record's
-- terminator if present. A multiline match can make one Row cover several lines.
private structure Row where
  start : Nat
  stop : Nat
  number : Nat
  lineCount : Nat := 1
  hits : List Hit := []
  -- Used on inverted multiline searches. A record can intersect a match
  -- without containing a complete hit suitable for a JSON submatch.
  crossed : Bool := false

private def cutRows (term : UInt8) : Bytes → Nat → Nat → Nat → List Row → List Row
  | [], pos, lo, no, acc =>
    if lo < pos then ({ start := lo, stop := pos, number := no : Row }::acc).reverse
    else acc.reverse
  | x::xs, pos, lo, no, acc =>
    if x == term then
      cutRows term xs (pos+1) (pos+1) (no+1) ({start := lo, stop := pos+1, number := no}::acc)
    else cutRows term xs (pos+1) lo no acc

private def ordered (lo : Nat) : List Hit → Bool
  | [] => true
  | h::hs => lo ≤ h.start && ordered h.start hs

private def checkedHits (lo size : Nat) (hs : List Hit) : List Hit :=
  let valid : List Hit := hs.filterMap fun h =>
    if h.start ≤ h.stop && h.stop ≤ size then
      some { start := lo + h.start, stop := lo + h.stop }
    else none
  if ordered lo valid then valid else valid.mergeSort (fun h k => h.start ≤ k.start)

private def oneLine (term : UInt8) (crlf : Bool) (buf : ByteArray) (findHits : Finder) (r : Row) : Row :=
  let ended := buf[r.stop - 1]? == some term
  let hi := if ended then r.stop - 1 else r.stop
  let hi := if ended && crlf && term == 10 && r.start < hi && buf[hi - 1]? == some 13 then hi - 1 else hi
  let hs := findHits (buf.extract r.start hi).data.toList
  {r with hits := checkedHits r.start (hi - r.start) hs}

-- Consume the ordered matches starting on this line. A zero-width match at
-- EOF belongs to the final *unterminated* line, never to a phantom new line.
private def takeOnLine (hi : Nat) (ownEnd : Bool) :
    List Hit → List Hit → Nat → List Hit × List Hit × Nat
  | [], taken, far => ([], taken, far)
  | h::hs, taken, far =>
    if h.start < hi || (ownEnd && h.start == hi) then
      takeOnLine hi ownEnd hs (h::taken) (max far h.stop)
    else (h::hs, taken, far)

-- Merge only line spans that overlap. Hits on consecutive but disjoint lines
-- still generate separate JSON messages.
private def multiRows (size : Nat) (ownEOF : Bool) :
    List Row → List Hit → Option (Row × Nat) → List Row → List Row
  | [], _, _, acc => acc.reverse
  | r::rs, hs, carry, acc =>
    let (g, far) := carry.getD ({ r with lineCount := 0 }, 0)
    let (hs', pending, far') := takeOnLine r.stop (ownEOF && r.stop == size) hs g.hits far
    let g := { g with stop := r.stop, lineCount := g.lineCount + 1, hits := pending }
    if r.stop < far' then multiRows size ownEOF rs hs' (some (g,far')) acc
    else multiRows size ownEOF rs hs' none ({ g with hits := g.hits.reverse }::acc)

-- Context in an inverted search is still measured in physical records.
-- Keep a crossing hit from selecting any of its lines, but do not serialize a
-- misleading clipped submatch for a context line containing only part of it.
private def invertMultiRows (size : Nat) (ownEOF : Bool) :
    List Row → List Hit → Nat → List Row → List Row
  | [], _, _, acc => acc.reverse
  | r::rs, hs, far, acc =>
    let (hs', here, far') := takeOnLine r.stop (ownEOF && r.stop == size) hs [] far
    let covered := r.start < far || far' > r.stop
    let r := { r with hits := (here.filter (fun h => h.stop ≤ r.stop)).reverse, crossed := covered }
    invertMultiRows size ownEOF rs hs' far' (r::acc)

private def firstNul : Bytes → Nat → Option Nat
  | [], _ => none
  | x::xs, i => if x == 0 then some i else firstNul xs (i+1)

-- In binary-search mode NUL is a synthetic record separator. In the
-- ordinary recursive mode an initial binary buffer is skipped altogether;
-- for a later detection, keep only completed lines before that buffer.
private def input (o : Opts) (direct : Bool) (data : Bytes) : Bytes × Option Nat :=
  let action := o.last ["text","no-text","binary","no-binary"]
  if o.on "null-data" || action == "text" then (data, none)
  else match firstNul data 0 with
  | none => (data, none)
  | some i =>
    if action == "binary" || direct then
      (if o.on "mapped" then data else data.map (fun x => if x == 0 then 10 else x), some i)
    else
      let n := (i / 65536) * 65536
      let saved := (data.take n).reverse.dropWhile (· != 10)
      (saved.reverse, some i)

private def contextSize (o : Opts) (key : String) : Nat :=
  o.num key (o.num "context")

private structure Config where
  invert : Bool
  passthru : Bool
  before : Nat
  after : Nat
  limit : Option Nat
  stopOnMiss : Bool
  number : Bool

private def config (o : Opts) : Config where
  invert := o.on "invert-match"
  passthru := o.on "passthru"
  before := contextSize o "before-context"
  after := contextSize o "after-context"
  limit := o.num? "max-count"
  stopOnMiss := o.on "stop-on-nonmatch"
  number := o.on "line-number" true

private inductive Tag where
  | matched
  | context
  | pending
  deriving BEq

private structure Scan where
  rev : List (Row × Tag) := []
  groups : Nat := 0
  hits : Nat := 0
  lines : Nat := 0
  through : Nat := 0
  capped : Bool := false

-- One forward pass selects matches and after-context; before-context is
-- resolved on the reversed marks, without copying or filling a window of
-- the user-specified context size.
private def scanRows (c : Config) (buf : ByteArray) (term : UInt8) (annotate : Row → Row)
    (rows : List Row) : Scan := Id.run do
  let mut s : Scan := {}
  let mut owed := 0
  for raw in rows do
    let limited := c.limit.any (fun m => s.groups ≥ m)
    if limited then
      if owed == 0 then break
      -- After the cap, only actual trailing context is requested, even if
      -- the next match would have spanned more lines than remain in scope.
      let tailRows := if raw.lineCount == 1 then
                        [annotate raw]
                      else
                        (cutRows term (buf.extract raw.start raw.stop).data.toList
                          raw.start raw.start raw.number []).take owed
      for r in tailRows do
        let found := (!r.hits.isEmpty || r.crossed) != c.invert
        let r := {r with hits := r.hits.filter (fun h => h.start < r.stop)}
        let tag := if found then Tag.matched else Tag.context
        s := {s with
          rev := (r,tag)::s.rev, through := r.stop, groups := s.groups + (if found then 1 else 0),
          lines := s.lines + (if found then r.lineCount else 0), hits := s.hits + (if found then r.hits.length else 0)}
      owed := owed - tailRows.length
      continue
    let r := annotate raw
    let found := (!r.hits.isEmpty || r.crossed) != c.invert
    if c.stopOnMiss && s.groups > 0 && !found then
      s := { s with through := r.stop }
      break
    let r := {r with hits := r.hits.filter (fun h => h.start < r.stop)}
    let kind := if found then Tag.matched else if c.passthru || owed > 0 then Tag.context else Tag.pending
    let rev := if kind == .pending && c.before == 0 then s.rev else (r,kind)::s.rev
    owed := if found then c.after else owed - r.lineCount
    if found then
      s := {rev, groups := s.groups+1, hits := s.hits+r.hits.length, lines := s.lines+r.lineCount, through := r.stop}
    else
      s := {s with rev, through := r.stop}
  return {s with capped := c.limit.any (s.groups >= ·) && owed == 0}

private def message (kind body : String) : String :=
  "{\"type\":\"" ++ kind ++ "\",\"data\":" ++ body ++ "}\n"

private def submatch (buf : ByteArray) (lo : Nat) (h : Hit) : String :=
  obj [("match", dataField (buf.extract h.start h.stop)), ("start", toString (h.start - lo)),
       ("end", toString (h.stop - lo))]

private def rowMessage (number : Bool) (buf : ByteArray) (path : String) (kind : Tag) (r : Row) : String :=
  let subs := "[" ++ String.intercalate "," (r.hits.map (submatch buf r.start)) ++ "]"
  message (if kind == .matched then "match" else "context")
    (obj [("path",path), ("lines",dataField (buf.extract r.start r.stop)),
          ("line_number", if number then toString r.number else "null"),
          ("absolute_offset",toString r.start), ("submatches",subs)])

private def render (c : Config) (buf : ByteArray) (path : String) (s : Scan) : List String × Nat := Id.run do
  let mut nextMatch : Option Nat := none
  let mut msgs := []
  let mut n := 0
  for (r,kind) in s.rev do
    let near := nextMatch.any (fun k => k < r.number + r.lineCount + c.before)
    if kind != .pending || near then
      let msg := rowMessage c.number buf path kind r
      msgs := msg::msgs
      n := n + msg.utf8ByteSize
    if kind == .matched then nextMatch := some r.number
  return (msgs,n)

def search (o : Opts) (findHits : Finder) (path : String) (direct : Bool) (data : Bytes) : FileResult :=
  if o.num? "max-count" == some 0 then {}
  else
    let (bs, binaryAt) := input o direct data
    let term : UInt8 := if o.on "null-data" then 0 else 10
    let buf := bs.toByteArray
    let c := config o
    let rows := cutRows term bs 0 0 1 []
    let s := if o.on "multiline" then
               let ownEOF := buf[buf.size - 1]? != some term
               let hs := checkedHits 0 buf.size (findHits bs)
               let pieces := if c.invert then invertMultiRows buf.size ownEOF rows hs 0 []
                             else multiRows buf.size ownEOF rows hs none []
               scanRows c buf term id pieces
             else scanRows c buf term (oneLine term (o.on "crlf") buf findHits) rows
    let p := textField path
    let (msgs, n) := render c buf p s
    if msgs.isEmpty then {bytesSearched := if o.on "quiet" then bs.length else 0}
    else
      let selected := s.groups != 0
      let beginMsg := message "begin" (obj [("path",p)])
      let printed := beginMsg.utf8ByteSize + n
      let base := (s.rev.filter (fun (_,k) => k == .matched)).getLast?
      let used := if base.any (fun (r,_) => r.stop <= 3) then 0 else max c.before c.after
      let seen := if o.on "mapped" then binaryAt.getD s.through else if s.capped && !o.on "multiline" then
        Rg.RenderLines.committed bs term s.through used else s.through
      let counts : Counters := ⟨1, s.hits, s.lines, if selected then 1 else 0, seen, printed⟩
      let offset := (binaryAt.map toString).getD "null"
      let endMsg := message "end" (obj [("path",p), ("binary_offset",offset), ("stats",stats false 0 counts)])
      let out := if o.on "quiet" then [] else b (String.join (beginMsg :: msgs) ++ endMsg)
      {out, selected, matchCount := s.hits, matchedLines := s.lines, bytesSearched := seen}

-- The end event is the last literal JSON line, so user text containing
-- escaped newlines or the word "elapsed" cannot affect this update.
def timed (ns : Nat) (bs : Bytes) : Bytes :=
  if bs.isEmpty then [] else
  let rev := bs.reverse.drop 1
  let last := rev.takeWhile (· != 10)
  let hdr := rev.drop last.length
  hdr.reverse ++ b ((str last.reverse).replace (duration false 0) (duration false ns)) ++ [10]

end Rg.Json
