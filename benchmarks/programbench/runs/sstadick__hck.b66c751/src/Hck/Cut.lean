import Hck.Types
import Hck.Layout
import Hck.Select
import LojitaCtx.Posix.Types
namespace Hck.Cut

open LojitaCtx.Posix Hck.Types Hck.Select

structure Cutter where
  cfg : Opts
  split : Bytes → List Bytes
  plans : Except String Plan
  inc : List (Bytes → Bool)
  exc : List (Bytes → Bool)
  initial : Option Selection
  sep : Bytes
  eol : Bytes
  strictLast : Bool
  separatorIsLF : Bool

def make (cfg : Opts) (split : Bytes → List Bytes)
    (inc exc : List (Bytes → Bool)) : Except String Cutter := do
  let plan := prepare cfg
  let initial ← if cfg.headers.isEmpty && cfg.exHeaders.isEmpty then
      plan.bind fun p => (columns p [] [] []).map some
    else pure none
  let raw := bytes cfg.delimiter
  let strict := cfg.literal && !cfg.crlf && raw.length == 1
  return ⟨cfg, split, plan, inc, exc, initial, Hck.Layout.outSeparator cfg,
    if cfg.crlf then [13,10] else [10], strict, strict && raw == [10]⟩

structure Cursor where
  selected : Option Selection
  tailRev : Bytes := []
  firstBody : Bool := true
  groupN : Nat := 0
  groupRev : List Bytes := []
  deriving Inhabited

def Cutter.start (c : Cutter) : Cursor := { selected := c.initial }

def Cursor.skip (s : Cursor) : Bool := s.selected.any Selection.isEmpty

structure Batch where
  cursor : Cursor
  rowsRev : List Bytes
  err : Option String

private def render (c : Cutter) (sel : Selection) (fields : List Bytes) : Bytes :=
  ((pick sel fields).intersperse c.sep ++ [c.eol]).flatten

def fastPanic : String :=
  "\nthread 'main' panicked at /workspace/src/lib/single_byte_delim_parser.rs:84:57:\nattempted to index slice up to maximum usize\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n"

private def selectionFor (c : Cutter) (selection : Option Selection)
    (data : Bytes) : Except String Selection := do
  match selection with
  | some s => return s
  | none =>
    if (String.fromUTF8? data.toByteArray).isNone then throw "stream did not contain valid UTF-8"
    let plan ← c.plans
    columns plan (c.split data) c.inc c.exc

private def complete (c : Cutter) (onStdin atEOF : Bool) (cur : Cursor)
    (data : Bytes) (outRev : List Bytes) : Except String (Cursor × List Bytes) := do
  let s ← selectionFor c cur.selected data
  let headerOnly := onStdin && cur.selected.isNone
  let next : Cursor := { selected := some s, firstBody := headerOnly }
  if s.isEmpty then return (next,outRev)
  if !headerOnly && c.strictLast && s.fastEligible then
    if atEOF then throw "invalid data"
    if c.separatorIsLF then
      -- In the single-byte path the last requested field and the skipped
      -- tail each consume a terminator. When LF is itself the delimiter,
      -- this makes a record span (greatest requested field + 1) lines.
      if cur.firstBody && data.isEmpty then return (next,c.eol :: outRev)
      let stop := s.spans.foldl (fun n r => max n r.hi) 0
      if cur.groupN == stop then
        let row := (cur.groupRev.reverse.intersperse c.sep ++ [c.eol]).flatten
        return (next, row :: outRev)
      let keep := stop < 18446744073709551615 &&
        s.spans.any (fun r => r.lo <= cur.groupN && cur.groupN < r.hi)
      let fields := if keep then data :: cur.groupRev else cur.groupRev
      return ({ next with groupN := cur.groupN + 1, groupRev := fields }, outRev)
    if cur.firstBody && !data.isEmpty && data.head? == (bytes c.cfg.delimiter).head? &&
        s.spans.any (fun span => span.lo == 0) then throw fastPanic
  if headerOnly && data.isEmpty then return (next,outRev)
  return (next, render c s (c.split data) :: outRev)

private def consume (c : Cutter) (onStdin eof : Bool) :
    Bytes → Bytes → Cursor → List Bytes → Batch
  | b :: tail, rev, cur, out =>
    if b == 10 then
      match complete c onStdin false cur (Hck.Layout.finishLine c.cfg.crlf rev) out with
      | .error e => ⟨cur, out, some e⟩
      | .ok (s, out') => if s.skip then ⟨s,out',none⟩ else consume c onStdin eof tail [] s out'
    else consume c onStdin eof tail (b :: rev) cur out
  | [], rev, cur, out =>
    if !eof then ⟨{cur with tailRev := rev},out,none⟩
    else if !rev.isEmpty then
      match complete c onStdin true cur rev.reverse out with
      | .ok (s, out') => ⟨s,out',none⟩
      | .error e => ⟨cur,out,some e⟩
    else if cur.groupN != 0 then ⟨cur,out,some "invalid data"⟩
    else match cur.selected with
      | some _ => ⟨cur,out,none⟩
      | none =>
        match selectionFor c none [] with
        | .ok s => ⟨{cur with selected := some s},out,none⟩
        | .error e => ⟨cur,out,some e⟩

def feed (c : Cutter) (onStdin eof : Bool) (s : Cursor) (data : Bytes) : Batch :=
  if s.skip then ⟨s, [], none⟩ else consume c onStdin eof data s.tailRev {s with tailRev := []} []

end Hck.Cut
