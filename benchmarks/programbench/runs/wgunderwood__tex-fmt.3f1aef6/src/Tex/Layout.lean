import Tex.Types
import Tex.LayoutLex
namespace Tex.Layout

open Tex.Types Tex.LayoutLex

private structure Config where
  o : Opts
  path : String
  wrapStep : WrapFn
  prose : ProseCuts
  verbBegin : List String
  verbEnd : List String

/-- Command suffixes share both their UTF-8 buffer and their character list
    with the physical line. A long one-line sequence of commands need not
    repeatedly copy and retokenize the entire remaining document. -/
private structure Pending where
  raw : String.Slice
  chars : Option (List Char) := none
  cleanVerb : Bool := false

private def fresh (s : String) : Pending := {raw := s.toSlice}

private structure State where
  indent : Int := 0
  verb : Int := 0
  ignored : Bool := false
  srcNum : Nat := 0
  outNum : Nat := 1
  lastZero : Nat := 1
  fault : Option FormatFault := none
  firstNeg : Option Nat := none
  linesRev : List String := []
  logsRev : List String := []

private def addLog (cfg : Config) (s : State) (level : String) (msg : Unit → String) : State :=
  if logEnabled cfg.o level then
    { s with logsRev := logLine cfg.o level cfg.path (msg ()) :: s.logsRev }
  else s

private def atLine (cfg : Config) (s : State) (level : String) (msg : Unit → String) : State :=
  addLog cfg s level fun _ => s!"Line {s.outNum} ({s.srcNum}). " ++ msg ()

private def emitLine (s : State) (line : String) : State :=
  { s with outNum := s.outNum+1, linesRev := rspace line :: s.linesRev }

private def commit (cfg : Config) (s : State) (actual visual : Int) (line : String) (raw : String.Slice) : State :=
  let n := (visual.toNat * cfg.o.tabsize) % 256
  let txt := if line.isEmpty || n == 0 then line
    else if raw.utf8ByteSize > line.utf8ByteSize && (raw.takeWhile isWhite).length == n then raw.toString
    else repeatChar n (if cfg.o.usetabs then '\t' else ' ') ++ line
  let firstNeg := if s.firstNeg.isNone && (actual < 0 || visual < 0) then some s.outNum else s.firstNeg
  let lastZero := if visual == 0 then s.outNum else s.lastZero
  emitLine {s with indent := actual, firstNeg, lastZero} txt

/-- Update both skip mechanisms even when one of them already skips the line.
    Verbatim delimiters are recognized on the raw line, including comments. -/
private def skipLine (cfg : Config) (s : State) (p : Pending) (line : String.Slice) : State × Bool × Bool := Id.run do
  let raw := p.raw
  let off := raw.endsWith "% tex-fmt: off"
  let on' := raw.endsWith "% tex-fmt: on"
  let ignoreThis := s.ignored || off || on' || raw.endsWith "% tex-fmt: skip"
  let st := if on' && !s.ignored then
      atLine cfg s "WARN" (fun _ => "No ignore block to end. " ++ line.toString)
    else if off && s.ignored then
      atLine cfg s "WARN" (fun _ => "Cannot begin ignore block: " ++ line.toString)
    else s
  let (verb, clean) := if p.cleanVerb then (s.verb, true)
    else if raw.contains "\\begin{" && cfg.verbBegin.any (fun v => raw.contains v) then (signedIndent (s.verb+1), false)
    else if raw.contains "\\end{" && cfg.verbEnd.any (fun v => raw.contains v) then (signedIndent (s.verb-1), false)
    else (s.verb, true)
  let st := if verb < 0 then
      atLine cfg st "WARN" (fun _ => "Verbatim count is negative. " ++ line.toString)
    else st
  let skip := ignoreThis || s.verb > 0 || verb > 0
  return ({st with verb, ignored := (s.ignored || off) && !on'}, skip, clean)

/-- A command cut queues its suffix and formats its prefix now. A wrapping
    cut, on the other hand, retries *both* halves; only committed leaves
    advance indentation and the output-line counter. -/
private def next (cfg : Config) (allowWrap : Bool) (st : State)
    (p : Pending) (rest : List Pending) : State × List Pending := Id.run do
  if st.fault.isSome then return (st, [])
  let raw := p.raw
  let line := raw.dropWhile isWhite
  let (s, skip, clean) := skipLine cfg st p line
  if skip then return (emitLine s raw.toString, rest)
  let sc := match p.chars with
    | none => scan line.toString
    | some chars => scanChars chars
  let (s, head, tail) := match sc.cut with
    | some atPos =>
      let suffix : Pending := {raw := line.drop atPos, chars := some sc.remaining, cleanVerb := clean}
      (atLine cfg s "TRACE" (fun _ => "Placing environment on new line. " ++ line.toString),
       (line.take atPos).toString, suffix :: rest)
    | none => (s, line.toString, rest)
  let rawHead := if sc.cut.isSome then head.toSlice else raw
  let (actual, visual) := indentation cfg.o s.indent sc head
  let s := atLine cfg s "TRACE" fun _ => s!"Indent: actual = {actual}, visual = {visual}: " ++ head
  let s := if actual < 0 || visual < 0 then
    atLine cfg s "WARN" (fun _ => "Indent is negative. " ++ head) else s
  if (visual.toNat * cfg.o.tabsize) % 256 >= 128 then
    return ({s with fault := some ⟨"src/format.rs:105:26", "Visual indent is non-negative.: TryFromIntError(())"⟩}, [])
  if allowWrap && cfg.o.wrap then
    let wr := cfg.wrapStep cfg.o visual.toNat head
    if let some fault := wr.fault then return ({s with fault := some fault}, [])
    let s := if wr.tried then atLine cfg s "TRACE" (fun _ => "Wrapping long line. " ++ head) else s
    let s := if wr.warn then atLine cfg s "WARN" (fun _ => "Line cannot be wrapped. " ++ head) else s
    if let some (a,b) := wr.pieces then
      if ltrim a != head && ltrim b != head then return ({s with verb := st.verb, ignored := st.ignored}, fresh a :: fresh b :: tail)
    return (commit cfg s actual visual head rawHead, tail)
  return (commit cfg s actual visual head rawHead, tail)

/-- Without wrapping, processing one fragment leaves at most a strictly
    shorter command suffix. This pass drains pending text if an arbitrary
    user-supplied wrap callback fails to make progress. -/
private def drain (cfg : Config) (st : State) (p : Pending) : State :=
  go (p.raw.utf8ByteSize+1) st [p]
where
  go : Nat → State → List Pending → State
    | _, s, [] => s
    | 0, s, pending => pending.foldl (fun acc q => emitLine acc q.raw.toString) s
    | n+1, s, r :: rs =>
      let (s',rs') := next cfg false s r rs
      go n s' rs'

/-- The worklist and budget are local to one physical line: no recursion
    bound on the number of file lines. Normal cuts consume original characters;
    allow several steps per input byte for comment prefixes and retries. -/
private def runLine (cfg : Config) (st : State) (raw : String) : State :=
  let s := {st with srcNum := st.srcNum + 1}
  let parts := if raw.utf8ByteSize >= 512 && !st.ignored && st.verb == 0 && st.indent >= 0 && st.fault.isNone
    then cfg.prose cfg.o st.indent.toNat raw else none
  match parts with
  | some cuts => cuts.foldl (fun acc part => commit cfg acc st.indent st.indent part.toString part) s
  | none => go (8 + 4 * raw.utf8ByteSize) s [fresh raw]
where
  go : Nat → State → List Pending → State
    | _, s, [] => s
    | 0, s, pending => pending.foldl (drain cfg) s
    | n+1, s, r :: rs =>
      let (s',rs') := next cfg true s r rs
      go n s' rs'

private def finishText : List String → String
  | [] => "\n"
  | line :: rest =>
    let last := rtrim line
    if last.isEmpty then finishText rest
    else "\n".intercalate (last :: rest).reverse ++ "\n"

/-- Pure layout stage. Outer read/write and start/complete diagnostics belong
    to the caller. -/
def formatWith (wrapStep : WrapFn) (prose : ProseCuts) (o : Opts) (path input : String) : Reply := Id.run do
  let verbBegin := o.verbatims.map (fun name => "\\begin{" ++ name ++ "}")
  let verbEnd := o.verbatims.map (fun name => "\\end{" ++ name ++ "}")
  let cfg : Config := {o, path, wrapStep, prose, verbBegin, verbEnd}
  let s := foldLines o input (runLine cfg) {}
  if let some f := s.fault then return {fault := some f, code := 101}
  let s := if s.indent != 0 then addLog cfg s "WARN" (fun _ =>
    s!"Indent does not return to zero. Last non-indented line is line {s.lastZero} ") else s
  let s := match s.firstNeg with
    | some n => addLog cfg s "WARN" (fun _ => s!"Negative indents. First negatively indented line is line {n} ")
    | none => s
  return { out := finishText s.linesRev, err := String.join s.logsRev.reverse }

def format (wrapStep : WrapFn) := formatWith wrapStep (fun _ _ _ => none)

end Tex.Layout
