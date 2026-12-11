import Rg.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Rg.Pipe

open Rg.Types LojitaCtx.Posix

private def summaries : List String :=
  ["json", "stats", "count", "count-matches", "files-with-matches", "files-without-match"]

private def autoBOM (o : Opts) : Bool :=
  match o.pick ["encoding", "no-encoding"] with
  | none => true
  | some (k, v) => k == "encoding" && v == "auto"

/-- For a single stdin root. An omitted filename choice on that root means no path.
    Global reports, context stitching, transcoders and preprocessors belong to the
    full-file path, not a collection of invocations of the record renderer. -/
def eligible (o : Opts) : Bool := Id.run do
  let quiet := o.on "quiet"
  let limited := (o.num? "max-count").isSome
  let lineBuf := o.last ["line-buffered", "block-buffered", "no-line-buffered", "no-block-buffered"]
                   == "line-buffered"
  let terminal := o.on "stdout-tty" && o.last ["line-buffered","block-buffered","no-line-buffered","no-block-buffered"] != "block-buffered"
  if !(quiet || limited || lineBuf || terminal) then return false
  if o.on "multiline" || o.on "stop-on-nonmatch" || o.on "search-zip" ||
      (o.last ["pre", "no-pre"] == "pre" && o.get "pre" != "") then return false
  if let some ("encoding", enc) := o.pick ["encoding", "no-encoding"] then
    if enc != "auto" && enc != "none" then return false
  if o.on "files" || o.on "type-list" then return false
  if quiet then return true
  if summaries.any (fun k => o.on k) || o.on "passthru" then return false
  if ["context", "before-context", "after-context"].any (fun k => o.num k != 0) then
    return false
  let path := o.last ["with-filename", "no-filename"] == "with-filename" || o.on "vimgrep"
  let heading := o.on "heading" (o.on "pretty" || o.on "stdout-tty")
  return !(heading && path)

abbrev Renderer := Opts → Finder → String → Bool → Bool → Bytes → FileResult

/-- Frames on the original wire. The renderer owns decoding. A recognized BOM
    can be reattached to a later record, but is counted as input only once. -/
inductive Wire where
  | raw | utf8 | le | be

private def Wire.tag : Wire → Bytes
  | .raw => []
  | .utf8 => [0xEF, 0xBB, 0xBF]
  | .le => [0xFF, 0xFE]
  | .be => [0xFE, 0xFF]

private def Wire.wide : Wire → Bool
  | .le | .be => true
  | _ => false

-- none means a *proper* BOM prefix, not "get a full block first".
private def sniff : Bytes → Option (Wire × Bytes)
  | [0xFF] | [0xFE] | [0xEF] | [0xEF, 0xBB] => none
  | 0xFF :: 0xFE :: rest => some (.le, rest)
  | 0xFE :: 0xFF :: rest => some (.be, rest)
  | 0xEF :: 0xBB :: 0xBF :: rest => some (.utf8, rest)
  | bs => some (.raw, bs)

structure Position where
  lines : Nat := 0
  offset : Nat := 0
  selected : Nat := 0
  marker : Option Nat := none

structure Carry where
  rev : Bytes := []
  half : Bool := false  -- one octet into a UTF-16 code unit

private def Carry.push (c : Carry) (w : Wire) (x : UInt8) : Carry :=
  ⟨x :: c.rev, w.wide && !c.half⟩

private def endsUnit (w : Wire) (delim : UInt8) (c : Carry) (x : UInt8) : Bool :=
  match w with
  | .le => c.half && c.rev.head? == some delim && x == 0
  | .be => c.half && c.rev.head? == some 0 && x == delim
  | _ => x == delim

-- Left: need another read. Right: one complete record *including* its
-- delimiter and the still-uninspected suffix of this read.
private def cut (w : Wire) (delim : UInt8) (c : Carry) : Bytes → Carry ⊕ (Bytes × Bytes)
  | [] => .inl c
  | x :: xs =>
    let c' := c.push w x
    if endsUnit w delim c x then .inr (c'.rev.reverse, xs)
    else cut w delim c' xs

private def wideZero : Bytes → Bool
  | 0 :: 0 :: _ => true
  | _ :: _ :: rest => wideZero rest
  | _ => false

private def hasNul (w : Wire) (c : Carry) (bs : Bytes) : Bool :=
  if w.wide then wideZero (if c.half then c.rev.head?.toList ++ bs else bs)
  else bs.contains 0

inductive Input where
  | sniffing (pre : Bytes)
  | records (w : Wire) (p : Position) (c : Carry)

inductive State where
  | read (input : Input)
  | scan (w : Wire) (p : Position) (c : Carry) (bs : Bytes)
  | send (bytes : Bytes) (next : State)
  | wait (fd events : Nat) (next : State)
  | done (code : UInt32)

private structure Config where
  opts : Opts
  render : Opts → Bytes → FileResult
  report : Nat → Bytes
  wireLength : Opts → Bytes → Nat
  quiet : Bool
  limit : Option Nat
  delim : UInt8
  checkBinary : Bool

private def codeFor (n : Nat) : UInt32 := if n == 0 then 1 else 0

private def atLimit (cfg : Config) (n : Nat) : Bool :=
  cfg.limit.any (fun m => m ≤ n)

private def sendBefore (bs : Bytes) (next : State) : State :=
  if bs.isEmpty then next else .send bs next

private def applyRenderer (cfg : Config) (w : Wire) (p : Position) (raw : Bytes) : FileResult := Id.run do
  let mut o := cfg.opts
  -- Neither a BOM-like substring at column zero of line 2, nor a short
  -- prefix at EOF, is a new file signature.
  if let .raw := w then o := o.put "encoding" "none"
  if p.lines != 0 then o := o.put "line-base" (toString p.lines)
  if p.offset != 0 then o := o.put "offset-base" (toString p.offset)
  if p.selected != 0 then
    if let some m := cfg.limit then o := o.put "max-count" (toString (m - p.selected))
  return cfg.render o (w.tag ++ raw)

private def record (cfg : Config) (w : Wire) (p : Position) (raw : Bytes)
    (rest : Option Bytes) : State := Id.run do
  let r := applyRenderer cfg w p raw
  if let some pos := p.marker then
    if r.selected then return sendBefore (if cfg.quiet then [] else cfg.report pos) (.done 0)
  let n := if r.selected then p.selected + 1 else p.selected
  let bytes := p.offset + (if w.wide then cfg.wireLength cfg.opts (w.tag ++ raw) else raw.length)
  let next := match rest with
    | none => State.done (codeFor n)
    | some tail =>
      if (cfg.quiet && r.selected) || atLimit cfg n then .done (codeFor n)
      else .scan w ⟨p.lines + 1, bytes, n, p.marker⟩ {} tail
  return sendBefore (if cfg.quiet || p.marker.isSome then [] else r.out) next

-- Detect the marker before rendering any records from this read. Keep its
-- absolute decoded byte offset until a match settles the binary report.
private def convertWide (le : Bool) : Bytes → Bytes → Bytes
  | 0 :: 0 :: xs, acc => convertWide le xs ((if le then (0 : UInt8) else 10) :: (if le then 10 else 0) :: acc)
  | x :: y :: xs, acc => convertWide le xs (y :: x :: acc)
  | xs, acc => acc.reverse ++ xs

private def beforeWide : Bytes → Bytes → Bytes
  | 0 :: 0 :: _, acc => acc.reverse
  | x :: y :: xs, acc => beforeWide xs (y :: x :: acc)
  | xs, acc => acc.reverse ++ xs

private def accept (cfg : Config) (w : Wire) (p : Position) (c : Carry) (bs : Bytes) : State := Id.run do
  if !cfg.checkBinary || !(p.marker.isSome || hasNul w c bs) then return .scan w p c bs
  if w.wide then
    let all := c.rev.reverse ++ bs
    let off := p.marker.getD (p.offset + cfg.wireLength cfg.opts (w.tag ++ beforeWide all []))
    if p.selected > 0 then return sendBefore (if cfg.quiet then [] else cfg.report off) (.done 0)
    let le := match w with | .le => true | _ => false
    return .scan w {p with marker := some off} {} (convertWide le all [])
  let off := p.marker.getD (p.offset + c.rev.length + bs.idxOf 0)
  if p.selected > 0 then return sendBefore (if cfg.quiet then [] else cfg.report off) (.done 0)
  return .scan w {p with marker := some off} c (bs.map (fun x => if x == 0 then 10 else x))

private def received (cfg : Config) (i : Input) (bs : Bytes) : State :=
  match i with
  | .sniffing pre =>
    let all := pre ++ bs
    match sniff all with
    | none => .read (.sniffing all)
    | some (w, data) => accept cfg w {} {} data
  | .records w p c => accept cfg w p c bs

private def eofAt (cfg : Config) : Input → State
  | .sniffing [] => .done 1
  | .sniffing pre => record cfg .raw {} pre none
  | .records w p c =>
    if c.rev.isEmpty then .done (codeFor p.selected)
    else record cfg w p c.rev.reverse none

private def step (cfg : Config) (s : State) : FreeSys CoreCaps (State ⊕ UInt32) := do
  match s with
  | .done code => return .inr code
  | .scan w p c bs =>
    match cut w cfg.delim c bs with
    | .inl pending => return .inl (.read (.records w p pending))
    | .inr (raw, rest) => return .inl (record cfg w p raw (some rest))
  | .read i =>
    let amount := match i with
      | .sniffing pre => 3-pre.length
      | .records _ p c => if p.lines == 0 && c.rev.isEmpty then 3 else 65536
    let r ← FreeSys.call (PolyOp.observe (.stream 0 (max 1 amount) none)).toSys hIo
    match r with
    | .ok data =>
      return .inl (if data.size == 0 then eofAt cfg i else received cfg i data.data.toList)
    | .wouldBlock _ => return .inl (.wait 0 1 s)
    | .err .EINTR => return .inl s
    | .err _ => return .inr 2
  | .send bs next =>
    let packet := (bs.take 8192).toByteArray
    let r : Ret Nat ← FreeSys.call (PolyOp.mutate (.stream 1 packet none)).toSys hIo
    match r with
    | .ok n =>
      if n == 0 || n > packet.size then return .inr 2
      return .inl (sendBefore (bs.drop n) next)
    | .wouldBlock _ => return .inl (.wait 1 4 s)
    | .err .EINTR => return .inl s
    | .err .EPIPE => return .inr 0
    | .err _ => return .inr 2
  | .wait fd events next =>
    let r ← FreeSys.call (PolyOp.await (.poll [{ fd, events }] none false)).toSys hIo
    match r with
    | .ok masks => return .inl (if masks.any (· != 0) then next else s)
    | .err .EINTR | .wouldBlock _ => return .inl s
    | .err _ => return .inr 2

/-- Incremental stdin search. Callback order is path, showPath, direct, data.
    Do not call for multiple inputs or modes rejected by eligible. -/
def run (o : Opts) (finder : Finder) (showPath : Bool) (render : Renderer) (wireLength : Opts → Bytes → Nat) (report : Nat → Bytes) :
    PosixMachine CoreCaps State UInt32 :=
  let quiet := o.on "quiet"
  let recOpts := if quiet then { o with opts := o.opts.filter (fun kv => !summaries.contains kv.1) } else o
  let nul := o.on "null-data"
  let cfg : Config := {
    opts := recOpts, wireLength, report, quiet, limit := o.num? "max-count", delim := if nul then 0 else 10
    checkBinary := !nul && !o.on "text"
    render := fun opts data => render opts finder "<stdin>" showPath true data }
  let start := if cfg.limit == some 0 then State.done 1
    else if autoBOM o then .read (.sniffing [])
    else .read (.records .raw {} {})
  ⟨start, step cfg⟩

end Rg.Pipe
