import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import Std.Data.HashSet.Basic
import Xsv.Types
import Xsv.Sampler
import Xsv.Stats
import Xsv.Transform
import LojitaCtx.Posix.ExtTypes
import Xsv.Files
import Xsv.Csv
namespace Xsv.Runtime
open LojitaCtx.Posix Xsv.Types Xsv.Files

abbrev Route := List String → Except Output Args
abbrev Run := Args → List Data → Output

def inputs (a : Args) : List String :=
  let ps := match a.cmd with
    | "join" => [a.pos[1]?.getD "-", a.pos[3]?.getD "-"]
    | "headers" => a.pos
    | "cat" | "split" | "select" | "sample" | "search" => a.pos.drop 1
    | "partition" => a.pos.drop 2
    | _ => a.pos
  if ps.isEmpty then ["-"] else ps

def early (a : Args) := ["cat","stats","frequency","sample"].contains a.cmd
def opened (a : Args) := ["fmt","input","select","search","slice","fixlengths"].contains a.cmd
def target (a : Args) : Option String :=
  if a.cmd == "index" || !a.has "output" || a.val "output" == "-" then none else some (a.val "output")

def truncateTarget (a : Args) : F String := do
  let some p := target a | return ""
  let r ← openW p
  match r with
  | .ok fd => close fd; return ""
  | _ => return re r

def prepare (a : Args) : F String := do
  if ["headers","cat"].contains a.cmd && ((inputs a).filter (· == "-")).length > 1 then
    return "At most one <stdin> input is allowed."
  if a.cmd == "fixlengths" then
    if a.has "length" && a.num "length" == 0 then return "Length must be greater than 0."
    if !a.has "length" && inputs a == ["-"] then return "<stdin> cannot be used in this command. Please specify a file path."
  if ["split","partition"].contains a.cmd then
    if ((a.val "filename" "{}.csv").splitOn "{}").length != 2 then return "The --filename argument must contain one '{}'."
    if a.cmd == "split" && a.num "size" 500 == 0 then return "--size must be greater than 0."
    let i := if a.cmd == "split" then 0 else 1
    let r ← mkdirs (a.pos[i]?.getD "")
    if !(r matches .ok _) then return re r
  if early a then truncateTarget a else return ""

def toggleHeaders (a : Args) : F Args := do
  let env : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let .ok vars := env | return a
  if vars.lookup (b "XSV_TOGGLE_HEADERS") != some (b "1") then return a
  let keys := ("toggle-on","") :: (if a.noHead then [("original-no-headers","")] else [])
  let rest := a.opts.filter (·.1 != "no-headers")
  let hs := if a.noHead then rest else ("no-headers","") :: rest
  return {a with opts := keys ++ hs}

def withSeed (a : Args) : F Args := do
  if a.cmd != "frequency" && (a.cmd != "sample" || a.has "seed") then return a
  let rnd : Ret ByteArray ← FreeSys.call (PolyOp.observe (.entropy 8)).toSys hClock
  let seed := match rnd with | .ok bs => be bs.data.toList | _ => 1
  return {a with opts := ((if a.cmd == "frequency" then "frequency-salt" else "seed"), toString seed)::a.opts}

def redirect (a : Args) (o : Output) : Output :=
  match target a with
  | none => o
  | some p =>
    let data := if Csv.tabFile p && !(["fmt","table"].contains a.cmd) then
      let s := Csv.scan {flexible := true} o.out {}
      csv s.rowsRev.reverse {delim := 9}
    else o.out
    {o with out := [], files := (p,data) :: o.files}

def inputErr (run : Run) (a : Args) (past : List Data) (err : String) : Output :=
  if a.cmd == "cat" && a.pos.head? == some "rows" && !past.isEmpty then
    let o := run a past.reverse
    redirect a (if o.code != 0 then o else fail err o.out)
  else fail err

def wantsIdx (a : Args) := ["count","slice","stats","frequency","sample","split"].contains a.cmd

def limit (a : Args) (indexed : Bool) : Option Nat :=
  if a.cmd == "headers" then some 1
  else if a.cmd == "slice" && !indexed then
    let nh := if a.noHead then 0 else 1
    if a.has "index" then some (nh+a.num "index"+1)
    else if a.has "end" then some (nh+a.num "end")
    else if a.has "len" then some (if a.num "len" == 0 then nh else nh+a.num "start"+a.num "len")
    else none
  else none

def atLimit (mx : Option Nat) (s : Csv.Scan) :=
  match mx with | none => false | some n => s.count >= n

def feed (cfg : Csv.Reader) (mx : Option Nat) : Bytes → Csv.Scan → Csv.Scan
  | [], s => s
  | x :: xs, s =>
    let t := Csv.atom cfg s x
    if t.error.isEmpty && !atLimit mx t then feed cfg mx xs t else t

inductive SourceMode where
  | ordinary
  | sliceHeader (total : Nat)
  | sliceBody (pre : Rows)
  | transform (dst : Fd) (cursor : Option Transform.Cursor)
  | analyse (chunk : Nat) (state : Stats.Session)
  | reservoir (store : Sampler.Store)
  | sampleHeader (n k : Nat)
  | sampleOne (n k : Nat) (rev : Rows) (seen : Std.HashSet Nat)

structure ReaderCtx where
  sel : Selector
  mode : SourceMode := .ordinary
  a : Args
  cfg : Csv.Reader
  mx : Option Nat
  idx : Bool
  path : String
  fd : Fd
  nextPaths : List String
  pastRev : List Data

inductive State where
  | boot
  | next (a : Args) (paths : List String) (pastRev : List Data)
  | read (ctx : ReaderCtx) (s : Csv.Scan) (bom : Bytes)
  | flush (ctx : ReaderCtx) (dst : Fd) (bs : ByteArray) (off : Nat) (next : Sum Csv.Scan Output)
  | pick (ctx : ReaderCtx) (width n k : Nat) (rev : Rows) (seen : Std.HashSet Nat)

def sliceFinish (r : ReaderCtx) (pre : Rows) (msg : String) : F (Sum State Output) := do
  close r.fd
  return .inr (redirect r.a (finish (csv pre) msg))

def seekSlice (r : ReaderCtx) (s : Csv.Scan) (total : Nat) : F (Sum State Output) := do
  let nh := if r.a.noHead then 0 else 1
  let pre := if r.a.noHead then [] else s.rowsRev.reverse
  let n := total - nh
  match Transform.bounds r.a with
  | .error msg => return ← sliceFinish r pre msg
  | .ok (k,len) =>
    if len == some 0 then return ← sliceFinish r pre ""
    if k >= n then return ← sliceFinish r pre s!"invalid record index {k} (there are {n} records)"
    let num := nh+k
    match ← indexOffset r.path num with
    | .error msg => return ← sliceFinish r pre msg
    | .ok off =>
      let pos : Ret Nat ← FreeSys.call (PolyOp.setAttr (.seek r.fd (Int.ofNat off) .set)).toSys (by exact hIo)
      if !(pos matches .ok _) then return ← sliceFinish r pre (re pos)
      let ctx := {r with mode := .sliceBody pre, mx := len.map (num + ·), cfg := {r.cfg with ignoreBefore := 0}}
      return .inl (.read ctx {byte := off, startByte := off, count := num, width := s.width} [])

def transduce (r : ReaderCtx) (fd : Fd) (c : Option Transform.Cursor) (s : Csv.Scan) (last : Bool) : State :=
  let (cursor, batch) := Transform.encode r.sel r.a c s.rowsRev.reverse last
  let r := {r with mode := .transform fd cursor}
  let next := if batch.code != 0 then .inr {batch with out := []}
    else if !s.error.isEmpty then .inr (fail s.error)
    else if last then .inr {}
    else .inl {s with rowsRev := [], startsRev := []}
  .flush r fd batch.out.toByteArray 0 next

def finishTransform (r : ReaderCtx) (dst : Fd) (v : Output) : F (Sum State Output) := do
  if r.path != "-" then close r.fd
  if dst != 1 then close dst
  return .inr v

def flush (r : ReaderCtx) (dst : Fd) (bs : ByteArray) (off : Nat) (next : Sum Csv.Scan Output) : F (Sum State Output) := do
  if off >= bs.size then
    match next with
    | .inl s => return .inl (.read r s [])
    | .inr v => return ← finishTransform r dst v
  let buf := bs.extract off (min bs.size (off+65536))
  let v : Ret Nat ← FreeSys.call (PolyOp.mutate (.stream dst buf none)).toSys hIo
  match v with
  | .err .EINTR => return .inl (.flush r dst bs off next)
  | .ok n => if n == 0 then return ← finishTransform r dst (fail (reason .EIO))
             else return .inl (.flush r dst bs (off+n) next)
  | .err .EPIPE => return ← finishTransform r dst {}
  | _ => return ← finishTransform r dst (fail (re v))

def completeRead (r : ReaderCtx) (s : Csv.Scan) : F (Sum State Output) := do
  match r.mode with
  | .transform dst c => return .inl (transduce r dst c s true)
  | .sliceHeader total => return ← seekSlice r s total
  | .sliceBody pre => return ← sliceFinish r (pre ++ s.rowsRev.reverse) s.error
  | .analyse n st =>
    if r.path != "-" then close r.fd
    let t := Stats.ingest r.sel r.a n st s.rowsRev.reverse
    return .inr (redirect r.a (Stats.result r.sel r.a t s.error))
  | .reservoir store =>
    if r.path != "-" then close r.fd
    return .inr (redirect r.a (Sampler.result (Sampler.consume r.a store s)))
  | .sampleHeader n k =>
    let rev := if r.a.noHead then [] else s.rowsRev
    return .inl (.pick r s.width n k rev {})
  | .sampleOne n k rev seen =>
    if !s.error.isEmpty then return ← sliceFinish r rev.reverse s.error
    return .inl (.pick r s.width n k (s.rowsRev ++ rev) seen)
  | .ordinary => pure ()
  if r.path != "-" then close r.fd
  if r.a.cmd == "count" then
    if !s.error.isEmpty then return .inr (fail s.error)
    let n := s.count - (if r.a.noHead then 0 else 1)
    return .inr {out := b (toString n ++ "\n")}
  let rows := s.rowsRev.reverse
  let dropFirst := r.a.has "toggle-on" &&
    (["fmt","input","table","fixlengths"].contains r.a.cmd || (r.a.cmd == "cat" && r.a.pos.head? == some "columns"))
  let d : Data := {path := r.path, rows := if dropFirst then rows.drop 1 else rows, offsets := s.startsRev.reverse, err := s.error, indexed := r.idx}
  return .inl (.next r.a r.nextPaths (d :: r.pastRev))

def pick (r : ReaderCtx) (width n k : Nat) (rev : Rows) (seen : Std.HashSet Nat) : F (Sum State Output) := do
  if seen.size >= k || n == 0 then return ← sliceFinish r rev.reverse ""
  let rnd : Ret ByteArray ← FreeSys.call (PolyOp.observe (.entropy 8)).toSys hClock
  let .ok bs := rnd | return ← sliceFinish r rev.reverse (re rnd)
  let v := be bs.data.toList
  let j := v % n
  if v >= 18446744073709551616 / n * n || seen.contains j then return .inl (.pick r width n k rev seen)
  let num := j + (if r.a.noHead then 0 else 1)
  match ← indexOffset r.path num with
  | .error msg => return ← sliceFinish r rev.reverse msg
  | .ok off =>
    let pos : Ret Nat ← FreeSys.call (PolyOp.setAttr (.seek r.fd (Int.ofNat off) .set)).toSys (by exact hIo)
    if !(pos matches .ok _) then return ← sliceFinish r rev.reverse (re pos)
    let ctx := {r with mode := .sampleOne n k rev (seen.insert j), mx := some (num+1)}
    return .inl (.read ctx {byte := off, startByte := off, count := num, width := width} [])

def readRound (r : ReaderCtx) (s : Csv.Scan) (bom : Bytes) : F (Sum State Output) := do
  if atLimit r.mx s || !s.error.isEmpty then return ← completeRead r s
  let amount := match r.mode with | .sampleOne .. => 4096 | _ => 65536
  let got : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream r.fd amount none)).toSys hIo
  match got with
  | .ok bs =>
    if bs.size == 0 then
      let s := feed r.cfg r.mx bom s
      return ← completeRead r (if s.error.isEmpty then Csv.scan r.cfg [] s else s)
    let xs := bom ++ bs.data.toList
    if s.byte == 0 && (xs == [239] || xs == [239,187]) then return .inl (.read r s xs)
    let s := if s.byte == 0 && xs.take 3 == [239,187,191] then
        feed r.cfg r.mx (xs.drop 3) {s with byte := 3}
      else feed r.cfg r.mx xs s
    if let .transform dst c := r.mode then
      return .inl (transduce r dst c s false)
    if let .analyse n st := r.mode then
      let t := Stats.ingest r.sel r.a n st s.rowsRev.reverse
      if let .failed msg := t then
        if r.path != "-" then close r.fd
        return .inr (redirect r.a (fail msg))
      return .inl (.read {r with mode := .analyse n t} {s with rowsRev := [], startsRev := []} [])
    if let .reservoir store := r.mode then
      let store := Sampler.consume r.a store s
      if !store.msg.isEmpty then
        if r.path != "-" then close r.fd
        return .inr (redirect r.a (Sampler.result store))
      return .inl (.read {r with mode := .reservoir store} {s with rowsRev := [], startsRev := [], linesRev := []} [])
    let s := if r.a.cmd == "count" then {s with rowsRev := [], startsRev := []}
             else if r.a.cmd == "index" then {s with rowsRev := []} else s
    return .inl (.read r s [])
  | .err .EINTR => return .inl (.read r s bom)
  | _ =>
    if r.path != "-" then close r.fd
    if let .transform dst _ := r.mode then
      if dst != 1 then close dst
    let o := fail (re got)
    if r.a.cmd == "index" then return .inr {o with files := [(r.a.val "output" (r.path ++ ".idx"),[])]}
    return .inr o

def cpuRange (s : String) : Nat :=
  match s.splitOn "-" with
  | [v] => if v.toNat?.isSome then 1 else 0
  | [lo,hi] => (hi.toNat?.getD 0 + 1) - lo.toNat?.getD 0
  | _ => 0

def availableCpus : F Nat := do
  let info : Ret SysInfo ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv
  let fallback := match info with | .ok s => max 1 s.cpuCount | _ => 1
  let .ok fd ← openR "/proc/self/status" | return fallback
  let r : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys hIo
  close fd
  let .ok bs := r | return fallback
  let doc := (String.fromUTF8? bs).getD ""
  let some l := (doc.splitOn "\n").find? (·.startsWith "Cpus_allowed_list:") | return fallback
  let v := ((l.drop "Cpus_allowed_list:".length).toString.trimAscii).toString
  let n := ((v.splitOn ",").map cpuRange).sum
  return if n == 0 then fallback else n

def nextFile (run : Run) (sel : Selector) (a : Args) (path : String) (rest : List String) (past : List Data) : F (Sum State Output) := do
  if ["join","index"].contains a.cmd && path == "-" then return .inr (fail "Cannot use <stdin> here")
  let fr ← if path == "-" then pure (.ok (0 : Fd)) else openR path
  let .ok fd := fr | return .inr (inputErr run a past
    (if ["join","index"].contains a.cmd then re fr else "failed to open " ++ path ++ ": " ++ re fr))
  let idx ← if wantsIdx a && path != "-" then indexCount path else pure (.ok none)
  let .ok idx := idx | do
    if path != "-" then close fd
    match idx with
    | .error msg => return .inr (fail msg)
    | _ => return .inr (fail "invalid index")
  if a.cmd == "count" then
    if let some n := idx then
      close fd
      return .inr {out := b (toString (n - (if a.noHead then 0 else 1)) ++ "\n")}
  let tx := Transform.active a idx.isSome
  if opened a && !tx then
    let err ← truncateTarget a
    if !err.isEmpty then
      if path != "-" then close fd
      return .inr (fail err)
  let sliceMode := a.cmd == "slice" && idx.isSome
  let ctx := { a, sel, cfg := Csv.settings a path, mx := if sliceMode then some 1 else limit a idx.isSome,
               idx := idx.isSome, mode := if sliceMode then .sliceHeader (idx.getD 0) else .ordinary,
               path, fd, nextPaths := rest, pastRev := past : ReaderCtx }
  if tx then
    let wr ← if let some p := target a then openW p else pure (.ok (1 : Fd))
    let .ok dst := wr | do
      if path != "-" then close fd
      return .inr (fail (re wr))
    return .inl (.read {ctx with mode := .transform dst none} {} [])
  if a.cmd == "stats" || a.cmd == "frequency" then
    let mut chunk := 0
    if let some total := idx then
      let j := a.num "jobs"
      let jobs ← if j == 0 then availableCpus else pure j
      let n := total - (if a.noHead then 0 else 1)
      chunk := n / jobs
    return .inl (.read {ctx with mode := .analyse chunk .initial} {} [])
  if a.cmd == "sample" then
    let k := (a.pos.headD "").toNat?.getD 0
    let n := idx.getD 0 - (if a.noHead then 0 else 1)
    if idx.isSome && k*10 <= n then return .inl (.read {ctx with mx := some 1, mode := .sampleHeader n k} {} [])
    let mx := if k == 0 then some (if a.noHead then 0 else 1) else none
    return .inl (.read {ctx with mx, cfg := {ctx.cfg with flexible := true}, mode := .reservoir (Sampler.start a)} {} [])
  return .inl (.read ctx {} [])

def step (route : Route) (run : Run) (sel : Selector) : State → F (Sum State Output)
  | .boot => do
    let .ok argv ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv | return .inr (fail "Unable to read arguments.")
    match route (argv.map txt) with
    | .error o => return .inr o
    | .ok a =>
      let a ← toggleHeaders a
      let pre ← prepare a
      if !pre.isEmpty then return .inr (fail pre)
      let a ← withSeed a
      return .inl (.next a (inputs a) [])
  | .next a [] rev =>
    let o := run a rev.reverse
    if o.code != 0 && ["sort","reverse"].contains a.cmd && o.out.isEmpty then pure (.inr o)
    else pure (.inr (redirect a o))
  | .next a (p::ps) rev => nextFile run sel a p ps rev
  | .read r s bom => readRound r s bom
  | .pick r w n k rev seen => pick r w n k rev seen
  | .flush r dst bs off next => flush r dst bs off next

def program (route : Route) (run : Run) (sel : Selector) :=
  (PosixMachine.mk State.boot (step route run sel)).bind deliver

end Xsv.Runtime
