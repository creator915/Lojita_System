import Chrom.Types
import Chrom.Registry
import Chrom.Themes
import Chrom.Export
import Chrom.Profile
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace Chrom.Driver
open Chrom.Types LojitaCtx.Posix LojitaCtx.Io

abbrev Output := UInt32 × String × String

def ioCap : .fdIoCap ∈ CoreCaps := .head _
def fsCap : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def clockCap : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def ttyCap : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def envCap : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def bytes (s : String) : Bytes := s.toUTF8.data.toList

def runeSize (b : UInt8) : Nat :=
  if b < 128 then 1 else if 194 ≤ b && b < 224 then 2 else
  if 224 ≤ b && b < 240 then 3 else if 240 ≤ b && b ≤ 244 then 4 else 0

def laxUtf8 : Nat → Bytes → String → String
  | k+1, x::xs, acc =>
    let n := runeSize x
    let ch := String.fromUTF8? ((x :: xs.take (n-1)).toByteArray)
    match ch with
    | some c => laxUtf8 k (xs.drop (n-1)) (acc ++ c)
    | none => laxUtf8 k xs (acc.push '�')
  | _, _, acc => acc

def utf8 (s : Bytes) : String := (String.fromUTF8? s.toByteArray).getD (laxUtf8 s.length s "")

def goQuote (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    out := out ++ match c with
      | '"' => "\\\"" | '\\' => "\\\\" | '\n' => "\\n" | '\r' => "\\r" | '\t' => "\\t"
      | _ => match c.toNat with
        | 7 => "\\a" | 8 => "\\b" | 11 => "\\v" | 12 => "\\f"
        | n => if n < 32 || n == 127 then
                  "\\x" ++ String.ofList [(n/16).digitChar, (n%16).digitChar]
               else String.singleton c
  return out ++ "\""

def codeErr (s : String) (c : UInt32 := 1) : Output :=
  (c, "", "executable: error: " ++ s.replace "\n" "\n                   " ++ "\n")

def errText : Errno → String
  | .ENOENT => "no such file or directory" | .EACCES => "permission denied"
  | .ENOTDIR => "not a directory" | .EISDIR => "is a directory"
  | .ELOOP => "too many levels of symbolic links" | .ENAMETOOLONG => "file name too long"
  | .EPERM => "operation not permitted" | _ => "input/output error"

def absPath (cwd home path : String) := Id.run do
  if path == "-" then return "-"
  let p := if path.startsWith "~/" || path == "~" then home ++ (path.drop 1).toString else path
  if p.startsWith "/" then return p
  let p := cwd ++ "/" ++ p
  let v := (p.splitOn "/").foldl (fun stack part =>
    if part.isEmpty || part == "." then stack else if part == ".." then stack.drop 1 else part :: stack) []
  return "/" ++ String.intercalate "/" v.reverse

def statFiles : List (String × String) → FreeSys CoreCaps (Option Output)
  | [] => pure none
  | (k,p)::ps => do
    let dir := k == "xml"
    let label := if dir then "--xml: " else "[<files> ...]: "
    if p == "-" && !dir then statFiles ps else
    let r ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes p) true))).toSys fsCap
    match r with
    | .ok a =>
      if a.kind == .directory && !dir then
        return some (codeErr (label ++ goQuote p ++ " exists but is a directory") 80)
      else if a.kind != .directory && dir then
        return some (codeErr (label ++ goQuote p ++ " exists but is not a directory") 80)
      else statFiles ps
    | .err e => return some (codeErr (label ++ "stat " ++ p ++ ": " ++ errText e) 80)
    | _ => return some (codeErr (label ++ "stat " ++ p ++ ": resource temporarily unavailable") 80)

structure Hooks where
  parse : List String → List (String × String) × Except Output Opts
  help : Int → String
  customStyle : String → Except String String
  configure : Opts → Except String Opts
  stylesheet : String → Opts → String
  process : Opts → String → Option String → Option String → String → Output

structure Job where
  o : Opts
  css : String
  lx : Option String := none
  remaining : List (Option String)
  out : String := ""
  err : String := ""

inductive ReadWhat where
  | style (o : Opts)
  | custom (job : Job)
  | item (job : Job) (name : String)

abbrev FileProgress := Option (Fd × ReadProgress)

inductive State where
  | start
  | file (what : ReadWhat) (path : String) (stepState : FileProgress := none)
  | stdin (job : Job) (stepState : ReadProgress)
  | items (job : Job)
  | flush (job : Job) (p : WriteProgress)
  | exports (dir : String) (left : List Chrom.Registry.Info)
  | exportFile (dir path : String) (data : Bytes) (left : List Chrom.Registry.Info) (st : Option (Fd × WriteProgress) := none)
  | profileEnd (o : Opts) (output : Output)
  | profileWrite (output : Output) (path : String) (data : Bytes) (st : Option (Fd × WriteProgress) := none)
  | result (output : Output)
  | write (code : UInt32) (follow : Bytes) (p : WriteProgress)
  | stop (code : UInt32)

def success (o : Opts) (out : Output) := if (o.get "profile" "").isEmpty then State.result out else State.profileEnd o out

def afterStyle (h : Hooks) (o : Opts) (sheet : String) : State :=
  match h.configure o with
  | .error msg => .result (codeErr msg)
  | .ok o =>
    if o.has "html-styles" then success o (0, h.stylesheet sheet o, "") else
    let job : Job := { o, css := sheet, remaining := if o.files.isEmpty then [none] else o.files.map some }
    if o.lexer != "autodetect" && (Chrom.Registry.named o.lexer).isNone then .file (.custom job) o.lexer
    else .items job

def initialStep (h : Hooks) : FreeSys CoreCaps State := do
  let a ← FreeSys.call (PolyOp.getAttr .args).toSys envCap
  let c ← FreeSys.call (PolyOp.getAttr .cwd).toSys fsCap
  let env : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys envCap
  let home := match env with
    | .ok xs => ((xs.find? (fun (k,_) => k == bytes "HOME")).map (fun (_,v) => utf8 v)).getD "/root"
    | _ => "/root"
  let cwd := match c with | .ok b => utf8 b | _ => "/work"
  let args := match a with | .ok xs => xs.map utf8 | _ => []
  let (fs,r) := h.parse args
  if let some error ← statFiles (fs.map fun (k,p) => (k,absPath cwd home p)) then return .result error
  match r with
  | .error out => return .result out
  | .ok o =>
    if o.has "help" then
      let columns : Option Int := match env with
        | .ok xs => ((xs.find? (fun (k,_) => k == bytes "COLUMNS")).map (fun (_,v) => utf8 v)).bind fun n =>
          (if n.startsWith "+" then (n.drop 1).toString else n).toInt?
        | _ => none
      let size ← FreeSys.call (PolyOp.getAttr (.ttyWinsize 1)).toSys ttyCap
      let w := match size with | .ok sz => Int.ofNat sz.cols | _ => 80
      return .result (0,h.help (columns.getD w),"")
    if o.has "version" then return .result (0,"?-?-?\n","")
    let dest := o.get "xml" ""
    if dest != "" then return .exports (absPath cwd home dest) Chrom.Registry.infos
    if o.has "list" then return .result (0,Chrom.Registry.listing,"")
    let profile := o.get "profile" ""
    if profile != "" then
      match ← FreeSys.call (PolyOp.acquire (.openFile none (bytes profile) {access:=.writeOnly,trunc:=true,create:=true} 0o666)).toSys fsCap with
      | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys ioCap
                  pure ()
      | .err e => return .result (codeErr ("open " ++ profile ++ ": " ++ errText e))
      | _ => return .result (codeErr ("open " ++ profile ++ ": resource temporarily unavailable"))
    let progName ← FreeSys.call (PolyOp.getAttr .argv0).toSys envCap
    let less := match progName with | .ok b => Chrom.Registry.baseName (utf8 b) == ".lessfilter" | _ => false
    let started : Nat ← if profile.isEmpty then pure 0 else do
      match ← FreeSys.call (PolyOp.getAttr (.clock true)).toSys clockCap with
      | .ok n => pure n
      | _ => pure 0
    let o := {o with
      files := o.files.map (absPath cwd home)
      flags := if less then "fail"::o.flags else o.flags
      values := ("startedNanos",toString started) :: o.values}
    if let some sheet := Chrom.Themes.css? o.style.toLower then return afterStyle h o sheet
    return .file (.style o) o.style

def readDone (h : Hooks) (job : Job) (name : Option String) (s : String) : State :=
  let (code,stdout,stderr) := h.process job.o job.css job.lx name ((s.replace "\r\n" "\n").replace "\r" "\n")
  if code == 0 then
    if job.o.has "unbuffered" || job.o.has "check" then
      .flush {job with err := job.err ++ stderr} (.ready {fd:=1,remaining:=bytes stdout})
    else .items {job with out := job.out ++ stdout, err := job.err ++ stderr}
  else
    let before := if job.o.has "unbuffered" || job.o.has "check" || job.out.utf8ByteSize > 4096 then job.out else ""
    .result (code, before ++ stdout, job.err ++ stderr)

def readError (path : String) (e : Errno) := codeErr ((if e == .EISDIR then "read " else "open ") ++ path ++ ": " ++ errText e)

def handleFile (h : Hooks) (what : ReadWhat) (path : String) (r : Ret Bytes) : State :=
  match what with
  | .style o => match r with
    | .ok b =>
      let raw := utf8 b
      match h.customStyle raw with
      | .ok sheet => afterStyle h {o with styleXML := raw} sheet
      | .error msg => .result (codeErr msg)
    | .err e => .result (readError path e)
    | _ => .result (readError path .EAGAIN)
  | .custom job => match r with
    | .ok b => .items {job with lx := some (utf8 b)}
    | .err .EISDIR => .result (readError ("./" ++ path) .EISDIR)
    | _ => .items job
  | .item job name => match r with
    | .ok b => readDone h job (some name) (utf8 b)
    | .err e => .result (readError path e)
    | _ => .result (readError path .EAGAIN)

def step (h : Hooks) : State → FreeSys CoreCaps (Sum State UInt32)
  | .start => do return .inl (← initialStep h)
  | .items job =>
    match job.remaining with
    | [] => pure (.inl (success job.o (0,job.out,job.err)))
    | n::tl =>
      let j := {job with remaining := tl}
      pure <| .inl <| match n with
        | none => .stdin j (.ready {fd:=0,chunkSize:=65536})
        | some f => .file (.item j f) f
  | .stdin j s => do
    match ← (readAll ioCap {fd:=0,chunkSize:=65536}).step s with
    | .inl t => return .inl (.stdin j t)
    | .inr (.ok b,_) => return .inl (readDone h j none (utf8 b))
    | _ => return .inl (.result (codeErr "read /dev/stdin: input/output error"))
  | .file what path fp => do
    match ← (FsLib.readFileAll ioCap fsCap (bytes path)).step fp with
    | .inl t => return .inl (.file what path t)
    | .inr r => return .inl (handleFile h what path r)
  | .flush j p =>
    match writeStep ioCap p with
    | .done _ => pure (.inl (.items j))
    | .ask op cap k => .step op cap fun r => pure (.inl (.flush j (k r)))
  | .exports dir left => match left with
    | [] => pure (.inl (.result (0,"",Chrom.Export.warnings)))
    | i::tl => if Chrom.Export.skip i.name then pure (.inl (.exports dir tl))
               else pure (.inl (.exportFile dir (dir ++ "/" ++ Chrom.Export.fileName i.name) (bytes (Chrom.Export.serialize i)) tl))
  | .exportFile dir path data left st => do
    match ← (FsLib.writeFileTrunc ioCap fsCap (bytes path) data 0o600).step st with
    | .inl t => return .inl (.exportFile dir path data left t)
    | .inr (.ok _) => return .inl (.exports dir left)
    | .inr (.err e) => return .inl (.result (codeErr ("open " ++ path ++ ": " ++ errText e)))
    | _ => return .inl (.result (codeErr ("write " ++ path ++ ": input/output error")))
  | .profileEnd o output => do
    let started := (o.get "startedNanos" "0").toNat?.getD 0
    let stopped ← FreeSys.call (PolyOp.getAttr (.clock true)).toSys clockCap
    let n := match stopped with | .ok t => t | _ => started
    return .inl (.profileWrite output (o.get "profile" "") (Chrom.Profile.encode started n))
  | .profileWrite output path data st => do
    match ← (FsLib.writeFileTrunc ioCap fsCap (bytes path) data 0o666).step st with
    | .inl st' => return .inl (.profileWrite output path data st')
    | .inr _ => return .inl (.result output)
  | .result (c,s,e) =>
    if s.isEmpty then
      if e.isEmpty then pure (.inr c) else pure (.inl (.write c [] (.ready {fd:=2,remaining := bytes e})))
    else pure (.inl (.write c (bytes e) (.ready {fd:=1,remaining := bytes s})))
  | .write c after p =>
    match writeStep ioCap p with
    | .done _ => if after.isEmpty then pure (.inr c)
                 else pure (.inl (.write c [] (.ready {fd:=2,remaining:=after})))
    | .ask op cap k => .step op cap (fun r => pure (.inl (.write c after (k r))))
  | .stop c => pure (.inr c)

def run (h : Hooks) : PosixMachine CoreCaps State UInt32 := ⟨.start, step h⟩

end Chrom.Driver
