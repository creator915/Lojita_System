import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Aln.Core
import Aln.Usage
import Aln.Fa
import Aln.Filter
import Aln.SamIO
import Aln.View
import Aln.Depth
import Aln.Edit
import Aln.Counts
import Aln.Export
import Aln.Bam
import Aln.Order
import Aln.Stats
import Aln.Deflate
import Aln.Inflate
import Aln.Formats
import Aln.Groups
import Aln.Table
import Aln.Index
import Aln.Mark
import Aln.Compare
import Aln.Checksum
import Aln.Extra
namespace Aln.Main
open LojitaCtx.Posix LojitaCtx.Io Aln.Core Aln.Usage

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))

def start : FreeSys CoreCaps (Ctx × Bool) := do
  let .ok raw ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
    | return (default,false)
  let wd ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
  let tty ← FreeSys.call (PolyOp.getAttr (.isatty 0)).toSys hTty
  let cwd := match wd with | .ok b => str b | _ => "/work"
  let as := raw.map str
  let cmd := as.headD ""
  let args := as.drop 1
  let c : Ctx := if cmd == "help" || cmd == "--help" then
                    {cmd := args.headD "global-help", args := [], cwd}
                  else {cmd, args, cwd}
  return (c, match tty with | .ok true => true | _ => false)

def iter {S A B : Type} (init : A) (step : A → PosixMachine CoreCaps S (A ⊕ B)) :
    PosixMachine CoreCaps (A × S) B where
  init := (init,(step init).init)
  step := fun (a,s) => ((step a).step s).bind fun
    | .inl t => .pure (.inl (a,t))
    | .inr (.inl b) => .pure (.inl (b,(step b).init))
    | .inr (.inr r) => .pure (.inr r)

def paths (c : Ctx) : Strs := Id.run do
  let mut ps : Strs := []
  for a in c.args do
    let p := if a.startsWith "--" then (a.splitOn "=").getLast?.getD ""
             else if a.startsWith "-" then drop a 2 else a
    let p := if p.startsWith "^" then drop p 1 else p
    if p != "" then
      ps := p :: ps
      if p.contains ":" then ps := ((p.splitOn ":").getLast?.getD "") :: ps
      if ["faidx","fqidx","dict","view","samples","calmd","mpileup"].contains c.cmd then ps := (p ++ ".fai") :: ps
      if p.endsWith ".bam" || p.endsWith ".cram" then
        ps := (p ++ ".bai") :: (p ++ ".crai") :: (p ++ ".csi") :: ((p.dropEnd 4).toString ++ ".bai") :: ps
  return ps.eraseDups

def readOne (p : String) : PosixMachine CoreCaps (Unit ⊕ (Ret StatObs × Option (Fd × ReadProgress))) (Ret Bytes) :=
  let file := FsLib.readFileAll hIo hFs (bytes p)
  let chk := PosixMachine.ofFree (FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes p) true))).toSys hFs)
  chk.bind fun info =>
    let ok : Bool := match info with | .ok st => st.kind == .regular | _ => false
    if ok then file else {file with init := none, step := fun _ => .pure (.inr (.err .ENOENT))}

def loadFiles (c : Ctx) (paths : Strs) :=
  iter (paths,c) fun (ps,ctx) =>
    (readOne (ps.headD "")).map fun res =>
      match ps with
      | [] => Sum.inr ctx
      | p :: tail =>
        let ctx' := match res with
          | .ok b => {ctx with files := (p,b) :: ctx.files}
          | _ => ctx
        Sum.inl (tail,ctx')

def storeFiles (fs : List (String × Bytes)) :=
  iter fs fun xs =>
    let (p,b) := xs.headD ("",[])
    let put := FsLib.writeFileTrunc hIo hFs (bytes p) b
    let put := if xs.isEmpty || p == "-" then
        {put with step := fun _ => .pure (.inr (.ok ()))}
      else put
    put.map fun res =>
      match xs, res with
      | [], _ => Sum.inr ""
      | _::ys, .ok _ => Sum.inl ys
      | _, _ => Sum.inr p

def indirect (c : Ctx) : Strs := Id.run do
  let key := match c.cmd with
    | "depth" => "-f"
    | "samples" => "-F"
    | "coverage" | "mpileup" | "merge" | "cat" => "-b"
    | _ => ""
  if key == "" then return []
  let mut ps := []
  if c.cmd == "samples" && (parse c.args "ofFT").pos.isEmpty then ps := lines (c.read "-")
  for (a,b) in c.args.zip (c.args.drop 1) do
    if a == key then ps := ps ++ lines (c.read b)
  return ps.filter (fun p => !c.exists p && p != "")

def withFai (c : Ctx) (p : String) (r : Resp) : Resp :=
  if p != "" && c.exists p && !c.exists (p ++ ".fai") then
    let ix := Fa.run {c with cmd := "faidx",args := [p]}
    {r with files := r.files ++ ix.files}
  else r

def checkEOF (raw c : Ctx) (r : Resp) : Resp := Id.run do
  if c.cmd == "quickcheck" then return r
  let mut warn := ""
  for (p,b) in raw.files do
    if b.take 2 == [31,139] && ((c.raw p).getD []).take 4 == Bam.magic &&
       b.drop (b.length-28) != Formats.eof then
      warn := warn ++ "[W::bam_hdr_read] EOF marker is absent. The input is probably truncated\n"
  return {r with err := warn ++ r.err}

def run (c : Ctx) : Resp :=
  if c.cmd == "global-help" then {out := usage "help"}
  else match basic c with
  | some r => r
  | none =>
    let cmd := canonical c.cmd
    let raw := c
    let c := Formats.prepare {c with cmd}
    let get := Formats.load c
    checkEOF raw c <| Index.automatic c <| Formats.finish c <| match cmd with
    | "index" => Index.run c raw
    | "checksum" => Checksum.run c get
    | "markdup" =>
      if (parse c.args "lfTdmO@" ["output-fmt"]).pos.length < 2 then fail (usage cmd)
      else Mark.run c get
    | "calmd" =>
      let o := parse c.args "@" ["input-fmt-option","output-fmt","output-fmt-option","reference","threads","verbosity"]
      if o.pos.length < 2 then fail (usage cmd)
      else withFai c (o.pos[1]?.getD "") (Compare.run c get)
    | "stats" => Stats.run c get
    | "sort" => Order.sortFile c get
    | "mpileup" => withFai c ((Table.options c.args).get "f") (Table.run c get)
    | "collate" | "cat" | "merge" | "split" => Groups.run c get
    | "view" => View.view c get
    | "head" => View.head c get
    | "faidx" | "fqidx" | "dict" => Fa.run c
    | "flagstat" | "idxstats" | "samples" | "quickcheck" => Counts.run c get raw
    | "depth" | "coverage" => Depth.run c get
    | "fastq" | "fasta" | "import" => Export.run c get
    | "addreplacerg" | "fixmate" | "reset" | "reheader" => Edit.run c get
    | _ => Extra.run c get

def writeError (cmd p : String) :=
  if p.isEmpty then "" else
  if cmd == "view" then openErr p ++ "samtools view: failed to open \"" ++ p ++ "\" for writing: No such file or directory\n"
  else if cmd == "sort" then openErr p ++ "samtools sort: failed to create \"" ++ p ++ "\": No such file or directory\n"
  else "samtools " ++ cmd ++ ": failed to write \"" ++ p ++ "\"\n"

def app :=
  let inputs := (PosixMachine.ofFree start).bind fun (c,tty) =>
    let needed := (basic c).isNone
    let rd := readAll hIo {fd := 0}
    let rd := if needed && !tty then rd else
        {rd with step := fun _ => .pure (.inr (.ok [],{fd := 0}))}
    rd.bind fun (res,_) =>
      let data := match res with | .ok b => b | _ => []
      loadFiles {c with files := [("-",data)]} (if needed then paths c else [])
  ((inputs.bind fun c => loadFiles c (indirect c)).map (fun c => (c.cmd,run c))).bind fun (cmd,r) =>
    (storeFiles r.files).bind fun e =>
      let out := (r.files.lookup "-").getD (bytes r.out)
      (writeAll hIo {fd := 1, remaining := out}).andThen <|
        (writeAll hIo {fd := 2, remaining := bytes (r.err ++ writeError cmd e)}).map fun _ =>
          UInt32.ofNat (if e.isEmpty then r.code else 1)

end Aln.Main
