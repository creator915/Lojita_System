import Bed.Types
import Bed.Help
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
namespace Bed.Runtime
open Bed.Types LojitaCtx.Posix

def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hIo : .fdIoCap ∈ CoreCaps := .head _
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def b (s : String) := s.toUTF8.data.toList

def pathGroups (c : Ctx) : List (String × List String) :=
  let pair := ["intersect","closest","coverage","map","jaccard","fisher","subtract","pairtopair","reldist","window","pairtobed"].contains c.cmd
  let multi := ["multiinter","unionbedg"].contains c.cmd
  let seqTool := ["getfasta","maskfasta","nuc"].contains c.cmd
  let fileI := !pair && !seqTool && !["random","makewindows","multicov"].contains c.cmd
  let g := if c.cmd == "groupby" then [] else c.vals "-g" |>.take 1
  let i := if fileI then
      if multi then c.vals "-i" else if c.has "-ibam" then [] else [c.val "-i" "stdin"]
    else []
  let av := if pair then
      if c.has "-abam" then [c.val "-abam"] else [c.val "-a" "stdin"]
    else []
  let bv := if pair || c.cmd == "makewindows" then c.vals "-b" else []
  [("-g",g),("-a",av),("-b",bv),("-i",i),("-ibam",c.vals "-ibam"),
   ("-faidx",c.vals "-faidx"),("-fi",c.vals "-fi"),
   ("-bed",if seqTool || c.cmd == "multicov" then c.vals "-bed" else []),
   ("-files",c.vals "-files"),("-bams",c.vals "-bams"),("-incl",c.vals "-incl"),("-excl",c.vals "-excl")]

def paths (c : Ctx) : List String :=
  let fs := (pathGroups c).flatMap Prod.snd
  ((fs ++ ((c.vals "-fi").map (· ++ ".fai")) ++ ((c.vals "-bams").flatMap (fun p => [p ++ ".bai",(p.dropEnd 4).toString ++ ".bai"]))).filter (· != "")).eraseDups

def asStdin (s : String) := s == "-" || s == "stdin" || s == "/dev/stdin"
def adjust (c : Ctx) (r : Res) : Res :=
  if r.code != 2 then r else
    let h := Bed.Help.help c.cmd
    let newStyle := ["intersect","map","coverage","closest","subtract","merge","complement","summary","spacing","sample","groupby","jaccard","fisher"].contains c.cmd
    let detail := if newStyle && r.err.startsWith "\n" then (r.err.drop 1).toString else r.err
    {r with code := 1, err := if newStyle then h.err ++ detail else detail ++ h.err ++ h.out}

def early (c : Ctx) : Option Res :=
  if let some v := Bed.Help.top c.cmd then some v
  else if !Bed.Help.commands.contains c.cmd then some <| fail ("error: unrecognized command: " ++ c.cmd ++ "\n\n")
  else if c.cmd == "split" && (c.has "-v" || c.has "--version") then some (ok "9560abc\n")
  else if c.has "-h" then some (Bed.Help.help c.cmd)
  else if c.has "--help" && ["intersect","map","coverage","closest","subtract","merge","complement","summary","spacing","sample","groupby","jaccard","fisher","makewindows","split"].contains c.cmd then some (Bed.Help.longHelp c.cmd)
  else if c.args == ["--help"] then some (Bed.Help.longHelp c.cmd)
  else none

structure Sink where
  dest : String
  bytes : ByteArray

inductive Phase where
  | init
  | next (ctx : Ctx) (todo : List String)
  | reading (ctx : Ctx) (name : String) (todo : List String) (fd : Fd) (own : Bool) (data : ByteArray)
  | outputs (queue : List Sink) (status : UInt32)
  | writing (fd : Fd) (own : Bool) (s : Sink) (pos : Nat) (queue : List Sink) (status : UInt32)

def resultPhase (r : Res) : Phase :=
  let queue := r.writes.map fun (p,s) => Sink.mk p s.toUTF8
  .outputs (queue ++ [⟨"/dev/stdout",r.rawOut.getD r.out.toUTF8⟩,⟨"/dev/stderr",r.err.toUTF8⟩]) r.code

def closeFd (fd : Fd) (own : Bool) : FreeSys CoreCaps Unit := do
  if own then
    let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
    return ()
  else return ()

def addFile (c : Ctx) (p : String) (data : ByteArray) (decode : ByteArray → ByteArray) : Ctx :=
  let plain := decode data
  let txt := (String.fromUTF8? plain).getD ""
  let keys := if asStdin p then ["stdin","-","/dev/stdin"] else [p]
  {c with files := keys.map (fun k => (k,txt)) ++ c.files, rawFiles := keys.map (fun k => (k,plain)) ++ c.rawFiles}

def extractGlobal : List String → List String
  | "--cram-ref" :: _ :: xs => extractGlobal xs
  | x::xs => x :: extractGlobal xs
  | [] => []

def splitArg (s : String) : List String :=
  let pair := s.splitOn "="
  let k := if s.startsWith "--" then pair.headD s else (s.take 2).toString
  let v := match k with
    | "--input" => "-i" | "--number" => "-n" | "--algorithm" => "-a" | "--prefix" => "-p" | _ => k
  if !["-i","-n","-p","-a"].contains v then [s] else if s == k then [v]
  else if s.startsWith "--" then [v,String.intercalate "=" (pair.drop 1)] else [v,(s.drop 2).toString]

def boot (args : List String) (seed : Nat) : Phase :=
  let args := extractGlobal args
  let cmd := args.headD "--help"
  let flags := if cmd == "split" then (args.drop 1).flatMap splitArg else args.drop 1
  let c := Ctx.mk cmd flags [] [] seed
  match early c with
  | some r => resultPhase r
  | none => .next c (paths c)

def step (decode : ByteArray → ByteArray) (run : Ctx → Res) (st : Phase) : FreeSys CoreCaps (Phase ⊕ UInt32) := do
  match st with
  | .init =>
    let .ok args ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv | return .inr 1
    let a := args.map fun x => (String.fromUTF8? x.toByteArray).getD ""
    if let [cmd] := a then
      if Bed.Help.commands.contains cmd then
        if let .ok true ← FreeSys.call (PolyOp.getAttr (.isatty 0)).toSys hTty then
          let h := Bed.Help.help cmd
          let r := if cmd == "merge" then {h with err := h.err ++ "***** ERROR: No input file given. Exiting. *****\n"}
            else if cmd == "sort" || cmd == "cluster" then {h with err := "\n*****\n*****ERROR: Need -i BED file. \n*****\n" ++ h.err}
            else Bed.Help.empty cmd
          return .inl (resultPhase r)
    let mut seed : Nat := 0
    if ["random","shuffle","sample","split"].contains (a.headD "") && !a.contains "-seed" then
      if let .ok n ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock then seed := n
    return .inl (boot a seed)
  | .next c [] =>
    let r := if c.args.isEmpty && (c.file "stdin").isEmpty then Bed.Help.empty c.cmd else adjust c (run c)
    return .inl (resultPhase r)
  | .next c (p::ps) =>
    if (c.file? p).isSome then return .inl (.next c ps)
    if asStdin p then return .inl (.reading c p ps 0 false ByteArray.empty)
    match ← FreeSys.call (PolyOp.acquire (.openFile none (b p) {cloexec := true} 0)).toSys hFs with
    | .ok fd => return .inl (.reading c p ps fd true ByteArray.empty)
    | _ => return .inl (.next c ps)
  | .reading c p ps fd own acc =>
    let rr : Ret ByteArray ← FreeSys.call (.read fd 65536) hIo
    match rr with
    | .ok chunk =>
      if chunk.isEmpty then
        closeFd fd own
        return .inl (.next (addFile c p acc decode) ps)
      else return .inl (.reading c p ps fd own (acc ++ chunk))
    | .err .EINTR => return .inl st
    | .wouldBlock _ =>
      let _ ← FreeSys.call (PolyOp.await (.poll [{fd,events := 1}] none false)).toSys hIo
      return .inl st
    | _ => closeFd fd own; return .inl (.next c ps)
  | .outputs [] status => return .inr status
  | .outputs (s::ss) status =>
    if s.dest == "/dev/stdout" then return .inl (.writing 1 false s 0 ss status)
    if s.dest == "/dev/stderr" then return .inl (.writing 2 false s 0 ss status)
    match ← FreeSys.call (PolyOp.acquire (.openFile none (b s.dest) {access := .writeOnly,create := true,trunc := true,cloexec := true} 0o666)).toSys hFs with
    | .ok fd => return .inl (.writing fd true s 0 ss status)
    | _ => return .inl (.outputs ss 1)
  | .writing fd own s pos ss status =>
    if pos >= s.bytes.size then
      closeFd fd own
      return .inl (.outputs ss status)
    else
      let rr : Ret Nat ← FreeSys.call (.write fd (s.bytes.extract pos (min s.bytes.size (pos+65536)))) hIo
      match rr with
      | .ok n =>
        if n == 0 then closeFd fd own; return .inr 1
        return .inl (.writing fd own s (pos+n) ss status)
      | .err .EINTR => return .inl st
      | .wouldBlock _ =>
        let _ ← FreeSys.call (PolyOp.await (.poll [{fd,events := 4}] none false)).toSys hIo
        return .inl st
      | _ => closeFd fd own; return .inr 1

def cli (decode : ByteArray → ByteArray) (run : Ctx → Res) : PosixMachine CoreCaps Phase UInt32 :=
  ⟨.init, step decode run⟩

end Bed.Runtime

