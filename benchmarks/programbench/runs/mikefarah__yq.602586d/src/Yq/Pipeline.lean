import Yq.Types
import Yq.Expr
import Yq.Driver
import Yq.Cli
import Yq.Context
import Yq.Codec
import Yq.Syntax
import Yq.Display
import Yq.Eval
namespace Yq.Pipeline
open Yq.Types Yq.Expr Yq.Driver Yq.Cli

def front (raw : String) : String × String :=
  let rows := raw.splitOn "\n"
  let pre := rows.headD "" :: rows.tail.takeWhile (fun s => s.trimAsciiEnd != "---".toSlice)
  let rest := rows.drop pre.length
  if rest.isEmpty then (raw,"")
  else (String.intercalate "\n" pre ++ "\n",String.intercalate "\n" rest)

def keepRoot : E → Bool
  | .here => true
  | .call "select" _ | .call "del" _ | .call "with" _ | .call "sort_keys" _ | .call "explode" _ => true
  | .name ".." | .name "..." | .name "split_doc" => true
  | .optional e => keepRoot e
  | .bin "|" a b => keepRoot a && keepRoot b
  | .bin "," a b => keepRoot a || keepRoot b
  | .bin op _ _ => op == "as" || (op.endsWith "=" && !(["==","!=","<=",">="] : List String).contains op)
  | _ => false

def sourcePosition : E → Bool
  | .object _ => true
  | .get .. | .iter .. | .slice .. => true
  | .bin "|" a b => sourcePosition a || sourcePosition b
  | .bin _ a b => sourcePosition a || sourcePosition b
  | e => keepRoot e

def transfersHeader : E → Bool
  | .name s => ["..","...","parent","to_entries","from_entries","sort","reverse","unique","flatten","split_doc","splitDoc"].contains s
  | .call "with_entries" _ => true
  | .bin "|" a b => transfersHeader b && (transfersHeader a || keepRoot a) || (match b with | .name "parent" => true | _ => false)
  | e => keepRoot e

def hasSplit : E → Bool
  | .name "splitDoc" | .name "split_doc" => true
  | .bin "|" a b => hasSplit a || hasSplit b
  | _ => false

def paintHeader (s : String) := String.join (((s.splitOn "\n").dropLast).map fun line =>
  if line.trimAsciiStart.startsWith "#" then "\x1b[90m" ++ line ++ "\n\x1b[0m" else line ++ "\n")

def headerText (h : String) (omitSep : Bool) : String :=
  if h.isEmpty then "" else
  let s := if h.endsWith "\n" then h else h ++ "\n"
  if omitSep then String.intercalate "\n" ((s.splitOn "\n").filter fun x => x.trimAscii != "---".toSlice)
  else s

structure Acc where
  chunks : List String := []
  saves : List Sink := []
  previous : Option (Nat × Nat) := none
  positive : Bool := false
  count : Nat := 0

structure TaskCtx where
  spec : Spec
  exp : E
  split : Option E

def outName (fmt name : String) : String :=
  if ext name != "" then name else
  name ++ "." ++ (match fmt with | "yaml" => "yml" | "props" => "properties" | "shell" => "sh" | _ => fmt)

def one (ctx : TaskCtx) (w : Inputs) (roots : List Item) (a : Acc) (i : Item) : Calc Acc := do
  let s := ctx.spec
  let cfg := s.cfg
  let yml := s.ofmt == "yaml" || s.ofmt == "kyaml"
  let sameRoot := transfersHeader ctx.exp && i.path.isEmpty
  let loc := if !i.path.isEmpty || sourcePosition ctx.exp then (i.fi,i.di) else (0,0)
  let nodoc := flag cfg "no-doc"
  let h := if (yml || s.ofmt == "props") && sameRoot then headerText i.header (nodoc || !yml) else ""
  let h := if flag cfg "colors" && yml then paintHeader h else h
  let splitD := hasSplit ctx.exp && a.previous.isSome && !i.path.isEmpty
  let sep := if yml && !nodoc && (splitD || a.previous.any (· != loc)) then "---\n" else ""
  let nulo := flag cfg "nul-output"
  if nulo && i.v.kind == "scalar" && flag cfg "unwrapScalar" (s.ofmt == "yaml") && i.v.text.contains '\x00' then
    throw (.fail "can't serialise value because it contains NUL char and you are using NUL separated output")
  let root := (roots.find? fun d => d.fi == i.fi && d.di == i.di).getD i
  let v := if s.ofmt == "json" then Eval.expandAliases (flag cfg "yaml-fix-merge-anchor-to-spec") root.v i.v else i.v
  let data ← if sameRoot && h != "" && yml && i.v.tag == "!!null" && i.v.text.isEmpty then pure ""
             else if flag cfg "debug-node-info" then pure "" else (Codec.encode cfg s.ofmt v).mapError Problem.fail
  let unwrapped := i.v.kind == "scalar" && flag cfg "unwrapScalar" (s.ofmt == "yaml")
  let data := if !data.isEmpty && flag cfg "colors" && !unwrapped && (s.ofmt == "json" || s.ofmt == "yaml") then Display.colorize s.ofmt data else data
  let record := if flag cfg "debug-node-info" then Display.debugNode i.v else sep ++ h ++ (if nulo then Codec.chopLF data ++ "\x00" else data)
  let a' := {a with previous := some (if i.path.isEmpty then loc.1 else 0,loc.2), positive := a.positive || truth i.v, count := a.count+1}
  match ctx.split with
  | none => return {a' with chunks := record :: a.chunks}
  | some f =>
    let expr := E.bin "|" (.bin "as" (.lit (num a.count)) (.name "$index")) f
    let vs ← Context.run w cfg s.splitExpr expr [i]
    let some x := vs.head? | throw (.fail "no matches found for split file expression")
    let path := outName s.ofmt x.v.text
    return {a' with saves := {path,data := record,dirs := true} :: a.saves}

def finish (s : Spec) (acc : Acc) (why : Option String) : Output :=
  let inPlace := flag s.cfg "inplace"
  let data := String.join acc.chunks.reverse
  let reason := why <|> (if flag s.cfg "exit-status" && !acc.positive then some "no matches found" else none)
  let saves := if inPlace && reason.isNone then [{path := s.files.headD "", data}] else acc.saves.reverse
  { out := if inPlace then "" else data, saves
    err := reason.elim "" (fun x => "Error: " ++ x ++ "\n"), code := if reason.isNone then 0 else 1 }

def failed (s : Spec) (acc : Acc) : Problem → Calc Output
  | .demand k => .error (.demand k)
  | .fail why => .ok (finish s acc (some why))

def printBatch (t : TaskCtx) (w : Inputs) (acc : Acc) (ds : List Item) : Calc Acc := do
  let xs ← Context.run w t.spec.cfg t.spec.source t.exp ds
  xs.foldlM (one t w ds) acc

def work (w : Inputs) (spec : Spec) : Calc Output := do
  let parse := Syntax.parseWith (flag spec.cfg "string-interpolation" true)
  let exp ← (parse spec.source).mapError Problem.fail
  let split ← if spec.splitExpr.isEmpty then pure none
              else (parse spec.splitExpr).map some |>.mapError Problem.fail
  let t := {spec, exp, split : TaskCtx}
  let mut acc : Acc := {}
  let mut hadInput := false
  let mut readStdin := false
  let mut all : List Item := []
  let mut suffix := ""
  for (file,fi) in spec.files.zipIdx do
    let raw := if file == "-" && readStdin then (.ok "" : Calc String) else
               fetch w (if file == "-" then .standard else .file file)
    if file == "-" then readStdin := true
    let .ok data := raw | match raw with | .error p => return ← failed spec acc p | _ => pure ()
    let fm := opt spec.cfg "front-matter"
    let (data,tail') := if fi == 0 && (fm == "process" || fm == "extract") then front data else (data,"")
    if fm == "process" then suffix := suffix ++ tail'
    let (ds,err) := Codec.decodeStream spec.cfg spec.ifmt file data
    let items := ds.map fun i => {i with fi}
    hadInput := hadInput || !items.isEmpty
    if spec.allDocs then all := all ++ items
    else
      for i in items do
        match printBatch t w acc [i] with
        | .ok a => acc := a
        | .error p => return ← failed spec acc p
    if let some msg := err then return finish spec acc (some msg)
  if !hadInput || spec.allDocs then
    match printBatch t w acc (if hadInput then all else [{}]) with
    | .error p => return ← failed spec acc p
    | .ok a => acc := a
  return finish spec {acc with chunks := suffix :: acc.chunks} none

end Yq.Pipeline
