import Jq.Types
import Jq.Core
import Jq.Ops
import Jq.Json
import Jq.Paths
import Jq.Regex
import Jq.Strings
import Jq.Builtin
import Jq.Higher
import Jq.Eval
import Jq.Parser
import Jq.Cli
namespace Jq.Debug
open Jq.Types Jq.Core

-- Instruction lowering used by the diagnostic switches.  Displacements are
-- measured in words past each jump, not in list elements.
structure Ins where
  name : String
  width : Nat := 1
  arg : String := ""
  value : J := .null
  jump : Option Nat := none
  arity : Nat := 1
  deriving Inhabited

def pcStr (i : Nat) :=
  let s := toString i
  String.ofList (List.replicate (4-s.length) '0') ++ s

def Ins.showAt (instr : Ins) (pc : Nat) : String :=
  let arg := match instr.jump with
    | none => instr.arg
    | some d => pcStr (pc+instr.width+d)
  pcStr pc ++ " " ++ instr.name ++ if arg == "" then "" else " " ++ arg

def op (name : String) : Ins := {name}
def jump (name : String) (d : Nat) : Ins := {name, width := 2, jump := some d}
def argOp (name : String) (x : J) : Ins := {name, width := 2, arg := Jq.Json.dump x, value := x}
def call (name : String) (n : Nat) : Ins :=
  {name := "CALL_BUILTIN", arg := name, width := 3, arity := n+1}
def size (code : List Ins) := code.foldl (fun n ins => n+ins.width) 0

def sub (code : List Ins) : List Ins :=
  match code with
  | [] => [op "DUP"]
  | [i] => if i.name == "LOADK" then [argOp "PUSHK_UNDER" i.value]
           else [op "SUBEXP_BEGIN",i,op "SUBEXP_END"]
  | _ => op "SUBEXP_BEGIN" :: code ++ [op "SUBEXP_END"]

def opName : String → String
  | "+" => "_plus"
  | "-" => "_minus"
  | "*" => "_multiply"
  | "/" => "_divide"
  | "%" => "_mod"
  | "==" => "_equal"
  | "!=" => "_notequal"
  | "<" => "_less"
  | ">" => "_greater"
  | "<=" => "_lesseq"
  | ">=" => "_greatereq"
  | s => s

def constExp : Nat → F → Bool
  | 0, _ => false
  | n+1, f => match f.tag with
    | "lit" => true
    | "bin" => !["|","//","=","|="].contains f.s && f.xs.all (constExp n)
    | "array" | "neg" | "obj" | "pair" => f.xs.all (constExp n)
    | _ => false

def lower (fuel : Nat) (f : F) : List Ins :=
  match fuel with
  | 0 => []
  | n+1 => Id.run do
    let a := f.atN 0
    let b := f.atN 1
    let child := lower n
    if f.s != "," && constExp 64 f then
      let (xs,s) := Jq.Eval.eval 256 {} f .null {}
      if let some e := s.err then return [argOp "ERRORK" e]
      if let [v] := xs then return [argOp "LOADK" v]
    match f.tag with
    | "id" => return []
    | "bin" =>
      let l := child a
      let r := child b
      if f.s == "|" then return l ++ r
      if f.s == "," then return [jump "FORK" (size l+2)] ++ l ++ [jump "JUMP" (size r)] ++ r
      if f.s == "//" then
        let v := fun s => ({ name := s, arg := "$found:0", width := 3 } : Ins)
        return [op "DUP",argOp "LOADK" (.bool false),v "STOREV",jump "FORK" (size l+11)] ++ l ++
          [jump "JUMP_F" 8,op "DUP",argOp "LOADK" (.bool true),v "STOREV",jump "JUMP" (8+size r),
           op "BACKTRACK",op "DUP",v "LOADV",jump "JUMP_F" 1,op "BACKTRACK",op "POP"] ++ r
      return sub r ++ sub l ++ [call (opName f.s) 2]
    | "field" => return argOp "PUSHK_UNDER" (.str f.s) :: child a ++ [op "INDEX"]
    | "idx" => return sub (child b) ++ child a ++ [op "INDEX"]
    | "each" => return child a ++ [op "EACH"]
    | "neg" => return child a ++ [call "_negate" 0]
    | "opt" =>
      let code := child a
      let last := code.getLast?.getD default
      if ["INDEX","EACH"].contains last.name then return code.dropLast ++ [op (last.name ++ "_OPT")]
      return code
    | "array" =>
      let code := child a
      let v := fun s => ({ name := s, arg := "$collect:0", width := 3 } : Ins)
      return [op "DUP",argOp "LOADK" (.arr []),v "STOREV",jump "FORK" (size code+4)] ++
        code ++ [v "APPEND",op "BACKTRACK",v "LOADVN"]
    | "obj" =>
      let mut code := [argOp "PUSHK_UNDER" (.obj [])]
      for item in f.xs do
        code := code ++ sub (child (item.atN 0)) ++ sub (child (item.atN 1)) ++ [op "INSERT"]
      return code ++ [op "POP"]
    | "call" => return (f.xs.reverse.flatMap (fun x => sub (child x))) ++ [call f.s f.xs.length]
    | _ => return [op f.tag.toUpper]

def instructions (f : F) := op "TOP" :: lower 512 f ++ [op "RET"]

def listing (code : List Ins) : String := Id.run do
  let mut pc := 0
  let mut s := ""
  for i in code do
    s := s ++ i.showAt pc ++ "\n"
    pc := pc+i.width
  return s ++ "\n"

def annotated (depth : Nat) (v : J) (refs := 1) : String :=
  match depth with
  | 0 => Jq.Json.dump v
  | n+1 =>
    let count := " (" ++ toString refs ++ ")"
    match v with
    | .arr [] | .obj [] => Jq.Json.dump v
    | .arr xs => "[" ++ String.intercalate "," (xs.map fun x => annotated n x 1) ++ "]" ++ count
    | .obj xs => "{" ++ String.intercalate "," (xs.map fun (k,x) =>
      Jq.Json.dump (.str k) ++ ":" ++ annotated n x 1) ++ "}" ++ count
    | .str _ => Jq.Json.dump v ++ count
    | _ => Jq.Json.dump v

def prefixLog (all : Bool) (code : List Ins) (x : J) : String := Id.run do
  let mut stack : List (J × Nat) := [(x,1)]
  let mut pc := 0
  let mut result := ""
  for i in code do
    if i.name == "RET" then break
    let argn := if i.name == "TOP" then 0 else if ["INDEX","INDEX_OPT","SUBEXP_END"].contains i.name then 2 else i.arity
    let fmt := fun (v,r) => annotated 128 v r
    let visible := String.intercalate " | " ((stack.take argn).map fmt)
    let more := if all && argn > 0 then String.join ((stack.drop argn).map fun a => " || " ++ fmt a) else ""
    result := result ++ i.showAt pc ++ "\t" ++ visible ++ more ++ "\n"
    pc := pc + i.width
    let (v,r) := stack.headD (.null,0)
    let tail := stack.tail
    match i.name with
    | "SUBEXP_BEGIN" | "DUP" => stack := (v,r+1) :: (v,r+1) :: tail
    | "SUBEXP_END" => stack := (tail.headD (.null,1)) :: (v,r) :: tail.tail
    | "PUSHK_UNDER" => stack := (v,r) :: (i.value,2) :: tail
    | "LOADK" => stack := (i.value,2) :: tail
    | "INDEX" | "INDEX_OPT" =>
      let y := (Jq.Ops.index v (tail.headD (.null,0)).1).toOption.getD .null
      stack := (y,1) :: tail.tail.map (fun (z,k) => (z,max 1 (k-1)))
    | _ => pure ()
  return result

def traceResult (code : List Ins) (x v : J) (s : String) (i n : Nat) : String :=
  let pc := size code - 1
  let prev := code[code.length-2]?.getD default
  let each := prev.name.startsWith "EACH"
  let rc := if each && (i+1 < n || x.kind == "object") then 2 else 1
  let line := pcStr pc ++ " RET\t"
  let suffix := "\t<backtracking>\n"
  let back := if each && (i+1 < n || x.kind == "object") then prev.showAt (pc-1) ++ "\t" ++ suffix else ""
  line ++ annotated 128 v rc ++ "\n" ++ s ++ line ++ suffix ++ back

end Jq.Debug
