import LojitaCtx.Posix.Program
import Hush.Types
import Hush.CmdFS
import Hush.CmdWords
namespace Hush.CmdPlan
open Hush.Types Hush.CmdFS Hush.CmdWords

structure Problem where
  status : Nat
  message : String
  pos : Pos
  isPanic : Bool := false
  deriving Inhabited

def badSyntax (p : Pos) (m : String) : Problem := ⟨2, m, p, false⟩
def panicAt (d : Diag) : Problem := ⟨127, d.msg, d.pos, true⟩

structure Stage where
  nodes : List Node
  tolerate : Bool
  pipeErr : Bool
  pos : Pos
  deriving Inhabited

private def makeStage (rev : List Node) (pipeErr : Bool) : Stage :=
  let q := match rev with
    | n :: _ => n.tag == "sym" && n.val == "?"
    | [] => false
  let ns := (if q then rev.drop 1 else rev).reverse
  ⟨ns, q, pipeErr, (ns.headD default).pos⟩

private def sep (n : Node) := n.tag == "sym" && (n.val == ";" || n.val == "\n")

-- Empty statement separators are harmless; missing sides of a pipe are not.
private def collect (wordsRev : List Node) (stagesRev : List Stage) (jobsRev : List (List Stage))
    (p : Pos) : List Node → Except Problem (List (List Stage))
  | [] =>
    if wordsRev.isEmpty then
      if stagesRev.isEmpty then .ok jobsRev.reverse else .error (badSyntax p "missing pipeline stage")
    else .ok (((makeStage wordsRev false :: stagesRev).reverse :: jobsRev).reverse)
  | n :: ns =>
    if sep n then
      if wordsRev.isEmpty then
        if stagesRev.isEmpty then collect [] [] jobsRev p ns
        else .error (badSyntax n.pos "missing pipeline stage")
      else collect [] [] ((makeStage wordsRev false :: stagesRev).reverse :: jobsRev) p ns
    else if n.tag == "sym" && (n.val == "|" || n.val == "|&") then
      if wordsRev.isEmpty then .error (badSyntax n.pos "missing pipeline stage")
      else collect [] (makeStage wordsRev (n.val == "|&") :: stagesRev) jobsRev n.pos ns
    else collect (n :: wordsRev) stagesRev jobsRev p ns

def parseJobs (cmd : Node) := collect [] [] [] cmd.pos cmd.kids

structure RawRedir where
  dst : Nat
  both : Bool
  op : String
  word : Node

structure SyntaxParts where
  words : List Node := []
  redirs : List RawRedir := []

private def isRd (s : String) : Bool :=
  ["<", "<<", "<<<", ">", ">>", ">|", ">!", "<>", "<&", ">&", "&>", "&>>"].contains s

-- Accept a descriptor supplied as its own fd token, or attached to its operator.
private def operator (n : Node) : Option (Option Nat × String) :=
  if n.tag != "sym" then none else
  let cs := n.val.toList
  let head := cs.takeWhile Char.isDigit
  let op := String.ofList (cs.drop head.length)
  if isRd op then some ((String.ofList head).toNat?, op) else none

private def rd (dst : Option Nat) (op : String) (word : Node) : RawRedir :=
  { dst := dst.getD (if op.startsWith "<" then 0 else 1), both := op.startsWith "&", op, word }

-- Splitting off the operator makes the direction unambiguous in forms like
-- "2 > & 1"; a numeric *word* remains a file name for the plain ">" operator.
private def splitAux (wordsRev : List Node) (redirsRev : List RawRedir) :
    List Node → Except Problem SyntaxParts
  | [] => .ok ⟨wordsRev.reverse, redirsRev.reverse⟩
  | n :: ns =>
    if (n.tag == "fd" || (n.tag == "word" && (n.val.toNat?.getD 256) < 256)) && !wordsRev.isEmpty && (ns.head?.bind operator).isSome then
      match ns with
      | opN :: arg :: rest =>
        let op := opN.val
        if arg.tag == "sym" && arg.val == "&" && (op == ">" || op == "<") then
          match rest with
          | dst :: more => splitAux wordsRev (rd n.val.toNat? (op ++ "&") dst :: redirsRev) more
          | [] => .error (badSyntax arg.pos "missing descriptor")
        else if arg.tag == "sym" then .error (badSyntax arg.pos "missing redirection target")
        else splitAux wordsRev (rd n.val.toNat? op arg :: redirsRev) rest
      | _ => .error (badSyntax n.pos "missing redirection target")
    else if let some (dst, op) := operator n then
      match ns with
      | arg :: rest =>
        if arg.tag == "sym" && arg.val == "&" && (op == ">" || op == "<") then
          match rest with
          | target :: more => splitAux wordsRev (rd dst (op ++ "&") target :: redirsRev) more
          | [] => .error (badSyntax arg.pos "missing descriptor")
        else if arg.tag == "sym" then .error (badSyntax arg.pos "missing redirection target")
        else splitAux wordsRev (rd dst op arg :: redirsRev) rest
      | [] => .error (badSyntax n.pos "missing redirection target")
    else if n.tag == "word" || n.tag == "fd" then splitAux (n :: wordsRev) redirsRev ns
    else .error (badSyntax n.pos ("unexpected command token " ++ n.val))

inductive Redirect where
  | input (s : String)
  | literal (s : String)
  | output (s : String) (append : Bool)
  | readWrite (s : String)
  | copyFd (fd : Nat)

structure Binding where
  dst : Nat
  both : Bool
  how : Redirect
  pos : Pos

structure Ready where
  argv : List String
  env : Env
  bindings : List Binding
  pos : Pos
  tolerate : Bool
  pipeErr : Bool
  builtin : String := ""

private def bindings (env : Env) (resolve : Resolver) (cmdPos : Pos) (acc : List Binding) :
    List RawRedir → Act (Except Problem (List Binding))
  | [] => pure (.ok acc.reverse)
  | r :: rs => do
    match ← expandOne env resolve r.word cmdPos "redirection" with
    | .error d => return .error (panicAt d)
    | .ok s =>
      let p := r.word.pos
      let isDup := r.op == ">&" || r.op == "<&" || (r.op == ">" && (r.word.tag == "fd" || r.word.tag == "word") && (r.word.val.toNat?.getD 256) < 256)
      if isDup then
        let some i := s.toNat? | return .error (badSyntax p "invalid file descriptor")
        bindings env resolve cmdPos (⟨r.dst, false, .copyFd i, p⟩ :: acc) rs
      else
        let how := match r.op with
          | "<" => Redirect.input s
          | "<<" => .literal (s ++ "\n")
          | "<<<" => .literal (s ++ "\n")
          | "<>" => .readWrite s
          | _ => .output s (r.op.endsWith ">>")
        bindings env resolve cmdPos (⟨r.dst, r.both, how, p⟩ :: acc) rs

private def arguments (resolve : Resolver) (env : Env) (before : Bool)
    (argsRev : List String) (pos : Pos) : List Node → Act (Except Problem (Env × List String × Pos))
  | [] => pure (.ok (env, argsRev.reverse, pos))
  | n :: ns => do
    if before then
      if let some (key, rhs) := envAssignment n then
        match ← expandOne env resolve rhs pos "env" with
        | .error d => return .error (panicAt d)
        | .ok value =>
          return ← arguments resolve (putEnv env key value) true argsRev pos ns
    let r : Except Diag (List String) ← if before then do
        pure ((← expandOne env resolve n pos "program").map List.singleton)
      else expandWord env resolve n pos
    match r with
    | .error d => return .error (panicAt d)
    | .ok vals =>
      let start := before && !vals.isEmpty
      arguments resolve env (before && vals.isEmpty) (vals.reverse ++ argsRev) (if start then n.pos else pos) ns

def prepare (env : Env) (resolve : Resolver) (s : Stage) : Act (Except Problem Ready) := do
  match splitAux [] [] s.nodes with
  | .error e => return .error e
  | .ok parts =>
    let core := parts.words.dropWhile fun w => (envAssignment w).isSome
    let cmd := core.headD default
    let name := String.join (cmd.kids.map Node.val)
    let builtin := if cmd.kids.all (·.tag == "lit") && ["cd","exec","alias"].contains name then name else ""
    match ← arguments resolve env true [] cmd.pos (if builtin.isEmpty then parts.words else core) with
    | .error e => return .error e
    | .ok (localEnv, argv, p) =>
      match ← bindings localEnv resolve p [] parts.redirs with
      | .error e => return .error e
      | .ok rs => return .ok ⟨argv, localEnv, rs, p, s.tolerate && builtin.isEmpty, s.pipeErr, builtin⟩


private def t (tag s : String) : Node := leaf tag s ⟨1, 0⟩

-- The same character '2' denotes a literal file name or a descriptor according
-- to the target token's tag. The pre-pipe "?" belongs to the preceding stage.
private def samplePlan : Bool :=
  let cmd := Node.mk "cmd" "{" ⟨1,0⟩
    [t "word" "example", t "fd" "2", t "sym" ">", t "word" "2", t "sym" "?",
     t "sym" "|", t "word" "cat", t "sym" ">", t "fd" "2", t "sym" ";"]
  match parseJobs cmd with
  | .ok [[a,b]] =>
    let check := fun (s : Stage) =>
      prepare [] (fun _ => .ok []) s
    match check a, check b with
    | .pure (.ok u), .pure (.ok v) =>
      match u.bindings, v.bindings with
      | [⟨2,false,.output "2" false,_⟩], [⟨1,false,.copyFd 2,_⟩] =>
        u.argv == ["example"] && v.argv == ["cat"] && u.tolerate && !v.tolerate
      | _, _ => false
    | _, _ => false
  | _ => false

example : ((parseJobs (Node.mk "cmd" "{" default [t "word" "false", t "sym" "?",
    t "sym" ";", t "word" "echo"])).toOption.map (fun js => js.map (fun ss => ss.map Stage.tolerate))) =
    some [[true], [false]] := rfl

end Hush.CmdPlan

