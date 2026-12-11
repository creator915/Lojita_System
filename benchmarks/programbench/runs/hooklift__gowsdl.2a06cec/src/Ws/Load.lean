import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
import Ws.Core
import Ws.Cli
import Ws.Xml
import Ws.Schema
import Ws.SystemAccess
import Ws.Location
import Ws.Http
namespace Ws.Load
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Ws.Core Ws.SystemAccess

structure Document where
  source : String := ""
  root : Node := default
  schemas : List Node := []
  deriving Inhabited

inductive Task where
  | wsdl (path : String)
  | external (path : String)
  | appendSchema (schema : Node)
  | warn (msg : String)

structure State where
  tasks : List Task
  skipTLS : Bool := false
  seen : List String := []
  doc : Document := {}

abbrev Result := Except String Document
abbrev Step := State ⊕ Result

def references (path : String) (n : Node) : List Task :=
  let imports := (n.kids "import").map fun i =>
    let loc := i.attr "schemaLocation"
    if loc.isEmpty then Task.warn ("[WARN] Don't know where to find XSD for " ++ i.attr "namespace")
    else Task.external (Ws.Location.resolve path loc)
  imports ++ (n.kids "include").map (fun i => .external (Ws.Location.resolve path (i.attr "schemaLocation")))

def parse (data : Bytes) : Except String (String × Node) := do
  let some text := String.fromUTF8? data.toByteArray
    | throw "XML syntax error on line 1: invalid UTF-8"
  let root ← Ws.Xml.parse text
  return (text,root)

def loaded (st : State) (path : String) (main : Bool) (r : Except String Bytes) : Step :=
  match r.bind parse with
  | .error e => .inr (.error e)
  | .ok (text,root) =>
    let schemas := if main then Ws.Schema.embedded root else [root]
    match schemas.findSome? Ws.Schema.validate with
    | some err => .inr (.error err)
    | none =>
      let more := schemas.flatMap (references path)
      if main then
        .inl {st with tasks := more, doc := ⟨text,root,schemas⟩}
      else .inl {st with tasks := more ++ .appendSchema root :: st.tasks, seen := path :: st.seen}

def fetch (s : State) (path : String) (main : Bool) :=
  let remote := !(Ws.Location.scheme path).isEmpty
  let action := if remote then "Downloading file " else "Reading file "
  chain (print (line (action ++ path))) fun _ =>
    (choose (if remote then .inl (Ws.Http.fetch path s.skipTLS) else .inr (readLocal path))).map (loaded s path main)

def step (st : State) :=
  let follow := {st with tasks := st.tasks.tail}
  PosixMachine.doneOr <|
    match st.tasks with
    | [] => .inl (Sum.inr (Except.ok st.doc) : Step)
    | .warn msg :: _ => .inr <| choose <| .inl <| (print (line msg)).map (fun _ => Sum.inl follow)
    | .appendSchema s :: _ => .inl <| .inl {follow with doc := {st.doc with schemas := st.doc.schemas ++ [s]}}
    | .wsdl path :: _ => .inr <| choose <| .inr <| fetch follow path true
    | .external path :: _ =>
      if st.seen.contains path then .inl (.inl follow)
      else .inr <| choose <| .inr <| fetch follow path false

def load (cwd file : String) (skip : Bool) :=
  let path := Ws.Location.relative cwd file
  iterate {tasks := [.wsdl path],skipTLS := skip} step

end Ws.Load
