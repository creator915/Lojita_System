import Ws.Core
import Ws.Names
import Ws.Schema
namespace Ws.Ports
open Ws.Core Ws.Names Ws.Schema

structure Method where
  name : String
  input : String
  output : String
  action : String
  docs : String
  faults : List String
  warnIn : String
  warnOut : String
  deriving Inhabited

structure Service where
  name : String
  priv : String
  methods : List Method

def actionFor (root : Node) (port op : String) : String := Id.run do
  for b in root.ws "binding" do
    if (unqual b.typ).toLower != port.toLower then continue
    for k in b.ws "operation" do
      if k.name == op then
        let a := (k.kid "operation" soapNS).attr "soapAction"
        if !a.isEmpty then return a
  return "''"

def partType (schemas : List Node) (part : Node) : String :=
  let el := unqual (part.attr "element")
  if !part.typ.isEmpty || el.isEmpty then unqual part.typ
  else
    let els := schemas.flatMap (·.kids "element")
    match els.find? (fun e => e.name.toLower == el.toLower) with
    | none => ""
    | some e => if e.typ.isEmpty then el else unqual e.typ

def resolve (root : Node) (schemas : List Node) (o : Options) (ref : String) : String × String :=
  let name := unqual ref
  let fn := fun s => ident s o.exportTypes
  match (root.ws "message").find? (·.name == name) with
  | none => (fn "", "")
  | some msg =>
    match msg.ws "part" with
    | [] => (fn "", "[WARN] " ++ name ++ " message doesn't have any parts, ignoring message...")
    | p::_ => (fn (partType schemas p), "")

def services (root : Node) (schemas : List Node) (o : Options) : List Service :=
  (root.ws "portType").map fun p =>
    let name := cap p.name o.exportTypes
    let priv := match p.name.toList with
      | c :: cs => String.ofList (c.toLower :: cs)
      | [] => ""
    let methods := (p.ws "operation").map fun op =>
      let (req,wi) := resolve root schemas o ((op.w "input").attr "message")
      let (resp,wo) := resolve root schemas o ((op.w "output").attr "message")
      let faults := (op.ws "fault").map fun f =>
        (f.name ++ " " ++ (f.w "documentation").value).trimAsciiEnd.toString
      Method.mk (cap (sanitize op.name) o.exportTypes) req resp (actionFor root p.name op.name)
        (op.w "documentation").value faults wi wo
    ⟨name,priv,methods⟩

def warnings (services : List Service) : List String :=
  let both := fun (m : Method) => [m.warnIn,m.warnOut]
  let clients := services.flatMap fun s =>
    let warns := s.methods.flatMap both
    warns ++ warns
  let ms := services.flatMap Service.methods
  let server := ms.map Method.warnIn ++ ms.flatMap (fun m => [m.warnIn,m.warnIn,m.warnOut]) ++ ms.flatMap both
  (clients ++ server).filter (!·.isEmpty)

def signature (m : Method) (context : Bool) : String :=
  let params := ([if context then "ctx context.Context" else "",
                  if m.input.isEmpty then "" else "request *" ++ m.input]).filter (!·.isEmpty)
  let ret := if m.output.isEmpty then "error" else "(*" ++ m.output ++ ", error)"
  m.name ++ (if context then "Context(" else "(") ++ String.intercalate ", " params ++ ") " ++ ret

def commentLines (s : String) : String :=
  let lines := ("/* " ++ s ++ " */").splitOn "\n"
  let first := (lines.headD "").trimAsciiEnd.toString
  let body := lines.tail
  let pad := fun (l : String) => (l.toList.takeWhile (·.isWhitespace)).length
  let contents := body.filter (fun l => !(l.trimAscii.isEmpty || l.trimAscii == "*/".toSlice))
  let common := (contents.map pad).min?.getD 0
  let n := if first == "/*" then common-3 else common
  "\t" ++ first ++ "\n" ++ String.join (body.map fun l =>
    let indent := if l.trimAscii == "*/".toSlice && body.length > 1 then pad l else min n (pad l)
    let t := (l.drop indent).trimAsciiEnd.toString
    if t.isEmpty then "\n" else "\t" ++ t ++ "\n")

def methodSpec (m : Method) : String :=
  let errs := if m.faults.isEmpty then "" else
    "\t// Error can be either of the following types:\n\t//\n" ++
    String.join (m.faults.map fun s => "\t//   - " ++ s ++ "\n")
  let docs := if m.docs.isEmpty then (if errs.isEmpty then "" else "\n") else commentLines m.docs
  errs ++ docs ++ "\t" ++ signature m false ++ "\n\n\t" ++ signature m true

def methodImpl (r : String) (m : Method) : String :=
  let head := "func (service *" ++ r ++ ") "
  let arg := if m.input.isEmpty then "nil" else "request"
  let out := !m.output.isEmpty
  head ++ signature m true ++ " {\n" ++
  (if out then "\tresponse := new(" ++ m.output ++ ")" else "") ++
  "\n\terr := service.client.CallContext(ctx, \"" ++ m.action ++ "\", " ++ arg ++ ", " ++
  (if out then "response" else "struct{}{}") ++ ")\n\tif err != nil {\n\t\treturn " ++
  (if out then "nil, " else "") ++ "err\n\t}\n\n\treturn " ++ (if out then "response, " else "") ++ "nil\n}\n\n" ++
  head ++ signature m false ++ " {\n\treturn service." ++ m.name ++ "Context(\n\t\tcontext.Background(),\n" ++
  (if m.input.isEmpty then "" else "\t\trequest,\n") ++ "\t)\n}"

def render (s : Service) : String :=
  let api := "type " ++ s.name ++ " interface {\n" ++ members (s.methods.map methodSpec) ++ "}"
  let client := "type " ++ s.priv ++ " struct {\n\tclient *soap.Client\n}"
  let ctor := "func New" ++ s.name ++ "(client *soap.Client) " ++ s.name ++
    " {\n\treturn &" ++ s.priv ++ "{\n\t\tclient: client,\n\t}\n}"
  blocks ([api,client,ctor] ++ s.methods.map (methodImpl s.priv))

end Ws.Ports
