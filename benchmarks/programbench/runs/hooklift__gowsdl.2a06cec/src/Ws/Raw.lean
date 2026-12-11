import Ws.Core
import Ws.Names
import Ws.Schema
import Ws.Ports
namespace Ws.Raw
open Ws.Core Ws.Names Ws.Schema Ws.Ports

-- The Go formatter reports positions in the original (unformatted)
-- declaration stream. Keep its whitespace for the error-file path.
def tab (n : Nat) := String.ofList (List.replicate n '\t')
def space (ns : List Nat) := ns.map tab
def indentLines (n : Nat) (s : String) :=
  (s.splitOn "\n").map (fun l => if l == "" then "" else tab n ++ l)

def rawDoc (n : Node) : List String :=
  let value := (n.kid "annotation" |>.kid "documentation").value
  if value.isEmpty then [] else
    (value.splitOn "\n").map fun l => "// " ++ l.trimAsciiStart.toString ++ " "

def rawSimple (pub : Bool) (n : Node) (name : String) (d := 1) : List String :=
  let enums := (n.kid "restriction").kids "enumeration"
  let vals := enums.flatMap fun e =>
    let v := e.attr "value"
    [tab (d+3)] ++ rawDoc e ++
      [tab (d+3) ++ name ++ ident v pub ++ " " ++ name ++ " = \"" ++ v.replace "\"" "\\\"" ++ "\" "]
  let con := if vals.isEmpty then [] else
    [tab d ++ "const (",tab (d+1),tab (d+2)] ++ vals ++ [tab (d+1),tab d ++ ")",tab d]
  let beginLines := if d == 1 then space [2,1] ++ [if (rawDoc n).isEmpty then tab 1 else "\t "] ++ rawDoc n ++ space [1] else space [4]
  let tailLines := if d == 1 then [if (n.kids "restriction").isEmpty then "\t" else "    ","","\t"] else space [4,3,4]
  beginLines ++ [tab (d+1) ++ "type " ++ name ++ " " ++ simpleType n] ++ tailLines ++ con ++
    (if d == 1 then space [0,1] else [])

def rawFields (ctx : Context) (c : Node) (d : Nat) : List String :=
  let seqs := c.kids "sequence"
  let field := fun (e : Node) =>
    let val := elementLine ctx "\t\t\t" e (fun _ => "struct {\n\t}")
    let line := ((val.splitOn "\n").getLast?).getD ""
    let lines := if !(e.attr "ref").isEmpty then [line]
      else if !e.typ.isEmpty then space [2,3] ++ rawDoc e ++ [line ++ " "]
      else space [2,3,4] ++ [val] ++ space [3,2]
    space [2] ++ lines ++ space [2,1]
  let group := fun (ns : List Node) => [tab d,"\t"] ++ ns.flatMap field ++ [""]
  let anyLines := (seqs.flatMap (·.kids "any")).flatMap fun _ =>
    ["\t\tItems     []string `xml:\",any\" json:\"items,omitempty\"`","\t"]
  let attrs := (c.kids "attribute").flatMap fun a =>
    space [2,2] ++ [attrLine ctx a "\t\t\t"] ++ space [2,1]
  group (seqs.flatMap (·.kids "element")) ++ space [d,1] ++ anyLines ++ [""] ++
    group ((c.kids "choice").flatMap (·.kids "element")) ++
    group ((seqs.flatMap (·.kids "choice")).flatMap (·.kids "element")) ++
    group ((c.kids "all").flatMap (·.kids "element")) ++
    [tab d,"    ","\t"] ++ attrs ++ [""]

def xmlLine (ctx : Context) (name : String) :=
  tab 5 ++ "XMLName xml.Name `xml:\"" ++ ctx.ns ++ " " ++ name ++ "\"`"

def rawElement (ctx : Context) (n : Node) : List String :=
  let name := ident n.name ctx.pub
  let head := tab 4 ++ "type " ++ name ++ " "
  let t := goType n.typ
  let middle := if !n.typ.isEmpty then
      if t == name then [] else
        let extra := aliasMethods name t
        let funcs := if extra == "" then [] else indentLines 5 extra.trimAscii.toString ++ [tab 4]
        [head ++ t,tab 4] ++ funcs ++ [tab 3]
    else if !(n.kids "complexType").isEmpty then
      [head ++ "struct {",xmlLine ctx n.name,tab 5] ++ rawFields ctx (n.kid "complexType") 6 ++
      [tab 5,tab 4 ++ "}"] ++ space [3,3,3]
    else if !(n.kids "simpleType").isEmpty then
      space [3,3,4] ++ rawSimple ctx.pub (n.kid "simpleType") name 4 ++ [tab 3]
    else space [3,3]
  space [2,2,2,3,3] ++ middle ++ space [2,1]

def rawSchema (ctx : Context) (els : List Node) (s : Node) : List String :=
  let simples := (s.kids "simpleType").flatMap fun n => rawSimple ctx.pub n (ident n.name ctx.pub)
  let structs := (s.kids "complexType").flatMap fun c =>
    let tag := namedFor els c.name
    let xml := if tag.isEmpty then [] else [xmlLine ctx tag,tab 4]
    space [2,2,2] ++ [tab 3 ++ "type " ++ ident c.name ctx.pub ++ " struct {"] ++
      space [4,4] ++ xml ++ space [0,4] ++ rawFields ctx c 5 ++
      [tab 4,tab 3 ++ "}"] ++ space [2,1]
  space [1,0,1] ++ simples ++ space [0,1] ++ (s.kids "element").flatMap (rawElement ctx) ++
    space [0,1] ++ structs

def rawMethod (m : Method) : List String :=
  let faults := if m.faults.isEmpty then [] else
    ["\t\t\t// Error can be either of the following types:","\t\t\t// "] ++
    m.faults.map (fun f => "\t\t\t//   - " ++ f)
  let docLine := "\t\t\t" ++ if m.docs.isEmpty then "" else "/* " ++ m.docs ++ " */"
  let sigLine := fun flag => tab 3 ++ (signature m flag).replace "(" " (" |>.replace ")  (" ") ("
  space [3,3,3,3,0,3,3] ++ faults ++ [docLine, sigLine false,tab 3,sigLine true] ++ space [3,2]

def rawPort (s : Service) : List String :=
  let body := [tab 1 ++ "type " ++ s.priv ++ " struct {","\t\tclient *soap.Client","\t}","",
    "\tfunc New" ++ s.name ++ "(client *soap.Client) " ++ s.name ++ " {",
    "\t\treturn &" ++ s.priv ++ "{","\t\t\tclient: client,","\t\t}","\t}","","\t"]
  let funcs := s.methods.flatMap fun m =>
    let code := methodImpl s.priv m
    let raw := (code.replace (") " ++ m.name ++ "(") (") " ++ m.name ++ " (")).replace
      (") " ++ m.name ++ "Context(") (") " ++ m.name ++ "Context (")
    space [2,2,2] ++ indentLines 2 raw ++ ["","\t"]
  space [1,1,0] ++ ["\ttype " ++ s.name ++ " interface {","\t\t"] ++
    s.methods.flatMap rawMethod ++ ["\t}",""] ++ body ++ funcs

def layout (head : String) (o : Options) (root : Node) (schemas : List Node) (ss : List Service) : String :=
  let els := (schemas.flatMap descend).filter (·.has "element")
  let sections := schemas.flatMap fun s =>
    rawSchema ⟨s.attr "targetNamespace",o.exportTypes,schemas,s.attrs ++ root.attrs⟩ els s
  let gaps := List.replicate ((if ss.isEmpty then 1 else 2) + schemas.length) ""
  String.intercalate "\n" <| [head] ++ List.replicate 17 "" ++ sections ++ gaps ++
    List.intercalate [""] (ss.map rawPort) ++ ["",""]

end Ws.Raw
