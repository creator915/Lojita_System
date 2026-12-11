import Ws.Core
import Ws.Names
namespace Ws.Schema
open Ws.Core Ws.Names

def embedded (root : Node) := (root.ws "types").flatMap (·.kids "schema")

def descend : Node → List Node
  | .mk t ns attrs val kids =>
    Node.mk t ns attrs val kids :: kids.flatMap (fun k => descend k)

def validate (s : Node) : Option String := Id.run do
  for n in descend s do
    if n.ns != xsdNS then continue
    for (k,v) in n.attrs do
      if (n.tag == "element" && k == "nillable") ||
         (n.tag == "complexType" && (k == "abstract" || k == "mixed")) then
        let a := v.trimAscii.toString
        if !a.isEmpty && !["true","True","TRUE","t","T","1","0","false","False","FALSE","f","F"].contains a then
          return some ("strconv.ParseBool: parsing \"" ++ a ++ "\": invalid syntax")
  return none

def namedFor (els : List Node) (name : String) : String :=
  let matching := els.filter (fun e => !e.typ.isEmpty && unqual e.typ == name)
  match (matching.map Node.name).eraseDups with
  | [n] => if name == n then "" else n
  | _ => ""

def blocks (ss : List String) : String :=
  String.intercalate "\n\n" (ss.filter (!·.isEmpty))

def members (fields : List String) : String :=
  let body := blocks fields
  if body.isEmpty then "" else
    (if body.trimAsciiStart.toString.startsWith "/" then "\n" else "") ++ body ++ "\n"

def commented (text cm : String) (gap := false) : String :=
  if cm.isEmpty then text else cm ++ (if gap then "\n\n" else "\n") ++ text

def aliasMethods (name t : String) : String :=
  let v := match t with
    | "soap.XSDDateTime" => "xdt"
    | "soap.XSDDate" => "xd"
    | "soap.XSDTime" => "xt"
    | _ => ""
  if v.isEmpty then "" else
    "\n\nfunc (" ++ v ++ " " ++ name ++ ") MarshalXML(e *xml.Encoder, start xml.StartElement) error {\n" ++
    "\treturn " ++ t ++ "(" ++ v ++ ").MarshalXML(e, start)\n}\n\n" ++
    "func (" ++ v ++ " *" ++ name ++ ") UnmarshalXML(d *xml.Decoder, start xml.StartElement) error {\n" ++
    "\treturn (*" ++ t ++ ")(" ++ v ++ ").UnmarshalXML(d, start)\n}"

def simpleType (n : Node) (field := false) : String :=
  let base := (n.kid "restriction").attr "base"
  let item := (n.kid "list").attr "itemType"
  if !base.isEmpty then goType base field
  else if !item.isEmpty then "[]" ++ goType item field
  else if field then "*EmptyString"
  else if !(n.kids "union").isEmpty then "string"
  else "interface{}"

def simpleDecl (n : Node) (name : String) (pub : Bool) : String :=
  let enums := (n.kid "restriction").kids "enumeration"
  let vals := enums.map fun e =>
    let v := e.attr "value"
    let text := "\t" ++ name ++ ident v pub ++ " " ++ name ++ " = \"" ++ v.replace "\"" "\\\"" ++ "\""
    commented text (doc e "\t")
  let constants := if vals.isEmpty then "" else "\n\nconst (\n" ++ members vals ++ ")"
  commented ("type " ++ name ++ " " ++ simpleType n ++ constants) (doc n) true

structure Context where
  ns : String
  pub : Bool
  decls : List Node
  xmlns : Attrs

def resolveAttr (ctx : Context) (n : Node) : String × Node :=
  let ref := n.attr "ref"
  if ref.isEmpty then (ctx.ns,n) else
  let uri := (ctx.xmlns.lookup ("xmlns:" ++ (ref.splitOn ":").headD "")).getD ""
  let found := (ctx.decls.filter (fun d => d.attr "targetNamespace" == uri)).flatMap (·.kids "attribute")
  match found.find? (fun a => a.name == unqual ref) with
  | some a => (uri,a)
  | none => (ctx.ns,n)

def fieldTags (name : String) (att := false) (ns := "") : String :=
  let xml := (if ns.isEmpty then "" else ns ++ " ") ++ name ++ if att then ",attr" else ""
  " `xml:\"" ++ xml ++ ",omitempty\" json:\"" ++ name ++ ",omitempty\"`"

def attrLine (ctx : Context) (n : Node) (ind : String) : String :=
  let (ns,a) := resolveAttr ctx n
  let ty := if !a.typ.isEmpty then goType a.typ true else
    if (a.kids "simpleType").isEmpty then "string" else simpleType (a.kid "simpleType") true
  let field := ind ++ cap (sanitize a.name) ++ " " ++ ty ++ fieldTags a.name true ns
  commented field (doc a ind) true

def elementLine (ctx : Context) (ind : String) (n : Node)
    (render : Node → String) : String :=
  let ref := unqual (n.attr "ref")
  let many := if n.attr "maxOccurs" == "unbounded" then "[]" else ""
  let nilable := ["true","1","TRUE","True","t","T"].contains (n.attr "nillable").trimAscii.toString
  if !ref.isEmpty then
    ind ++ ident ref ctx.pub ++ " " ++ many ++ goType ref true ++ fieldTags ref
  else
    let k := if n.name == "string" then "astring" else n.name
    let left := ind ++ ident k ++ " "
    let right := fieldTags n.name
    if !n.typ.isEmpty then
      commented (left ++ many ++ goType n.typ true nilable ++ right) (doc n ind)
    else if !(n.kids "simpleType").isEmpty then
      left ++ simpleType (n.kid "simpleType") true ++ right
    else left ++ many ++ render (n.kid "complexType") ++ right

def fields (ctx : Context) (ind : String) (n : Node)
    (render : Node → String) : List String :=
  let seqs := n.kids "sequence"
  let choices := n.kids "choice" ++ seqs.flatMap (·.kids "choice") ++ (if n.tag == "extension" then [] else n.kids "all")
  let el := fun e => elementLine ctx ind e render
  let xs := (seqs.flatMap (·.kids "element")).map el
  let rest := (choices.flatMap (·.kids "element")).map el
  let wild := if ind != "\t" || n.tag == "extension" then [] else (seqs.flatMap (·.kids "any")).map fun _ =>
    ind ++ "Items []string `xml:\",any\" json:\"items,omitempty\"`"
  xs ++ wild ++ rest ++ (n.kids "attribute").map (fun a => attrLine ctx a ind)

-- The depth decreases only when entering a nested anonymous complex type;
-- the traversal count of the schema bounds the maximum nesting.
def structText (ctx : Context) (n : Node) (xmlName ind : String) : Nat → String
  | 0 => "struct{}"
  | d+1 =>
    let tab := ind ++ "\t"
    let nested := fun k => structText ctx k "" tab d
    let first := if xmlName.isEmpty then [] else
      [tab ++ "XMLName xml.Name `xml:\"" ++ ctx.ns ++ " " ++ xmlName ++ "\"`"]
    let ext := (n.kid "complexContent").kid "extension"
    let base := ext.attr "base"
    let extFields := if base.isEmpty then [] else
      [tab ++ goType base true] ++ fields ctx tab ext nested
    let simpExt := (n.kid "simpleContent").kid "extension"
    let valType := simpExt.attr "base"
    let simpFields := if valType.isEmpty then [] else
      [tab ++ "Value " ++ goType valType true ++ " `xml:\",chardata\" json:\"-,\"`"] ++
        fields ctx tab simpExt nested
    "struct {\n" ++ members (first ++ extFields ++ simpFields ++ fields ctx tab n nested) ++ ind ++ "}"

def elementDecl (ctx : Context) (n : Node) (depth : Nat) : String :=
  let name := ident n.name ctx.pub
  let head := "type " ++ name ++ " "
  if !n.typ.isEmpty then
    let t := goType n.typ
    if name == t then "" else head ++ t ++ aliasMethods name t
  else if !(n.kids "simpleType").isEmpty then simpleDecl (n.kid "simpleType") name ctx.pub
  else if !(n.kids "complexType").isEmpty then head ++ structText ctx (n.kid "complexType") n.name "" depth
  else ""

def generate (o : Options) (root : Node) (schemas : List Node) : String :=
  let els := (schemas.flatMap descend).filter (·.has "element")
  let depth := els.length + 2
  blocks <| schemas.map fun s =>
    let ctx : Context := ⟨s.attr "targetNamespace", o.exportTypes, schemas, s.attrs ++ root.attrs⟩
    let name := fun (n : Node) => ident n.name ctx.pub
    let simples := (s.kids "simpleType").map (fun n => simpleDecl n (name n) ctx.pub)
    let items := (s.kids "element").map (fun n => elementDecl ctx n depth)
    let complex := (s.kids "complexType").map fun n =>
      "type " ++ name n ++ " " ++ structText ctx n (namedFor els n.name) "" depth
    blocks (simples ++ items ++ complex)

end Ws.Schema
