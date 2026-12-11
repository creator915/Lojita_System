import Std
import Ag.DebugTree
import Ag.DebugExpr
import Ag.DebugStmt
namespace Ag.DebugData
open Ag.DebugTree Ag.DebugExpr Ag.DebugStmt

def fromRange (k : String) (lo hi : Nat) : N := .mk k lo hi true "" []

private def region (k : String) (gs : List G) := fromRange k (gs.headD default).lo (gs.getLastD default).hi

private def jsonValue (p : Parser) (c : Ctx) (gs : List G) : N :=
  let g := gs.headD default
  if gs.isEmpty then skipN else
  if g.s == "{" then wrap "object" g (separated (p "jsonPair") [","] g.inside)
  else if g.s == "[" then wrap "array" g (separated (p "json") [","] g.inside)
  else if isQuote g.s || isNum g.s || ["true","false","null"].contains g.s then scalar c g
  else if g.s == "-" && gs.length == 2 && isNum (lastS gs) then region "number" gs
  else node "ERROR" [region ("UNEXPECTED '" ++ String.ofList (g.s.toList.take 1) ++ "'") gs]

private def jsonPair (p : Parser) (gs : List G) : N :=
  let (key,vr) := splitAtS gs ":"
  if vr.isEmpty then p "json" key else
  let v := p "json" (vr.drop 1)
  let k := p "json" key
  if v.k == "ERROR" then node "ERROR" ([k,anon (vr.headD default)] ++ v.ns)
  else node "pair" [k.asF "key",anon (vr.headD default),v.asF "value"]

private def yamlFlow (p : Parser) (gs : List G) : N :=
  if gs.isEmpty then skipN else
  let g := (gs.headD default)
  let s := g.s
  let k := if isNum s then (if s.contains '.' then "float_scalar" else "integer_scalar")
           else if ["true","false"].contains s.toLower then "boolean_scalar"
           else if ["null","~"].contains s.toLower then "null_scalar" else "string_scalar"
  node "flow_node" [if g.s == "{" then wrap "flow_mapping" g (separated (p "yamlFlowPair") [","] g.inside)
    else if g.s == "[" then wrap "flow_sequence" g (separated (p "yamlFlow") [","] g.inside)
    else if isQuote s then
      let q := String.ofList (s.toList.take 1)
      node (if q == "'" then "single_quote_scalar" else "double_quote_scalar")
        [leaf q ⟨q,g.lo,g.lo+1⟩ false,leaf q ⟨q,g.hi-1,g.hi⟩ false]
    else node "plain_scalar" [region k gs]]

private def yamlPair (p : Parser) (flow : Bool) (gs : List G) : N :=
  let (key,value) := splitAtS gs ":"
  node (if flow then "flow_pair" else "block_mapping_pair")
    [onSub p "yamlFlow" key "key",if value.isEmpty then skipN else anon (value.headD default),
     onSub p "yamlFlow" (value.drop 1) "value"]

private def yamlDoc (c : Ctx) (p : Parser) (gs : List G) : List N :=
  if gs.isEmpty then [] else
  let n :=
    if hasS gs ":" then node "block_node" [node "block_mapping" ((segments c gs).map (yamlPair p false))]
    else if headS gs == "-" then node "block_node" [node "block_sequence" ((segments c gs).map fun xs =>
      node "block_sequence_item" [anon (xs.headD default),onSub p "yamlFlow" (xs.drop 1)])]
    else yamlFlow p gs
  [node "document" [n]]

private def cssSelector (p : Parser) (gs : List G) : N :=
  if gs.isEmpty then skipN else
  let (base,cls) := gs.span (fun g => ![".","#",":"].contains g.s)
  if cls.isEmpty then region "tag_name" base else
  let k := if headS cls == "." then "class_selector" else if headS cls == "#" then "id_selector" else "pseudo_class_selector"
  let member := if k == "id_selector" then region "id_name" (cls.drop 1) else node "class_name" [region "identifier" (cls.drop 1)]
  node k [onSub p "cssSelector" base,anon (cls.headD default),member]

private def cssDecl (gs : List G) : N :=
  let (name,val) := splitAtS gs ":"
  let endSemi := lastS val == ";"
  let vs := if endSemi then (val.drop 1).dropLast else val.drop 1
  node "declaration" ([region "property_name" name,if val.isEmpty then skipN else anon (val.headD default)] ++
    (vs.map fun g => idn g (if isNum g.s then "integer_value" else "plain_value")) ++
    (if endSemi then [anon (val.getLastD default)] else []))

private def cssRule (c : Ctx) (p : Parser) (gs : List G) : N :=
  if lastS gs == "{" then
    let b := (gs.getLastD default)
    node "rule_set" [node "selectors" (separated (p "cssSelector") [","] gs.dropLast),
      wrap "block" b ((segments c b.inside).map cssDecl)]
  else if lastS gs == ";" && hasS gs ":" then cssDecl gs
  else node "ERROR" [cssSelector p gs]

private def jsxExpr (p : Parser) (g : G) := wrap "jsx_expression" g [onSub p "expr" g.inside]

private def attrVal (c : Ctx) (p : Parser) (g : G) : N :=
  if c.js then (if g.s == "{" then jsxExpr p g else p "expr" [g])
  else if isQuote g.s then
    let n := scalar c g
    node "quoted_attribute_value" (n.ns.map fun x => if x.named then x.asK "attribute_value" else x)
  else fromRange "attribute_value" g.lo g.hi

private def attrs (c : Ctx) (p : Parser) : List G → List N
  | [] => []
  | key::eq::v::rest =>
    if eq.s == "=" then
      let n := node (if c.js then "jsx_attribute" else "attribute")
        [idn key (if c.js then "property_identifier" else "attribute_name"),anon eq,attrVal c p v]
      n.asF (if c.js then "attribute" else "") :: attrs c p rest
    else
      let n := if c.js && key.s == "{" then jsxExpr p key else node (if c.js then "jsx_attribute" else "attribute")
        [idn key (if c.js then "property_identifier" else "attribute_name")]
      n.asF (if c.js then "attribute" else "") :: attrs c p (eq :: v :: rest)
  | key::rest =>
    let n := if c.js && key.s == "{" then jsxExpr p key else node (if c.js then "jsx_attribute" else "attribute")
      [idn key (if c.js then "property_identifier" else "attribute_name")]
    n.asF (if c.js then "attribute" else "") :: attrs c p rest

private def joinDashes : Nat → List G → List G
  | 0,gs => gs
  | _+1,[] => []
  | f+1,a::b::d::rest =>
    if b.s == "-" && a.hi == b.lo && b.hi == d.lo && isId a.s then
      joinDashes f (.atom ⟨a.s ++ "-" ++ d.s,a.lo,d.hi⟩ :: rest)
    else a :: joinDashes f (b::d::rest)
  | _+1,gs => gs

private def mkTag (c : Ctx) (p : Parser) (gs : List G) : N :=
  let fst := gs.headD default
  let term := gs.getLastD default
  let cls := fst.s == "</"
  let self := term.s == "/>"
  let gd := joinDashes gs.length (gs.drop 1).dropLast
  let k := if c.js then (if cls then "jsx_closing_element" else if self then "jsx_self_closing_element" else "jsx_opening_element")
    else (if cls then "end_tag" else if self then "self_closing_tag" else "start_tag")
  let name := gd.headD default
  let n := if gd.isEmpty then skipN else (idn name (if c.js then "identifier" else "tag_name")).asF (if c.js then "name" else "")
  node k ([anon fst,n] ++ attrs c p (gd.drop 1) ++ [anon term])

private def textN (c : Ctx) (l h : Nat) : List N :=
  let s := sub c.src l h
  if c.js then (if s.isEmpty then [] else [fromRange "jsx_text" l h])
  else if s.trimAscii.isEmpty then [] else
    let start := l + (s.utf8ByteSize - s.trimAsciiStart.toString.utf8ByteSize)
    [fromRange "text" start (l + s.trimAsciiEnd.toString.utf8ByteSize)]

private def markupTokens (c : Ctx) (p : Parser) : Nat → Nat → List G → List N
  | 0,_,_ => []
  | _+1,pos,[] => textN c pos c.src.utf8ByteSize
  | f+1,pos,gs@(g :: rest) =>
    if ["<","</"].contains g.s then
      let (mid,tailT) := rest.span (fun t => ![">","/>"].contains t.s)
      let tag := mkTag c p (g :: mid ++ tailT.take 1)
      textN c pos g.lo ++ [tag] ++ markupTokens c p f tag.hi (tailT.drop 1)
    else if c.js && g.s == "{" then textN c pos g.lo ++ [jsxExpr p g] ++ markupTokens c p f g.hi rest
    else
      let (_,next) := gs.span (fun t => !["<","</"].contains t.s && !(c.js && t.s == "{"))
      match next with
      | [] => textN c pos (gs.getLastD default).hi
      | t::_ => textN c pos t.lo ++ markupTokens c p f t.lo next

private def reduceTags (c : Ctx) (ns : List N) : List N :=
  let (rev,st) := ns.foldl (fun (st : List N × List (N × List N)) n =>
    if ["start_tag","jsx_opening_element"].contains n.k then
      if !c.js && ["area","base","br","col","embed","hr","img","input","link","meta","param","source","track","wbr"].contains
          ((n.ns[1]?.map (·.text c)).getD "").toLower then
        (node "element" [n] :: st.1,st.2)
      else ([],(n,st.1) :: st.2)
    else if ["end_tag","jsx_closing_element"].contains n.k then
      match st.2 with
      | [] => (n :: st.1,[])
      | (op,outer)::r =>
        let k := if c.js then "jsx_element" else "element"
        let cs := [op.asF (if c.js then "open_tag" else "")] ++ st.1.reverse ++ [n.asF (if c.js then "close_tag" else "")]
        (node k cs :: outer,r)
    else ((if n.k == "self_closing_tag" then node "element" [n] else n) :: st.1,st.2)) ([],[])
  (st.foldl (fun acc (op,outer) => node (if c.js then "jsx_element" else "element") (op::acc.reverse) :: outer) rev).reverse

def markup (c : Ctx) (p : Parser) (gs : List G) : List N :=
  if gs.isEmpty then [] else
  -- Tag and text coordinates are relative to the entire query, including expression contexts.
  let stop := (gs.getLastD default).hi
  let ctx := { c with src := sub c.src 0 stop }
  reduceTags ctx (markupTokens ctx p (gs.length+1) (gs.headD default).lo gs)

private def badHtml (c : Ctx) (gs : List G) : List N :=
  let chars := ["<","</",">","/>","="]
  let chunk := fun (xs : List G) =>
    let k := "UNEXPECTED '" ++ String.ofList ((headS xs).toList.take 1) ++ "'"
    let n := region k xs
    if xs.length == 1 && isQuote (headS xs) then
      let q := String.ofList ((headS xs).toList.take 1)
      let ch := String.ofList (((n.text c).toList.drop 1).take 1)
      [leaf q ⟨q,n.lo,n.lo+1⟩ false, fromRange ("UNEXPECTED '" ++ ch ++ "'") (n.lo+1) (n.hi-1),
       leaf q ⟨q,n.hi-1,n.hi⟩ false]
    else [n]
  let (rev,cur) := gs.foldl (fun (st : List N × List G) g =>
    if chars.contains g.s then (anon g :: (if st.2.isEmpty then st.1 else (chunk st.2.reverse).reverse ++ st.1),[])
    else (st.1,g::st.2)) ([],[])
  let ns := rev.reverse ++ (if cur.isEmpty then [] else chunk cur.reverse)
  if lastS gs == "/>" then [node "ERROR" ([ns.headD skipN,node "ERROR" ((ns.drop 1).dropLast),ns.getLastD skipN])]
  else [node "ERROR" ns]

private def shArg (g : G) :=
  if g.s.startsWith "$" && g.s.length > 1 then
    node "simple_expansion" [leaf "$" ⟨"$",g.lo,g.lo+1⟩ false,fromRange "variable_name" (g.lo+1) g.hi]
  else idn g "word"

private def shCmd (gs : List G) : N :=
  let g := gs.headD default
  node "command" ((node "command_name" [shArg g]).asF "name" :: (gs.drop 1).map (fun a => (shArg a).asF "argument"))

def runData (c : Ctx) (p : Parser) (mode : String) (gs : List G) : Option N :=
  match mode with
  | "json" => some (jsonValue p c gs)
  | "jsonPair" => some (jsonPair p gs)
  | "yamlFlow" => some (yamlFlow p gs)
  | "yamlFlowPair" => some (yamlPair p true gs)
  | "cssSelector" => some (cssSelector p gs)
  | "jsx" => some ((markup c p gs).headD skipN)
  | "stmtList" =>
    match c.lang with
    | "html" => some (node "statements" (if c.raw && headS gs == "<" && gs[1]?.any (fun g => g.s.startsWith "$") then badHtml c gs else markup c p gs))
    | "json" =>
      let ns := if isId (headS gs) && !["true","false","null"].contains (headS gs) then [jsonValue p c gs]
                else if headS gs == "-" && gs.length == 2 then [jsonValue p c gs]
                else gs.map (fun g => jsonValue p c [g])
      some (node "statements" ns)
    | "yaml" => some (node "statements" (yamlDoc c p gs))
    | "css" => some (node "statements" ((segments c gs).map (cssRule c p)))
    | "bash" => some (node "statements" ((segments c gs).map shCmd))
    | _ => none
  | _ => none

end Ag.DebugData
