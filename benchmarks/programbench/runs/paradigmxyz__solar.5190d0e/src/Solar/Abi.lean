import Solar.Types
import Solar.Ast
import Solar.Keccak
namespace Solar.Abi
open Solar.Types Solar.Ast

structure World where
  contracts : List Contract
  globals : List Member
  aliases : List (String × String)
  deriving Inhabited

def build (units : List UnitAst) : World :=
  ⟨units.flatMap (·.contracts),units.flatMap (·.globals),
    units.flatMap fun u => u.imports.flatMap fun i => i.names.map fun (n,a) => (a.val,n.val)⟩

def actual (w : World) (s : String) := (w.aliases.lookup s).getD s

def getContract (w : World) (s : String) : Option Contract :=
  let key := actual w ((s.splitOn ".").getLast?.getD s)
  w.contracts.find? (·.name.val == key)

def lineage (w : World) (c : Contract) : List Contract := Id.run do
  let mut todo := [c]
  let mut seen := []
  let mut result := []
  for _ in [:1 + w.contracts.length + (w.contracts.map (·.bases.length)).sum] do
    let t::ts := todo | break
    todo := ts
    if seen.contains t.name.val then continue
    seen := t.name.val::seen
    result := t::result
    todo := (t.bases.reverse.filterMap fun b => getContract w b.val) ++ todo
  return result.reverse

def isTypeDef (m : Member) := ["struct","enum","type"].contains m.kind

def getDef (w : World) (c : Contract) (s : String) : Option (String × Member) := Id.run do
  let path := (s.splitOn ".").reverse
  let key := actual w (path.headD s)
  let cs := if path.length > 1 then (getContract w (path[1]?.getD "")).toList else lineage w c
  for owner in cs do
    if let some m := owner.members.find? fun x => isTypeDef x && x.name.val == key then
      return some (owner.name.val ++ "." ++ key,m)
  if let some m := w.globals.find? fun x => isTypeDef x && x.name.val == key then return some (key,m)
  return none

def constant (w : World) (c : Contract) (s : String) : String := Id.run do
  if s.isEmpty then return ""
  if let some n := (s.replace "_" "").toNat? then return toString n
  let mut val := s
  if let some m := (c.members ++ w.globals).find? fun m => m.has "constant" && m.name.val == s then
    val := String.join ((m.body.getD []).map (·.val))
  for op in ["+","-","**","*","/"] do
    if let [x,y] := val.splitOn op then
      if let some a := x.toNat? then
        if let some b := y.toNat? then
          return toString (match op with
            | "+" => a+b
            | "-" => a-b
            | "**" => a^(min b 256)
            | "*" => a*b
            | _ => a/b)
  return val

def canonical (s : String) : String :=
  if ["uint","int"].contains s then s ++ "256" else if ["fixed","ufixed"].contains s then s ++ "256x0" else s

structure Encoding where
  abi : String
  internal : String
  sig : String
  components : List String := []
  deriving Inhabited

def jsonParam (ev : Bool) (p : Param) (t : Encoding) : String :=
  obj <| [("name",quote p.name.val),("type",quote t.abi)] ++
    (if ev then [("indexed",toString p.indexed)] else []) ++
    [("internalType",quote t.internal)] ++
    (if t.components.isEmpty then [] else [("components",arr t.components)])

def encode (w : World) (c : Contract) : Nat → Param → Encoding
  | 0, _ => ⟨"tuple","tuple","()",[]⟩
  | n+1, p =>
    let s := canonical p.ty.val
    let tail := String.join (p.dims.map fun d => "[" ++ constant w c d ++ "]")
    let base : Encoding :=
      if s == "address payable" then ⟨"address",s,"address",[]⟩
      else if s.startsWith "function" then ⟨"function",s,"function",[]⟩
      else match getDef w c s with
      | some (q,m) =>
        match m.kind with
        | "enum" => ⟨"uint8","enum " ++ q,"uint8",[]⟩
        | "struct" =>
          let owner := (getContract w ((q.splitOn ".").headD "")).getD c
          let parts := m.inputs.map fun f =>
            let enc := encode w owner n f
            (jsonParam false f enc,enc.sig)
          ⟨"tuple","struct " ++ q,"(" ++ String.intercalate "," (parts.map Prod.snd) ++ ")",parts.map Prod.fst⟩
        | _ =>
          let u := canonical (m.outputs.headD default).ty.val
          ⟨u,q,u,[]⟩
      | none => match getContract w s with
        | some contract => ⟨"address","contract " ++ contract.name.val,"address",[]⟩
        | none => ⟨s,s,s,[]⟩
    {base with abi:=base.abi ++ tail,internal:=base.internal ++ tail,sig:=base.sig ++ tail}

def getter (w : World) (c : Contract) (m : Member) : Member :=
  let ty := m.outputs.headD default
  let indexes : List Param := ty.dims.map fun _ => {ty:={val:="uint256"}}
  let out := match getDef w c ty.ty.val with
    | some (_,d) => if d.kind == "struct" then d.inputs.filter (fun p => p.dims.isEmpty && p.ty.val != "mapping")
                    else [{ty with dims:=[]}]
    | _ => [{ty with dims:=[]}]
  {m with kind:="function",inputs:=m.inputs ++ indexes,outputs:=out,mods:={val:="view"}::m.mods}

structure Item where
  kind : String
  name : String
  json : String
  sig : String

def formatItem (w : World) (c : Contract) (m : Member) : Item :=
  let kind := m.kind
  let name := m.name.val
  let isEvent := kind == "event"
  let fn := kind == "function"
  let args := m.inputs.map fun p =>
    let enc := encode w c 16 p
    (jsonParam isEvent p enc, enc.sig)
  let inputs := arr (args.map Prod.fst)
  let sig := name ++ "(" ++ String.intercalate "," (args.map Prod.snd) ++ ")"
  let mutability := ("stateMutability",quote m.mutability)
  let rest := if fn || isEvent || kind == "error" then
      [("name",quote name),("inputs",inputs)] ++
      (if isEvent then [("anonymous",toString (m.has "anonymous"))]
       else if fn then [("outputs",arr (m.outputs.map fun p => jsonParam false p (encode w c 16 p))),mutability]
       else [])
    else if kind == "constructor" then [("inputs",inputs),mutability]
    else [mutability]
  ⟨kind,name,obj (("type",quote kind)::rest),sig⟩

def collect (w : World) (c : Contract) : List Item := Id.run do
  let mut seen := []
  let mut result := []
  for base in lineage w c do
    for m in base.members do
      if m.kind == "constructor" && base.name.val != c.name.val then continue
      if ["function","variable"].contains m.kind && !["public","external"].contains m.vis then continue
      if !["constructor","fallback","receive","event","error","function","variable"].contains m.kind then continue
      let m := if m.kind == "variable" then getter w base m else m
      let item := formatItem w base m
      let key := (item.kind,item.sig)
      if seen.contains key && item.kind != "event" then continue
      seen := key::seen
      result := item::result
  return result.reverse.mergeSort fun a b => a.kind < b.kind || (a.kind == b.kind && a.name ≤ b.name)

def contractJson (o : Options) (w : World) (c : Contract) : String := Id.run do
  let items := collect w c
  let mut fields := []
  if o.abi then fields := [("abi",arr (items.map (·.json)))]
  if o.hashes then
    let sigs := ((items.filter (·.kind == "function")).map (·.sig)).mergeSort
    fields := fields ++ [("hashes",obj (sigs.map fun s => (s,quote (Solar.Keccak.selector s))))]
  return obj fields

def emit (o : Options) (w : World) : String :=
  let cs := w.contracts.map fun c => (c.span.src.file ++ ":" ++ c.name.val, contractJson o w c)
  let fields := if cs.isEmpty then [] else [("contracts",obj (cs.mergeSort fun a b => a.1 ≤ b.1))]
  let json := obj (fields ++ [("version",quote "0.1.8")])
  if o.pretty then prettify json else json

end Solar.Abi
