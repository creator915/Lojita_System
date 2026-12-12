import Solar.Types
import Solar.Lex
import Solar.Ast
import Solar.Abi
import Solar.Validate
namespace Solar.Sema
open Solar.Types Solar.Ast Solar.Lex Solar.Abi Solar.Validate

def builtins := ["this","super","msg","tx","block","abi","assert","require","revert",
  "keccak256","sha256","ripemd160","ecrecover","selfdestruct","addmod","mulmod","gasleft",
  "blockhash","blobhash","_","unicode","hex","from","Error","Panic","wrap","unwrap"]

def isDefinedType (w : World) (c : Contract) (v : String) : Bool :=
  elementary v || v == "mapping" || v.startsWith "function" ||
  (getContract w v).isSome || (getDef w c v).isSome

def refType (w : World) (c : Contract) (p : Param) : Bool :=
  ["string","bytes","mapping"].contains p.ty.val || !p.dims.isEmpty ||
    match getDef w c p.ty.val with
    | some (_,m) => m.kind == "struct"
    | none => false

def dataLocation (w : World) (c : Contract) (m : Member) (p : Param) (out : Bool) : List Diag := Id.run do
  let marked := {p.ty with stop:=p.ty.stop + (String.join (p.dims.map fun d => "[" ++ d ++ "]")).length + (if p.loc == "" then 0 else p.loc.length+1)}
  let span := between m.span.src p.ty (if p.name.val == "" then marked else p.name)
  if !refType w c p then
    if p.loc != "" then return [err span "data location can only be specified for array, struct or mapping types"]
    return []
  let publicFn := ["public","external"].contains m.vis && c.kind != "library"
  let ctor := m.kind == "constructor"
  let loc := p.loc
  if loc == "memory" || (loc == "storage" && !publicFn) || (loc == "calldata" && !ctor) then return []
  let kind := if m.vis == "" then "" else m.vis ++ " "
  let allowed := if ctor then "`memory` or `storage`" else if publicFn then "`memory` or `calldata`" else "`memory`, `storage`, or `calldata`"
  let desc := "data location must be " ++ allowed ++ " for " ++ kind ++ "function " ++ (if out then "return " else "") ++ "parameter"
  if loc == "" then return [err span "expected data location" [{msg:=desc}]]
  return [err span ("invalid data location " ++ q loc) [{msg:=desc ++ ", but got " ++ q loc}]]

def checkLiteral (src : Source) (ty : String) (t : Tok) : List Diag := Id.run do
  if !elementary ty then return []
  let exp := canonical ty
  let s := t.val
  let found := if ["true","false"].contains s && ty != "bool" then "bool"
    else if strLit s && ty != "string" && !ty.startsWith "bytes" then "utf8_string_literal[" ++ toString (s.utf8ByteSize-2) ++ "]"
    else if num s && ty == "bool" then "int_literal[" ++ toString ((s.toNat?.getD 0).log2+1) ++ "]" else ""
  if found == "" then return []
  return [{span:=some (t.span src),msg:="mismatched types",label:="expected " ++ q exp ++ ", found " ++ q found}]

def resolveBody (o : Options) (w : World) (c : Contract) (m : Member) (symbols : List String) (params : List Tok) : List Diag := Id.run do
  let body := (m.body.getD []).toArray
  let src := m.span.src
  let mut locals := params
  let mut ds := []
  let mut depth := 0
  let mut asmDepth := none
  let mut uncheckedStart := none
  let mut types := (m.inputs ++ m.outputs).map fun p => (p.name.val,p.ty.val)
  for i in [:body.size] do
    let t := body[i]?.getD default
    let k := t.val
    let last := if i == 0 then default else body[i-1]?.getD default
    let next := body[i+1]?.getD default
    let before := if i < 2 then "" else (body[i-2]?.getD default).val
    if k == "assembly" then asmDepth := some depth
    if k == "{" then depth := depth + 1
    if k == "}" then
      depth := depth - 1
      if asmDepth == some depth then asmDepth := none
      if uncheckedStart == some depth then uncheckedStart := none
    if asmDepth.isSome then continue
    if k == "unchecked" then
      if uncheckedStart.isSome then
        let close := ((body.extract i body.size).find? (·.val == "}")).getD next
        ds := err (between src t close) "`unchecked` blocks cannot be nested"::ds
      else uncheckedStart := some depth
    if k == "=" && o.unstable.contains "typeck" && (body[i+2]?.getD default).val == ";" then
      let ty := (types.lookup last.val).getD ""
      ds := checkLiteral src ty next ++ ds
    if !ident k || keyword k || last.val == "." || next.val == ":" then continue
    let decl := elementary last.val || ["calldata","memory","storage"].contains last.val ||
      (last.val == "]" && ["=",";",",",")"].contains next.val) ||
      (ident last.val && !keyword last.val && !["revert","emit","return","new","delete","unicode","hex"].contains last.val && ["=",";",",",")"].contains next.val)
    if decl then
      if let some prev := locals.find? (·.val == k) then
        if depth == 0 && !["for","catch"].contains before then ds := dup src t prev::ds
      locals := t::locals
      types := (k,last.val)::types
      if ["string","bytes"].contains last.val then
        let stop := ((body.extract i body.size).find? (·.val == ";")).getD t
        ds := err ⟨src,last.start,stop.start⟩ "expected data location" [{msg:="data location must be `memory`, `storage`, or `calldata` for variable"}]::ds
      continue
    if builtins.contains k || symbols.contains k || locals.any (·.val == k) then continue
    if isDefinedType w c k then continue
    ds := unknown src t::ds
  return ds.reverse

def resolveMember (o : Options) (w : World) (c : Contract) (m : Member) (symbols : List String) : List Diag := Id.run do
  if ["pragma","enum","using"].contains m.kind then return []
  if m.kind == "struct" && m.inputs.any (fun p => p.ty.val == m.name.val && !p.dims.contains "") then
    return [err m.span "recursive struct definition"]
  let src := m.span.src
  let mut ds := []
  let mut names : List Tok := []
  let mut locs := []
  for (ps,out) in [(m.inputs,false),(m.outputs,true)] do
    for p in ps do
      let ty := p.ty.val
      let invisible := (getContract w ty).isSome && !symbols.contains ((ty.splitOn ".").headD "")
      if invisible || !isDefinedType w c ty then ds := unknown src p.ty :: ds
      else if functions.contains m.kind then
        locs := locs ++ dataLocation w c m p out
        if ["public","external"].contains m.vis && c.kind != "library" then
          let directMapping := ty == "mapping" || (match getDef w c ty with
            | some (_,s) => s.inputs.any (·.ty.val == "mapping")
            | none => false)
          if directMapping then
            locs := locs ++ [err (p.ty.span src) "types containing mappings cannot be parameter or return types of public functions"]
      if functions.contains m.kind || m.kind == "struct" then
        if p.name.val != "" then
          if let some prev := names.find? (·.val == p.name.val) then ds := dup src p.name prev :: ds
          names := p.name::names
      for d in p.dims do
        if d == "0" then ds := err ⟨src,p.ty.stop+1,p.ty.stop+2⟩ "array length must be greater than zero"::ds
  if functions.contains m.kind then
    for modif in m.mods do
      if !keyword modif.val && !symbols.contains modif.val then ds := unknown src modif::ds
  if m.kind == "variable" then
    if m.vis == "public" && (getter w c m).outputs.isEmpty then
      ds := err m.span "getter must return at least one value" [noteAt "the struct has all its members omitted, therefore the getter cannot return any values" ((m.outputs.headD default).ty.span src)]::ds
    if o.unstable.contains "typeck" then
      if let some [t] := m.body then ds := checkLiteral src (m.outputs.headD default).ty.val t ++ ds
  let errs := resolveBody o w c m symbols names
  return ds.reverse ++ errs ++ locs

def storageSize (w : World) (c : Contract) : Nat → Param → Nat
  | 0,_ => 1
  | n+1,p =>
    let base := match getDef w c p.ty.val with
      | some (_,m) => if m.kind == "struct" then 1 + (m.inputs.map (storageSize w c n)).sum else 1
      | _ => 1
    p.dims.foldl (fun a d => if d.isEmpty then 1 else a*((constant w c d).toNat?.getD 1)) base

def storageNote (w : World) (c : Contract) : Diag := Id.run do
  let mut n := 0
  for owner in lineage w c do
    for m in varsOf owner.members do
      if m.has "constant" || m.has "immutable" || m.has "transient" then continue
      if !m.inputs.isEmpty then n := n+1 else n := n + storageSize w c 12 (m.outputs.headD default)
  return {level:="note",span:=some (c.name.span c.span.src),msg:=c.span.src.file ++ ":" ++ c.name.val ++ " requires a maximum of " ++ toString n ++ " storage slots"}

def analyze (o : Options) (w : World) (us : List UnitAst) : List Diag := Id.run do
  let mut ds := validate o us
  if !ds.isEmpty || o.stop != "" then return ds
  let declarations := checkUnits o w us
  let duplicate := fun (d : Diag) => d.msg.endsWith "parameter types declared twice"
  ds := declarations.filter fun d => !duplicate d
  if ds.any (·.msg.startsWith "declaration ") then return ds
  for u in us do
    let global := visibleNames us u
    let empty : Contract := {name:={},kind:="",span:=⟨u.src,0,0⟩}
    for m in u.globals do
      ds := ds ++ resolveMember o w empty m global
    for c in u.contracts do
      let symbols := global ++ ((lineage w c).flatMap (·.members)).map (·.name.val)
      for m in c.members do
        ds := ds ++ resolveMember o w c m symbols
  if !ds.isEmpty then return ds
  if !declarations.isEmpty then return declarations
  for c in w.contracts do ds := ds ++ overrides w c
  if o.unstable.contains "print-max-storage-sizes" then ds := ds ++ w.contracts.map (storageNote w)
  return ds

end Solar.Sema
