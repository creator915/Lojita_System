import Solar.Types
import Solar.Ast
import Solar.Lex
namespace Solar.Parser
open Solar.Types Solar.Ast Solar.Lex

structure Cursor where
  src : Source
  rest : List Tok
  prev : Tok := {}
  errors : List Diag := []
  unitAst : UnitAst

abbrev P := ExceptT Unit (StateM Cursor)

def cur : P Tok := do
  let s ← get
  return s.rest.headD {s.prev with val:=""}
def peek : P String := do return (← cur).val
def source : P Source := do return (← get).src
def prev : P Tok := do return (← get).prev
def advance : P Tok := do
  let s ← get
  match s.rest with
  | [] => return {s.prev with val:=""}
  | t::ts => set {s with rest:=ts,prev:=t}; return t
def eat (k : String) : P Bool := do
  if (← peek) != k then return false
  let _ ← advance
  return true
def report (t : Tok) (msg : String) (label := "") (notes : List Note := []) (level := "error") : P Unit := do
  modify fun s => {s with errors:={level,msg,span:=some (t.span s.src),label,notes}::s.errors}
def expected (desc : String) (n := 0) : P Unit := do
  let t ← cur
  let msg := "expected " ++ desc
  report t (msg ++ ", found " ++ found t.val) (if n == 0 then msg else "expected one of " ++ toString n ++ " possible tokens")
  throw ()
def expect (k : String) : P Unit := do
  if !(← eat k) then expected ("`" ++ k ++ "`")
def isName (s : String) := ident s && ((!keyword s && !reserved s) || ["from","case","default","switch","after"].contains s)
def readName : P Tok := do
  let t ← cur
  if !isName t.val then
    report t ("expected identifier, found " ++ found t.val)
    if !ident t.val then throw ()
  advance
def readPath : P Tok := do
  let mut t ← readName
  for _ in (← get).rest do
    if !(← eat ".") then break
    let v ← readName
    t := {t with val:=t.val ++ "." ++ v.val,stop:=v.stop}
  return t

def badItem (global : Bool) : P Unit := do
  let t ← cur
  let what := if global then "global item (pragma, import directive, contract, interface, library, struct, enum, constant, function, modifier, or error definition)" else "contract item (function, variable, struct, or modifier definition)"
  let place := if global then "global" else "contract"
  let link := if global then "sourceUnit" else "contractBodyElement"
  report t ("expected " ++ what ++ ", found " ++ found t.val) "" [{msg:="for a full list of valid " ++ place ++ " items, see <https://docs.soliditylang.org/en/latest/grammar.html#a4.SolidityParser." ++ link ++ ">"}]
  throw ()

def grouped (left right : String) : P (List Tok) := do
  expect left
  let mut depth := 0
  let mut ts := []
  for _ in (← get).rest do
    let t ← advance
    if t.val == right then
      if depth == 0 then return ts.reverse
      depth := depth - 1
    if t.val == left then depth := depth + 1
    ts := t::ts
  if right == "}" then badItem false else expect right
  return []

def simpleName (s : String) : String :=
  if s == "uint" || s == "int" then s ++ "256" else s

def functionTypeArgs : P String := do
  let ts ← grouped "(" ")"
  let mut prevType := false
  for t in ts do
    if prevType && isName t.val then report t "named function type parameters are deprecated" "" [] "warning[6162]"
    prevType := elementary t.val || ["memory","calldata","storage"].contains t.val
  let vs := ts.filterMap fun t => if [",","[","]"].contains t.val || elementary t.val || num t.val then some (simpleName t.val) else none
  return "(" ++ ((String.join vs).replace "," ", ") ++ ")"

def parseSimple : P Param := do
  let mut ty ← cur
  if ← eat "function" then
    let mut s := "function " ++ (← functionTypeArgs)
    for _ in (← get).rest do
      if !["internal","external","payable","view","pure"].contains (← peek) then break
      s := s ++ " " ++ (← advance).val
    for vis in ["external","internal"] do
      for mutability in ["pure","view","payable"] do
        s := s.replace (vis ++ " " ++ mutability) (mutability ++ " " ++ vis)
    if ← eat "returns" then s := s ++ " returns " ++ (← functionTypeArgs)
    ty := {ty with val:=s,stop:=(← prev).stop}
  else if elementary ty.val then
    let _ ← advance
    if ty.val == "address" then
      if ← eat "payable" then ty := {ty with val:="address payable",stop:=(← prev).stop}
  else if ident ty.val then ty ← readPath
  else expected "one of `function`, `mapping`, elementary type name, or path"
  let mut dims := []
  for _ in (← get).rest do
    if (← peek) != "[" then break
    let tokens ← grouped "[" "]"
    dims := String.join (tokens.map (·.val)) :: dims
  return {ty,dims:=dims.reverse}

def parseType : P (Param × List Param) := do
  let mut keys := []
  for _ in (← get).rest do
    if !(← eat "mapping") then break
    expect "("
    let mut key ← parseSimple
    if ident (← peek) then key := {key with name:= ← readName}
    expect "=>"
    keys := key::keys
  let mut v ← parseSimple
  for _ in keys do
    if ident (← peek) then v := {v with name:= ← readName}
    expect ")"
  return (v,keys.reverse)

def asType (v : Param) (keys : List Param) : Param :=
  if keys.isEmpty then v else {ty:={v.ty with val:="mapping"}}

def eofParams : P Unit := expected "one of `)`, `;`, `external`, `internal`, `override`, `payable`, `private`, `public`, `pure`, `returns`, `view`, `virtual`, or `{`" 13

def parseParams (rets := false) : P (List Param) := do
  expect "("
  if !rets then
    if ← eat ")" then return []
  let mut ps := []
  for _ in [:(← get).rest.length+1] do
    if (← peek) == "" then eofParams
    if !ident (← peek) then
      if rets || !ps.isEmpty then expected "one of `function`, `mapping`, elementary type name, or path"
      else expected "one of `)`, `function`, `mapping`, elementary type name, or path"
    let start ← cur
    let (val,keys) ← parseType
    let endPos := (← prev).stop
    let mut p := if keys.isEmpty then val else ({ty:={start with val:="mapping",stop:=endPos}} : Param)
    if ← eat "indexed" then
      p := {p with indexed:=true}
      if ← eat "indexed" then report (← prev) "`indexed` already specified"
    if ["memory","calldata","storage"].contains (← peek) then p := {p with loc:=(← advance).val}
    if isName (← peek) then p := {p with name:= ← readName}
    ps := p :: ps
    if ← eat ")" then break
    if (← peek) == "" then eofParams
    if !(← eat ",") then
      if p.name.val != "" then expected "one of `)` or `,`"
      else if elementary p.ty.val then expected "one of `)`, `,`, `[`, `calldata`, `constant`, `external`, `immutable`, `indexed`, `internal`, `memory`, `override`, `payable`, `private`, `public`, `pure`, `storage`, `transient`, `view`, `virtual`, or identifier" 20
      else expected "one of `)`, `,`, `[`, `calldata`, `constant`, `external`, `immutable`, `indexed`, `internal`, `memory`, `override`, `private`, `public`, `storage`, `transient`, `virtual`, or identifier" 17
    if (← peek) == ")" then
      report (← prev) "trailing `,` separator is not allowed"
      let _ ← advance
      break
  return ps.reverse

def exprError (after : String) : P Unit := do
  if after == "return" then expected "one of `(`, `+`, `;`, `[`, `delete`, `new`, `payable`, `type`, elementary type name, identifier, or literal" 11
  else if after == "(" then expected "one of `(`, `)`, `+`, `[`, `delete`, `new`, `payable`, `type`, elementary type name, identifier, or literal" 11
  else expected "one of `(`, `+`, `[`, `delete`, `new`, `payable`, `type`, elementary type name, identifier, or literal" 10

def missingSemi (varDecl := false) : P Unit :=
  if varDecl then expected "one of `;` or `=`" else expected "one of `(`, `.`, `;`, `?`, `[`, or `{`"

def expressionOps := ["=","+","-","*","/","%","!","==","!=","<",">","<=",">=","&&","||","|","~","&","+=","-=","*=","/=","**","?",":"]
def parseBody (block : Bool) : P (List Tok) := do
  if block then expect "{"
  let mut depth := 0
  let mut ts : List Tok := []
  let mut pars := 0
  let mut assembly := false
  for _ in [:(← get).rest.length+1] do
    let t ← cur
    let v := t.val
    let last := (← prev).val
    let before := (ts[1]?.getD default).val
    if v == "" then
      if block then badItem false else if last == "=" then exprError last else missingSemi
    if v == "assembly" then assembly := true
    if !assembly then
      if (v == ";" || v == "}" || v == ")") && expressionOps.contains last then exprError last
      if last == "return" && v == "}" then exprError last
      if last == "(" && v == ";" then exprError last
      if last == "(" && v == ")" && ["if","while"].contains before then exprError ""
      if v == "var" then expected "one of `(`, `+`, `[`, `_`, `assembly`, `break`, `continue`, `delete`, `do`, `emit`, `for`, `if`, `new`, `payable`, `return`, `revert`, `throw`, `try`, `type`, `unchecked`, `while`, `{`, `}`, elementary type name, identifier, or literal" 26
      if v == "+" && (["(","=","return",",",";","{"].contains last || expressionOps.contains last) then report t "unary plus is not supported"
      if v == "{" && pars > 0 && (ts.any (·.val == "if")) && !ident last then expected "one of `(`, `)`, `.`, `?`, or `[`"
      if v == "{" && pars > 0 && ["true","false"].contains last then expected "one of `(`, `)`, `.`, `?`, or `[`"
      if v == "is" || (num last && ident v && !["gwei","wei","ether","seconds","minutes","hours","days","weeks","years"].contains v) then missingSemi
      if v == ";" && pars > 0 && !(ts.any (·.val == "for")) then expected "one of `)` or `,`"
    if v == "(" then pars := pars+1
    if v == ")" then pars := pars-1
    if v == ";" && !block && depth == 0 then
      let _ ← advance
      return ts.reverse
    if v == "}" then
      if depth == 0 then
        if !block || (![";","{","}"].contains last && !assembly) then missingSemi (elementary before)
        let _ ← advance
        return ts.reverse
      depth := depth - 1
      if depth == 0 then assembly := false
    if v == "{" then depth := depth + 1
    ts := (← advance) :: ts
  return ts.reverse

def parseMods (variableDecl : Bool) : P (List Tok) := do
  let mut mods : List Tok := []
  let mut vis : Option Tok := none
  let mut mutab : Option Tok := none
  for _ in (← get).rest do
    let k ← peek
    if variableDecl then
      if !["public","private","internal","external","constant","immutable","override","transient","virtual"].contains k then break
      if k == "transient" && !ident (((← get).rest[1]?.getD default).val) then break
    else if !ident k || ["returns","constant"].contains k then break
    let t ← advance
    if ["public","external","internal","private"].contains k then
      if let some old := vis then
        if variableDecl then report t "visibility already specified"
        else report t "visibility already specified" "" [{level:="mark",span:=some (old.span (← source)),msg:="previous definition"}]
      vis := some t
    if ["view","payable","pure"].contains k then
      if let some old := mutab then report t "state mutability already specified" "" [{level:="mark",span:=some (old.span (← source)),msg:="previous definition"}]
      mutab := some t
    if k == "virtual" || k == "override" then
      if let some old := mods.find? (·.val == k) then
        report t (k ++ " already specified") "" [{level:="mark",span:=some (old.span (← source)),msg:="previous definition"}]
    mods := t::mods
    if (← peek) == "(" then
      let _ ← grouped "(" ")"
  return mods.reverse

def parseVariable : P Member := do
  let t ← cur
  let (v,keys) ← parseType
  let mods ← parseMods true
  let name ← readName
  let mut body := none
  if ← eat "=" then body := some (← parseBody false)
  else if !(← eat ";") then missingSemi true
  return {kind:="variable",name,span:=between (← source) t (← prev),mods,inputs:=keys,outputs:=[v],body}

def parseFn : P Member := do
  let t ← advance
  let kind := t.val
  let mut name := t
  if !["receive","fallback","constructor"].contains kind then name ← readName
  let mut inputs := []
  if kind != "modifier" || (← peek) == "(" then inputs ← parseParams
  let mut mods := []
  let mut outputs := []
  let mut body := none
  if kind == "event" || kind == "error" then
    if ← eat "anonymous" then mods := [← prev]
    expect ";"
  else
    mods ← parseMods false
    if ← eat "returns" then outputs ← parseParams true
    if (← peek) == "{" then body := some (← parseBody true)
    else if !(← eat ";") then
      if !outputs.isEmpty then expected "one of `;` or `{`"
      else expected "one of `;`, `external`, `internal`, `override`, `payable`, `private`, `public`, `pure`, `returns`, `view`, `virtual`, or `{`" 12
  return {kind,name,span:=between (← source) t (← prev),inputs,outputs,mods,body}

def parseDef : P Member := do
  let t ← advance
  let kind := t.val
  let name ← readName
  let mut fields := []
  let mut outputs := []
  if kind == "type" then
    expect "is"
    outputs := [← parseSimple]
    expect ";"
  else
    expect "{"
    for _ in [:(← get).rest.length+1] do
      if ← eat "}" then break
      if kind == "enum" then
        fields := ({name:= ← readName} : Param)::fields
        if (← peek) != "}" then expect ","
      else
        let (v,keys) ← parseType
        let field ← readName
        fields := {(asType v keys) with name:=field}::fields
        expect ";"
  return {kind,name,span:=between (← source) t (← prev),inputs:=fields.reverse,outputs}

def parseMember (global : Bool) : P Member := do
  let t ← cur
  let k := t.val
  if k == "using" then
    let mut ts := []
    for _ in (← get).rest do
      if ← eat ";" then break
      ts := (← advance)::ts
    return {kind:=k,span:=between (← source) t (← prev),mods:=ts.reverse}
  if ["struct","enum","type"].contains k then return ← parseDef
  if k == "function" && ((← get).rest[1]?.getD default).val == "(" then
    let param ← parseSimple
    let mods ← parseMods true
    if (← peek) == "{" then
      report (← cur) "expected a state variable declaration" "" [{msg:="this style of fallback function has been removed; use the `fallback` or `receive` keywords instead"}]
      throw ()
    let name ← readName
    expect ";"
    return {kind:="variable",name,span:=between (← source) t (← prev),outputs:=[param],mods}
  if ["function","receive","fallback","constructor","modifier","event","error"].contains k then return ← parseFn
  if !isName k && !elementary k && k != "mapping" then badItem global
  parseVariable

def parseContract : P Contract := do
  let t ← advance
  let mut kind := t.val
  if kind == "abstract" then
    expect "contract"
    kind := "abstract contract"
  let name ← readName
  let mut bases := []
  for _ in [:2] do
    if ← eat "is" then
      for _ in [:(← get).rest.length+1] do
        bases := (← readPath)::bases
        if (← peek) == "(" then
          let _ ← grouped "(" ")"
        if !(← eat ",") then break
    else if ← eat "layout" then
      expect "at"
      for _ in (← get).rest do
        if ["is","{"].contains (← peek) then break
        let _ ← advance
    else break
  if !(← eat "{") then expected "one of `is`, `layout`, or `{`"
  let mut members := []
  for _ in [:(← get).rest.length+1] do
    if ← eat "}" then break
    members := (← parseMember false)::members
  return {kind,name,span:=between (← source) t (← prev),bases:=bases.reverse,members:=members.reverse}

def parseImport : P ImportDir := do
  expect "import"
  let mut names := []
  let mut aliasName : Tok := {}
  if ← eat "{" then
    for _ in [:(← get).rest.length+1] do
      let n ← readName
      let a ← if ← eat "as" then readName else pure n
      names := (n,a)::names
      if ← eat "}" then break
      expect ","
    expect "from"
  else if ← eat "*" then
    expect "as"
    aliasName ← readName
    expect "from"
  else if !strLit (← peek) then expected "one of `*`, `{`, or string literal"
  if !strLit (← peek) then expected "string literal"
  let path ← advance
  if ← eat "as" then aliasName ← readName
  if !(← eat ";") then expected "one of `;` or `as`"
  return {path:={path with val:=((path.val.drop 1).dropEnd 1).toString},aliasName,names:=names.reverse}

def parsePragma : P Member := do
  let t ← advance
  let name ← advance
  let mut mods : List Tok := []
  for _ in [:(← get).rest.length+1] do
    if ← eat ";" then break
    if (← peek) == "" then expected "one of `;` or `||`"
    let c ← advance
    if name.val == "solidity" && !num c.val && ![".",">","<",">=","<=","^","=","~","||","-","*","x","X"].contains c.val then
      report c "expected version number"
      if c.val.length != 1 || !ident c.val then report {c with start:=min (c.stop-1) (c.start+1)} "unexpected trailing characters"
    mods := c::mods
  if name.val == "solidity" && mods.isEmpty then report {name with stop:=(← prev).stop} "empty version requirement"
  return {kind:="pragma",name,span:=between (← source) t (← prev),mods:=mods.reverse}

def parseItems : P Unit := do
  for _ in (← get).rest do
    let k ← peek
    if k.isEmpty then break
    let u := (← get).unitAst
    if ["contract","interface","abstract","library"].contains k then
      let c ← parseContract
      modify fun s => {s with unitAst:={u with contracts:=c::u.contracts}}
    else if k == "import" then
      let imp ← parseImport
      modify fun s => {s with unitAst:={u with imports:=imp::u.imports}}
    else
      let m ← if k == "pragma" then parsePragma else parseMember true
      modify fun s => {s with unitAst:={u with globals:=m::u.globals}}

def parse (src : Source) : UnitAst × List Diag :=
  let (toks,ds) := lex src
  let (_,s) := parseItems.run.run {src,rest:=toks,unitAst:={src,toks}}
  let u := s.unitAst
  ({u with contracts:=u.contracts.reverse,imports:=u.imports.reverse,globals:=u.globals.reverse},ds ++ s.errors.reverse)

end Solar.Parser
