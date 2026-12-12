import Solar.Types
import Solar.Lex
import Solar.Ast
import Solar.Abi
import Solar.Keccak
namespace Solar.Validate
open Solar.Types Solar.Ast Solar.Lex Solar.Abi

def err (sp : Span) (msg : String) (notes : List Note := []) (code := "") : Diag :=
  {span:=some sp,msg,notes,level:=if code.isEmpty then "error" else "error[" ++ code ++ "]"}

def help (msg : String) : Note := {level:="help",msg}
def noteAt (msg : String) (sp : Span) : Note := {msg,span:=some sp}
def q (s : String) := "`" ++ s ++ "`"

def dup (src : Source) (n old : Tok) : Diag :=
  err (n.span src) ("identifier " ++ q n.val ++ " already declared")
    [noteAt "previous declaration declared here" (old.span src)]

def unknown (src : Source) (n : Tok) : Diag :=
  err (n.span src) ("unresolved symbol " ++ q n.val)

def functions := ["function","constructor","fallback","receive","modifier"]
def signature (m : Member) :=
  m.name.val ++ "(" ++ String.intercalate "," (m.inputs.map fun p =>
    p.ty.val ++ String.join (p.dims.map fun d => "[" ++ d ++ "]")) ++ ")"

def parsedChecks (m : Member) : List Diag := Id.run do
  let mut ds := []
  let src := m.span.src
  if m.kind == "variable" && m.has "constant" && m.body.isNone then
    ds := [err m.span "constant variable must be initialized"]
  let allowed := match m.kind with
    | "variable" => ["private","internal","public"]
    | "fallback" | "receive" => ["external"]
    | "constructor" => ["internal","public"]
    | _ => []
  if !allowed.isEmpty && !m.vis.isEmpty && !allowed.contains m.vis then
    ds := err ((findTok m.mods m.vis).span src) (q m.vis ++ " not allowed here; allowed values: " ++ String.intercalate ", " allowed)::ds
  for t in m.body.getD [] do
    if t.val == "throw" then
      ds := err (t.span src) "`throw` statements have been removed; use `revert`, `require`, or `assert` instead"::ds
  return ds.reverse

def checkItem (scope owner : String) (m : Member) : List Diag := Id.run do
  let k := m.kind
  let mut ds := []
  let src := m.span.src
  let name := m.name.span src
  let global := scope == ""
  if k == "pragma" then
    let arg := (m.mods.headD default).val
    if !(m.name.val == "solidity" ||
          (m.name.val == "abicoder" && ["v1","v2"].contains arg) ||
          (m.name.val == "experimental" && ["SMTChecker","ABIEncoderV2"].contains arg)) then
      ds := err m.span "unknown pragma"::ds
  if k == "struct" && m.inputs.isEmpty then ds := err name "structs must have at least one field"::ds
  if k == "enum" && m.inputs.isEmpty then ds := err name "enum must have at least one variant"::ds
  if k == "variable" && !(m.has "constant") then
    if global then ds := err m.span "only constant variables are allowed at file level"::ds
    if scope == "library" then ds := err m.span "library cannot have non-constant state variable"::ds
  if ["function","receive","fallback"].contains k then
    if m.vis == "" && !global then
      let vis := if scope == "interface" || k != "function" then "external" else "public"
      ds := err m.span "no visibility specified" [help ("add " ++ q vis ++ " to the declaration")]::ds
    if !m.vis.isEmpty && global then
      ds := err m.span "free functions cannot have visibility" [help ("remove " ++ q m.vis ++ " from the declaration")]::ds
    if m.name.val == owner then
      ds := err name "functions are not allowed to have the same name as the contract" [{msg:="if you intend this to be a constructor, use `constructor(...) { ... }` to define it"}]::ds
  if k == "receive" then
    if m.mutability != "payable" then
      ds := err m.span "receive ether function must be payable" [help "add `payable` state mutability"]::ds
    if !m.inputs.isEmpty then ds := err m.span "receive ether function cannot take parameters"::ds
    if !m.outputs.isEmpty then ds := err m.span "receive ether function cannot return values"::ds
  if let some body := m.body then
    if k == "modifier" && !body.any (·.val == "_") then
      ds := err name "modifier must have a `_;` placeholder statement"::ds
    let loops := body.any fun t => ["while","do","for","assembly"].contains t.val
    let mut last : Tok := {}
    for t in body do
      if !loops && (t.val == "break" || t.val == "continue") then
        ds := err ⟨src,t.start,t.stop+1⟩ (q t.val ++ " outside of a loop")::ds
      if t.val == "years" && num last.val then
        ds := err (between src last t) "using \"years\" as a unit denomination is deprecated"::ds
      last := t
  return ds.reverse

def checkScope (ms : List Member) (scope name : String) : List Diag := Id.run do
  let mut ds := []
  let mut specs : List Member := []
  for m in ms do
    if ["constructor","receive","fallback"].contains m.kind then
      if let some prev := specs.find? (·.kind == m.kind) then
        ds := ds ++ [err m.span (m.kind ++ " function already declared") [noteAt "previous declaration here" prev.span]]
      specs := m::specs
    ds := ds ++ checkItem scope name m
  return ds

def validate (o : Options) (us : List UnitAst) : List Diag := Id.run do
  let mut ds := []
  for u in us do
    ds := ds ++ (u.globals ++ u.contracts.flatMap (·.members)).flatMap parsedChecks
    if o.stop != "" then continue
    ds := ds ++ checkScope u.globals "" ""
    for c in u.contracts do
      ds := ds ++ checkScope c.members c.kind c.name.val
  return ds

def checkDuplicates (ms : List Member) (src : Source) : List Diag := Id.run do
  let mut seen : List Member := []
  let mut ds := []
  for m in ms do
    if ["pragma","using","constructor","fallback","receive"].contains m.kind then continue
    let canOverload := ["event","function"].contains m.kind
    for other in seen do
      if m.name.val != other.name.val then continue
      if canOverload && m.kind == other.kind then
        if signature m != signature other then continue
        ds := err (other.name.span src) (m.kind ++ " with same name and parameter types declared twice") [noteAt "other declaration" (m.name.span src)] :: ds
      else ds := dup src m.name other.name :: ds
      break
    seen := m::seen
  return ds.reverse

def ownNames (u : UnitAst) :=
  u.contracts.map (·.name.val) ++ (u.globals.filter fun m => m.kind != "pragma").map (·.name.val)

-- Walk wildcard imports to a fixed point, while named imports expose
-- exactly their aliases and the namespace form exposes a single name.
def visibleNames (us : List UnitAst) (u : UnitAst) : List String := Id.run do
  let mut todo := [u.src.file]
  let mut seen := []
  let mut names := []
  for _ in [:1 + (us.map (·.imports.length)).sum] do
    let f::fs := todo | break
    todo := fs
    if seen.contains f then continue
    seen := f::seen
    let some a := us.find? (·.src.file == f) | continue
    names := ownNames a ++ names
    for i in a.imports do
      if i.target.isEmpty then continue
      if !i.aliasName.val.isEmpty then names := i.aliasName.val::names
      else if !i.names.isEmpty then names := i.names.map (·.2.val) ++ names
      else todo := i.target::todo
  return names

def checkUnits (o : Options) (w : World) (us : List UnitAst) : List Diag := Id.run do
  let mut ds := []
  for u in us do
    let mut names : List Tok := []
    let visible := visibleNames us u
    if !o.unstable.contains "no-resolve-imports" then
      for i in u.imports do
        let some target := us.find? (·.src.file == i.target) | continue
        let imported := visibleNames us target
        if i.names.isEmpty && i.aliasName.val.isEmpty && target.src.file != u.src.file then
          for c in u.contracts do
            if imported.contains c.name.val && (ownNames target).contains c.name.val then
              let line := u.toks.takeWhile (·.start < i.path.start)
              let start := (line.reverse.find? (·.val == "import")).getD i.path
              let last := (u.toks.find? (fun t => t.start ≥ i.path.stop && t.val == ";")).getD i.path
              ds := err (between u.src start last) ("identifier " ++ q c.name.val ++ " already declared")
                [noteAt "previous declaration declared here" (c.name.span u.src)]::ds
        for (n,_) in i.names do
          if !imported.contains n.val then
            ds := err (n.span u.src) ("declaration " ++ q n.val ++ " not found in " ++ u.src.file)::ds
    for c in u.contracts do
      if let some prev := names.find? (·.val == c.name.val) then ds := dup u.src c.name prev::ds
      names := c.name::names
      let keys := c.bases.map (·.val)
      if keys.eraseDups.length < keys.length then
        ds := err (c.name.span u.src) "linearization of inheritance graph impossible"::ds
      for b in c.bases do
        if b.val == c.name.val then ds := err (b.span u.src) "contracts cannot inherit from themselves"::ds
        else if ds.any (·.msg.startsWith "declaration ") then continue
        else if !visible.contains ((b.val.splitOn ".").headD "") then ds := unknown u.src b::ds
        else if let some parent := getContract w b.val then
          if parent.span.src.file == u.src.file && parent.span.start > c.span.start then
            ds := err (c.name.span u.src) "definition of base has to precede definition of derived contract"::ds
        else ds := unknown u.src b::ds
      ds := (checkDuplicates c.members u.src).reverse ++ ds
    ds := (checkDuplicates u.globals u.src).reverse ++ ds
  return ds.reverse

-- Raw source signatures distinguish aliases. The ABI boundary erases them,
-- so two distinct declarations may still clash, as can two 32-bit selectors.
def externalChecks (w : World) (c : Contract) : List Diag := Id.run do
  let mut seen : List (String × String × Member) := []
  let mut ds := []
  for base in lineage w c do
    for m in base.members do
      if !["public","external"].contains m.vis || !["function","variable"].contains m.kind then continue
      let member := if m.kind == "variable" then getter w base m else m
      let key := signature member
      let types := member.inputs.map fun p => (encode w base 12 p).sig
      let sig := member.name.val ++ "(" ++ String.intercalate "," types ++ ")"
      let hash := Solar.Keccak.selector sig
      if let some (_,sig0,prev) := seen.find? (·.1 == hash) then
        if sig == sig0 then
          if key != signature prev then
            ds := err prev.span "function overload clash during conversion to external types for arguments"
              [{level:="help",span:=some m.span,msg:="other declaration is here"}] "9914" :: ds
        else
          ds := err (c.name.span c.span.src) "function signature hash collision"
            [noteAt "first function" m.span,noteAt "second function" prev.span,
             {msg:="the function signatures " ++ q sig ++ " and " ++ q sig0 ++ " produce the same 4-byte selector " ++ q ("0x" ++ hash)}] :: ds
      else seen := (hash,sig,member)::seen
  return ds.reverse

def baseClashes (w : World) (c : Contract) : List Diag := Id.run do
  if c.bases.length < 2 then return []
  let mut seen := c.members.map signature
  let mut ds := []
  let direct := c.bases.filterMap fun b => getContract w b.val
  for b in direct do
    for f in b.members do
      if f.kind != "function" || f.vis == "private" || seen.contains (signature f) then continue
      seen := signature f::seen
      let owners := direct.filter fun owner => owner.members.any fun m => m.kind == "function" && signature f == signature m
      if owners.length > 1 then
        let names := String.intercalate ", " (owners.map fun owner => q owner.name.val)
        ds := err (c.name.span c.span.src) ("derived contract must override function " ++ q f.name.val)
          [{msg:="two or more base classes define function with same name and parameter types"},
           {msg:="defined in: " ++ names}] "6480"::ds
  return ds.reverse

def overrides (w : World) (c : Contract) : List Diag := Id.run do
  let mut ds := []
  let mut needed := []
  let mut seen := []
  let bases := (lineage w c).drop 1
  for base in c::bases do
    for m in base.members do
      if !["function","variable"].contains m.kind then continue
      if m.kind == "variable" && m.vis != "public" then continue
      let key := signature m
      if seen.contains key then continue
      seen := key::seen
      if m.kind == "function" && m.body.isNone then
        if base.name.val == c.name.val && !m.has "virtual" && c.kind != "interface" then
          ds := err m.span "functions without implementation must be marked virtual" [] "5424" :: ds
        needed := noteAt ("unimplemented function " ++ q m.name.val ++ " defined in " ++ q base.name.val) m.span :: needed
      if base.name.val != c.name.val || m.kind != "function" then continue
      let mut overridesAny := false
      for b in bases do
        if let some bfn := b.members.find? fun f => f.kind == "function" && signature f == key && f.vis != "private" then
          overridesAny := true
          if b.kind != "interface" then
            if !m.has "override" then
              ds := err m.span "overriding function is missing `override` specifier" [noteAt "overridden function is here" bfn.span,help "add `override` to the function signature"] "9456"::ds
            if !bfn.has "virtual" then
              ds := err bfn.span "cannot override non-virtual function" [noteAt "overriding function is here" m.span,help "add `virtual` to the base function to allow overriding"] "4334"::ds
          break
      if m.has "override" && !overridesAny then ds := err m.span "Function has override specified but does not override anything" [] "7792"::ds
  if c.kind == "contract" && !needed.isEmpty then
    ds := err (c.name.span c.span.src) ("contract " ++ q c.name.val ++ " has unimplemented functions") needed.reverse "3656"::ds
  return externalChecks w c ++ baseClashes w c ++ ds.reverse

end Solar.Validate
