import Solar.Types
import Solar.Ast
namespace Solar.Debug
open Solar.Types Solar.Ast

-- A pretty-printing fragment carries its visitation trace and the counted nodes.
-- In particular, formatting a span and accounting for its size are independent.
abbrev Row := String × Nat × String
structure Doc where
  fmt : Nat → String
  spans : List Span := []
  rows : List Row := []

def atom (s : String) : Doc := { fmt := fun _ => s }

def group (l r : String) (xs : List Doc) : Doc :=
  { fmt := fun n =>
      if xs.isEmpty then l ++ r else
      let pad := repeats "    " n
      l ++ "\n" ++ String.join (xs.map fun x =>
        pad ++ "    " ++ x.fmt (n+1) ++ ",\n") ++ pad ++ r
    spans := xs.flatMap (·.spans)
    rows := xs.flatMap (·.rows) }

def recd (tag : String) (fields : List (String × Doc)) : Doc :=
  group (tag ++ " {") "}" <| fields.map fun (k,d) =>
    { d with fmt := fun n => k ++ ": " ++ d.fmt n }

def seqD (xs : List Doc) := group "[" "]" xs
def app (tag : String) (xs : List Doc) := group (tag ++ "(") ")" xs
def opt (x : Doc) := app "Some" [x]
def absent := atom "None"
def optStr (s : String) := if s.isEmpty then absent else opt (atom s)
def sized (tag : String) (size : Nat) (d : Doc) (variant := "") : Doc :=
  { d with rows := (tag,size,variant) :: d.rows }
def visit (s : Span) (d : Doc) : Doc := { d with spans := [s] }
def ident (s : Source) (t : Tok) := visit (t.span s) (atom t.val)
def nameOpt (s : Source) (t : Tok) := if t.val.isEmpty then absent else opt (ident s t)
def docs := sized "DocComments" 8 (atom "DocComments[]")

def filename (s : Source) :=
  if ["", "-", "<stdin>"].contains s.file then "<stdin>"
  else s.file

def fileDoc (s : Source) :=
  if filename s == "<stdin>" then atom "Stdin" else
  app "Real" [atom (quote s.realPath)]

def position (s : Source) (offset : Nat) : String := Id.run do
  let mut pos := 0
  let mut line := 1
  let mut col := 1
  for c in s.data.toList do
    if pos >= offset then break
    if c == '\n' then
      line := line + 1
      col := 1
    else col := col + 1
    pos := pos + c.utf8Size
  return toString line ++ ":" ++ toString col

def loc (s : Span) : Doc :=
  { fmt := fun _ => filename s.src ++ ":" ++ position s.src s.start ++ ": " ++ position s.src s.stop }
def sp (s : Span) := visit s (loc s)
def nodeSpan (s : Span) := sized "Span" 8 (sp s)
def range (s : Source) (ts : List Tok) :=
  between s (ts.headD default) (ts.getLast?.getD default)

def ckind (c : Contract) :=
  atom (if c.kind == "abstract contract" then "AbstractContract" else c.kind.capitalize)

def elementary (t : String) : String := Id.run do
  for k in ["uint","int","bytes"] do
    if t.startsWith k then
      let n := (t.drop k.length).toString
      if k == "bytes" && n.isEmpty then return "Bytes"
      if n.isEmpty || n.toNat?.isSome then
        let tag := if k == "uint" then "UInt" else if k == "bytes" then "FixedBytes" else "Int"
        return tag ++ "(" ++ (if n.isEmpty then "0" else n) ++ ")"
  if t == "address" then return "Address(false)"
  if t == "address payable" then return "Address(true)"
  return if ["string","bool"].contains t then t.capitalize else ""

def typeDoc (u : UnitAst) (p : Param) (hir : Bool) : Doc := Id.run do
  let tag := elementary p.ty.val
  let k := if tag.isEmpty then app "Custom" [ident u.src p.ty]
           else if hir then app "Elementary" [atom tag] else atom tag
  let mut d := recd "Type" [("span",sp (p.ty.span u.src)), ("kind",k)]
  let mut stop := p.ty.stop
  for dim in p.dims do
    let endTok := findTok (u.toks.dropWhile (·.start < stop)) "]"
    stop := max stop endTok.stop
    let sz := if dim.isEmpty then absent else opt (atom dim)
    d := recd "Type" [("span",sp ⟨u.src,p.ty.start,stop⟩), ("kind",app "Array" [d,sz])]
  return d

def paramSpan (u : UnitAst) (p : Param) : Span :=
  let ts := (u.toks.dropWhile (·.start < p.ty.stop)).takeWhile fun t =>
    ![",",")",";","}"].contains t.val
  let stop := max p.ty.stop (max p.name.stop (ts.getLast?.getD default).stop)
  ⟨u.src,p.ty.start,stop⟩

def memberToks (u : UnitAst) (m : Member) :=
  (u.toks.dropWhile (·.start < m.span.start)).takeWhile (·.stop ≤ m.span.stop)

def sigBody (u : UnitAst) (m : Member) :=
  let ts := memberToks u m
  let hd := ts.takeWhile fun t => t.val != "{" && t.val != ";"
  let tail := ts.drop hd.length
  (hd, if tail.isEmpty then m.span else range u.src tail)

def refId (kind : String) (i : Nat) := kind ++ "Id(" ++ toString i ++ ")"
def vid (i : Nat) := atom (refId "Variable" i)

-- Resolve expressions against the current HIR bindings. Without an environment
-- retain the AST identifiers, including their separate visitor callbacks.
abbrev Env := Option (List (String × Nat))

def exprDoc (s : Span) (env : Env) (idx : Nat) (kind : Doc) (tag : String) :=
  if env.isSome then
    recd "Expr" [("id",atom (refId "Expr" idx)),("kind",kind),("span",loc s)]
  else sized "Expr" 48 (recd "Expr" [("span",nodeSpan s),("kind",kind)]) tag

def leafExpr (src : Source) (ts : List Tok) (env : Env) (idx : Nat) : Doc :=
  let s := range src ts
  let v := String.join (ts.map (fun (z : Tok) => z.val))
  let literal := v.toNat?.isSome || ["true","false"].contains v || v.startsWith "\""
  let k := if literal then
             let str := v.startsWith "\""
             let sym := if str then v else quote v
             let kind := (if str then "Str" else if v.toNat?.isSome then "Number" else "Bool") ++ "(" ++ v ++ ")"
             let lit := sized "Lit" 88 (recd "Lit" [("span",sp s),("symbol",atom sym),("kind",atom kind)])
             app "Lit" (if env.isSome then [lit] else [lit,absent])
           else match env with
             | none => app "Ident" [sized "Ident" 12 (visit s (atom v))]
             | some names =>
               let rs := (names.lookup v).toList.map fun i =>
                 atom ("Res::Item(ItemId::" ++ refId "Variable" i ++ ")")
               let gs := (names.lookup ("getter:" ++ v)).toList.map fun i =>
                 atom ("Res::Item(ItemId::" ++ refId "Function" i ++ ")")
               app "Ident" [seqD (rs ++ gs)]
  exprDoc s env idx k (if literal then "Lit" else "Ident")

def binOps := [("+","Add"),("-","Sub"),("*","Mul"),("/","Div"),("%","Rem"),("**","Pow"),
  ("&&","And"),("||","Or"),("==","Eq"),("!=","Ne"),(">","Gt"),("<","Lt"),(">=","Ge"),("<=","Le"),
  ("&","BitAnd"),("|","BitOr"),("^","BitXor"),("<<","Shl"),(">>","Shr")]

def exprAt (src : Source) (env : Env) : Nat → List Tok → Nat → Doc
  | 0,ts,idx => leafExpr src ts env idx
  | n+1,ts,idx => Id.run do
    let s := range src ts
    if let [a,b] := ts then
      let post := ["++","--"].contains b.val
      let (op,v) := if post then (b,a) else (a,b)
      let tag := match op.val with
        | "++" => if post then "PostInc" else "PreInc"
        | "--" => if post then "PostDec" else "PreDec"
        | "!" => "Not"
        | "~" => "BitNot"
        | "-" => "Neg"
        | _ => ""
      if !tag.isEmpty then
        let k := recd "UnOp" [("span",loc (op.span src)),("kind",atom tag)]
        return exprDoc s env (idx+1) (app "Unary" [k,leafExpr src [v] env idx]) "Unary"
    let mut best := 100
    let mut pos := 0
    let mut depth := 0
    let ops := [["=","+=","-=","*=","/=","%="],["||"],["&&"],["==","!="],["<",">","<=",">="],["|"],["^"],["&"],["<<",">>"],["+","-"],["*","/","%"],["**"]]
    for (t,i) in ts.zipIdx do
      if t.val == "(" then depth := depth + 1
      if t.val == ")" then depth := depth - 1
      if depth > 0 || i == 0 then continue
      let prec := ops.findIdx (·.contains t.val)
      if prec < ops.length && prec ≤ best then
        best := prec
        pos := i
    if pos == 0 then return leafExpr src ts env idx
    let op := ts[pos]?.getD default
    let lhs := exprAt src env n (ts.take pos) idx
    let rhs := exprAt src env n (ts.drop (pos+1)) (idx+pos)
    let opname := if best == 0 then (op.val.dropEnd 1).toString else op.val
    let k := recd "BinOp" [("span",loc (op.span src)),("kind",atom ((binOps.lookup opname).getD opname))]
    let id := idx + ts.length - 1
    if best == 0 then return exprDoc s env id (app "Assign" [lhs,if opname == "" then absent else opt k,rhs]) "Assign"
    return exprDoc s env id (app "Binary" [lhs,k,rhs]) "Binary"

def expr (src : Source) (ts : List Tok) (env : Env) (idx : Nat) :=
  exprAt src env 40 ts idx

def stmt (st : Span) (hir ret : Bool) (e : Option Doc) :=
  let tag := if ret then "Return" else "Expr"
  let k := app tag [if ret then (e.map opt).getD absent else e.getD absent]
  let fs := if hir then [] else [("docs",docs)]
  let d := recd "Stmt" (fs ++ [("span",nodeSpan st),("kind",k)])
  sized "Stmt" 64 d tag

def block (s : Span) (ts : List Tok) (env : Env) (start := 0) : Doc := Id.run do
  let mut stmts := #[]
  let mut acc : Array Tok := #[]
  let mut idx := start
  for t in ts do
    if t.val != ";" then
      acc := acc.push t
    else
      let xs := acc.toList
      let st := between s.src (xs.headD t) t
      let ret := (xs.headD default).val == "return"
      let args := if ret then xs.drop 1 else xs
      let e := expr s.src args env idx
      stmts := stmts.push (stmt st env.isSome ret (if args.isEmpty then none else some e))
      if !args.isEmpty then idx := idx + args.length
      acc := #[]
  return sized "Block" 16 (recd "Block" [("span",nodeSpan s),("stmts",seqD stmts.toList)])

def varFields (m : Member) (p : Param) (hir : Bool) :=
  let muta := if m.has "constant" then "Constant" else if m.has "immutable" then "Immutable" else ""
  let ov := if hir then [("override_",atom (toString (m.has "override"))),("overrides",seqD [])]
            else [("override_",absent)]
  [("visibility",optStr m.vis.capitalize),("mutability",optStr muta),
   ("data_location",optStr p.loc.capitalize)] ++ ov ++ [("indexed",atom (toString p.indexed))]

def initializer (m : Member) (env : Env) :=
  match m.body with
  | some ts => opt (expr m.span.src ts env 0)
  | none => absent

def blank : Member := { span := default }

def varAst (u : UnitAst) (p : Param) (s : Span) (m := blank) (tag := "") :=
  recd (tag ++ "VariableDefinition") <|
    [("span",sp s), ("ty",typeDoc u p false)] ++ varFields m p false ++
    [("name",nameOpt u.src p.name),("initializer",initializer m none)]

def params (u : UnitAst) (ts : List Tok) (ps : List Param) :=
  let a := findTok ts "("
  let b := findTok ts ")"
  let s := between u.src a b
  let vars := seqD (ps.map fun p => varAst u p (paramSpan u p))
  let d := recd "ParameterList" [("span",loc s),("vars",vars)]
  { d with spans := d.spans ++ [s] }

def marked (m : Member) (k : String) :=
  let t := findTok m.mods k
  if t.val.isEmpty then absent else
    opt (recd "Spanned" [("span",sp (t.span m.span.src)),("data",atom k.capitalize)])

def fnAst (u : UnitAst) (m : Member) :=
  let (hd,bs) := sigBody u m
  let returns := hd.dropWhile (fun (z : Tok) => z.val != "returns")
  let header := recd "FunctionHeader" [
    ("span",sp (range u.src hd)),("name",nameOpt u.src m.name),
    ("parameters",params u hd m.inputs),
    ("visibility",marked m m.vis),("state_mutability",marked m m.mutability),
    ("modifiers",seqD []),
    ("virtual_",if m.has "virtual" then opt (sp ((findTok m.mods "virtual").span u.src)) else absent),
    ("override_",absent),
    ("returns",if returns.isEmpty then absent else opt (params u returns m.outputs))]
  let body := match m.body with
    | some ts => opt (block bs ts none)
    | none => absent
  sized "ItemFunction" 144 <| recd "ItemKind::ItemFunction"
    [("kind",atom m.kind.capitalize),("header",header),("body",body),("body_span",sp bs)]

def item (s : Span) (kind : String) (d : Doc) :=
  sized "Item" 160 (recd "Item" [("docs",docs),("span",nodeSpan s),("kind",d)]) kind

def fnKinds := ["function","constructor","receive","fallback","modifier"]

def memberAst (u : UnitAst) (m : Member) : Doc := Id.run do
  if fnKinds.contains m.kind then return item m.span "Function" (fnAst u m)
  if m.kind == "variable" then
    let p := { m.outputs.headD unnamed with name := m.name }
    return item m.span "Variable" (sized "VariableDefinition" 72 (varAst u p m.span m "ItemKind::"))
  let k := if m.kind == "type" then "Udvt" else m.kind.capitalize
  let args := match m.kind with
    | "struct" => [("fields",seqD (m.inputs.map fun p => varAst u p (paramSpan u p)))]
    | "enum" => [("variants",seqD (m.inputs.map fun p => ident u.src p.name))]
    | "type" => [("ty",typeDoc u (m.outputs.headD unnamed) false)]
    | _ => [("parameters",params u (memberToks u m) m.inputs)] ++
             (if m.kind == "event" then [("anonymous",atom (toString (m.has "anonymous")))] else [])
  return item m.span k <| sized ("Item" ++ k) 32 <|
    recd ("ItemKind::Item" ++ k) ([("name",ident u.src m.name)] ++ args)

def contractAst (u : UnitAst) (c : Contract) :=
  item c.span "Contract" <| sized "ItemContract" 48 <|
    recd "ItemKind::ItemContract" [("kind",ckind c),("name",ident u.src c.name),
      ("layout",absent),("bases",seqD (c.bases.map (ident u.src))),
      ("body",seqD (c.members.map (memberAst u)))]

def pragmaAst (s : Source) (ts : List Tok) :=
  let name := (ts[1]?.getD default).val
  let vs := (ts.drop 2).dropLast
  let op := [("^","Caret"),("~","Tilde"),(">", "Gt"),("<","Lt"),(">=","Ge"),("<=","Le"),("=","Eq")].lookup
    (vs.headD default).val
  let digits := vs.drop op.toList.length
  let v := recd "SemverVersion" [
    ("span",loc (range s (ts.drop (2 + op.toList.length)))),
    ("version",atom (String.join (digits.map (fun (z : Tok) => z.val))))]
  let r := loc (range s vs)
  let component := recd "SemverReqComponent" [("span",r),("kind",app "Op" [optStr (op.getD ""),v])]
  let con := recd "SemverReqCon" [("span",r),("components",seqD [component])]
  let tokens := app "Version" [atom name,recd "SemverReq" [("dis",seqD [con])]]
  item (range s ts) "Pragma" (sized "PragmaDirective" 32
    (recd "ItemKind::PragmaDirective" [("tokens",tokens)]))

def sourceAst (u : UnitAst) :=
  let cs := u.contracts.map fun c => (c.span.start,contractAst u c)
  let gs := (u.globals.filter (·.kind != "pragma")).map fun m => (m.span.start,memberAst u m)
  let ps := (u.toks.filter (fun (z : Tok) => z.val == "pragma")).map fun t =>
    let xs := u.toks.dropWhile (·.start < t.start)
    (t.start,pragmaAst u.src (xs.take ((xs.takeWhile (fun (z : Tok) => z.val != ";")).length+1)))
  let items := (cs ++ gs ++ ps).mergeSort fun x y => x.1 ≤ y.1
  let root := sized "SourceUnit" 16 (group "SourceUnit[" "]" (items.map Prod.snd))
  recd "Source" [("file",fileDoc u.src),("imports",seqD []),("ast",opt root)]

def noAst (units : List UnitAst) :=
  let sources := units.map fun u => recd "Source" [("file",fileDoc u.src),("imports",seqD []),("ast",absent)]
  (group "ParsedSources[" "]" sources).fmt 0 ++ "\n"

def astDoc (us : List UnitAst) := group "ParsedSources[" "]" (us.map sourceAst)

def pad (n : Nat) (s : String) := repeats " " (n - s.length) ++ s

def groupDigits (n : Nat) : String := Id.run do
  let mut result := []
  for (c,i) in (toString n).toList.reverse.zipIdx do
    if i != 0 && i%3 == 0 then result := '_'::result
    result := c::result
  return String.ofList result

def statLine (total : Nat) (name : String) (size count : Nat) (sub := false) :=
  let n := size * count
  let pct := (n * 1000 + total/2) / total
  let dec := toString (pct/10) ++ "." ++ toString (pct%10)
  "ast-stats " ++ name ++ pad (28-name.length) (groupDigits n) ++ " (" ++ pad 4 dec ++ "%)" ++
    pad 14 (toString count) ++ (if sub then "" else pad 14 (toString size)) ++ "\n"

def stats (rows : List Row) : String := Id.run do
  let sep := "ast-stats " ++ repeats "-" 64 ++ "\n"
  let mut out := "ast-stats AST STATS\nast-stats Name                Accumulated Size         Count     Item Size\n" ++ sep
  let total := rows.foldl (fun n r => n + r.2.1) 0
  let groups := (rows.map Prod.fst).eraseDups.map fun tag =>
    let rs := rows.filter (·.1 == tag)
    let size := (rs.headD default).2.1
    (size * rs.length,tag,size,rs)
  for (_,tag,size,rs) in groups.mergeSort (fun x y =>
      if x.1 == y.1 then x.2.1 ≤ y.2.1 else x.1 ≤ y.1) do
    out := out ++ statLine total tag size rs.length
    let variants := ((rs.map fun r => r.2.2).eraseDups.filter (!·.isEmpty)).map fun v =>
      ((rs.filter (·.2.2 == v)).length,v)
    for (count,v) in variants.mergeSort (fun x y =>
        if x.1 == y.1 then x.2 ≤ y.2 else x.1 ≤ y.1) do
      out := out ++ statLine total ("- " ++ v) size count true
  return out ++ sep ++ "ast-stats Total" ++ pad 23 (groupDigits total) ++ "\nast-stats\n"

def notes (xs : List Span) : List Diag :=
  xs.zipIdx.map fun (s,i) => { level := "note", msg := "span #" ++ toString (i+1), span := some s }

-- Number declarations per arena. Allocate the state slots before the
-- variables local to function signatures. A public slot has two item IDs.
structure Entry where
  u : UnitAst
  sid : Nat
  cid : Option Nat
  m : Member
  tag : String
  idx : Nat := 0
  firstParam : Nat := 0
  getter : Option Nat := none
  gettee : Option Nat := none

def entriesFor (u : UnitAst) (sid : Nat) (cid : Option Nat) (ms : List Member) :=
  ms.filterMap fun m =>
    let tag := if fnKinds.contains m.kind then "Function" else if m.kind == "type" then "Udvt"
               else m.kind.capitalize
    if m.kind == "using" then none else some ({ u, sid, cid, m, tag } : Entry)

def arena (es : List Entry) (tag : String) := es.filter (·.tag == tag)

def number (es : List Entry) : List Entry := Id.run do
  let mut next := (arena es "Variable").length
  let mut acc : List Entry := []
  let mut counts : List (String × Nat) := []
  for e in es do
    let i := (counts.lookup e.tag).getD 0
    counts := (e.tag,i+1) :: counts
    let d := { e with idx := i, firstParam := next }
    if e.tag == "Variable" && e.cid.isSome && e.m.vis == "public" then
      let fi := (counts.lookup "Function").getD 0
      counts := ("Function",fi+1) :: counts
      let args := e.m.inputs
      let p := e.m.outputs.headD unnamed
      let m := { e.m with kind := "function", mods := [], inputs := args, outputs := [{ p with name := {}, dims := [] }] }
      let f := { d with tag := "Function", idx := fi, m, gettee := some i }
      acc := f :: { d with getter := some fi } :: acc
      next := next + args.length + 1
    else
      acc := d :: acc
      if e.tag != "Variable" && e.tag != "Enum" && e.tag != "Udvt" then
        next := next + e.m.inputs.length + e.m.outputs.length
  return acc.reverse

def optId (tag : String) (i : Option Nat) :=
  match i with
  | some n => opt (atom (refId tag n))
  | none => absent

def origin (sid : Nat) (cid : Option Nat) :=
  [("source",atom (refId "Source" sid)),("contract",optId "Contract" cid)]

def varHir (e : Entry) (kind : String) (p : Param) (s : Span) (m := blank) :=
  let cid := if e.gettee.isSome then none else e.cid
  recd "Variable" <| origin e.sid cid ++
    [("function",if e.tag == "Function" then opt (atom (refId "Function" e.idx)) else absent),
     ("span",loc s),("kind",atom kind),("ty",typeDoc e.u p true),("name",nameOpt e.u.src p.name)] ++
    varFields m p true ++ [("initializer",initializer m (some [])),("getter",optId "Function" e.getter)]

def stateVar (e : Entry) :=
  let p := { e.m.outputs.headD unnamed with name := e.m.name }
  varHir e (if e.cid.isSome then "State" else "Global") p e.m.span e.m

def paramsHir (e : Entry) : List Doc :=
  if ["Variable","Udvt","Enum"].contains e.tag then [] else
  let kind := if e.tag == "Struct" then "StructField" else e.tag ++ "Param"
  let mk := fun k p => varHir e k p (if e.gettee.isSome then e.m.span else paramSpan e.u p)
  e.m.inputs.map (mk kind) ++ e.m.outputs.map (mk "FunctionReturn")

def paramIds (e : Entry) (returns := false) :=
  let start := e.firstParam + if returns then e.m.inputs.length else 0
  let ps := if returns then e.m.outputs else e.m.inputs
  seqD (ps.zipIdx.map fun (_,i) => vid (start+i))

def getterBlock (m : Member) (i start : Nat) :=
  let t := { m.name with start := m.span.start, stop := m.span.stop }
  let ref := expr m.span.src [t] (some [(t.val,i)]) start
  recd "Block" [("span",loc m.span),("stmts",seqD [stmt m.span true true (some ref)])]

def fnHir (es : List Entry) (e : Entry) :=
  let m := e.m
  let bs := if e.gettee.isSome then m.span else (sigBody e.u m).2
  let args := (m.inputs ++ m.outputs).zipIdx.map fun (p,i) => (p.name.val,e.firstParam+i)
  let fields := (arena es "Variable").filterMap fun x =>
    if x.cid == e.cid && x.sid == e.sid then some (x.m.name.val,x.idx) else none
  let getters := (arena es "Variable").filterMap fun x =>
    x.getter.map fun i => ("getter:" ++ x.m.name.val,i)
  let earlier := es.takeWhile fun x => x.tag != e.tag || x.idx != e.idx
  let start := earlier.foldl (fun i x =>
    if x.gettee.isSome then i+1 else i + ((x.m.body.getD []).filter fun t => !["return",";"].contains t.val).length) 0
  let body := match e.gettee, m.body with
    | some i,_ => opt (getterBlock m i start)
    | none,some ts => opt (block bs ts (some (args ++ fields ++ getters)) start)
    | _,_ => absent
  let vis := if e.gettee.isSome then "External" else if !m.vis.isEmpty then m.vis.capitalize
             else if e.cid.isNone || m.kind == "modifier" then "Internal" else "Public"
  let virt := m.has "virtual"
  recd "Function" <| origin e.sid e.cid ++ [
    ("span",loc m.span),("name",nameOpt e.u.src m.name),("kind",atom m.kind.capitalize),
    ("visibility",atom vis),("state_mutability",atom (if e.gettee.isSome then "View" else if m.mutability == "nonpayable" then "NonPayable" else m.mutability.capitalize)),
    ("modifiers",seqD []),("marked_virtual",atom (toString virt)),("virtual_",atom (toString virt)),
    ("override_",atom (toString (m.has "override"))),("overrides",seqD []),
    ("parameters",paramIds e),("returns",paramIds e true),("body",body),("body_span",loc bs),
    ("gettee",optId "Variable" e.gettee)]

def auxHir (e : Entry) :=
  let m := e.m
  let fields := match m.kind with
    | "struct" => [("fields",paramIds e)]
    | "enum" => [("variants",seqD (m.inputs.map fun p => atom p.name.val))]
    | "type" => [("ty",typeDoc e.u (m.outputs.headD unnamed) true)]
    | _ => [("parameters",paramIds e)] ++
           (if m.kind == "event" then [("anonymous",atom (toString (m.has "anonymous")))] else [])
  recd e.tag <| origin e.sid e.cid ++ [("span",loc m.span),("name",atom m.name.val)] ++ fields

def itemId (e : Entry) := atom ("ItemId::" ++ refId e.tag e.idx)

abbrev Contracts := List ((Nat × Contract) × Nat)

def contractHir (cs : Contracts) (es : List Entry) (sid : Nat) (c : Contract) (i : Nat) :=
  let items := es.filter (·.cid == some i)
  let special := fun k => optId "Function" ((items.find? (·.m.kind == k)).map (·.idx))
  let cid := fun j => atom (refId "Contract" j)
  let bases := c.bases.filterMap fun t =>
    (cs.find? fun ((_,b),_) => b.name.val == t.val).map fun (_,j) => cid j
  recd "Contract" [
    ("source",atom (refId "Source" sid)),("span",loc c.span),("name",atom c.name.val),
    ("kind",ckind c),("bases",seqD bases),("bases_args",seqD []),
    ("linearized_bases",seqD (cid i :: bases.reverse)),("linearized_bases_args",seqD []),
    ("ctor",special "constructor"),("fallback",special "fallback"),("receive",special "receive"),
    ("items",seqD (items.map itemId))]

def sourceHir (cs : Contracts) (es : List Entry) (u : UnitAst) (sid : Nat) :=
  let contracts := cs.filterMap fun ((s,c),i) =>
    if sid == s then some (c.span.start,atom ("ItemId::" ++ refId "Contract" i)) else none
  let globals := es.filterMap fun e =>
    if e.sid == sid && e.cid.isNone then some (e.m.span.start,itemId e) else none
  let items := (contracts ++ globals).mergeSort fun x y => x.1 ≤ y.1
  recd "Source" [("file",fileDoc u.src),("imports",seqD []),("items",seqD (items.map Prod.snd))]

def hirDoc (us : List UnitAst) :=
  let cs : Contracts := (us.zipIdx.flatMap fun (u,i) => u.contracts.map fun c => (i,c)).zipIdx
  let globals := us.zipIdx.flatMap fun (u,i) => entriesFor u i none (u.globals.filter (·.kind != "pragma"))
  let localItems := cs.flatMap fun ((sid,c),i) =>
    entriesFor (us[sid]?.getD default) sid (some i) c.members
  let es := number (globals ++ localItems)
  let aux := fun k => seqD ((arena es k).map auxHir)
  recd "Hir" [
    ("sources",seqD (us.zipIdx.map fun (u,i) => sourceHir cs es u i)),
    ("contracts",seqD (cs.map fun ((sid,c),i) => contractHir cs es sid c i)),
    ("functions",seqD ((arena es "Function").map (fnHir es))),
    ("structs",aux "Struct"),("enums",aux "Enum"),("udvts",aux "Udvt"),
    ("events",aux "Event"),("errors",aux "Error"),
    ("variables",seqD ((arena es "Variable").map stateVar ++ es.flatMap paramsHir))]

def chosenAst (units : List UnitAst) (paths : String) : String × List Diag := Id.run do
  let mut out := ""
  for path in paths.splitOn "," do
    let file := if path == "stdin" then "<stdin>" else if path.startsWith "./" then (path.drop 2).toString else path
    let some u := units.find? (fun u => u.src.file == file || u.src.realPath == file) |
      return (out,[{msg:="`-Zdump=ast=" ++ path ++ "` did not match any source file",notes:=[{msg:="available source files: " ++ String.intercalate ", " (units.map (·.src.file))}]}])
    out := out ++ (sourceAst u).fmt 0 ++ "\n"
  return (out,[])

def debug (o : Options) (units : List UnitAst) : Output × List Diag :=
  let onFlag := o.unstable.contains
  let ast := if onFlag "dump=ast" || onFlag "ast-stats" || onFlag "span-visitor"
             then astDoc units else atom ""
  let (a,errs) := match o.unstable.find? (·.startsWith "dump=ast=") with
    | some f => chosenAst units (f.drop 9).toString
    | none => (if onFlag "dump=ast" then ast.fmt 0 ++ "\n" else "",[])
  let h := if o.stop == "" && o.unstable.any (·.startsWith "dump=hir") then (hirDoc units).fmt 0 ++ "\n" else ""
  let err := if onFlag "ast-stats" then String.join (units.map fun u => stats (sourceAst u).rows) else ""
  ({ out := a ++ h, err }, if onFlag "span-visitor" then notes ast.spans ++ errs else errs)

end Solar.Debug
