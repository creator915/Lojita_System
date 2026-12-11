import Ag.Types
namespace Ag.Query
open Ag.Types

abbrev StageCompiler := String → Option (Except Diag Step)
abbrev FilterCompiler := String → Except Diag (String → Bool)

structure Part where
  text : String
  start : Nat
  stop : Nat
  deriving Inhabited

def part (rev : List Char) (pos : Nat) : Part :=
  let s := str rev.reverse
  {text := trim s, start := pos + (s.toList.takeWhile Char.isWhitespace).length, stop := pos + s.length}

def scanParts (aliasMode : Bool) : List Char → Nat → Option Char → Bool → List Char → List Part → List Part
  | [], pos, _, _, rev, out => (part rev pos :: out).reverse
  | c::cs, pos, q, esc, rev, out =>
    match q with
    | some qc =>
      scanParts aliasMode cs pos (if c == qc && !esc then none else q) (!esc && c == '\\') (c::rev) out
    | none =>
      if c == '"' || c == '\'' then scanParts aliasMode cs pos (some c) false (c::rev) out
      else if c == '|' then
        let f := part rev pos
        if cs.head? == some '|' && (!out.isEmpty || aliasMode) &&
            (f.text.startsWith "where" || (!(["json","logfmt","count",""].contains f.text)
              && !(f.text.startsWith "sort by"))) then
          match cs with
          | _::rest => scanParts aliasMode rest pos none false ('|'::'|'::rev) out
          | [] => (f::out).reverse
        else scanParts aliasMode cs (f.stop+1) none false [] (f::out)
      else scanParts aliasMode cs pos none false (c::rev) out

def parts (s : String) (aliasMode := false) := scanParts aliasMode s.toList 0 none false [] []

def spaces (n : Nat) := str (List.replicate n ' ')
def repeatChar (n : Nat) (c : Char) := str (List.replicate n c)
def markLines (ls : List String) (pos len width : Nat) (lab : String) : List String :=
  let (_,_,rev) := ls.foldl (fun (i,off,rev) line =>
    let num := toString (i : Nat)
    let r := (spaces (width - num.length) ++ num ++ " | " ++ line) :: rev
    let endp := off + line.length
    let r := if pos ≥ off && pos ≤ endp then
        (spaces (width+1) ++ "| " ++ spaces (pos-off) ++ repeatChar (min (endp-pos) len) '^' ++
          (if lab.isEmpty then "" else " " ++ lab)) :: r
      else r
    (i+1,endp+1,r)) (1,0,[])
  rev.reverse

def annotate (q : String) (pos len : Nat) (d : Diag) : String :=
  let ls := q.splitOn "\n"
  let ls := if q.endsWith "\n" || q.isEmpty then ls.dropLast else ls
  let w := if ls.isEmpty then 0 else (toString ls.length).length
  let gutter := spaces (w+1) ++ "|"
  String.intercalate "\n" (["error: " ++ d.msg, gutter] ++ markLines ls pos len w d.label ++ [gutter] ++
    (d.helps.map fun h => spaces (w+1) ++ "= help: " ++ h)) ++ "\n"

def findStr (s sub : String) := ((s.splitOn sub).headD "").length

def located (q : String) (p : Part) (d : Diag) : String :=
  if d.simple then "" else
  if p.text.isEmpty then annotate q (p.stop - 1) 1 d
  else if d.frag.isEmpty && d.msg.startsWith "this operator takes" then
    let cs := p.text.toList
    let ix := (List.range cs.length).find? fun i => cs[i]? == some '(' &&
      ((cs.drop (i+1)).dropWhile Char.isWhitespace).head? == some ')'
    let k := ix.getD p.text.length + 1
    let loc := p.start + k + ((cs.drop k).takeWhile Char.isWhitespace).length
    annotate q loc 0 {d with label := "- " ++ d.label}
  else if d.msg.startsWith "expecting a parenthesized argument" &&
      (p.text.toList.dropWhile (fun c => c.isAlphanum || c == '_')).head?.any Char.isWhitespace then
    let n := (p.text.toList.takeWhile (fun c => c.isAlphanum || c == '_')).length
    annotate q (p.start+n) (p.stop-(p.start+n)-1) d
  else if d.frag == "\x01END" || (d.frag == "" && (d.msg.startsWith "expecting a parenthesized argument" ||
      d.msg.startsWith "this operator takes" || d.msg.startsWith "expecting the right-hand-side" ||
      d.msg.startsWith "expecting an operand" || d.msg.startsWith "expecting expression for unary")) then
    annotate q p.stop 0 d
  else
    let source := (q.drop p.start).toString
    let rel := if !d.frag.isEmpty && source.contains d.frag then findStr source d.frag else 0
    let len := if d.frag.isEmpty then p.text.length else d.frag.length
    let trail := if p.start + rel + len == p.start + p.text.length && p.stop < q.length &&
        (d.msg.startsWith "unrecognized option" || d.msg.startsWith "expecting a quoted") then
        p.stop - (p.start + p.text.length) else 0
    annotate q (p.start+rel) (len+trail) d

def chIdent (c : Char) := c.isAlphanum || c == '_'
def ident (s : String) := str (s.toList.takeWhile chIdent)

def distRow (c : Char) (xs : List Char) (pr : List Nat) (i : Nat) :=
  let (_,_,rs) := (xs.zip pr.tail!).foldl (fun (diag,left,rs) (x,up) =>
    let n := min (min (up+1) (left+1)) (diag + if c == x then 0 else 1)
    (up,n,n::rs)) (i,i+1,[i+1])
  rs.reverse

def distance (a b : String) : Nat :=
  let (row,_) := a.toList.foldl (fun (prev,i) c => (distRow c b.toList prev i,i+1)) (List.range (b.length+1),0)
  row.getLast!

def names := ["json","parse","logfmt","sort","min","max","sum","avg","count","count_distinct","average",
  "fields","limit","where","split","timeslice","total"]

def unknownOp (s : String) : Diag := Id.run do
  let iden := ident s
  if iden.isEmpty || s.toList.head!.isDigit then return {msg := "unrecognized syntax", frag := s}
  let (_,hint) := names.foldl (fun (best,h) cand =>
    let dist := distance iden cand
    if dist < best && (dist == 1 || (dist * 3 ≤ max iden.length cand.length)) then
      (dist, ["Did you mean \"" ++ cand ++ "\"?"]) else (best,h)) (100,[])
  return {msg := "Expected an operator", frag := iden, helps := [iden ++ " is not a valid operator"] ++ hint}

def splitAsAux : List Char → Option Char → Bool → Nat → List Char → Option (String × String)
  | [], _, _, _, _ => none
  | c::cs, q, esc, dep, rev =>
    match q with
    | some qc =>
      splitAsAux cs (if c == qc && !esc then none else q) (c == '\\' && !esc) dep (c::rev)
    | none =>
      if c.isWhitespace && dep == 0 then
        let tailS := str (cs.dropWhile Char.isWhitespace)
        if tailS.startsWith "as" && ((tailS.toList[2]?).any Char.isWhitespace) then
          some (trim (str rev.reverse), trim (tailS.drop 2).toString)
        else splitAsAux cs none false dep (c::rev)
      else let q' := if c == '"' || c == '\'' then some c else none
           let d' := if c == '(' || c == '[' then dep+1 else if c == ')' || c == ']' then dep-1 else dep
           splitAsAux cs q' false d' (c::rev)

def parseName (s : String) : Option String :=
  if s.startsWith "[\"" || s.startsWith "['" then
    let q := s.toList[1]!
    match ((s.drop 2).toString.splitOn (String.singleton q ++ "]")) with
    | k :: _ :: _ => some (((k.replace "\\\"" "\"").replace "\\'" "'").replace "\\\\" "\\")
    | _ => none
  else if s.toList.head?.any fun c => c.isAlpha || c == '_' then some (ident s) else none

def quoteDiag (c : Char) (s : String) : Diag :=
  let kind := if c == '"' then "double" else "single"
  {msg := "unterminated " ++ kind ++ " quoted string", frag := s, helps :=
    ["Insert a " ++ kind ++ " quote (" ++ String.singleton c ++ ") to terminate this string"]}

def unclosed? (s : String) : Option Diag := Id.run do
  let (_,q,_,st) := s.toList.foldl (fun (n,q,esc,st) c =>
    match q with
    | some (ch,_) =>
      let q' := if ch == c && !esc then none else q
      (n+1,q',c == '\\' && !esc,st)
    | none =>
      if c == '"' || c == '\'' then (n+1,some (c,n),false,st)
      else if c == '(' then (n+1,none,false,n::st)
      else if c == ')' then (n+1,none,false,st.drop 1)
      else (n+1,none,false,st))
    (0,(none : Option (Char × Nat)),false,([] : List Nat))
  if let some (c,n) := q then return some (quoteDiag c (s.drop n).toString)
  if let some n := st.head? then
    let fn := ((s.take n).toString.toList.getLast?).any chIdent
    let title := if fn then "unterminated function call" else "unterminated parenthesized expression"
    return some {msg := title, frag := (s.drop n).toString, label := title, helps :=
      ["Insert a right parenthesis to terminate this " ++ (if fn then "call" else "expression")]}
  return none

def endMarker := "\x01END"

def badCond (e : ExprCompiler) (s : String) : Diag := Id.run do
  let last := s.toList.getLastD ' '
  if last == '!' then return {msg := "expecting expression for unary operator", frag := endMarker, label := "-"}
  if ['=','<','>'].contains last && !["=","==","!=","<",">",">=","<="].contains s then
    return {msg := "expecting the right-hand-side of the comparison", frag := endMarker}
  if ['+','-','*','/'].contains last then
    return {msg := "expecting an operand for binary operator", frag := endMarker, label := "- dangling binary operator", helps := ["Add the operand or delete the operator"]}
  for w in ["and","or","&&","||"] do
    if s.endsWith (" " ++ w) then
      return {msg := "expecting an operand for '" ++ w ++ "' operator", frag := w, label := "- dangling '" ++ w ++ "'", helps := ["Add the operand or delete the '" ++ w ++ "'"]}
  if s.length ≤ 1024 then
    let a := s.toList.toArray
    for n in (List.range s.length).reverse do
      let boundary := !(a[n]?.any chIdent && a[n-1]?.any chIdent)
      if n > 0 && boundary then
        if let .ok _ := e (trim (s.take n).toString) then
          return {msg := "unrecognized option, only the condition can be specified", frag := trim (s.drop n).toString}
  return {msg := "expecting an expression", frag := s}

def whereExpr (e : ExprCompiler) (cond : String) : Except Diag Step := do
  if cond.isEmpty then
    throw {msg := "Expected an expression", frag := "where", last := "Expected an expression", label := "No condition provided for this 'where'", helps :=
      ["Insert an expression whose result determines whether a record should be passed downstream",
        "example: where duration > 100"]}
  if cond.startsWith "-" then throw {msg := "expecting an expression", frag := cond}
  let ev ← match e cond with
    | .error d => if d.msg == "unrecognized syntax" then .error (badCond e cond) else .error d
    | .ok f => .ok f
  let cs := cond.toList
  let atom := trim (str (((cs.dropWhile (· == '(')).reverse.dropWhile (· == ')')).reverse))
  let lit := atom.toInt?.isSome || atom == "null" ||
    ((atom.startsWith "\"" && atom.endsWith "\"" && (atom.splitOn "\"").length == 3) ||
     (atom.startsWith "'" && atom.endsWith "'" && (atom.splitOn "'").length == 3))
  if lit then
    if let .ok v := ev {} then
      let dbg := match v with
        | .int n => "Int(" ++ toString n ++ ")"
        | .str s => "Str(" ++ reprStr s ++ ")"
        | _ => v.display
      let msg := "Expected boolean expression, found " ++ dbg
      throw {msg, frag := cond, last := msg, label := "This is constant", helps :=
        ["Perhaps you meant to compare a field to this value?", "example: where field1 == " ++ v.display]}
  return .row fun r => do
    match ← ev r with
    | .bool b => return if b then some r else none
    | v => throw ("Expected boolean, found " ++ v.rawString)

abbrev NamedStep := String × Nat × Step
abbrev AliasTable := List (String × List NamedStep)

def compilePart (e : ExprCompiler) (other : StageCompiler) (tbl : AliasTable) (p : Part) :
    Except Diag (List NamedStep) := do
  let s := p.text
  if s.isEmpty then throw {msg := "expecting an expression"}
  let name := ident s
  if let some issue := unclosed? s then throw issue
  if let some res := other s then
    let op ← res
    if s == "count" then return [(name,0,.tally "_count")]
    if name == "count" then
      if let ["count","as",k] := ((s.toList.map (fun c => if c.isWhitespace then ' ' else c) |> str).splitOn " ").filter (!·.isEmpty) then
        if k.toList.all chIdent then return [(name,0,.tally k)]
    return [(name,clockCalls s,op)]
  if name == "where" || s.startsWith "where" then
    let suffix := (s.drop 5).toString
    if !suffix.isEmpty && !suffix.toList.head!.isWhitespace then
      throw {msg := "unrecognized option, only the condition can be specified", frag := suffix}
    return [(name,clockCalls s,← whereExpr e (trim suffix))]
  if let some (a,b) := splitAsAux s.toList none false 0 [] then
    let some dest := parseName b | throw {msg := "expecting a name for the field", frag := b, helps := ["Give the value a name"]}
    let ev ← match e a with
      | .ok v => .ok v
      | .error d =>
        if d.msg != "unrecognized syntax" then .error d else
        if a.toList.head?.any (fun c => !chIdent c && c != '(' && c != '"' && c != '\'') then .error {msg := "expecting an expression",frag := s}
        else .error (unknownOp s)
    return [("assign",clockCalls s,.row fun r => do return some (r.put dest (← ev r)))]
  if let some x := tbl.lookup name then return x
  throw (unknownOp s)

def compileParts (expr : ExprCompiler) (stage : StageCompiler) (tbl : AliasTable) (q : String) (ps : List Part) :
    List NamedStep × String × Option String :=
  Id.run do
    let mut ops := []
    let mut parseErrors : List String := []
    let mut semantic : Option (String × String) := none
    let mut skip := false
    for p in ps do
      if skip then
        skip := false
        if !p.text.isEmpty then
          parseErrors := annotate q p.start (p.stop-p.start) {msg := "unrecognized option, only the 'from' and 'nodrop' options are available"} :: parseErrors
        continue
      if p.text == "parse" && p.stop > p.start+p.text.length then
        parseErrors := annotate q p.stop 1 {msg := "expecting a quoted string",helps := ["Enclose the text in a single or double-quoted string"]} :: parseErrors
        skip := true
        continue
      if p.text.endsWith " by" && p.stop < q.length && (["count","min","max","sum","average","avg","count_distinct"].contains (ident p.text)) then
        let d := annotate q (p.stop-1) 1 {msg := "expecting an expression"}
        parseErrors := (d ++ d) :: parseErrors
        continue
      let res := if p.text == "where" && p.stop < q.length then
          .error ({msg := "expecting an expression",frag := ""} : Diag)
        else compilePart expr stage tbl p
      match res with
      | .ok xs => ops := xs.reverse ++ ops
      | .error d =>
        let msg := if p.text == "where" && p.stop < q.length && d.msg == "expecting an expression" then
            annotate q (p.stop-1) 1 d
          else if d.msg == "expecting an expression" && d.frag == "," && p.text.endsWith "," then
            let t := annotate q (p.stop-1) 1 d
            t ++ t
          else located q p d
        if d.simple || d.last != "Failed to parse query" then
          if semantic.isNone then semantic := some (msg,if d.simple then d.msg else d.last)
        else if d.msg != "Expected an operator" || parseErrors.isEmpty then parseErrors := msg :: parseErrors
    if !parseErrors.isEmpty then return (ops.reverse, String.join parseErrors.reverse, some "Failed to parse query")
    if let some (msg,last) := semantic then return (ops.reverse,msg,some last)
    return (ops.reverse,"",none)

/-- Before the first aggregation, ordinary operators act on records as they arrive;
    a pending sort consumes the resulting record stream. -/
def placeSort : List (String × Step) → List Step → List Step
  | [], ss => ss.reverse
  | (name, op)::rest, ss =>
    if name == "sort" then placeSort rest (op::ss)
    else match op with
    | .tally _ | .batch _ => ss.reverse ++ [op] ++ rest.map Prod.snd
    | _ => op :: placeSort rest ss

/-- Assign the clock calls of each expanded pipeline stage their own range
    in the record's observation array. Pure stages do not copy the record. -/
def setClockBase (base : Nat) : Step → Step
  | .row f => .row fun r => f {r with clockBase := base}
  | .scan v f => .scan v fun s r => f s {r with clockBase := base}
  | .batch f => .batch fun cols rs => f cols (rs.map fun r => {r with clockBase := base})
  | op => op

def schedule (xs : List NamedStep) : Nat × List (String × Step) :=
  let (n,rev) := xs.foldl (fun (base,acc) (k,arity,s) =>
    (base+arity,(k, if arity == 0 then s else setClockBase base s)::acc)) (0,[])
  (n,rev.reverse)

structure Plan where
  clockCount : Nat
  acceptLine : String → Bool
  steps : List Step

def compile (e : ExprCompiler) (stage : StageCompiler) (filt : FilterCompiler)
    (tbl : AliasTable) (q : String) : Except String Plan := do
  let ps := parts q
  let f := ps.headD {text := "",start := 0,stop := 0}
  let pred ← match filt f.text with
    | .ok f => .ok f
    | .error d =>
      let count := if d.msg.startsWith "unterminated" then 4 else 1
      .error (String.join (List.replicate count (located q f d)) ++ "Error: " ++ (if d.simple then d.msg else d.last) ++ "\n")
  let (ops, errs, last) := compileParts e stage tbl q ps.tail!
  if let some msg := last then throw (errs ++ "Error: " ++ msg ++ "\n")
  let (clockCount, stages) := schedule ops
  return {acceptLine := pred, steps := placeSort stages [], clockCount}

end Ag.Query
