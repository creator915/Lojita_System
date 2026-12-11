import Std
import Ag.Types
import Ag.Yaml
import Ag.RuleRegex
import Ag.RuleSchema
import Ag.RuleCheck
namespace Ag.RuleMatch
open Ag.Types Ag.Yaml Ag.RuleCheck Ag.RuleSchema

def preorder (a b : Span) := a.lo < b.lo || a.lo == b.lo && a.hi >= b.hi
def wraps (a b : Span) := a.lo ≤ b.lo && b.hi ≤ a.hi && a != b

private def uniqSpans (xs : List Span) : List Span := Id.run do
  let mut seen : Std.HashSet (Nat × Nat) := {}
  let mut spans := []
  for s in xs do
    let k := (s.lo,s.hi)
    if !seen.contains k then
      seen := seen.insert k
      spans := s :: spans
  return spans.reverse

structure Ctx where
  doc : Doc
  find : Find
  kinds : Kinds
  utils : Val
  named : Thunk (List Span)
  allNodes : Thunk (List Span)

def mkCtx (doc : Doc) (utils : Val) (find : Find) (kinds : Kinds) : Ctx :=
  let named : Thunk (List Span) := Thunk.mk fun _ =>
    let hits := find doc.lang "$RULE_NODE" "smart" "" doc.src
    let extra := if hits.isEmpty || hits.all (fun h => !(slice doc.src h.span).contains '(') then
      let keys := match doc.lang with
        | "Python" => ["module","block","expression_statement","assignment","function_definition","return_statement","call","argument_list","binary_operator","attribute","identifier","string","integer","list","dictionary","pair"]
        | _ => ["program","expression_statement","statement_block","lexical_declaration","variable_declarator","function_declaration","if_statement","return_statement","call_expression","member_expression","arguments","formal_parameters","binary_expression","assignment_expression","identifier","property_identifier","number","string","array","object","pair"]
      keys.flatMap (fun k => kinds doc.lang k doc.src)
      else []
    uniqSpans ((hits++extra).map Hit.span) |>.mergeSort preorder
  let allNodes : Thunk (List Span) := Thunk.mk fun _ =>
    uniqSpans (named.get ++ (find doc.lang "$$RULE_NODE" "smart" "" doc.src).map Hit.span) |>.mergeSort preorder
  ⟨doc,find,kinds,utils,named,allNodes⟩

private def sameText (src : String) (a b : Span) := a == b || slice src a == slice src b
private def combine (doc : Doc) (h newHit : Hit) : Option Hit := Id.run do
  let mut single := h.single
  let mut multi := h.multi
  for (key,b) in newHit.single do
    if let some a := single.lookup key then
      if !sameText doc.src a b then return none
    else single := single ++ [(key,b)]
  for (key,bs) in newHit.multi do
    if let some as_ := multi.lookup key then
      if !(List.zip as_ bs).all (fun (a,b) => sameText doc.src a b) || as_.length != bs.length then return none
    else multi := multi ++ [(key,bs)]
  return some {h with single,multi}

structure Pred where
  seed : Option (List Span)
  apply : Hit → Option Hit

def pass : Pred := ⟨none,some⟩
def failP : Pred := ⟨some [],fun _ => none⟩

private def fromHits (d : Doc) (xs : List Hit) : Pred :=
  let idx := xs.foldr (fun h (m : Std.HashMap (Nat × Nat) (List Hit)) =>
    let k := (h.span.lo,h.span.hi)
    m.insert k (h :: m[k]?.getD [])) {}
  ⟨some (uniqSpans (xs.map Hit.span)),fun h =>
    (idx[(h.span.lo,h.span.hi)]?.getD []).findSome? (combine d h)⟩

private def predBy (f : Hit → Bool) : Pred :=
  ⟨none,fun h => if f h then some h else none⟩

def both (a b : Pred) : Pred :=
  ⟨a.seed.orElse (fun _ => b.seed),fun h => (a.apply h).bind b.apply⟩

def either (a b : Pred) : Pred :=
  ⟨do return uniqSpans ((← a.seed) ++ (← b.seed)),fun h => (a.apply h).orElse (fun _ => b.apply h)⟩

private def fetchKind (ctx : Ctx) (k : String) :=
  fromHits ctx.doc (ctx.kinds ctx.doc.lang k ctx.doc.src)

private def patternP (ctx : Ctx) (v : Val) : Pred :=
  let src := patSrc v
  let pat := trim src
  if isMeta pat && (patSel v).isEmpty then
    let name := varName pat
    let multi := pat.startsWith "$$$"
    ⟨none,fun h =>
      if name.isEmpty || name.startsWith "_" then some h
      else combine ctx.doc h {
        span := h.span, single := if multi then [] else [(name,h.span)], multi := if multi then [(name,[h.span])] else []}⟩
  else fromHits ctx.doc (ctx.find ctx.doc.lang src (patStrict v) (patSel v) ctx.doc.src)

private def pos (src : String) (offset : Nat) :=
  let bs := (src.toUTF8.extract 0 offset).data.toList
  bs.foldl (fun (p : Nat × Nat) b => if b == 10 then (p.1+1,0) else (p.1,p.2+1)) (0,0)

private def direct (stack : List Span) (parent child : Span) :=
  wraps parent child && !stack.any (fun m => wraps parent m && wraps m child)

private def parentOf (stack : List Span) (child : Span) : Option Span :=
  (stack.filter (fun p => wraps p child)).foldl (fun a s =>
    if a.all (fun t => wraps t s) then some s else a) none

private def leftOf (a b : Span) := a.hi ≤ b.lo && a != b

private def gap (s : String) (lo hi : Nat) := slice s ⟨lo,hi⟩

private def fieldFits (s field : String) (parent child : Span) : Bool :=
  if field.isEmpty then true
  else
    let before := gap s parent.lo child.lo
    let after := gap s child.hi parent.hi
    match field with
    | "function" | "constructor" => !before.contains '(' && after.contains '('
    | "arguments" | "parameters" =>
      before.contains '(' || (slice s child).startsWith "("
    | "body" => before.contains '{' || before.contains ':' || (slice s child).startsWith "{"
    | "name" => !(before.contains '(' || before.contains '{' || before.contains '=')
    | "object" => !before.contains '.' && !before.contains '['
    | "property" => before.contains '.'
    | "index" => before.contains '['
    | "key" => after.contains ':'
    | "value" => before.contains ':' || before.contains '='
    | "left" => child.lo == parent.lo || after.contains '='
    | "right" => child.hi == parent.hi || before.contains '='
    | "condition" => !before.contains '{' && !before.contains ')'
    | "consequence" => !before.contains "else" && (before.contains ')' || before.contains ':')
    | "alternative" => before.contains "else"
    | _ => true

private def appendSecondary (h : Hit) (s : Span) :=
  let sec := h.secondary ++ [s]
  {h with secondary := sec, multi := h.multi.filter (fun p : String × List Span => p.1 != "secondary") ++ [("secondary",sec)]}

private def relPred (ctx : Ctx) (key : String) (spec : Val) (child : Pred) (stop? : Option Pred) : Pred :=
  let field := strField spec "field"
  let neighbor := (optVal spec "stopBy").isNone || strField spec "stopBy" == "neighbor"
  let src := ctx.doc.src
  let inner := key == "inside" || key == "has"
  let ancestors := key == "inside"
  let forward := key == "precedes"
  let nodes := Thunk.mk fun _ => match child.seed with | some xs => xs | none => ctx.allNodes.get
  ⟨none,fun h => Id.run do
    let s := h.span
    let fits := fun (t : Span) => if inner then
        if ancestors then wraps t s else wraps s t
      else if forward then leftOf s t else leftOf t s
    let candidates := (nodes.get.filter fits)
    let candidates := if ancestors then candidates.mergeSort (fun a b => a.hi-a.lo ≤ b.hi-b.lo)
      else if !inner && !forward then candidates.mergeSort (fun a b => a.lo ≥ b.lo)
      else candidates.mergeSort preorder
    for t in candidates do
      if inner then
        let (par,ch) := if ancestors then (t,s) else (s,t)
        if !fieldFits src field par ch then continue
        if neighbor && !direct ctx.named.get par ch then continue
        if let some st := stop? then
          if ctx.allNodes.get.any (fun m => wraps par m && wraps m ch && (st.apply {h with span := m}).isSome) then continue
      else
        let stack := ctx.allNodes.get
        if parentOf stack s != parentOf stack t then continue
        let (l,r) := if forward then (s,t) else (t,s)
        if neighbor && !(trim (gap src l.hi r.lo)).isEmpty then continue
        if let some st := stop? then
          let par := parentOf stack s
          if stack.any (fun m => leftOf l m && leftOf m r && parentOf stack m == par && (st.apply {h with span := m}).isSome) then continue
      if let some out := child.apply {h with span := t} then return some (appendSecondary {out with span := s} t)
    return none⟩

private def nthMatch (form : String) (idx : Nat) :=
  let s := form.replace " " ""
  if let some n := s.toNat? then idx == n
  else
    match s.splitOn "n" with
    | [a,b] =>
      let a := if a == "" || a == "+" then 1 else if a == "-" then -1 else a.toInt?.getD 0
      let b := ((b.dropWhile (· == '+')).toString.toInt?).getD 0
      let d := (idx : Int) - b
      if a == 0 then d == 0 else d % a == 0 && d / a >= 0
    | _ => false

private def nthP (ctx : Ctx) (t : Val) (ofRule : Option Pred) : Pred :=
  let form := (nthPos t).scalar
  let rev := strField t "reverse" == "true"
  predBy fun h => Id.run do
    let ns := ctx.named.get
    let par := parentOf ns h.span
    let sibs := ns.filter (fun s => parentOf ns s == par && ofRule.all (fun p => (p.apply {h with span := s}).isSome))
    let sibs := if rev then sibs.reverse else sibs
    let idx := sibs.findIdx (· == h.span)
    return idx < sibs.length && nthMatch form (idx+1)

private def lowerSimple (token : String) : Val := Id.run do
  let key := String.ofList (token.toList.takeWhile (· != ':'))
  let mut parts := [("kind",Val.str key)]
  if token.contains ':' then
    let ps := (token.drop (key.length+1)).toString
    let fn := String.ofList (ps.toList.takeWhile (· != '('))
    let arg := ((ps.drop (fn.length+1)).dropEnd 1).toString
    if fn == "nth-child" then parts := parts ++ [("nthChild",.str arg)]
    else if fn == "first-child" then parts := parts ++ [("nthChild",.str "1")]
    else if fn == "last-child" then parts := parts ++ [("nthChild",.obj [("position",.atom "1"),("reverse",.atom "true")])]
    else if fn == "has" then parts := parts ++ [("has",.obj [("kind",.str arg),("stopBy",.str "end")])]
    else if fn == "not" then parts := parts ++ [("not",.obj [("kind",.str arg)])]
  return .obj parts

private def oneSelector (s : String) : Val := Id.run do
  let tok := (((s.replace ">" " > ").replace "+" " + ").replace "~" " ~ ").splitOn " "
  let mut expr := Val.obj []
  let mut rel := "inside"
  let mut mode := "end"
  for t in tok do
    if t == "" then continue
    if [">","+","~"].contains t then
      rel := if t == ">" then "inside" else "follows"
      mode := if t == "~" then "end" else "neighbor"
    else
      let base := lowerSimple t
      if expr.pairs.isEmpty then expr := base
      else expr := .obj (base.pairs ++ [(rel,.obj (expr.pairs ++ [("stopBy",.str mode)]))])
      rel := "inside"
      mode := "end"
  return expr

private def sugar (s : String) := s.toList.any (fun c => c.isWhitespace || ">+,~:".toList.contains c)

def compile (ctx : Ctx) : Nat → Val → Pred
  | 0,_ => failP
  | n+1,v => Id.run do
    let v := asRule v
    let mut p := pass
    if let some pat := v.get? "pattern" then p := both p (patternP ctx pat)
    if let some k := v.get? "kind" then
      let ks := trim k.scalar
      if sugar ks then
        let parts := ks.splitOn ","
        let pr := parts.foldl (fun a s => either a (compile ctx n (oneSelector s))) failP
        p := both p pr
      else p := both p (fetchKind ctx ks)
    if let some r := v.get? "regex" then
      if let .ok rx := Ag.RuleRegex.compile r.scalar then
        p := both p (predBy (fun h => Ag.RuleRegex.accepts rx (slice ctx.doc.src h.span)))
      else return failP
    if let some r := v.get? "range" then
      let a := position (r.get "start")
      let b := position (r.get "end")
      p := both p (predBy (fun h => a == some (pos ctx.doc.src h.span.lo) && b == some (pos ctx.doc.src h.span.hi)))
    if let some t := v.get? "nthChild" then
      p := both p (nthP ctx t ((t.get? "ofRule").map (compile ctx n)))
    if let some t := v.get? "all" then
      for sub in t.items do p := both p (compile ctx n sub)
    if let some t := v.get? "any" then
      p := both p (t.items.foldl (fun a u => either a (compile ctx n u)) failP)
    if let some t := v.get? "not" then
      let no := compile ctx n t
      p := both p (predBy (fun h => (no.apply h).isNone))
    if let some t := v.get? "matches" then
      let pr := (ctx.utils.get? t.scalar).map (compile ctx n)
      p := both p (pr.getD failP)
    for key in relations do
      if let some r := v.get? key then
        let cond := compile ctx n (cutRelations r)
        let stop := ((optVal r "stopBy").filter Val.map?).map (compile ctx n)
        p := both p (relPred ctx key r cond stop)
    return p


def expandSide (ctx : Ctx) (forward : Bool) (rel : Val) : Hit → Option Span :=
  let child := compile ctx 128 (cutRelations rel)
  let bound := (optVal rel "stopBy").filter Val.map? |>.map (compile ctx 128)
  let p := relPred ctx (if forward then "precedes" else "follows") rel child bound
  fun h => ((p.apply h).bind (fun m => m.secondary.getLast?))

def expanded (ctx : Ctx) (fixer : Val) : Hit → Hit :=
  let begin? := (optVal fixer "expandStart").map (expandSide ctx false)
  let end? := (optVal fixer "expandEnd").map (expandSide ctx true)
  if begin?.isNone && end?.isNone then id else fun h =>
    let lo := ((begin?.bind (· h)).map Span.lo).getD h.span.lo
    let hi := ((end?.bind (· h)).map Span.hi).getD h.span.hi
    {h with explicitEdit := some ⟨lo,hi⟩}

def matchRule (ctx : Ctx) (rule : Rule) : List Hit := Id.run do
  let mut m := compile ctx 128 rule.body
  for (k,sub) in rule.constraints do
    let c := compile ctx 128 sub
    let p : Pred := ⟨none,fun h => do
      if let some s := h.single.lookup k then
        let matched ← c.apply {h with span := s}
        return {matched with span := h.span}
      return h⟩
    m := both m p
  let candidates := match m.seed with | some xs => xs | none => ctx.named.get
  return (candidates.mergeSort preorder).filterMap (fun s => m.apply {span := s})

end Ag.RuleMatch
