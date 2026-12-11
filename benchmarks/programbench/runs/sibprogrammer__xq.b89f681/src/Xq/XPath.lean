import Xq.Types
import Xq.XNav
import Xq.XParse
import Xq.XNum
import Xq.XValue
namespace Xq.XPath

open Xq.Types Xq.XNav Xq.XParse Xq.XNum Xq.XValue

abbrev Query := Focus → Except String Val

def keepAt (v : Val) (pos : Nat) : Bool :=
  match v with
  | .num x => x == natFloat pos
  | _ => asBool v

def filterBy (p : Query) (ls : List Loc) : Except String (List Loc) := do
  let size := ls.length
  let mut out := []
  let mut i := 1
  for l in ls do
    if keepAt (← p ⟨l, i, size⟩) i then out := l :: out
    i := i+1
  return out.reverse

def oneStep (a : Index) (axis : Axis) (test : Test) (p : Option Query) (l : Loc) :
    Except String (List Loc) :=
  let ls := (axisLocs a l axis).filter (testLoc a axis test)
  match p with
  | none => .ok ls
  | some pred => filterBy pred ls

def deepScope : Expr → Bool
  | .step _ .descSelf .node [] => true
  | _ => false

-- An axis streams matches for each input occurrence. In particular two
-- children can emit the same parent twice. Only a union removes duplicates.
-- The first bracket sees an axis group; subsequent brackets filter the
-- resulting stream (so //a[last()] and //a[@id][last()] differ).
def navigate (a : Index) (base : Query) (axis : Axis) (test : Test) (ps : List Query)
    (interleaved : Bool := false) : Query := fun c => do
  let input ← asNodes (← base c)
  let first := oneStep a axis test ps.head?
  let matched ← match input with
    | [] => pure []
    | [l] => first l
    | _ => do
      let ls := (← input.mapM first).flatten
      pure (if interleaved then docOrder ls else ls)
  return .nodes (← (ps.drop 1).foldlM (fun ls p => filterBy p ls) matched)

-- Selection and scalar evaluation are distinct: a scalar function has no
-- iterator. Validate its syntax even when selecting, but do not run its body.
def canSelect (e : Expr) (first : Bool) : Bool :=
  match e with
  | .root | .ctx | .step .. | .filter .. => true
  | .call n _ => n == "reverse"
  | .bin op _ _ => op == "|" || (first && ["=", "!=", "<", "<=", ">", ">=", "and", "or"].contains op)
  | _ => false

mutual
def compile (a : Index) : Expr → Except String Query
  | .root => .ok (fun _ => .ok (.nodes [loc 0]))
  | .ctx => .ok (fun c => .ok (.nodes [c.here]))
  | .str s => .ok (fun _ => .ok (.str s))
  | .num s => let v := readNum s; .ok (fun _ => .ok (.num v))
  | .neg e => do
    let q ← compile a e
    return fun c => do return .num (-(asNum a (← q c)))
  | .call fn args => do
    checkFn fn args.length
    let qs ← compileArgs a args
    match fn, args, qs with
    | "matches", [_, .str pat], [input, _] =>
      let test ← matchPattern pat
      return fun c => do return testPattern a test (← input c)
    | "replace", [_, .str pat, _], [input, _, subst] =>
      let prog := replacement pat
      return fun c => do applyReplacement a (← prog) (← input c) (← subst c)
    | _, _, _ => return fun c => do call a c fn (← qs.mapM (· c))
  | .bin op e f => do
    let p ← compile a e
    let q ← compile a f
    return fun c => do
      let x ← p c
      if op == "and" && !asBool x then return .flag false
      if op == "or" && asBool x then return .flag true
      binary a op x (← q c)
  | .filter e cond => do
    let q ← compile a e
    let p ← compile a cond
    if !canSelect e false then return fun _ => .ok (.nodes [])
    return fun c => do return .nodes (← filterBy p (enumerated (← q c)))
  | .step (.step e .descSelf .node []) .child t [] => do
    return navigate a (← compile a e) .desc t []
  | .step e axis t guards => do
    return navigate a (← compile a e) axis t (← compileArgs a guards) (axis == .child && deepScope e)

def compileArgs (a : Index) : List Expr → Except String (List Query)
  | [] => .ok []
  | e :: es => do return (← compile a e) :: (← compileArgs a es)
end

def evalExpr (e : Expr) (doc : Node) : Except String (Index × Val) := do
  let a := build doc
  let q ← compile a e
  return (a, ← q {})

def evaluate (s : String) (doc : Node) : Except String (Index × Val) := do
  evalExpr (← parse s) doc

-- Like -n: a valid scalar expression has no selected XML nodes.
def selectNodes (s : String) (doc : Node) : Except String (List Node) := do
  let e ← parse s
  let a := build doc
  let q ← compile a e
  if !canSelect e false then return []
  return (enumerated (← q {})).map (renderNode a)

def formatted (a : Index) (ls : List Loc) (fmt : Node → Result) : Result := Id.run do
  let mut r : Result := {}
  for l in ls do
    let n := renderNode a l
    let v := fmt (forDisplay n)
    let out := if v.code == 0 && blankText n && v.out.toList.all white then "\n" else v.out
    r := {out := r.out ++ out, err := r.err ++ v.err, code := v.code,
          written := if v.code != 0 then r.out.length + v.written else 0}
    if v.code != 0 then return r
  return r

-- Selecting once (-e) uses a node's InnerText, not the scalar value
-- returned by -x. Scalar functions do not enumerate nodes. A satisfied
-- top-level binary predicate selects its context, at most once.
def firstMatch (e : Expr) : Val → Option Loc
  | .nodes ls => ls.head?
  | .flag true => match e with | .bin _ _ _ => some (loc 0) | _ => none
  | _ => none

def queryResult (s : String) (first node : Bool) (doc : Node) (fmt : Node → Result) :
    Except String Result := do
  let e ← parse s
  let a := build doc
  let q ← compile a e
  if (first || node) && !canSelect e first then return ok ""
  match q {} with
  | .error msg => return fail ("XPath error: " ++ msg)
  | .ok v =>
    if first then
      let some l := firstMatch e v | return ok ""
      if node then return formatted a [l] fmt
      return ok (trim (innerText a l) ++ "\n")
    match v with
    | .nodes ls =>
      if node then return formatted a ls fmt
      return ok (String.join (ls.map (fun l => trim (value a l) ++ "\n")))
    | .num x => return if node then ok "" else ok (cliNum x ++ "\n")
    | .flag _ | .whole _ => return if node then ok "" else fail ("unknown type error: " ++ asStr a v)
    | .str out => return if node then ok "" else ok (trim out ++ "\n")
    | .raw bs => return if node then ok "" else {rawOut := some (trimBytes bs ++ [10])}

def run (opts : Opts) (doc : Node) (fmt : Node → Result) : Result :=
  let first := opts.xpath.isEmpty
  let s := if first then opts.extract else opts.xpath
  match queryResult s first opts.node doc fmt with
  | .error e => fail (if first || opts.node then "XPath error: " ++ e else "unable to parse the XPath query")
  | .ok r => r

end Xq.XPath
