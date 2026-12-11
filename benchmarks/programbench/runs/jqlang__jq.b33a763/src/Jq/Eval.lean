import Jq.Types
import Jq.Core
import Jq.Ops
import Jq.Json
import Jq.Paths
import Jq.Regex
import Jq.Strings
import Jq.Builtin
import Jq.Higher
namespace Jq.Eval
open Jq.Types Jq.Core

open Jq.Ops Jq.Paths Jq.Builtin Jq.Higher

def createObject (ev : Eval) (c : Context) (items : List F) (x : J) : Step :=
  let field (acc : Step) (p : F) := chain acc fun obj =>
    chain (ev c (p.atN 0) x) fun k =>
      match k with
      | .str s => chain (ev c (p.atN 1) x) fun v => one (obj.put s v)
      | _ => failMsg ("Cannot use " ++ describe k ++ " as object key")
  items.foldl field (one (.obj []))

def interpolate (ev : Eval) (c : Context) (f : F) (x : J) : Step :=
  let part (acc : Step) (p : F × Nat) :=
    chain (ev c p.1 x) fun y =>
      let text := if p.2 % 2 == 0 || f.s == "" then one (.str (rawText y))
                  else liftJ (Jq.Strings.format Jq.Json.dump f.s y)
      chain text fun t => chain acc fun prev => one (.str (prev.asStr ++ t.asStr))
  f.xs.zipIdx.foldl part (one (.str ""))

def bindPat (fuel : Nat) (c : Context) (p : F) (x : J) : Except String Context := do
  match fuel with
  | 0 => throw "Pattern too deep"
  | n+1 =>
    match p.tag with
    | "var" => return c.extend p.s x
    | "array" =>
      let mut ctx := c
      for (a,i) in p.xs.zipIdx do
        ctx ← bindPat n ctx a (← index x (jnat i))
      return ctx
    | "obj" =>
      let mut ctx := c
      for kv in p.xs do
        let k := kv.atN 0
        let key := if k.tag == "var" then (c.vars.lookup k.s).getD .null else k.v
        ctx ← bindPat n ctx (kv.atN 1) (← index x key)
      return ctx
    | "bin" =>
      let ctx := (patternVars p).foldl (fun u key => u.extend key .null) c
      match bindPat n ctx (p.atN 0) x with
      | .ok ctx' => return ctx'
      | _ => bindPat n ctx (p.atN 1) x
    | _ => return c

def withPat (c : Context) (p : F) (v : J) (k : Context → Step) : Step :=
  match bindPat 256 c p v with
  | .ok c' => k c'
  | .error e => failMsg e

def folding (ev : Eval) (c : Context) (f : F) (x : J) : Step :=
  chain (ev c (f.atN 2) x) fun init =>
    collect (ev c (f.atN 0) x) fun input => fun w => Id.run do
      let mut acc := init
      let mut rev := []
      let mut state := w
      for v in input do
        let .ok ctx := bindPat 256 c (f.atN 1) v | return withPat c (f.atN 1) v (fun _ => emit []) state
        let (us,s) := ev ctx (f.atN 3) acc state
        state := s
        if s.stopped then return (rev.reverse,s)
        acc := us.getLast?.getD .null
        if f.tag == "foreach" then
          let (outs,t) := runMany us (ev ctx (f.atN 4)) s
          rev := outs.reverse ++ rev
          state := t
          if t.stopped then return (rev.reverse,t)
      if f.tag == "foreach" then return (rev.reverse,state)
      return ([acc],state)

def defineFn (c : Context) (f : F) : Context :=
  let ps := f.xs.take (f.xs.length - 2)
  let fn := Closure.fn f.s ps (f.atN ps.length) c.vars c.defs false
  { c with defs := fn :: c.defs }

def applyFn (ev : Eval) (c : Context) (f : F) (x : J) (fn : Closure) : Step :=
  match fn with
  | .fn _ params body vars outer isArg =>
    let initial := { c with vars, defs := if isArg then outer else fn :: outer }
    let bindOne (p : F × F) (k : Context → Step) (ctx : Context) :=
      let (param, arg) := p
      if param.tag == "var" then
        chain (ev c.plain arg x) fun v => k (ctx.extend param.s v)
      else
        let argFn := Closure.fn param.s [] arg c.vars c.defs true
        k { ctx with defs := argFn :: ctx.defs }
    (params.zip f.xs).foldr bindOne (fun ctx => ev ctx body x) initial

def invoke (ev : Eval) (c : Context) (f : F) (x : J) : Step :=
  match c.defs.find? (fun | .fn name ps _ _ _ _ => name == f.s && ps.length == f.xs.length) with
  | some fn => applyFn ev c f x fn
  | none => higher ev c f x

def fallback (first second : Step) : Step := fun w =>
  let (xs,s) := first w
  let ys := xs.filter J.truth
  if !ys.isEmpty || s.stopped then (ys,s) else second s

-- Fuse an input generator with its continuation.  The current file, line
-- and remaining stream change before the right side runs for each value.
def pipeInputs (ev : Eval) (c : Context) (b : F) : Step := fun w => Id.run do
  let mut state := w
  let mut rev := []
  let mut n := 0
  for _ in [:w.pending.length] do
    if state.pending.isEmpty || (n >= c.cap && c.cap != 100000) then break
    let (vs,s) := chain (nextInput false 1) (ev c b) state
    rev := vs.reverse ++ rev
    n := n+vs.length
    state := s
    if s.stopped then break
  return (rev.reverse,state)

def infixOp (ev : Eval) (c : Context) (f : F) (x : J) : Step :=
  let a := f.atN 0
  let b := f.atN 1
  let left := ev c a x
  let right := ev c b x
  match f.s with
  | "|" => if a.tag == "call" && a.s == "inputs" then pipeInputs ev c b else pipe ev c a b x
  | "," => append left right
  | "//" => fallback left right
  | "and" | "or" => chain left fun y =>
    if y.truth == (f.s == "or") then one (.bool y.truth)
    else chain right fun z => one (.bool z.truth)
  | "=" | "|=" | "+=" | "-=" | "*=" | "/=" | "%=" | "//=" =>
    assignment ev c f.s a b x
  | op => chain right fun y => chain left fun z => liftJ (binary op z y)

def handleTry (a : Step) (k : J → Step) : Step := fun w =>
  let (vs,s) := a w
  match s.err with
  | none => (vs,s)
  | some err =>
    let (ys,t) := k err {s with err := none}
    (vs ++ ys,t)

def normalized (v : J) : J :=
  match v with
  | .num s => .num (Jq.Json.normalize s)
  | _ => v

def valueStep (ev : Eval) (c : Context) (f : F) (x : J) : Step :=
  let a := f.atN 0
  let gen := ev c a x
  match f.tag with
  | "lit" => one (normalized f.v)
  | "var" =>
    if f.s == "__loc__" then
      let line := ((c.source.take f.pos).toString.splitOn "\n").length
      one (.obj [("file",.str "<top-level>"),("line",jnat line)])
    else one ((c.vars.lookup f.s).getD .null)
  | "neg" =>
    if a.tag == "lit" && a.v.kind == "number" && a.v.asStr == "0" then one (jnat 0)
    else chain gen fun v => liftJ (negate v)
  | "array" =>
    if f.xs.isEmpty then one (.arr []) else collect gen fun vs => one (.arr vs)
  | "obj" => createObject ev c f.xs x
  | "interp" => interpolate ev c f x
  | "format" => liftJ (Jq.Strings.format Jq.Json.dump f.s x)
  | "reduce" | "foreach" => folding ev c f x
  | _ => emit []

def evaluate (ev : Eval) (c : Context) (f : F) (x : J) : Step :=
  let a := f.atN 0
  let b := f.atN 1
  match f.tag with
  | "id" | "each" | "idx" | "slice" | "field" => navigation ev c f x
  | "call" => invoke ev c f x
  | "bin" => infixOp ev c f x
  | "opt" => optional (ev c a x)
  | "try" => handleTry (ev c a x) fun e => if b.tag == "" then emit [] else ev c b e
  | "if" => chain (ev c.plain a x) fun cond => ev c (if cond.truth then b else f.atN 2) x
  | "as" => chain (ev c.plain a x) fun v => withPat c b v fun ctx => ev ctx (f.atN 2) x
  | "def" => ev (defineFn c f) (f.xs.getLast?.getD default) x
  | "label" => fun w =>
    let (ys,t) := ev c a x w
    (ys,if t.label == f.s then {t with label := ""} else t)
  | "break" => fun w => ([],{w with label := f.s})
  | _ =>
    let r := valueStep ev c.plain f x
    if c.track then chain r fun v => failMsg ("Invalid path expression with result " ++ Jq.Json.dump v)
    else r

def eval : Nat → Eval
  | 0 => fun _ _ _ => failMsg "Too deep recursion"
  | n+1 => fun c f x => evaluate (eval n) c f x

end Jq.Eval
