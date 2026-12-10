import Argc.Types
import Argc.EvalBase
namespace Argc.EvalBind
open Argc.Types Argc.EvalBase

def checkChoices (p : Param) (subject : String) (vs : List String) : Except String Unit := do
  -- Function choices without validation are completion-only. Evaluating arbitrary
  -- shell code is outside the pure evaluator, so it has no dynamic candidates.
  if !p.choices.isEmpty || (!p.choiceFn.isEmpty && p.validateFn) then
    if let some v := vs.find? (fun v => !p.choices.contains v) then
      throw (invalidValue v subject p.choices)

def hasPrefixName (p : Param) (k : String) :=
  (!p.longName.isEmpty && k.startsWith p.longName) ||
  (!p.shortName.isEmpty && k.startsWith p.shortName)

def useValues (u : Use) : List String :=
  if u.param.prefixed && hasPrefixName u.param u.name && u.vals.isEmpty then ["1"] else u.vals

def checkUses (p : Param) (us : List Use) : Except String Unit := do
  for u in us do
    let vs := useValues u
    if p.kind == .flag then
      if !vs.isEmpty then throw ("flag `" ++ optName p ++ "` don't accept any value")
    else
      if vs.length < p.numArgs.1 then
        throw ("incorrect number of values for `" ++ optionLabel p ++ "`")
      checkChoices p ("`<" ++ note p ++ ">`") (splitValues p vs)
  if !p.multi && us.length > 1 then
    throw ("the argument `" ++ optName p ++ "` cannot be used multiple times")

def envLabel (p : Param) := "environment variable `" ++ boundName p ++ "`"

def flagOn (v : String) := v == "true" || v == "1"
def checkBoundOpt (p : Param) (v : String) : Except String Unit := do
  if (p.kind == .flag && !flagOn v && v != "false" && v != "0") || p.numArgs.1 > 1 then
    throw (envLabel p ++ " has invalid value for param '" ++ optName p ++ "'")
  checkChoices p (envLabel p ++ " that bound to `" ++ optName p ++ "`") (splitValues p [v])

def usesOf (f : Frame) (id : String) := f.uses.filter (fun u => u.param.id == id)

def validateOpts (f : Frame) (env : Env) : Except String Unit := do
  for id in (f.uses.map (fun u => u.param.id)).eraseDups do
    let us := usesOf f id
    if let some u := us.head? then checkUses u.param us
  let mut absent := []
  for p in f.cmd.opts do
    if (usesOf f p.id).isEmpty then
      if let some v := boundValue p env then checkBoundOpt p v
      else if p.required then absent := absent ++ [optionLabel p]
  if !absent.isEmpty then throw (missing false absent)

/-- A prefixed option is one associative Bash variable, not a collection of ordinary flags. -/
def prefixKey (u : Use) : Option String :=
  let p := u.param
  if !p.longName.isEmpty && u.name.startsWith p.longName then some ((u.name.dropPrefix p.longName).toString)
  else if !p.shortName.isEmpty && u.name.startsWith p.shortName then some ((u.name.dropPrefix p.shortName).toString)
  else none

private def dqKey (s : String) :=
  "\"" ++ (((s.replace "\\" "\\\\").replace "\"" "\\\"").replace "$" "\\$").replace "`" "\\`" ++ "\""

def prefixVars (p : Param) (uses : List Use) : List String :=
  let kv := uses.filterMap fun u => (prefixKey u).map (fun k => (k, splitValues p (useValues u)))
  if kv.isEmpty then [] else
    ("declare -A " ++ varOf p) :: (kv.map Prod.fst).eraseDups.map fun k =>
      let values := (kv.filter (fun e => e.1 == k)).flatMap Prod.snd
      varOf p ++ "[" ++ dqKey k ++ "]=" ++ quote (String.intercalate "|" values)

def addVals (b : Bindings) (p : Param) (vs : List String) :=
  let ws := vs.map quote
  addVar b p (if p.isArray then arrayOf ws else ws.headD "''")

def bindOpt (f : Frame) (env : Env) (b : Bindings) (p : Param) : Bindings := Id.run do
  let us := usesOf f p.id
  if !us.isEmpty then
    if p.kind == .flag then return addVar b p (toString us.length)
    if p.prefixed then return {b with vars := b.vars ++ prefixVars p us}
    return addVals b p (splitValues p (us.flatMap useValues))
  if let some v := boundValue p env then
    if p.kind == .flag then return if flagOn v then addVar b p "1" else b
    return addVals b p (splitValues p [v])
  if let some d := p.defaultVal then return addVar b p (defaultWord d)
  return b

def bindOpts (fs : List Frame) (env : Env) : Bindings :=
  let syms := fs.flatMap fun f => f.symbols.map fun (k,v) => "argc_" ++ sanitize k ++ "=" ++ quote v
  fs.foldl (fun b f => f.cmd.opts.foldl (bindOpt f env) b) {vars := syms}

def multiArg (p : Param) := p.multi || p.terminated

-- Reserve one token per following operand, but never skip an earlier operand
-- just to fill a later one. A separator can explicitly split two variadics.
def partitionArgs (params : List Param) (args : List String) (sep : Option Nat) :
    List Nat :=
  let explicit := match params, sep with
    | [p,q], some n => multiArg p && multiArg q && n > 0
    | _, _ => false
  let (_, _, counts) := params.foldl (fun (remaining, numNext, acc) p =>
    let k := if !multiArg p then 1
      else if explicit && acc.isEmpty then sep.getD 0
      else max 1 (remaining - (numNext - 1))
    let n := min remaining k
    (remaining - n, numNext - 1, n :: acc)) (args.length, params.length, ([] : List Nat))
  counts.reverse

def bindArgs (c : Cmd) (vs : List String) (sep : Option Nat) (env : Env) (b₀ : Bindings)
    (checking : Bool := true) :
    Except String Bindings := do
  let ps := c.args
  if ps.isEmpty then return {b₀ with positionalWords := if checking then vs.map quote else []}
  let counts := partitionArgs ps vs sep
  if checking then
    if let some bad := vs[counts.sum]? then throw (unexpected bad)
  let mut rest := vs
  let mut b := b₀
  let mut absent := []
  for (p, n) in ps.zip counts do
    let paramArgs := rest.take n
    rest := rest.drop n
    let label := argLabel p
    let fromEnv := if paramArgs.isEmpty then boundValue p env else none
    let vals := splitValues p (paramArgs ++ fromEnv.toList)
    if !vals.isEmpty then
      let subj := (if fromEnv.isSome then envLabel p ++ " that bound to " else "") ++ "`" ++ label ++ "`"
      if checking then checkChoices p subj vals
      b := addVals b p vals
      b := {b with positionalWords := b.positionalWords ++ vals.map quote}
    else if let some d := p.defaultVal then
      let w := defaultWord d
      b := addVar b p w
      b := {b with positionalWords := b.positionalWords ++ [w]}
    else if p.required && checking then absent := absent ++ [label]
  if !absent.isEmpty then throw (missing false absent)
  return b

def exportEnvs (c : Cmd) (env : Env) (checking : Bool := true) : Except String (List String) := do
  let ps := c.envs
  let absent := ps.filter (fun p => p.required && (getKV env p.id).isNone)
  if checking && !absent.isEmpty then throw (missing true (absent.map Param.id))
  let mut lines := []
  for p in ps do
    if let some v := getKV env p.id then
      if checking then checkChoices p ("environment variable `" ++ p.id ++ "`") [v]
    else if let some d := p.defaultVal then
      lines := lines ++ ["export " ++ p.id ++ "=" ++ defaultWord d]
  return lines

end Argc.EvalBind
