import Ag.Types
import Ag.RecordJson
import Ag.RecordText
import Ag.RecordSyntax
namespace Ag.Record

open Ag.Types Ag.RecordSyntax

private abbrev TextSource := Row → Except String String

private def source (expr : ExprCompiler) : Option String → Except Diag TextSource
  | none => .ok (fun r => .ok r.raw)
  | some s => do
    if s.isEmpty then throw {msg := "expecting an expression"}
    let f ← expr s
    return fun r => do
      match ← f r with
      | .str text => return text
      | .null => throw "Found None, expected String"
      | _ => throw "Expected string, found other"

private def badOptions (options frag : String) : Diag :=
  {msg := "unrecognized option, only " ++ options ++ " available", frag}

private def decodeStage (expr : ExprCompiler) (json : Bool) (args : String) : Except Diag Step := do
  let fromField ← if args.isEmpty then pure none else do
    let (w, tail) := headWord args
    if w != "from" then throw (badOptions "the 'from' option is" args)
    if tail.isEmpty then
      let format := if json then "JSON" else "logfmt"
      throw {msg := "expecting an expression that supplies a " ++ format ++ "-encoded string",
             frag := w, label := "should be followed by an expression"}
    pure (some tail)
  let input ← source expr fromField
  return .row fun r => do
    let text ← input r
    if json then Ag.RecordJson.extract text r else return some (Ag.RecordText.logfmt text r)

private def fieldError (s : String) : Diag := {msg := "expecting a field name", frag := s}

private def column (s : String) (allowPath : Bool) : Except Diag String :=
  match access? s with
  | some a => if allowPath || a.path.isEmpty then .ok a.root else .error (fieldError s)
  | none => .error (fieldError s)

-- Read a nonempty comma-separated list and leave the next option to the caller.
private def columns (allowPath : Bool) : List Tok → Except Diag (List String × List Tok)
  | [] => .error (fieldError "")
  | t :: ts => do
    let name ← column t.val allowPath
    match ts with
    | d :: rest =>
      if d.val != "," then return ([name], ts)
      let (more, tail) ← columns allowPath rest
      return (name :: more, tail)
    | [] => return ([name], [])

private structure SplitArgs where
  sep : String := ","
  dest : Option String := none

private def splitOpts (s : String) : List Tok → SplitArgs → Except Diag SplitArgs
  | [], opts => .ok opts
  | kw :: rest, opts => do
    match kw.val with
    | "on" =>
      let t :: tail := rest | throw (quoteDiag "")
      let (sep, extra) ← readQuoted t.val
      if !extra.isEmpty then throw (quoteDiag t.val)
      splitOpts s tail {opts with sep}
    | "as" =>
      let t :: tail := rest | throw (fieldError "")
      let dest ← column t.val false
      splitOpts s tail {opts with dest := some dest}
    | _ => throw (badOptions "the 'on' and 'as' options are" (spanText s (kw :: rest)))

private def splitStage (expr : ExprCompiler) (args : String) : Except Diag Step := do
  let (arg, tail) ← readGroup args
  let opts ← splitOpts tail (tokens tail) {}
  let input ← source expr arg
  let target := match opts.dest with
    | some k => (⟨k, []⟩ : Access)
    | none => (arg.bind access?).getD ⟨"_split", []⟩
  return .row fun r => do
    let text ← input r
    return some (← target.store r (.arr (Ag.RecordText.split opts.sep text)))

private structure ParseArgs where
  src : Option String := none
  names : List String := []
  nodrop : Bool := false
  noconvert : Bool := false

private def parseOption (t : Tok) :=
  ["from", "as", "nodrop", "noconvert"].contains t.val

private def parseOpts (s : String) : Nat → List Tok → ParseArgs → Except Diag ParseArgs
  | _, [], opts => .ok opts
  | n+1, t :: rest, opts => do
    match t.val with
    | "from" =>
      let (part, tail) := rest.span (!parseOption ·)
      if part.isEmpty then throw {msg := "expecting an expression"}
      parseOpts s n tail {opts with src := some (spanText s part)}
    | "as" =>
      let (names, tail) ← columns false rest
      parseOpts s n tail {opts with names}
    | "nodrop" => parseOpts s n rest {opts with nodrop := true}
    | "noconvert" => parseOpts s n rest {opts with noconvert := true}
    | _ => throw (badOptions "the 'from' and 'nodrop' options are"
            (spanText s (t :: rest)))
  | 0, t :: _, _ => .error {msg := "unexpected parse option", frag := t.val}

private def passThrough : Step := .row (fun r => .ok (some r))

private def parseStage (expr : ExprCompiler) (s : String) : Except Diag Step := do
  if s.isEmpty then return passThrough
  let (pat, tail) ← readQuoted s
  let ts := tokens tail
  let opts ← parseOpts tail ts.length ts {}
  let g := Ag.RecordText.glob pat
  if g.arity != opts.names.length then
    throw (Diag.plain ("Wrong number of patterns for parse. Pattern has " ++ toString g.arity ++
      " but " ++ toString opts.names.length ++ " were extracted"))
  let input ← source expr opts.src
  return .row fun r => do
    let text ← input r
    return Ag.RecordText.parseRow g opts.names opts.nodrop opts.noconvert text r

private def fieldMode (s : String) : Bool × String :=
  match s.toList with
  | '+' :: cs => (true, trim (str cs))
  | '-' :: cs => (false, trim (str cs))
  | _ =>
    match headWord s with
    | ("only", tail) => (true, tail)
    | ("except", tail) => (false, tail)
    | _ => (true, s)

-- Fields names a column root. Access suffixes do not project into the
-- column and an adjacent arithmetic suffix does not turn it into an eval.
private def selector (s : String) : Except Diag String := do
  if let some a := access? s then return a.root
  let head := ['+', '-', '*', '/', '%'].findSome? fun op =>
    match splitTop s op with
    | left :: _ :: _ => (access? left).map Access.root
    | _ => none
  match head with
  | some k => return k
  | none => throw (fieldError s)

private def fieldsStage (s : String) : Except Diag Step := do
  let (keep, rest) := fieldMode s
  if rest.isEmpty then return passThrough
  let parts := splitTop rest ','
  let parts := if parts.getLast? == some "" then parts.dropLast else parts
  let names ← parts.mapM selector
  return .row fun r =>
    let xs := r.fields.filter fun kv => names.contains kv.1 == keep
    .ok (if xs.isEmpty then none else some {r with fields := xs})

def compile (expr : ExprCompiler) (s : String) : Option (Except Diag Step) :=
  let (op, args) := headWord (trim s)
  match op with
  | "json" => some (decodeStage expr true args)
  | "logfmt" => some (decodeStage expr false args)
  | "split" => some (splitStage expr args)
  | "fields" => some (fieldsStage args)
  | "parse" => if (headWord args).1 == "regex" then none else some (parseStage expr args)
  | _ => none

end Ag.Record
