import Ag.Types
import Ag.AggSyntax
import Ag.AggData
import Ag.AggDate
namespace Ag.Aggregate

open Ag.Types Ag.AggSyntax Ag.AggData

private def pctDigits? (op : String) : Option String := do
  let a ← if op.startsWith "pct" then some ((op.drop 3).toString)
    else if op.startsWith "p" then some ((op.drop 1).toString) else none
  let ds := a.toList.takeWhile Char.isDigit
  if ds.isEmpty then none else
  let tailS := str (a.toList.drop ds.length)
  if tailS.isEmpty || tailS.startsWith "." then some (str ds) else none

private def metricName (op : String) : Bool :=
  ["count","sum","min","max","avg","average","count_distinct"].contains op || (pctDigits? op).isSome

private def argPurpose (op : String) : String :=
  match op with
  | "count" => "the value to count"
  | "sum" => "the numeric value to find the sum of"
  | "min" => "the numeric value to find the minimum of"
  | "max" => "the numeric value to find the maximum of"
  | "average" | "avg" => "the numeric value to find the average of"
  | "count_distinct" => "the value to count distinctly"
  | "total" => "the value to sum"
  | "timeslice" => "the date-time value for the log message"
  | _ => "the value to compute the percentile of"

private def argument (op s : String) : Except Diag (String × String) := do
  let some (args,tailS) := parens s | throw (if s.startsWith "(" then
      parseError "expecting a closing parenthesis"
    else
      parseError ("expecting a parenthesized argument that supplies " ++ argPurpose op)
        ((s.dropEnd 1).toString))
  let n := if args.isEmpty then 0 else (splitTop args ',').length
  if n > 1 then
    throw (parseError "unhandled input" (String.intercalate "," ("" :: (args.splitOn ",").drop 1)))
  if n != 1 then
    let count := toString n
    throw { msg := "this operator takes 1 argument, but " ++ count ++ " were supplied",
            frag := args, label := "supplied " ++ count ++ " arguments",
            helps := ["the argument should supply " ++ argPurpose op] }
  return (args,tailS)

private def parseMeasure (expr : ExprCompiler) (s : String) : Except Diag (String × Metric) := do
  let (op,rest) := headTail s
  if op == "count" then
    if rest.startsWith "(" then
      let (arg,tailS) ← argument op rest
      let f ← expr arg
      let k ← aliasName tailS "_count"
      return (k,.count (some f))
    let k ← aliasName rest "_count"
    return (k,.count none)
  if let some n := pctDigits? op then
    let bad := parseError ("invalid percentile number: " ++ n) n "expecting a number between (0, 100)"
    let some q := parseFloat? n | throw bad
    if q ≤ 0 || q ≥ 100 then throw bad
    let endDigits := (if op.startsWith "pct" then 3 else 1) + n.length
    let (arg,tailS) ← argument op (trim ((s.drop endDigits).toString))
    let f ← expr arg
    let k ← aliasName tailS ("p" ++ toString (n.toNat?.getD 0))
    return (k,.percentile q f)
  if !metricName op then throw (parseError "expecting an aggregate operator" s)
  let (arg,tailS) ← argument op rest
  let f ← expr arg
  let (dflt,m) : String × Metric := match op with
    | "sum" => ("_sum", .sum f)
    | "min" => ("_min", .minimum f)
    | "max" => ("_max", .maximum f)
    | "count_distinct" => ("_countDistinct", .distinct f)
    | _ => ("_average", .average f)
  let k ← aliasName tailS dflt
  return (k,m)

private def parseGroup (expr : ExprCompiler) (s : String) : Except Diag Step := do
  let byClause := keyword s "by"
  if s.endsWith "," && byClause.isNone then return .row (fun r => .ok (some r))
  if byClause.any (fun (_,k) => k.isEmpty || (keyword k "as").isSome) then
    return .row (fun r => .ok (some r))
  let measures ← (splitTop (byClause.map Prod.fst |>.getD s) ',').mapM (parseMeasure expr)
  let keys ← match byClause with
    | none => pure []
    | some (_, "") => pure []
    | some (_,ks) => (splitTop ks ',').mapM fun k => do
      if k.isEmpty then throw (parseError "expecting an expression" ",")
      match keyword k "as" with
      | some (arg,name) =>
        let out ← aliasName ("as " ++ name) arg
        return (out, ← expr arg)
      | none => return (k, ← expr k)
  return .batch (fun _ rows => aggregate measures keys rows)

private def compileSort (expr : ExprCompiler) (s : String) : Except Diag Step := do
  if s == "" || s == "asc" || s == "desc" then
    return .batch (sortedBatch [] (s == "desc"))
  let keys := match keyword s "by" with
    | some ("", ks) => ks
    | _ => s
  if keys.isEmpty then return .batch (sortedBatch [] false)
  if (keyword s "by").isNone then return .batch (sortedBatch [] false)
  let (keys,descending) := match keyword keys "desc", keyword keys "asc" with
    | some (before, ""), _ => if before.isEmpty then (keys,false) else (before,true)
    | _, some (before, "") => if before.isEmpty then (keys,false) else (before,false)
    | _, _ => (keys,false)
  let fs ← (splitTop keys ',').mapM expr
  return .batch (sortedBatch fs descending)

private def limitError (frag label : String) : Diag :=
  let msg := "Limit must be a non-zero integer, found " ++ frag
  { msg, frag, label, last := msg,
    helps := ["Use a positive integer to select the first N rows",
              "Use a negative integer to select the last N rows"] }

private def compileLimit (s : String) : Except Diag Step := do
  if s.isEmpty then return .limit 10
  if let some n := s.toInt? then
    if n == 0 then throw (limitError s "Zero is not allowed")
    return .limit n
  if let some f := parseFloat? s then
    if f == 0 then throw (limitError s "Zero is not allowed")
    if f.isFinite && f == f.floor then return .limit (floatInt f)
    throw (limitError s "Fractional limits are not allowed")
  let token := str (s.toList.takeWhile (!·.isWhitespace))
  let frag := if (parseFloat? token).isSome then trim ((s.drop token.length).toString) else s
  throw (parseError "unrecognized option, only the numeric limit can be specified" frag)

private def compileTotal (expr : ExprCompiler) (s : String) : Except Diag Step := do
  let (arg,tailS) ← argument "total" s
  let f ← expr arg
  let k ← aliasName tailS "_total"
  return .scan (.int 0) fun state r =>
    let v := V.num (state.asFloat?.getD 0 + (number? f r).getD 0)
    (v, .ok (some (r.put k v)))

private def compileSlice (expr : ExprCompiler) (s : String) : Except Diag Step := do
  let (arg,tailS) ← argument "timeslice" s
  let f ← expr arg
  let (span,k) ← match keyword tailS "as" with
    | some (ds,al) => do pure (ds, ← aliasName ("as " ++ al) "_timeslice")
    | none => pure (tailS, "_timeslice")
  if span.isEmpty then throw (Diag.plain "Expected a duration for the timeslice (e.g. 1h)")
  let token := str (span.toList.takeWhile (!·.isWhitespace))
  let extra := trim ((span.drop token.length).toString)
  let badOption := fun t => parseError "unrecognized option, only the 'as' option is available" t
  let some width := AggDate.duration? token | throw (badOption span)
  if !extra.isEmpty then throw (badOption extra)
  return .row (AggDate.run k width f)

/-- Compile one complete stage. `none` means that the operator belongs to
    another stage compiler, not that its arguments failed to parse. -/
def compile (expr : ExprCompiler) (s : String) : Option (Except Diag Step) :=
  let (op,rest) := headTail s
  match op with
  | "sort" => some (compileSort expr rest)
  | "limit" => some (compileLimit rest)
  | "total" => some (compileTotal expr rest)
  | "timeslice" => some (compileSlice expr rest)
  | _ =>
    if !metricName op then none else
    let tailS := (s.drop op.length).toString
    if tailS.toList.head?.any Char.isWhitespace && rest.startsWith "(" then
      if op == "count" then some (.ok (.row fun r => .ok (some r)))
      else some (.error (parseError ("expecting a parenthesized argument that supplies " ++ argPurpose op) rest))
    else
      match parseGroup expr (trim s) with
      | .error d =>
        if d.msg == "expecting a column name" || (d.msg == "unrecognized syntax" &&
            (d.label == "unrecognized syntax" || (keyword s "by").isSome)) then
          some (.ok (.row fun r => .ok (some r)))
        else some (.error d)
      | .ok st => some (.ok st)

end Ag.Aggregate
