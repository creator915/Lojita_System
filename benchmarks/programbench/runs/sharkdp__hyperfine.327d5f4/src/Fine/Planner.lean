import Fine.Types
namespace Fine.Planner

open Fine.Types

private abbrev E := Except String
private abbrev Params := List (String × String)
private abbrev Axes := List (String × List String)

private def failWith (msg : String) : E α := .error ("Error: " ++ msg ++ "\n")

private def signBody (s : String) : Bool × String :=
  match s.toList with
  | '-' :: cs => (true, String.ofList cs)
  | '+' :: cs => (false, String.ofList cs)
  | _ => (false, s)

private def numberError (key why : String) : E α :=
  failWith ("Could not read numeric integer argument to '--" ++ key ++ "': " ++ why)

private def count (key s : String) : E Nat := do
  let (neg, body) := signBody s
  if s.isEmpty then numberError key "cannot parse integer from empty string"
  else if neg then numberError key "invalid digit found in string"
  else
    let some n := body.toNat? | numberError key "invalid digit found in string"
    if n > 18446744073709551615 then numberError key "number too large to fit in target type"
    else return n

private def countOpt (r : Raw) (key : String) : E (Option Nat) :=
  match r.get? key with
  | none => .ok none
  | some s => some <$> count key s

private def exitNumber (value : String) : E Int := do
  let s := value.trimAscii.toString
  let (neg, body) := signBody s
  if s.isEmpty then numberError "ignore-failure" "cannot parse integer from empty string"
  else
    let some n := body.toNat? | numberError "ignore-failure" "invalid digit found in string"
    if neg && n > 2147483648 then
      numberError "ignore-failure" "number too small to fit in target type"
    else if !neg && n > 2147483647 then
      numberError "ignore-failure" "number too large to fit in target type"
    else return if neg then -(Int.ofNat n) else Int.ofNat n

-- Split on unescaped commas, including empty leading, intermediate and final values.
private def listValues (s : String) : List String :=
  go s.toList [] []
where
  go : List Char → List Char → List String → List String
    | [], cur, acc => (String.ofList cur.reverse :: acc).reverse
    | '\\' :: '\\' :: cs, cur, acc => go cs ('\\' :: cur) acc
    | '\\' :: ',' :: cs, cur, acc => go cs (',' :: cur) acc
    | ',' :: cs, cur, acc => go cs [] (String.ofList cur.reverse :: acc)
    | c :: cs, cur, acc => go cs (c :: cur) acc

-- Keep the scale as well as the coefficient: e.g. 1.00 and 1 have different displays.
private structure Decimal where
  coeff : Int
  scale : Nat

private def decimalError (why : String) : E α :=
  failWith ("Error while parsing parameter scan arguments (Invalid decimal: " ++ why ++ ")")

-- The decimal mantissa has 96 bits and the fractional scale is at most 28.
private def fitDecimal (neg : Bool) (mag scale divisor : Nat) : E Decimal :=
  let n := (mag + divisor / 2) / divisor
  if n ≤ 79228162514264337593543950335 then
    .ok ⟨if neg then -(Int.ofNat n) else Int.ofNat n, scale⟩
  else
    match scale with
    | 0 => decimalError "overflow from too many digits"
    | k+1 => fitDecimal neg mag k (divisor * 10)

private def decimal (s : String) : E Decimal := do
  let (neg, t) := signBody s
  if t.startsWith "_" then decimalError "must start lead with a number"
  else pure ()
  let (whole, frac) ← match (t.replace "_" "").splitOn "." with
    | [a] => pure (a, "")
    | [a, b] => pure (a, b)
    | _ => decimalError "two decimal points"
  let digits := whole ++ frac
  if s.isEmpty then decimalError "empty"
  else if digits.isEmpty then decimalError "no digits found"
  else
    let some n := digits.toNat? | decimalError "unknown character"
    let scale := min 28 frac.length
    fitDecimal neg n scale (10 ^ (frac.length - scale))

private def Decimal.atScale (d : Decimal) (k : Nat) : Int :=
  d.coeff * (10 : Int) ^ (k - d.scale)

private def Decimal.render (d : Decimal) : String := Id.run do
  let sign := if d.coeff < 0 then "-" else ""
  let mag := d.coeff.natAbs
  if d.scale == 0 then return sign ++ toString mag
  let unit := 10 ^ d.scale
  let tailDigits := toString (mag % unit)
  let pad := String.ofList (List.replicate (d.scale - tailDigits.length) '0')
  return sign ++ toString (mag / unit) ++ "." ++ pad ++ tailDigits

private def rangeValues (lo hi : String) (step : Option String) : E (List String) := do
  let a ← decimal lo
  let b ← decimal hi
  let d ← match step with
    | some s => decimal s
    | none =>
      if a.scale != 0 || b.scale != 0 then
        failWith "A step size is required when the range bounds are floating point numbers. The step size can be specified with the '-D/--parameter-step-size <DELTA>' parameter"
      else pure (⟨1, 0⟩ : Decimal)
  if a.atScale (max a.scale b.scale) > b.atScale (max a.scale b.scale) then failWith "Empty parameter range"
  else if d.coeff == 0 then failWith "Zero is not a valid parameter step"
  else
    let k := max (max a.scale b.scale) d.scale
    let span := b.atScale k - a.atScale k
    if d.coeff < 0 then failWith "Parameter range is too large"
    else
      let steps := span.toNat / (d.atScale k).toNat
      let fmt := max a.scale d.scale
      let start := a.atScale fmt
      let delta := d.atScale fmt
      return a.render :: (List.range steps).map (fun i =>
        let j := Int.ofNat (i+1)
         let pastZero := start ≤ 0 && (-start) % delta == 0 && j > (-start) / delta
         if pastZero then (Decimal.mk ((j - (-start) / delta) * d.coeff) d.scale).render
         else (Decimal.mk (start + j * delta) fmt).render)

private def axes (r : Raw) : E Axes := do
  let mut out : Axes := []
  let mut duplicates : List String := []
  for (key, vs) in r.options do
    let axis ← match key, vs with
      | "parameter-list", [x, values] => pure (some (x, listValues values))
      | "parameter-scan", [x, lo, hi] => do
        let values ← rangeValues lo hi (r.get? "parameter-step-size")
        pure (some (x, values))
      | "parameter-list", _ => failWith "Expected a parameter name and a value list"
      | "parameter-scan", _ => failWith "Expected a parameter name and range bounds"
      | _, _ => pure none
    if let some p := axis then
      if out.any (fun q => q.1 == p.1) && !duplicates.contains p.1 then
        duplicates := p.1 :: duplicates
      out := p :: out
  if !duplicates.isEmpty then
    failWith ("Duplicate parameter names: " ++ String.intercalate ", " (duplicates.mergeSort (· ≤ ·)))
  else return out.reverse

-- Earlier axes vary faster; store the assignments themselves in declaration order.
private def assignments (xs : Axes) : List Params :=
  let revs := xs.foldl (fun acc (p, vs) =>
    vs.flatMap (fun v => acc.map (fun env => (p, v) :: env))) [[]]
  revs.map List.reverse

-- Scan the template (not the replacement strings), so a value "{other}" stays literal.
private def fill (ps : Params) (s : String) : String := Id.run do
  if ps.isEmpty then return s
  let pats := ps.map (fun (k, v) => ((k ++ "}").toList, v.toList))
  return String.ofList (go pats s.length s.toList [])
where
  go (pats : List (List Char × List Char)) : Nat → List Char → List Char → List Char
    | 0, cs, acc => acc.reverse ++ cs
    | _ + 1, [], acc => acc.reverse
    | n + 1, '{' :: cs, acc =>
      match pats.find? (fun p => p.1.isPrefixOf cs) with
      | some (pat, repl) => go pats n (cs.drop pat.length) (repl.reverseAux acc)
      | none => go pats n cs ('{' :: acc)
    | n + 1, c :: cs, acc => go pats n cs (c :: acc)

private def benchNames (expanded : Bool) (n : Nat) (names : List String) :
    E (List (Option String)) := do
  if expanded then
    match names with
    | [] => return List.replicate n none
    | [v] => return List.replicate n (some v)
    | vs =>
      if vs.length == n then return vs.map some
      failWith s!"'--command-name' has been specified {vs.length} times. It has to appear exactly once, or exactly {n} times (number of benchmarks)"
  else
    if names.length > n then failWith s!"Too many --command-name options: Expected {n} at most"
    else return names.map some ++ List.replicate (n - names.length) none

private def makeBench (ps : Params) (cmd : String) (label : Option String) : Bench := Id.run do
  let template := label.getD cmd
  let command := fill ps cmd
  let name := if template == cmd then command else fill ps template
  let unused := ps.filter fun (k, _) =>
    let tag := "{" ++ k ++ "}"
    !(cmd.contains tag)
  let suffix := if unused.isEmpty then "" else
    " (" ++ String.intercalate ", " (unused.map (fun (k, v) => k ++ " = " ++ v)) ++ ")"
  return { cmd := command, name := name ++ suffix, exportName := some name, params := ps }

private def benchList (r : Raw) : E (List Bench) := do
  let xs ← axes r
  let rows := (assignments xs).flatMap (fun env => r.commands.map (fun c => (env, c)))
  let names ← benchNames (!xs.isEmpty) rows.length (r.vals "command-name")
  let bs := rows.zipWith (fun (env, c) name => makeBench env c name) names
  match r.get? "reference" with
  | none => return bs
  | some cmd => return { cmd, name := (r.get? "reference-name").getD cmd, isRef := true } :: bs

-- Hooks and output policies are indexed by *expanded* benchmark (reference first).
private def distribute (r : Raw) (key : String) (bs : List Bench)
    (set : Bench → String → E Bench) : E (List Bench) := do
  match r.vals key with
  | [] => return bs
  | [v] => bs.mapM (fun b => set b v)
  | vs =>
    if vs.length != bs.length then
      failWith s!"The '--{key}' option has to be provided just once or N times, where N={bs.length} is the number of benchmark commands (including a potential reference)."
    else (bs.zip vs).mapM (fun (b, v) => set b v)

private def setOutput (b : Bench) (v : String) : E Bench :=
  if ["null", "inherit", "pipe"].contains v || v.contains '/' then
    .ok { b with output := v }
  else failWith s!"Unknown output policy '{v}'. Use './{v}' to output to a file named '{v}'."

private def ignorePolicy (r : Raw) : E (Bool × List Int) := do
  let vs := r.vals "ignore-failure"
  if r.has "ignore-failure" && (vs.isEmpty || vs == [""] || vs == ["all-non-zero"]) then return (true, [])
  let codes ← (vs.flatMap (fun s => s.splitOn ",")).mapM exitNumber
  return (false, codes)

private def exports (r : Raw) : List (String × String) :=
  r.options.flatMap fun (key, vs) =>
    match ["json", "csv", "markdown", "orgmode", "asciidoc"].find? (fun k => key == "export-" ++ k) with
    | none => []
    | some k => vs.map (fun path => (k, path))

-- All errors here are complete exit-1 stderr. The CLI handles syntax errors;
-- opening files, checking input existence, and executing the plan belong to the caller.
def settings (r : Raw) : E Plan := do
  let warmup ← countOpt r "warmup"
  let runs ← countOpt r "runs"
  let minRuns ← countOpt r "min-runs"
  let maxRuns ← countOpt r "max-runs"
  if let some mn := minRuns then
    if let some mx := maxRuns then
      if mn > mx then return ← failWith "Conflicting requirements for the number of runs (empty range, min is larger than max)"
  for v in r.vals "output" do
    let _ ← setOutput (default : Bench) v
  return {
    benches := []
    warmup := warmup.getD 0
    runs, minRuns := minRuns.getD (min 10 (maxRuns.getD 10)), maxRuns
    shell := if r.has "no-shell" then "none" else (r.get? "shell").getD "default"
    style := (r.get? "style").getD "auto"
    sort := (r.get? "sort").getD "auto"
    timeUnit := (r.get? "time-unit").getD "auto"
    exports := exports r }

def failures (r : Raw) (p : Plan) : E Plan := do
  let (ignoreAll,ignoreCodes) ← ignorePolicy r
  return {p with ignoreAll, ignoreCodes}

def commands (r : Raw) (p : Plan) : E Plan := do
  let bs ← benchList r
  let input := (r.get? "input").getD "null"
  let output := if r.has "show-output" then "inherit" else "null"
  return {p with benches := bs.map (fun b => { b with input, output })}

def hooks (r : Raw) (p : Plan) : E Plan := do
  let bs ← distribute r "setup" p.benches (fun b v => pure { b with setup := some (fill b.params v) })
  let bs ← distribute r "prepare" bs (fun b v => pure { b with prepare := some (fill b.params v) })
  let bs ← distribute r "conclude" bs (fun b v => pure { b with conclude := some (fill b.params v) })
  let bs ← distribute r "cleanup" bs (fun b v => pure { b with cleanup := some (fill b.params v) })
  let bs ← distribute r "output" bs setOutput
  return { p with benches := bs }

def build (r : Raw) : E Plan := do
  hooks r (← commands r (← failures r (← settings r)))

end Fine.Planner
