import Zox.Types
import Zox.CliShape
namespace Zox.Cli
open Zox.Types Zox.CliShape

def usageError (s : String) : Reply := { err := s, code := 2 }

private def quote (v : String) := "'" ++ v ++ "'"

private def diag (msg : String) (usage : String := "") : Reply :=
  usageError ("error: " ++ msg ++ (if usage.isEmpty then "" else "\n\nUsage: " ++ usage) ++
    "\n\nFor more information, try '--help'.\n")

private def hint (s : String) := "\n\n  tip: " ++ s

-- Match scalars within a half-length window; the rank depends on the order
-- of those matches in both strings, not just edit distance or a prefix.
private def confidence (a b : String) : Float := Id.run do
  if a == b then return 1
  let n := a.length
  let m := b.length
  if n == 0 || m == 0 || n > 10*m || m > 10*n then return 0
  let r := max n m / 2 - 1
  let ys := b.toList.zipIdx
  let mut used : List Nat := []
  let mut left : List Char := []
  for (ch,i) in a.toList.zipIdx do
    if let some (_,j) := ys.find? (fun (v,j) =>
        ch == v && i - r ≤ j && j ≤ i + r && !(used.contains j)) then
      used := j :: used
      left := ch :: left
  let k := left.length
  if k == 0 then return 0
  let right := (ys.filter fun (_,j) => used.contains j).map Prod.fst
  let trans := ((left.reverse.zip right).filter (fun (u,v) => u != v)).length / 2
  let f := fun t : Nat => Float.ofScientific t false 0
  return (f k / f n + f k / f m + f (k - trans) / f k) / 3

private def ranked (s : String) (choices : List String) : List String :=
  let scores := (choices.map fun c => (confidence s c, c)).filter (fun t => t.1 > 0.7)
  (scores.mergeSort (fun a b => a.1 ≤ b.1)).map Prod.snd

private def best (s : String) (choices : List String) :=
  (ranked s choices).getLast?

private def badChild (c : Scope) (v : String) : Reply :=
  let tips := match ranked v ((children c).map Prod.fst) with
    | [] => ""
    | [x] => hint ("a similar subcommand exists: " ++ quote x)
    | xs => hint ("some similar subcommands exist: " ++ String.intercalate ", " (xs.map quote))
  diag ("unrecognized subcommand " ++ quote v ++ tips) (defaultUsage c)

private def possible (vs : List String) : String :=
  if vs.isEmpty then "" else "\n  [possible values: " ++ String.intercalate ", " vs ++ "]"

private def needValue (arg : String) (vs : List String := []) :=
  diag ("a value is required for " ++ quote arg ++ " but none was supplied" ++ possible vs)

private def validEnum (key arg v : String) : Except Reply String := do
  let vs := enumVals key
  if vs.isEmpty then return v
  if v.isEmpty then throw (needValue arg vs)
  let val := canonicalVal key v
  if vs.contains val then return val
  let tip := ((best v vs).map (fun s => hint ("a similar value exists: " ++ quote s))).getD ""
  throw (diag ("invalid value " ++ quote v ++ " for " ++ quote arg ++ possible vs ++ tip))

private def stripSign (s : String) : String :=
  if s.startsWith "+" || s.startsWith "-" then (s.drop 1).toString else s

private def decimalDigits (s : String) : Bool :=
  !s.isEmpty && s.toList.all (fun c => '0' ≤ c && c ≤ '9')

private def scoreSyntax (val : String) : Bool :=
  let s := (stripSign val).toLower
  if ["nan", "inf", "infinity"].contains s then true else
    let validMant := fun (m : String) => match m.splitOn "." with
      | [a] => decimalDigits a
      | [a,b] => decimalDigits (a ++ b)
      | _ => false
    match s.splitOn "e" with
    | [m] => validMant m
    | [m,e] => validMant m && decimalDigits (stripSign e)
    | _ => false

private def validOpt (c : Scope) (key val : String) : Except Reply String := do
  let arg := label c key
  if c == .add && key == "score" then
    -- Check the spelling before conversion: Lean's numeral reader also accepts underscores.
    if !scoreSyntax val || (parseFloat? val).isNone then
      let why := if val.isEmpty then "cannot parse float from empty string" else "invalid float literal"
      throw (diag ("invalid value " ++ quote val ++ " for " ++ quote arg ++ ": " ++ why))
  validEnum key arg val

private def validPos (c : Scope) (v : String) : Except Reply String := do
  if v.isEmpty && (c == .add || c == .imp) then throw (needValue (renderPos c))
  validEnum (positionalName c) (renderPos c) v

-- Separated values are pending until a following occurrence is recognized.
-- This matters when an unknown switch or excess positional preempts validation.
private inductive Pending where
  | idle
  | named (key : String) (value : Option String)
  | positional (rev : List String)
  deriving Inhabited

private structure Scan where
  scope : Scope := .root
  revArgs : List String := []
  revOpts : Pairs := []
  pending : Pending := .idle
  literal : Bool := false
  deriving Inhabited

private def Scan.keys (s : Scan) : List String := (s.revOpts.map Prod.fst).reverse

private def recordOpt (s : Scan) (key val : String) : Except Reply Scan := do
  if (lookup s.revOpts key).isSome then
    throw (diag ("the argument " ++ quote (label s.scope key) ++ " cannot be used multiple times")
      (defaultUsage s.scope))
  let v ← validOpt s.scope key val
  return { s with revOpts := (key,v) :: s.revOpts }

private def commit (s : Scan) : Except Reply Scan := do
  let base := { s with pending := .idle }
  match s.pending with
  | .idle => return s
  | .named k none => throw (needValue (label s.scope k) (enumVals k))
  | .named k (some v) => recordOpt base k v
  | .positional rev =>
    let vs ← rev.reverse.mapM (validPos s.scope)
    return { base with revArgs := vs.reverse ++ s.revArgs }

private def unexpected (v tip usage : String) : Reply :=
  diag ("unexpected argument " ++ quote v ++ " found" ++ tip) usage

private def passHint (s : Scope) (v : String) :=
  if (positionalName s).isEmpty then "" else
    hint ("to pass " ++ quote v ++ " as a value, use " ++ quote ("-- " ++ v))

private def unknownLong (s : Scan) (raw : String) (remaining : List String) : Reply := Id.run do
  let tok := "--" ++ raw
  let mut keys := s.keys
  let mut hasPos := !s.revArgs.isEmpty
  match s.pending with
  | .positional _ => hasPos := true
  | .named k (some _) => keys := if keys.contains k then keys.erase k else keys ++ [k]
  | _ => pure ()
  let mut tip := passHint s.scope tok
  if let some guess := best raw (keyNames s.scope) then
    tip := hint ("a similar argument exists: " ++ quote ("--" ++ guess))
    let k := canonicalKey guess
    if !keys.contains k then keys := keys ++ [k]
  else
    for word in remaining do
      if let some (_, child) := (children s.scope).find? (fun p => p.1 == word) then
        if let some guess := best raw (keyNames child) then
          tip := hint (quote (word ++ " --" ++ guess) ++ " exists")
          break
  let usage := if hasPos || !keys.isEmpty then contextUsage s.scope keys hasPos else defaultUsage s.scope
  return unexpected tok tip usage

private def excessValue (s : Scan) (key val : String) : Reply :=
  let c := s.scope
  let usage := if s.revArgs.isEmpty && s.revOpts.isEmpty then contextUsage c [key] false else
    let group := "<" ++ String.intercalate "|" (positionalName c :: (regularKeys c).map (label c)) ++ ">"
    words [usagePrefix c, if key == "help" || key == "version" then label c key else "", group]
  diag ("unexpected value " ++ quote val ++ " for " ++ quote (label c key) ++
    " found; no more were expected") usage

private def acceptKey (s : Scan) (key : String) (attached : Option String) : Except Reply Scan := do
  let takesValue := !(metavar s.scope key).isEmpty
  if !takesValue then
    if let some extra := attached then throw (excessValue s key extra)
  let s ← commit s
  if key == "help" then throw { out := help s.scope }
  if key == "version" then throw { out := version s.scope }
  if takesValue then
    match attached with
    | some v => recordOpt s key v
    | none => return { s with pending := .named key none }
  else recordOpt s key "1"

private def shortFlags (s : Scan) : List Char → Except Reply Scan
  | [] => .ok s
  | h :: t => do
    let some key := shortKey s.scope h | do
      let v := "-" ++ String.singleton h
      throw (unexpected v (passHint s.scope v) (defaultUsage s.scope))
    if !(metavar s.scope key).isEmpty && !t.isEmpty then
      let val := match t with | '=' :: vs => String.ofList vs | _ => String.ofList t
      acceptKey s key (some val)
    else shortFlags (← acceptKey s key none) t

private def plainArg (s : Scan) (v : String) : Except Reply Scan := do
  if !s.literal then
    if let .named key none := s.pending then
      return { s with pending := .named key (some v) }
  let c := s.scope
  if !(children c).isEmpty then
    if let some (_,child) := (children c).find? (fun p => p.1 == v) then
      if s.literal then
        throw (unexpected v (hint ("subcommand " ++ quote v ++ " exists; to use it, remove the '--' before it"))
          (defaultUsage c))
      return { scope := child }
    throw (badChild c v)
  if (positionalName c).isEmpty then throw (unexpected v "" (defaultUsage c))
  if let .positional vs := s.pending then
    if !manyPos c then throw (unexpected v "" (defaultUsage c))
    return { s with pending := .positional (v :: vs) }
  if !manyPos c && !s.revArgs.isEmpty then throw (unexpected v "" (defaultUsage c))
  let s ← commit s
  return { s with pending := .positional [v] }

private def scan (s : Scan) : List String → Except Reply Scan
  | [] => commit s
  | x :: xs => do
    let next ← if s.literal then plainArg s x
      else if x == "--" then pure { s with literal := true }
      else if x.startsWith "--" then do
        let segs := ((x.drop 2).toString).splitOn "="
        let k := segs.headD ""
        if !(keyNames s.scope).contains k then throw (unknownLong s k xs)
        let attached := if segs.tail.isEmpty then none else some (String.intercalate "=" segs.tail)
        acceptKey s (canonicalKey k) attached
      else if x != "-" && x.startsWith "-" then shortFlags s (x.toList.drop 1)
      else plainArg s x
    scan next xs

private def finish (s : Scan) : Except Reply Call := do
  let c := s.scope
  if c == .root then throw (usageError (help c))
  let ks := s.keys
  let pos := !s.revArgs.isEmpty
  if c == .query && ks.contains "interactive" && ks.contains "list" then
    let first := (ks.find? (fun k => k == "interactive" || k == "list")).getD "interactive"
    let second := if first == "interactive" then "list" else "interactive"
    throw (diag ("the argument " ++ quote (label c first) ++ " cannot be used with " ++ quote (label c second))
      (contextUsage c (ks.erase second) pos))
  let missing := (if c == .imp && !ks.contains "from" then [label c "from"] else []) ++
    (if requiredPos c && !pos then [renderPos c] else [])
  if !missing.isEmpty then
    throw (diag ("the following required arguments were not provided:\n  " ++ String.intercalate "\n  " missing)
      (contextUsage c ks pos))
  let path := cmdWords c
  return {cmd := path.headD "", args := path.tail ++ s.revArgs.reverse, opts := s.revOpts.reverse}

/-- Parse argv without argv[0]. Successes that already have output (help or version)
    take the Reply branch; only executable, validated commands take the Call branch. -/
def parse (args : List String) : Reply ⊕ Call :=
  match (scan {} args).bind finish with
  | .error r => .inl r
  | .ok c => .inr c

end Zox.Cli
