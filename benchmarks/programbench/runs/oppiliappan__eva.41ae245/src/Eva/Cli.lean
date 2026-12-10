import Eva.Types
namespace Eva.Cli
open Eva.Types

inductive Action where
  | run (cfg : Settings) (expr : Option String)
  | print (status : UInt32) (body : String)
  deriving Inhabited, Repr

def help : String := "Calculator REPL similar to bc(1)\n\nUsage: executable [OPTIONS] [INPUT]\n\nArguments:\n  [INPUT]  Optional expression string to run eva in command mode\n\nOptions:\n  -f, --fix <FIX>                Number of decimal places in output (1 - 64) [default: 10]\n  -b, --base <RADIX>             Radix of calculation output (1 - 36) [default: 10]\n  -a, --angle_unit <angle_unit>  Angle unit [default: degree] [possible values: degree, radian, gradian]\n  -h, --help                     Print help\n  -V, --version                  Print version\n"
def version : String := "eva 0.3.1\n"
private def suffixText := "\n\nFor more information, try '--help'.\n"
private def usageText := "\n\nUsage: executable [OPTIONS] [INPUT]"
private def possible := "\n  [possible values: degree, radian, gradian]"

private def optName : String → String
  | "fix" => "--fix <FIX>"
  | "base" => "--base <RADIX>"
  | "angle_unit" => "--angle_unit <angle_unit>"
  | k => "--" ++ k

private def err (s : String) : Action := .print 2 ("error: " ++ s ++ suffixText)

private def names := ["fix", "base", "angle_unit", "help", "version"]

-- Match each character at most once within its Jaro matching window.
private def similarity (s t : String) : Float := Id.run do
  let a := s.toList.toArray
  let b := t.toList.toArray
  if a.size == 0 || b.size == 0 then return 0.0
  let win := max a.size b.size / 2 - 1
  let mut used := Array.replicate b.size false
  let mut matched := #[]
  for i in [:a.size] do
    for j in [(i-win):min b.size (i+win+1)] do
      if !(used[j]?.getD false) && a[i]? == b[j]? then
        used := used.setIfInBounds j true
        matched := matched.push (a[i]?.getD ' ')
        break
  let m := matched.size
  if m == 0 then return 0.0
  let mut k := 0
  let mut mis := 0
  for j in [:b.size] do
    if used[j]?.getD false then
      if matched[k]? != b[j]? then mis := mis+1
      k := k+1
  let f := fun (n : Nat) => n.toUInt64.toFloat
  return (f m / f a.size + f m / f b.size + f (m - mis/2) / f m) / 3.0

private def suggest (s : String) (candidates : List String) : Option String :=
  (candidates.foldl (fun (p : Float × Option String) k =>
    let v := similarity s k
    if v > 0.7 && v >= p.1 then (v,some k) else p) (0.0,none)).2

private inductive Item where
  | data (v : String)
  | stop
  | unknown (shown : String) (long : Bool)
  | flag (k : String) (attached : Option String) (long : Bool)

private def classify (s : String) : Item :=
  match s.toList with
  | ['-','-'] => .stop
  | '-' :: '-' :: cs =>
    let k := String.ofList (cs.takeWhile (· != '='))
    let rest := cs.dropWhile (· != '=')
    let v := match rest with | [] => none | _ :: tail => some (String.ofList tail)
    if names.contains k then .flag k v true else .unknown ("--" ++ k) true
  | '-' :: c :: cs =>
    let k := match c with
      | 'f' => "fix" | 'b' => "base" | 'a' => "angle_unit" | 'h' => "help" | 'V' => "version" | _ => ""
    if k.isEmpty then .unknown (String.ofList ['-',c]) false else
    let v := match cs with | [] => none | '=' :: tail => some (String.ofList tail) | _ => some (String.ofList cs)
    .flag k v false
  | _ => .data s

private structure State where
  cfg : Settings := {}
  input : Option String := none
  committedInput : Bool := false
  keys : List String := []
  pending : Option (String × Option String) := none
  afterEnd : Bool := false

private def usageFor (used : List String) (hasInput : Bool) : String :=
  if used.isEmpty && !hasInput then usageText else
  "\n\nUsage: executable" ++ String.join (used.map (fun k => " " ++ optName k)) ++
    (if hasInput then " <INPUT>" else " [INPUT]")

private def addKey (ks : List String) (k : String) := if ks.contains k then ks else ks ++ [k]

private def unknown (s : State) (arg : String) (long : Bool) : Action :=
  let sim := if long then suggest (String.ofList (arg.toList.drop 2)) names else none
  let ks := match s.pending with
    | some (k,some _) => addKey s.keys k
    | _ => s.keys
  let (tip,ks') := match sim with
    | none => ("to pass '" ++ arg ++ "' as a value, use '-- " ++ arg ++ "'",ks)
    | some k => ("a similar argument exists: '--" ++ k ++ "'",addKey ks k)
  err ("unexpected argument '" ++ arg ++ "' found\n\n  tip: " ++ tip ++
    (if long then usageFor ks' s.input.isSome else usageText))

private def missing (k : String) :=
  err ("a value is required for '" ++ optName k ++ "' but none was supplied" ++
    (if k == "angle_unit" then possible else ""))

private def uint (v : String) : Except String Nat :=
  if v.isEmpty then .error "cannot parse integer from empty string" else
  let ds := match v.toList with | '+' :: more => more | cs => cs
  if ds.isEmpty then .error "invalid digit found in string" else
  ds.foldlM (fun n c => do
    if !c.isDigit then throw "invalid digit found in string"
    let z := n*10 + (c.toNat - '0'.toNat)
    if z > 18446744073709551615 then throw "number too large to fit in target type"
    return z) 0

private def install (s : State) (k : String) (v? : Option String) : Except Action State := do
  let some v := v? | throw (missing k)
  if s.keys.contains k then
    throw (err ("the argument '" ++ optName k ++ "' cannot be used multiple times" ++ usageText))
  let desc := "invalid value '" ++ v ++ "' for '" ++ optName k ++ "'"
  let c := s.cfg
  let cfg ← match k with
    | "angle_unit" => do
      if v.isEmpty then throw (missing k)
      let vals := ["degree","radian","gradian"]
      if !vals.contains v then
        let tip := match suggest v vals with
          | none => "" | some t => "\n\n  tip: a similar value exists: '" ++ t ++ "'"
        throw (err (desc ++ possible ++ tip))
      pure {c with angle := v}
    | _ => do
      let n ← (uint v).mapError (fun reason => err (desc ++ ": " ++ reason))
      let hi := if k == "fix" then 64 else 36
      if n < 1 || n > hi then
        throw (err (desc ++ ": " ++ toString n ++ " is not in 1..=" ++ toString hi))
      pure (if k == "fix" then {c with fix := n} else {c with radix := n})
  return {s with cfg := cfg, keys := s.keys ++ [k], pending := none}

private def finishPending (s : State) : Except Action State := do
  let s := { s with committedInput := s.input.isSome }
  match s.pending with
  | some (k, v) => install s k v
  | none => return s

private def step (s : State) (arg : String) : Except Action State := do
  match (if s.afterEnd then Item.data arg else classify arg) with
  | .unknown a long => throw (unknown s a long)
  | .stop =>
    let s ← finishPending s
    return {s with afterEnd := true}
  | .data v =>
    if let some (k,none) := s.pending then return {s with pending := some (k,some v)}
    let s ← finishPending s
    if s.input.isSome then throw (err ("unexpected argument '" ++ v ++ "' found" ++ usageText))
    return {s with input := some v}
  | .flag k av long =>
    if (k == "help" || k == "version") && long then
      if let some v := av then
        throw (err ("unexpected value '" ++ v ++ "' for '--" ++ k ++ "' found; no more were expected" ++
                usageFor (addKey s.keys k) s.committedInput))
    let s ← finishPending s
    if k == "help" then throw (.print 0 help)
    if k == "version" then throw (.print 0 version)
    if av.isSome then install s k av
    else return {s with pending := some (k,none)}

def parse (args : List String) : Action :=
  match (args.foldlM step {} >>= finishPending) with
  | .error a => a
  | .ok s => .run s.cfg (s.input.filter (!·.isEmpty))

end Eva.Cli
