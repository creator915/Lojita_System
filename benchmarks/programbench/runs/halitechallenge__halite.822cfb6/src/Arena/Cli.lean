import Arena.Types
namespace Arena.Cli
open Arena.Types

def usage : String :=
  "   /workspace/executable  [-i <path to directory>] [-s <positive integer>]\n                          [-d <a string containing two space-seprated\n                          positive integers>] [-n <{1,2,3,4,5,6}>] [-r]\n                          [-t] [-o] [-q] [--] [--version] [-h] <Array of\n                          strings> ..."

def help : String :=
  "\nUSAGE: \n\n" ++ usage ++ "\n\n\nWhere: \n\n   -i <path to directory>,  --replaydirectory <path to directory>\n     The path to directory for replay output.\n\n   -s <positive integer>,  --seed <positive integer>\n     The seed for the map generator.\n\n   -d <a string containing two space-seprated positive integers>, \n      --dimensions <a string containing two space-seprated positive\n      integers>\n     The dimensions of the map.\n\n   -n <{1,2,3,4,5,6}>,  --nplayers <{1,2,3,4,5,6}>\n     Create a map that will accommodate n players [SINGLE PLAYER MODE\n     ONLY].\n\n   -r,  --noreplay\n     Turns off the replay generation.\n\n   -t,  --timeout\n     Causes game environment to ignore timeouts (give all bots infinite\n     time).\n\n   -o,  --override\n     Overrides player-sent names using cmd args [SERVER ONLY].\n\n   -q,  --quiet\n     Runs game in quiet mode, producing machine-parsable output.\n\n   --,  --ignore_rest\n     Ignores the rest of the labeled arguments following this flag.\n\n   --version\n     Displays version information and exits.\n\n   -h,  --help\n     Displays usage information and exits.\n\n   <Array of strings>  (accepted multiple times)\n     Start commands for bots.\n\n\n   Halite Game Environment\n\n"

structure Exit where
  code : UInt32 := 1
  out : String := ""
  err : String := ""

abbrev Parsed := Except Exit

def fail (arg msg : String) : Exit :=
  { err := "PARSE ERROR: Argument: " ++ arg ++ "\n             " ++ msg ++
      "\n\nBrief USAGE: \n" ++ usage ++
      "\n\nFor complete USAGE and HELP type: \n   /workspace/executable --help\n\n" }

def flags : List (Char × String) :=
  [('i',"replaydirectory"), ('s',"seed"), ('d',"dimensions"), ('n',"nplayers"),
   ('r',"noreplay"), ('t',"timeout"), ('o',"override"), ('q',"quiet"), ('h',"help")]

def labelOf (k : Char) : String :=
  "-" ++ String.singleton k ++ " (--" ++ ((flags.lookup k).getD "") ++ ")"

def space (c : Char) : Bool := c == ' ' || (c.toNat >= 9 && c.toNat <= 13)

-- Formatted integer extraction. A sign can delimit two fields without whitespace.
def scan (s : String) : Option (List Int) := Id.run do
  let mut start := false
  let mut digits := false
  let mut neg := false
  let mut n := 0
  let mut ns : List Int := []
  if s.isEmpty then return some []
  for c in s.toList do
    if c.isDigit then
      digits := true
      n := n * 10 + (c.toNat - 48)
      if n > 4294967295 then return none
    else
      if digits then
        ns := (if neg then -Int.ofNat n else Int.ofNat n) :: ns
      else if start then return none
      neg := c == '-'
      start := neg || c == '+'
      if !start && !space c then return none
      n := 0
      digits := false
  if !digits then return none
  return some (((if neg then -Int.ofNat n else Int.ofNat n) :: ns).reverse)

def setValue (cfg : Config) (k : Char) (s : String) : Parsed Config := do
  if k == 'i' then return {cfg with dir := s}
  let dim := k == 'd'
  let bad := fail (labelOf k) ("Couldn't read argument value from string '" ++ s ++ "'")
  let some ns := scan s | throw bad
  if dim && (ns.length % 2 != 0 || ns.any (fun x => x < -2147483648 || x > 2147483647)) then
    throw bad
  if ns.length > (if dim then 2 else 1) then
    throw (fail (labelOf k) ("More than one valid value parsed from string '" ++ s ++ "'"))
  let n := ns.headD (if k == 'n' then 1 else 0)
  if dim then return {cfg with dims := some (n, ns[1]?.getD 0)}
  let x := n % 4294967296
  if k == 's' then return {cfg with seed := some x.toNat}
  return {cfg with count := some (x%65536)}

def parseArgs (args : List String) : Parsed Config := do
  let mut cfg : Config := {}
  let mut raw := false
  let mut seen : List Char := []
  let mut pending := none
  for a in args do
    if let some k := pending then
      cfg ← setValue cfg k a
      pending := none
    else if raw then
      cfg := {cfg with bots := a :: cfg.bots}
    else if a == "--" || a == "--ignore_rest" then
      raw := true
    else if a == "--version" then
      throw {code := 0, out := "\n/workspace/executable  version: 1.2\n\n"}
    else
      let exact := flags.find? fun (k,v) => a == "-" ++ String.singleton k || a == "--" ++ v
      let cluster := a.startsWith "-" && !a.startsWith "--" && !a.contains ' '
      let chars := if cluster then a.toList.drop 1 else []
      let sw := "rtoqh".toList
      let keys := match exact with
        | some (k,_) => [k]
        | none => sw.flatMap fun k => chars.filter (· == k)
      if keys.isEmpty then
        cfg := {cfg with bots := a :: cfg.bots}
      else
        for k in keys do
          if seen.contains k then throw (fail (labelOf k) "Argument already set!")
          seen := k :: seen
          match k with
          | 'h' => throw {code := 0, out := help}
          | 'r' => cfg := {cfg with noReplay := true}
          | 'o' => cfg := {cfg with overrideNames := true}
          | 'q' => cfg := {cfg with quiet := true}
          | 't' => cfg := {cfg with noTimeout := true}
          | _ => pending := some k
        if exact.isNone && chars.any (fun k => !sw.contains k) then
          let rem := String.ofList (chars.map fun k => if sw.contains k then Char.ofNat 7 else k)
          throw (fail ("-" ++ rem) "Couldn't find match for argument")
  if let some k := pending then throw (fail (labelOf k) "Missing a value for this argument!")
  return {cfg with bots := cfg.bots.reverse}

def announce (cfg : Config) : String := Id.run do
  let mut s := ""
  for cmd in cfg.bots do
    if !cfg.overrideNames then s := s ++ cmd ++ "\n"
    if !cfg.quiet then s := s ++ cmd ++ "\n"
  return s

-- The launch diagnostic uses a line flush before the non-quiet
-- echo. Only the complete, flushed prefix is visible on a bad map.
def flushedLaunch (cfg : Config) : String :=
  if cfg.overrideNames then ""
  else if cfg.quiet then announce cfg
  else announce {cfg with bots := cfg.bots.dropLast} ++ cfg.bots.getLast?.getD "" ++ "\n"

def parse (args : List String) : Parsed Config := do
  let mut cfg ← parseArgs args
  if cfg.overrideNames then
    let xs := cfg.bots
    if xs.length < 4 || xs.length % 2 != 0 then
      throw {out := "Invalid number of player parameters with override switch enabled.  Override intended for server use only.\n"}
    cfg := { cfg with bots := xs.zipIdx.filterMap fun (s,i) => if i%2 == 0 then some s else none
                      names := xs.zipIdx.filterMap fun (s,i) => if i%2 == 1 then some s else none }
  if cfg.bots.isEmpty then
    throw {out := "Please provide the launch command string for at least one bot.\nUse the --help flag for usage details.\n"}
  let n := cfg.count.getD 1
  if n != 1 && cfg.bots.length > 1 then
    throw {out := announce cfg ++ "\nOnly single-player mode enables specified n-player maps.  When entering multiple bots, please do not try to specify n.\n\n"}
  if n < 1 || n > 6 || cfg.bots.length > 6 then
    throw {out := announce cfg ++ "\nA map can only accommodate between 1 and 6 players.\n\n"}
  return cfg

end Arena.Cli
