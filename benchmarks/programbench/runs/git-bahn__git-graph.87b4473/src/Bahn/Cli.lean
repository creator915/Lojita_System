import Bahn.Types
import Bahn.Strings
namespace Bahn.Cli
open Bahn.Types

def flags : List (String × String) :=
  [("p","path"),("s","style"),("m","model"),("n","max-count"),("w","wrap"),
   ("f","format"),("l","local"),("d","debug"),("r","reverse"),("V","version"),
   ("h","help"),("S","sparse"),("","no-color"),("","color"),("","svg"),
   ("","skip-repo-owner-validation")]

def takesOne (k : String) := ["path","style","model","max-count","format","color"].contains k
def display (k : String) : String :=
  "--" ++ k ++ (if k == "wrap" then " [<wrap>...]" else if k == "max-count" then " <n>"
    else if takesOne k then " <" ++ k ++ ">" else "")

def usage (sub : Bool) (ks : List String := []) : String :=
  "\n\nUsage: executable " ++ (if sub then "model [OPTIONS] [model]" else
    if ks.isEmpty then "[OPTIONS] [COMMAND]" else String.intercalate " " (ks.map display))

def errorMsg (msg : String) : Output :=
  failure ("error: " ++ msg ++ "\n\nFor more information, try '--help'.") 2

-- Fixed-point Jaro-Winkler similarity for option-name suggestions.
def similarity (bad name : String) : Nat := Id.run do
  let xs := bad.toList.toArray
  let ys := name.toList.toArray
  let span := max xs.size ys.size / 2 - 1
  let mut letters := #[]
  let mut used := Array.replicate ys.size false
  for i in [:xs.size] do
    for j in [i-span:min ys.size (i+span+1)] do
      if !used[j]! && xs[i]! == ys[j]! then
        letters := letters.push xs[i]!
        used := used.set! j true
        break
  let n := letters.size
  if n == 0 then return 0
  let mut t := 0
  let mut k := 0
  for j in [:ys.size] do
    if used[j]! then
      if ys[j]! != letters[k]! then t := t+1
      k := k+1
  let jaro := (n*100000/xs.size + n*100000/ys.size + (n-t/2)*100000/n)/3
  if jaro <= 70000 then return 0
  let mut same := 0
  for i in [:min 4 (min xs.size ys.size)] do
    if xs[i]! != ys[i]! then break
    same := same+1
  return jaro + (100000-jaro)*same/10

def closest (word : String) (names : List String) : String := Id.run do
  let mut score := 0
  let mut answer := ""
  for name in names do
    let value := similarity word name
    if value > score then
      score := value
      answer := name
  return answer

def unknown (k : String) (sub : Bool) (seen : List String) (positional := false) : Output :=
  let long := k.startsWith "--"
  let guess := if !long then "" else closest (k.drop 2).toString
    (if sub then ["list","help"] else flags.map Prod.snd)
  let tip := if !guess.isEmpty then "\n\n  tip: a similar argument exists: '--" ++ guess ++ "'"
    else if sub then "\n\n  tip: to pass '" ++ k ++ "' as a value, use '-- " ++ k ++ "'" else ""
  let used := if !long then [] else seen ++ (if guess == "" || seen.contains guess then [] else [guess])
  let guide := if sub && (!used.isEmpty || (long && positional)) then
      "\n\nUsage: executable model " ++ String.join (used.map fun x => display x ++ " ") ++
        (if positional then "<model>" else "[model]")
    else usage sub used
  errorMsg ("unexpected argument '" ++ k ++ "' found" ++ tip ++ guide)

def isOpt (s : String) := s.startsWith "-" && s != "-"

def unpack (s : String) : List String := Id.run do
  if !isOpt s || s.startsWith "--" then return [s]
  let mut tokens := []
  let mut left := (s.drop 1).toString
  for c in left.toList do
    left := (left.drop 1).toString
    let k := (flags.lookup (String.singleton c)).getD ""
    if k.isEmpty || takesOne k || k == "wrap" then
      return tokens.reverse ++ ["-" ++ String.singleton c ++ left]
    tokens := ("-" ++ String.singleton c) :: tokens
  return tokens.reverse

def nameOf (a : String) (sub : Bool) : String × String × Option String :=
  if a.startsWith "--" then
    let key := (a.splitOn "=").headD a
    let k := (key.drop 2).toString
    (key, k, if key == a then none else some (a.drop (key.length+1)).toString)
  else
    let key := (a.take 2).toString
    let k := if sub && key == "-l" then "list" else
      (flags.lookup (key.drop 1).toString).getD ""
    (key, k, if a == key then none else some (a.drop (if a.startsWith (key ++ "=") then 3 else 2)).toString)

def unrec (s : String) (sub : Bool := false) (offer := true) : Output :=
  let guess := if sub || !offer then "" else closest s ["model","help"]
  let tip := if guess != "" then "\n\n  tip: a similar subcommand exists: '" ++ guess ++ "'" else ""
  errorMsg ("unrecognized subcommand '" ++ s ++ "'" ++ tip ++ usage sub)

def set (o : Opts) (k v : String) : Opts :=
  match k with
  | "path" => { o with path := v }
  | "model" => { o with model := some v }
  | "max-count" => { o with count := some v }
  | "format" => { o with format := v }
  | "style" => { o with style := v }
  | "color" => { o with color := v }
  | "no-color" => { o with noColor := true }
  | "skip-repo-owner-validation" => { o with skipOwner := true }
  | "sparse" => { o with sparse := true }
  | "local" => { o with localOnly := true }
  | "svg" => { o with svg := true }
  | "reverse" => { o with reverse := true }
  | "debug" => { o with debug := true }
  | "list" => { o with listModels := true }
  | _ => o

def parse (args : List String) : Except Output Opts := do
  let mut o : Opts := {}
  let mut seen := []
  let mut left := args.flatMap unpack
  let mut plain := false
  for _ in [:left.length] do
    let a :: tail := left | break
    left := tail
    if !plain && a == "--" then
      plain := true
    else if !plain && isOpt a then
      let (key,k,attached) := nameOf a o.sub
      let known := if o.sub then ["list","help"].contains k else flags.any (·.2 == k)
      if !known then throw (unknown key o.sub seen o.setModel.isSome)
      if seen.contains k then
        throw (errorMsg ("the argument '" ++ display k ++ "' cannot be used multiple times" ++ usage o.sub))
      if k != "wrap" && !takesOne k && attached.isSome then
        throw (errorMsg ("unexpected value '" ++ attached.getD "" ++ "' for '" ++ display k ++
          "' found; no more were expected" ++ usage o.sub (seen ++ [k])))
      if k == "help" then
        throw { out := if o.sub then Bahn.Strings.model else if key == "-h" then Bahn.Strings.summary else Bahn.Strings.help }
      if k == "version" then throw { out := Bahn.Strings.version }
      if k == "wrap" then
        let ws := match attached with
          | some v => [v]
          | none => (left.take 3).takeWhile (!isOpt ·)
        if attached.isNone then left := left.drop ws.length
        o := { o with wrap := ws }
      else
        let mut v := attached.getD ""
        if takesOne k && attached.isNone then
          let next := left.headD ""
          if left.isEmpty || isOpt next then
            let (key',k',_) := nameOf next false
            if isOpt next && next != "--" && !flags.any (·.2 == k') then
              throw (unknown key' false seen)
            throw (errorMsg ("a value is required for '" ++ display k ++ "' but none was supplied"))
          v := next
          left := left.drop 1
        o := set o k v
      seen := seen ++ [k]
    else if o.sub then
      if o.setModel.isSome then throw (errorMsg ("unexpected argument '" ++ a ++ "' found" ++ usage true))
      o := { o with setModel := some a }
    else if !plain && a == "model" then
      o := { o with sub := true }
      seen := []
    else if !plain && a == "help" then
      match left with
      | [] => throw { out := Bahn.Strings.help }
      | ["model"] => throw { out := Bahn.Strings.model }
      | ["help"] => throw { out := Bahn.Strings.helpHelp }
      | "model"::bad::_ => throw (unrec bad true)
      | bad::_ => throw (unrec bad false false)
    else throw (unrec a)
  return o

def unsigned (s : String) : Option Nat := do
  let n ← (if s.startsWith "+" then (s.drop 1).toString else s).toNat?
  guard (n < 18446744073709551616)
  return n

def check (o : Opts) : Except Output (Option Nat) := do
  if o.sub then return none
  let count ← match o.count with
    | some v => match unsigned v with
      | some n => pure (some n)
      | none => throw (failure ("Option max-count must be a positive number, but got '" ++ v ++ "'"))
    | none => pure none
  if !["n","normal","thin","t","round","r","b","bold","d","double","a","ascii"].contains o.style then
    throw (failure ("Unknown characters/style '" ++ o.style ++ "'. Must be one of [normal|thin|round|bold|double|ascii]"))
  return count

def wrapping (o : Opts) (ttyWidth : Option Nat) : Except Output Wrap := do
  if !o.noColor && !["never","always","auto"].contains o.color then
    throw (failure ("Unknown color mode '" ++ o.color ++ "'. Supports [auto|always|never]."))
  let w := o.wrap.headD "auto"
  if w == "none" then return {}
  let bad := failure ("ERROR: Can't parse option --wrap '" ++ String.intercalate " " o.wrap ++ "' to integers.")
  let width := if w == "auto" then ttyWidth else unsigned w
  if w != "auto" && width.isNone then throw bad
  let some first := unsigned (o.wrap[1]?.getD "0") | throw bad
  let some rest := unsigned (o.wrap[2]?.getD (if o.wrap.isEmpty then "8" else "0")) | throw bad
  return { width, first, rest }

end Bahn.Cli
