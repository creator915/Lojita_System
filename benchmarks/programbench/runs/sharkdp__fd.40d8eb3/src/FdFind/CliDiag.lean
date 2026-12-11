import FdFind.Types
import FdFind.CliOptions
namespace FdFind.CliDiag
open FdFind.Types FdFind.CliOptions

private def quoteArg (s : String) := "'" ++ s ++ "'"

private def failMsg (body : String) : Message :=
  { code := 2, err := "error: " ++ body ++ "\n\nFor more information, try '--help'.\n" }

private def usage (seen : List Key) : String :=
  let opts := seen.filter (fun k => k != .pattern && k != .path)
  let flags := if seen.isEmpty then " [OPTIONS]" else
    String.join (opts.map (fun k => " " ++ k.label))
  let pat := if seen.contains .pattern then " <pattern>" else " [pattern]"
  let paths := if seen.contains .path then " <path>..." else " [path]..."
  "Usage: executable" ++ flags ++ pat ++ paths

-- Score two argument names by the number and order of characters in their
-- matching windows. Keeping a ratio avoids floating-point rounding on ties.
private def windows (radius : Nat) :
    List (Char × Nat) → List (Char × Nat) → List (Char × Nat)
  | [], _ => []
  | (c, i) :: cs, pool =>
    match pool.find? (fun (d, j) => c == d && i ≤ j + radius && j ≤ i + radius) with
    | none => windows radius cs pool
    | some p => p :: windows radius cs (pool.erase p)

private def score (word other : List Char) : Nat × Nat :=
  let n := word.length
  let t := other.length
  if n == 0 || t == 0 || 10 * min n t ≤ max n t then (0, 1) else
    let matched := windows (max n t / 2 - 1) word.zipIdx other.zipIdx
    let m := matched.length
    if m == 0 then (0, 1) else
      let ordered := other.zipIdx.filter matched.contains
      let bad := (matched.zip ordered).countP (fun (p, q) => p.1 != q.1)
      (2 * m * m * (n + t) + (2 * m - bad) * n * t, 6 * m * n * t)

private def similar? (word : String) (choices : List String) : Option String :=
  let chars := word.toList
  let (best, _) := choices.foldl (fun (acc : Option String × (Nat × Nat)) choice =>
    let (p, q) := score chars choice.toList
    if p * acc.2.2 > acc.2.1 * q || (acc.1.isSome && p * acc.2.2 == acc.2.1 * q) then (some choice, (p, q)) else acc)
    (none, (7, 10))
  best

private def optionNames : List String :=
  options.flatMap (fun k => if k.info.long.isEmpty then [] else k.info.long :: k.info.aliases)

def unexpected (token : String) (longName : Option String) (seen : List Key) : Message :=
  let guess := longName.bind (fun s => similar? s optionNames)
  let quoted := quoteArg token
  let tip := match guess with
    | some name => "a similar argument exists: " ++ quoteArg ("--" ++ name)
    | none => "to pass " ++ quoted ++ " as a value, use " ++ quoteArg ("-- " ++ token)
  let displaySeen := match guess.bind longKey? with
    | some k => if ([Key.noHidden, .ignore, .ignoreVcs, .requireGit, .relative, .noFollow, .bufferTime, .noGlobal, .completion] : List Key).contains k then seen else remember seen k
    | none => seen
  failMsg ("unexpected argument " ++ quoted ++ " found\n\n  tip: " ++ tip ++ "\n\n" ++ usage displaySeen)

def unexpectedValue (k : Key) (v : String) (seen : List Key) : Message :=
  failMsg ("unexpected value " ++ quoteArg v ++ " for " ++ quoteArg k.label ++
    " found; no more were expected\n\n" ++ usage (remember seen k))

private def possible (k : Key) : String :=
  if k.choices.isEmpty then "" else "\n  [possible values: " ++ String.intercalate ", " k.choices ++ "]"

def missing (k : Key) : Message :=
  failMsg ("a value is required for " ++ quoteArg k.label ++ " but none was supplied" ++ possible k)

def invalid (k : Key) (v reason : String) : Message :=
  failMsg ("invalid value " ++ quoteArg v ++ " for " ++ quoteArg k.label ++ ": " ++ reason)

def invalidChoice (k : Key) (v : String) : Message :=
  if v.isEmpty then missing k else
    let tip := match similar? v k.choices with
      | none => ""
      | some s => "\n\n  tip: a similar value exists: " ++ quoteArg s
    failMsg ("invalid value " ++ quoteArg v ++ " for " ++ quoteArg k.label ++ possible k ++ tip)

private def excludes (a b : Key) : Bool :=
  match a with
  | .glob => b == .fixed
  | .exactDepth => b == .maxDepth || b == .minDepth
  | .strip => b == .path || b == .searchPath
  | .searchPath => b == .path
  | .exec => b == .batch
  | .listDetails => b == .exec || b == .batch || b == .print0 || b == .format
  | .first | .maxResults | .quiet => b == .exec || b == .batch || b == .listDetails
  | _ => false

private def incompatible (a b : Key) : Bool :=
  excludes a b || excludes b a

private def conflict (k : Key) (others seen : List Key) : Message :=
  let labels := if [Key.first, .maxResults, .quiet].contains k then
      (others ++ [Key.exec, Key.batch, Key.listDetails]).eraseDups
    else others
  let names := match labels with
    | [b] => " " ++ quoteArg b.label
    | _ => ":" ++ String.join (labels.map (fun b => "\n  " ++ b.label))
  failMsg ("the argument " ++ quoteArg k.label ++ " cannot be used with" ++ names ++
    "\n\n" ++ usage (seen.filter (fun b => !others.contains b)))

def validate (seen : List Key) : Except Message Unit :=
  if seen.contains .completion && seen.length > 1 then
    .error (failMsg "the argument '--gen-completions [<GEN_COMPLETIONS>]' cannot be used with one or more of the other specified arguments\n\nUsage: executable [OPTIONS] [pattern] [path]...")
  else match seen.find? (fun a => seen.any (incompatible a)) with
  | some a => .error (conflict a (seen.filter (incompatible a)) seen)
  | none =>
    if seen.contains .batchSize && !seen.contains .batch then
      .error (failMsg ("the following required arguments were not provided:\n  " ++ Key.batch.label ++
        "\n\n" ++ usage (.batch :: seen)))
    else .ok ()

end FdFind.CliDiag
