import Ts.Types
import Ts.Commands
namespace Ts.Cli
open Ts.Types Ts.Commands

def fail (s : String) (usage : String := "") : Out :=
  let u := if usage == "" then "" else "\n\nUsage: " ++ usage
  { code := 2, stderr := "error: " ++ s ++ u ++ "\n\nFor more information, try '--help'.\n" }

-- Jaro-Winkler similarity, with fixed-point scores.
def similarity (a b : String) : Nat := Id.run do
  let as := a.toList
  let bs := b.toList
  let d := max as.length bs.length / 2 - 1
  let mut found := []
  let mut used := []
  for (x,i) in as.zipIdx do
    for (y,j) in bs.zipIdx do
      if x == y && i ≤ j + d && j ≤ i + d && !used.contains j then
        used := j :: used
        found := x :: found
        break
  let m := used.length
  if m == 0 then return 0
  let ys := bs.zipIdx.filterMap fun (y,i) => if used.contains i then some y else none
  let t := ((found.reverse.zip ys).filter (fun p => p.1 != p.2)).length
  let j := (100000*m/as.length + 100000*m/bs.length + 50000*(2*m-t)/m)/3
  let pre := min 4 (((as.zip bs).takeWhile (fun p => p.1 == p.2)).length)
  return if j > 70000 then j + (100000-j)*pre/10 else j

def similar (s : String) (xs : List String) :=
  let scores := xs.map (fun x => (similarity s x,x))
  ((scores.filter (fun p => p.1 > 70000)).mergeSort (fun x y => x.1 ≤ y.1)).map Prod.snd

def hint (kind : String) (xs : List String) :=
  match xs with
  | [] => ""
  | [x] => "\n\n  tip: a similar " ++ kind ++ " exists: '" ++ x ++ "'"
  | _ => "\n\n  tip: some similar " ++ kind ++ "s exist: '" ++ String.intercalate "', '" xs ++ "'"

def optName (cmd k : String) : String :=
  match (allFlags cmd).find? (·.key == k) with
  | some f => f.full
  | none => k

def usage (cmd : String) (ks : List String) : String :=
  if cmd == "complete" then basicUsage cmd else
  let suffixes := (basicUsage cmd).splitOn " " |>.filter (fun s => s.startsWith "[" || s.startsWith "<")
  let u := if cmd == "" then "executable" else "executable " ++ cmd
  let args := (ks.filter (fun k => !(k.startsWith "["))).map (optName cmd)
  let rest := (suffixes.filter (· != "[OPTIONS]")).map fun s =>
    if ks.contains s then (s.replace "[" "<").replace "]" ">" else s
  String.intercalate " " (u :: (args ++ rest).eraseDups)

def unexpected (cmd arg : String) (ks : List String := []) : Out :=
  let msg := "unexpected argument '" ++ arg ++ "' found"
  let suggest := if arg.startsWith "--" then
    (similar (arg.drop 2).toString ((allFlags cmd).map (·.key))).getLast? else none
  match suggest with
  | some x => fail (msg ++ hint "argument" ["--" ++ x]) (usage cmd (ks ++ [x]))
  | none =>
    let tip := if arg.startsWith "-" && ["parse","generate","build","query","highlight","tags","version"].contains cmd then
      "\n\n  tip: to pass '" ++ arg ++ "' as a value, use '-- " ++ arg ++ "'" else ""
    fail (msg ++ tip) (if ks.isEmpty || !arg.startsWith "--" then basicUsage cmd else usage cmd ks)

def regexErr (v : String) : String := Id.run do
  let mut br := none
  let mut stack := []
  let mut esc := false
  let err := fun n s => "regex parse error:\n    " ++ v ++ "\n    " ++ indent n ++ "^\nerror: " ++ s
  for (ch,i) in v.toList.zipIdx do
    if esc then esc := false
    else if ch == '\\' then esc := true
    else if br.isSome then
      if ch == ']' then br := none
    else if ch == '[' then br := some i
    else if ch == '(' then stack := i :: stack
    else if ch == ')' then
      if stack.isEmpty then return err i "unopened group"
      stack := stack.drop 1
    else if i == 0 && ['*','+','?'].contains ch then return err i "repetition operator missing expression"
  if let some i := br then return err i "unclosed character class"
  if let some i := stack.head? then return err i "unclosed group"
  return ""

def validate (cmd : String) (f : Flag) (val : Option String) : Except Out String := do
  let vs := values f
  let v := val.getD ""
  let possible := if vs.isEmpty then "" else "\n  [possible values: " ++ String.intercalate ", " vs ++ "]"
  if val.isNone || (v.isEmpty && !vs.isEmpty) then
    throw (fail ("a value is required for '" ++ f.full ++ "' but none was supplied" ++ possible))
  let invalid := "invalid value '" ++ v ++ "' for '" ++ f.full ++ "'"
  if !vs.isEmpty && !(vs.contains v) then
    throw (fail (invalid ++ possible ++ hint "value" (similar v vs).getLast?.toList))
  if ["test-number","timeout","iterations"].contains f.key || (cmd == "fuzz" && f.key == "edits") then
    let some n := ((v.dropPrefix "+").toString).toNat? |
      throw (fail (invalid ++ (if v.isEmpty then ": cannot parse integer from empty string" else ": invalid digit found in string")))
    if n > 18446744073709551615 then throw (fail (invalid ++ ": number too large to fit in target type"))
  if ["include","exclude"].contains f.key then
    let s := regexErr v
    if !s.isEmpty then throw (fail (invalid ++ ": " ++ s))
  return v

def conflict (cmd a b : String) : Bool :=
  ((if cmd == "parse" then [("stat","json"),("stat","json-summary")] else []) ++
  [("report-states-for-rule","json"),("report-states-for-rule","json-summary"),("json","json-summary"),("grammar-path","rebuild"),("bump","[VERSION]"),
    ("test-number","paths"),("test-number","[PATHS]...")]).any fun (x,y) => (a == x && b == y) || (a == y && b == x)

def record (cmd : String) (ks : List String) (k : String) : Except Out (List String) := do
  if ks.contains k && k != "[PATHS]..." && k != "skip" && !(k == "edits" && cmd == "parse") then
    throw (fail ("the argument '" ++ optName cmd k ++ "' cannot be used multiple times") (basicUsage cmd))
  if let some old := ks.find? (conflict cmd k) then
    throw (fail ("the argument '" ++ optName cmd old ++ "' cannot be used with '" ++ optName cmd k ++ "'") (usage cmd ks))
  return ks ++ [k]

def dashed (s : String) : Bool := s.startsWith "-" && s != "-"

def parseOptions (start : Ctx) (args : List String) : Except Out Ctx := do
  let cmd := start.cmd
  let mut c := start
  let mut rest := args
  let mut literal := false
  let mut ks := []
  for _ in [:args.foldl (fun n a => n + a.length + 1) 1] do
    let a::xs := rest | break
    rest := xs
    if !literal && a == "--" then
      literal := true
    else if !literal && dashed a then
      let long := a.startsWith "--"
      let flag := if long then (a.splitOn "=").headD "" else (a.take 2).toString
      let some f := (allFlags cmd).find? (fun o => if long then flag == "--" ++ o.key else flag == "-" ++ o.short)
        | throw (unexpected cmd flag ks)
      let tail := (a.drop flag.length).toString
      let mut v := ""
      if f.arg == "" then
        if long && !tail.isEmpty then
          throw (fail ("unexpected value '" ++ (tail.drop 1).toString ++ "' for '" ++ f.full ++ "' found; no more were expected")
            (usage cmd (ks ++ [f.key])))
        if f.key == "help" then throw {stdout := help c long}
        if f.key == "version" then throw {stdout := "tree-sitter 0.27.0\n"}
        if !long && !tail.isEmpty then rest := ("-" ++ tail) :: rest
      else
        let mut val := none
        if !tail.isEmpty then val := some (tail.dropPrefix "=").toString
        else if let some x := xs.head? then
          if !dashed x then
            val := some x
            rest := xs.drop 1
          else if x.startsWith "-" && !x.startsWith "--" && x.length > 1 &&
              !(allFlags cmd).any (fun o => "-" ++ o.short == (x.take 2).toString) then
            throw (unexpected cmd (x.take 2).toString ks)
        if f.arg.startsWith "[" && val.isNone then val := some "normal"
        v ← validate cmd f val
        if f.arg.endsWith "..." && tail.isEmpty then
          let more := rest.takeWhile (!dashed ·)
          rest := rest.drop more.length
          v := String.intercalate "\n" (v :: more)
      ks ← record cmd ks f.key
      c := {c with opts := (f.key,v) :: c.opts}
    else
      if ["parse","tags","highlight","query"].contains cmd then
        if cmd != "query" || !c.paths.isEmpty then ks ← record cmd ks "[PATHS]..."
      else if ["generate","build","version"].contains cmd && c.paths.isEmpty then
        if cmd == "version" then ks ← record cmd ks "[VERSION]"
      else throw (unexpected cmd a ks)
      c := {c with paths := c.paths ++ [a]}
  let req := if cmd == "query" && c.paths.isEmpty then "<QUERY_PATH>"
    else if cmd == "complete" && !c.has "shell" then "--shell <SHELL>" else ""
  if req != "" then
    throw (fail ("the following required arguments were not provided:\n  " ++ req) (usage cmd ks))
  return c

def parse (c : Ctx) : List String → Except Out Ctx
  | [] => .error {code := 2, stderr := help c false}
  | a :: args =>
    if a == "--" then match args with
    | [] => .error {code := 2, stderr := help c false}
    | x::_ =>
      let tip := if commands.contains x then "\n\n  tip: subcommand '" ++ x ++ "' exists; to use it, remove the '--' before it" else ""
      .error (fail ("unexpected argument '" ++ x ++ "' found" ++ tip) (basicUsage ""))
    else if dashed a then parseOptions c (a::args)
    else
      let cmd := (aliases.lookup a).getD a
      if commands.contains cmd then parseOptions {c with cmd} args
      else
        let names := commands ++ aliases.map Prod.fst
        .error (fail ("unrecognized subcommand '" ++ a ++ "'" ++ hint "subcommand" (similar a names)) (basicUsage ""))

end Ts.Cli
