import Mill.Types
import Mill.Manual
namespace Mill.Help
open Mill.Types Mill.Manual

def page (name : String) := (pages.lookup name).getD ""
def usage := page "-h"
def verb (name : String) := (verbs.lookup name).getD ""
def aliases : Opts := [("list-verbs","-l"),("list-functions","-f"),("list-keywords","-k"),("usage-functions","-F"),("usage-keywords","-K"),("usage-verbs","-L"),("-g","flags"),("--help","-h")]
def sepLine := rep 64 '=' ++ "\n"
def allVerbs := sepLine ++ String.intercalate ("\n" ++ sepLine) (verbs.map (fun (k,v) => k ++ "\n" ++ v)) ++ sepLine
def lookupPage (k : String) : Option String :=
  match (aliases.lookup k).getD k with
  | "-F" => some functions
  | "-K" => some keywords
  | "-L" => some allVerbs
  | name => pages.lookup name
def indexDocs (names content marker : String) : Opts := Id.run do
  let mut docs := []
  let mut cur := ""
  let mut k := ""
  let ns := names.splitOn "\n"
  for line in content.splitOn "\n" do
    let name := (line.splitOn marker).headD ""
    if name != "" && ns.contains name && line.contains marker then
      if k != "" then docs := (k,(cur.dropEnd 1).toString)::docs
      cur := ""
      k := name
    cur := cur ++ line ++ "\n"
  return ((k,(cur.dropEnd 1).toString)::docs).reverse
def fns := indexDocs (page "-f") functions "  (class="
def kws := indexDocs (page "-k") keywords ":"
def quote (x : String) := "\"" ++ x ++ "\""
def hit (terms : Opts) (s : String) (loose title : Bool) : String :=
  String.join <| terms.filterMap fun (k,v) =>
    if (if loose then k.contains s else k == s) then some ((if title then k ++ "\n" else "") ++ v ++ (if title && !v.endsWith "\n" then "\n" else "")) else none
def help (args : List String) : Result := Id.run do
  let a := args.headD "-h"
  let rest := args.drop 1
  if let some s := lookupPage a then
    if rest.isEmpty then return {out := s}
    if !["verb","flag","function","keyword","find","list-functions-in-class"].contains a then return {out := "mlr help " ++ a ++ " takes no additional argument.\n"}
  let mut out := ""
  let mut err := ""
  match a with
  | "verb" =>
    for v in rest do
      let h := verb v
      out := out ++ if h.isEmpty then "mlr: verb " ++ quote v ++ " not found. Please use \"mlr help list-verbs\" for a list.\n" else v ++ "\n" ++ h
  | "flag" =>
    out := String.intercalate "\n" (rest.map fun k => k ++ ":\n" ++ (flags.lookup k).getD "Not found." ++ "\n")
  | "function" =>
    for s in rest do
      if let some f := fns.lookup s then out := out ++ f else err := err ++ "Function " ++ quote s ++ " not found.\n"
  | "keyword" =>
    for s in rest do
      out := out ++ (kws.lookup s).getD ("mlr: unrecognized keyword " ++ quote s ++ ".\n")
  | "usage-functions-by-class" =>
    for cat in ((page "list-function-classes").splitOn "\n").filter (· != "") do
      out := out ++ "\n" ++ cat.toUpper ++ "\n\n"
      for (_,v) in fns do
        if v.contains ("class=" ++ cat ++ " ") then out := out ++ v
  | "list-functions-in-class" =>
    for (k,v) in fns do
      if rest.any (fun s => v.contains ("class=" ++ s ++ " ")) then out := out ++ k ++ "\n"
  | _ =>
    let loose := a == "find"
    for s in (if loose then rest else args) do
      let f := if !loose then hit flags s false true else
        hit (flags.filter (fun p => p.1.contains s) |>.eraseDupsBy (fun p q => p.2 == q.2)) s true true
      let more := hit verbs s loose true ++ hit fns s loose false ++ hit kws s loose false
      out := out ++ f ++ more
      if more == "" && (loose || f == "") then
        out := out ++ "No help found for " ++ quote s ++ "." ++
          (if loose then " " else " Please try 'mlr help find " ++ s ++ "' for approximate match.\n") ++ "See also 'mlr help topics'.\n"
  return {out,err}
end Mill.Help
