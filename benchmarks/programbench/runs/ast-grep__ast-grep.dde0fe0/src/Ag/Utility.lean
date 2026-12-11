import Ag.Types
import Ag.Yaml
import Ag.Lang
import Ag.RuleCheck
import Ag.RuleSchema
import Ag.Matcher
namespace Ag.Utility
open Ag.Yaml Ag.Types

structure Util where
  id : String
  lang : String
  body : Val

def fail (s : String) : Reply := {code := 1, err := "Error: " ++ s ++ "\n"}
def invalid (s : String) : Reply :=
  {code := 8, err := "Error: Error occurs when parsing global utility rules\nHelp: Please check the YAML rules inside the rule directory\nSee also: https://ast-grep.github.io/guide/rule-config/utility-rule.html\n\n✖ Caused by\n╰▻ " ++ s ++ "\n\n"}

def quoteVal (s : String) : String :=
  "\"" ++ (((((s.replace "\\" "\\\\").replace "\"" "\\\"").replace "\r" "\\r").replace "\n" "\\n").replace "\t" "\\t") ++ "\""

def dump : Nat → Val → String
  | 0,_ => "null"
  | _,.str s => quoteVal s
  | _,.nil => "null"
  | _,.atom s => s
  | n+1,.obj pairs => "{" ++ String.intercalate ", " (pairs.map fun (k,v) => quoteVal k ++ ": " ++ dump n v) ++ "}"
  | n+1,.arr a => "[" ++ String.intercalate ", " (a.map (dump n)) ++ "]"

def forLang (us : List Util) (lang : String) : List (String × Val) :=
  let never : Val := .obj [("kind",.str "ERROR"),("not", .obj [("kind",.str "ERROR")])]
  us.map fun u => (u.id, if u.lang == lang then u.body else never)

def loadUtils (ds : List Doc) : Except Reply (List Util) := do
  let mut us := []
  for d in ds do
    for v in Ag.Yaml.docs d.src do
      let t ← v.mapError fail
      for k in ["id","language","rule"] do
        if !t.has k then throw (fail (Ag.RuleSchema.missing k))
      let some lang := Ag.Lang.canon (t.get "language").scalar | throw (fail (Ag.RuleSchema.untag "SgLang"))
      let body := t.get "rule"
      let _ ← (Ag.RuleSchema.shapeRule 128 body false).mapError fail
      us := ⟨(t.get "id").scalar,lang,body⟩ :: us
  for u in us do
    let _ ← (Ag.RuleCheck.verifyExpr u.lang (.obj (forLang us u.lang)) Ag.Matcher.kinds 128 u.body [u.id]).mapError
      (fun why => invalid (Ag.RuleSchema.chain ["`rule` is not configured correctly.",why]))
  return us

def expand (us : List Util) (v : Val) : Val :=
  if !v.map? then v else
  let ls := (v.get "utils").pairs
  let extras := (forLang us ((Ag.Lang.canon (v.get "language").scalar).getD "")).filter (fun p => !(ls.lookup p.1).isSome)
  .obj ((v.pairs.filter (·.1 != "utils")) ++ [("utils", .obj (ls ++ extras))])

def inject (us : List Util) (src : String) : String :=
  if us.isEmpty then src else
    match (Ag.Yaml.docs src).mapM id with
    | .error _ => src
    | .ok vals => String.intercalate "\n---\n" (vals.map (fun v => dump 256 (expand us v)))

end Ag.Utility
