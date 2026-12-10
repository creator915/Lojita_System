import Surgeon.PluginJson
namespace Surgeon.PluginRegistry
open Surgeon.PluginJson

def registryLimit : Nat := 1024*1024
def ruleLimit : Nat := 1024

def unflag (s : String) : String :=
  if s.startsWith "--" then (s.drop 2).toString else s

def sourceKey (s : String) : String :=
  String.ofList ((s.toList.reverse.dropWhile (· == '/')).reverse)

private def plainText (s : String) (maxBytes : Nat) : Bool :=
  s.utf8ByteSize ≤ maxBytes && s.toList.all fun c => c.toNat ≥ 32 && !(127 ≤ c.toNat && c.toNat < 160)

private def flagOK (s : String) : Bool :=
  let ident := fun (c : Char) => c.toNat < 128 && c.isAlphanum
  (s.toList.head?.any ident) && s.utf8ByteSize ≤ 64 &&
    s.toList.all (fun c => ident c || c == '-' || c == '_')

structure Rule where
  flag : String
  label : String
  regex : String
  data : Value

structure Entry where
  source : String
  rules : List Rule
  data : Value

-- Retain unrelated local fields on edits; only downloaded data is normalized.
inductive Shape where
  | array
  | object (key : String) (fields : List (String × Value))

structure Registry where
  shape : Shape
  entries : List Entry

private def lookup (j : Value) (keys : List String) : Option Value :=
  keys.findSome? j.get?

private def readRule (j : Value) : Option Rule := do
  let pat ← (← lookup j ["regex","pattern"]).asString
  let key ← (← lookup j ["flag","long","long_flag","argument","command","name"]).asString
  let flag := unflag key
  let label ← match lookup j ["label","result_label","name"] with
    | none => some flag
    | some v => v.asString
  if !flagOK flag || !plainText label 256 || label.isEmpty ||
      pat.isEmpty || pat.utf8ByteSize > 16384 then none
  else return ⟨flag,label,pat,j⟩

private def readRules (j : Value) : Option (List Rule) := do
  match j.get? "rules" with
  | none => return [← readRule j]
  | some (.arr xs) => if xs.isEmpty then none else xs.mapM readRule
  | _ => none

private def readEntry (j : Value) : Option Entry := do
  let u ← match lookup j ["url","source"] with
    | none => some ""
    | some s => s.asString
  if !plainText u 2048 then none else return ⟨sourceKey u, ← readRules j, j⟩

private def layout (j : Value) : Option (Shape × List Value) := do
  match j with
  | .arr xs => return (.array,xs)
  | .obj [] => return (.object "plugins" [("plugins",.arr [])],[])
  | .obj fs =>
    let key := if (j.get? "plugins").isSome then "plugins" else "rules"
    let some (.arr xs) := j.get? key | none
    return (.object key fs, xs)
  | _ => none

def Registry.allRules (r : Registry) : List Rule := r.entries.flatMap Entry.rules

def distinctRules (xs : List Rule) : Bool :=
  xs.length ≤ ruleLimit && (xs.map Rule.flag).eraseDups.length == xs.length

def decode (text : String) : Option Registry := do
  let (shape, xs) ← layout (← parse registryLimit text)
  let r : Registry := ⟨shape, ← xs.mapM readEntry⟩
  if distinctRules r.allRules then return r else none

private def replaceField (fs : List (String × Value)) (k : String) (v : Value) :=
  fs.map fun p => if p.1 == k then (k,v) else p

def Registry.encode (r : Registry) : String :=
  let items := Value.arr (r.entries.map Entry.data)
  render (match r.shape with
    | .array => items
    | .object k fs => .obj (replaceField fs k items)) ++ "\n"

private def normalizedRule (rule : Rule) : Rule :=
  let data := Value.obj [("flag",.str rule.flag), ("label",.str rule.label), ("regex",.str rule.regex)]
  {rule with data := data}

-- A manifest is a rule, a group {"rules":[...]}, an array, or {"plugins":[...]}.
-- A remote "url", path or other metadata never selects another fetch or a file.
def package (requestedSource : String) (j : Value) : Option Entry := do
  let xs ← match j with
    | .arr xs => some xs
    | _ => match j.get? "plugins" with
      | none => some [j]
      | some (.arr xs) => some xs
      | _ => none
  let rs := ((← xs.mapM readRules).flatten).map normalizedRule
  if rs.isEmpty || !distinctRules rs then none else
    let u := sourceKey requestedSource
    let data := Value.obj [("url",.str u), ("rules",.arr (rs.map Rule.data))]
    return ⟨u,rs,data⟩

def Registry.sources (r : Registry) := ((r.entries.map Entry.source).filter (!·.isEmpty)).eraseDups

-- Replace all records for one URL, at their first position in registry order.
def Registry.install (r : Registry) (e : Entry) : Registry :=
  let other := fun (p : Entry) => p.source != e.source
  let before := r.entries.takeWhile other
  let after := (r.entries.dropWhile other).filter other
  {r with entries := before ++ e :: after}

private def withoutFlag (e : Entry) (flag : String) : Option Entry := do
  let rs := e.rules.filter (fun x => x.flag != flag)
  if rs.length == e.rules.length then return e
  if rs.isEmpty then none else
    let .obj fs := e.data | none
    return {e with rules := rs, data := .obj (replaceField fs "rules" (.arr (rs.map Rule.data)))}

def Registry.remove (r : Registry) (selector : String) : Option Registry :=
  let key := sourceKey selector
  let es := if !key.isEmpty && r.sources.contains key then r.entries.filter (·.source != key)
            else r.entries.filterMap (withoutFlag · (unflag selector))
  let new := {r with entries := es}
  if new.allRules.length == r.allRules.length then none else some new

def Registry.listText (r : Registry) : String :=
  String.join (r.entries.flatMap fun e => e.rules.map fun x =>
    "--" ++ x.flag ++ "\t" ++ x.label ++ (if e.source.isEmpty then "" else "\t" ++ e.source) ++ "\n")

end Surgeon.PluginRegistry
