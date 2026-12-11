import Ag.Types
import Ag.Yaml
import Ag.RuleCheck
import Ag.RuleMatch
import Ag.RuleSchema
import Ag.RuleRegex
namespace Ag.RuleEdit
open Ag.Types Ag.Yaml Ag.RuleCheck Ag.RuleMatch Ag.RuleSchema

abbrev Subst := String → String → Hit → String
abbrev Render := String → String → Hit → String

-- The scan boundary supplies an interpolator. Detect the literal/template slot
-- without relying on variable syntax or on any source-specific probe.
def adapt (subst : Subst) : Render := fun tmpl src h => subst src tmpl h

private def sepDefault := ["caseChange","underscore","dash","space","dot","slash"]

private def atWordEnd (seps : List String) (c : Char) :=
  (c == '_' && seps.contains "underscore") || (c == '-' && seps.contains "dash") ||
  (c == '.' && seps.contains "dot") || (c == '/' && seps.contains "slash") ||
  (c.isWhitespace && seps.contains "space")

private def caseWords (seps : List String) (s : String) : List String := Id.run do
  let chars := s.toList.toArray
  let mut out := []
  let mut word := ""
  for i in List.range chars.size do
    if let some c := chars[i]? then
      if atWordEnd seps c then
        if !word.isEmpty then out := word::out
        word := ""
      else
        let prev := chars[i-1]?.getD c
        let next := chars[i+1]?.getD c
        if !word.isEmpty && seps.contains "caseChange" && c.isUpper &&
            (prev.isLower || prev.isDigit || prev.isUpper && next.isLower) then
          out := word::out
          word := ""
        word := word.push c
  if !word.isEmpty then out := word::out
  return out.reverse

private def cap1 (s : String) := match s.toList with
  | [] => ""
  | c::cs => String.ofList (c.toUpper::cs)

def convert (v : Val) (s : String) :=
  let toCase := strField v "toCase"
  if toCase == "lowerCase" then s.toLower
  else if toCase == "upperCase" then s.toUpper
  else if toCase == "capitalize" then cap1 s
  else
    let seps := ((v.get? "separatedBy").map (fun x => x.items.map Val.scalar)).getD sepDefault
    let words := caseWords seps s
    match toCase with
    | "snakeCase" => String.intercalate "_" (words.map String.toLower)
    | "kebabCase" => String.intercalate "-" (words.map String.toLower)
    | "pascalCase" => String.join (words.map cap1)
    | _ => (words.head?.getD "").toLower ++ String.join (words.tail.map cap1)

def sourceSpan (h : Hit) (name : String) : Option Span := do
  if name.startsWith "$$$" then
    let xs ← h.multi.lookup (varName name)
    return ⟨(← xs.head?).lo,(← xs.getLast?).hi⟩
  h.single.lookup (varName name)

def sourceText (src : String) (h : Hit) (name : String) :=
  ((sourceSpan h name).map (slice src)).orElse (fun _ => h.transformed.lookup (varName name)) |>.getD ""

private def boundary (len : Nat) (n : Int) :=
  if n < 0 then ((len : Int) + n).toNat else min len n.toNat

private def subText (args : Val) (s : String) :=
  let len := s.length
  let start := boundary len ((strField args "startChar").toInt?.getD 0)
  let stop := boundary len ((strField args "endChar").toInt?.getD len)
  String.ofList ((s.toList.drop start).take (stop-start))

abbrev Rewrites := List (String × List (Hit × String))

def rewriterEdits (ctx : Ctx) (rs : List Rule) : Rewrites :=
  rs.map (fun r =>
    let ctx := {ctx with utils := r.utils}
    (r.id, (matchRule ctx r).map (fun h => (h,r.fix?.getD ""))))

private def rewrite (rw : Rewrites) (render : Render) (d : Doc) (h : Hit) (t : Trans) (s : String) := Id.run do
  let name := strField t.args "source"
  let some target := sourceSpan h name | return s
  let edits := ((t.args.get "rewriters").items.flatMap fun key => (rw.lookup key.scalar).getD []).filter
      (fun (c,_) => target.lo ≤ c.span.lo && c.span.hi ≤ target.hi)
  let sorted := edits.mergeSort (fun a b => preorder a.1.span b.1.span)
  let mut lo := target.lo
  let mut pieces := []
  let joined := t.args.get? "joinBy"
  for (c,tpl) in sorted do
    if c.span.lo < lo then continue
    if joined.isNone then pieces := slice d.src ⟨lo,c.span.lo⟩ :: pieces
    let captured := {c with single := c.single ++ h.single, multi := c.multi ++ h.multi, transformed := c.transformed ++ h.transformed}
    pieces := render tpl d.src captured :: pieces
    lo := c.span.hi
  if joined.isNone then pieces := slice d.src ⟨lo,target.hi⟩ :: pieces
  return String.intercalate ((joined.map Val.scalar).getD "") pieces.reverse

def annotate (r : Rule) (render : Render) (rw : Rewrites) (d : Doc) (hit : Hit) : Hit := Id.run do
  let mut h := hit
  for t in r.transform do
    let s := sourceText d.src h (strField t.args "source")
    let out := match t.op with
      | "substring" => subText t.args s
      | "replace" =>
        match Ag.RuleRegex.compile (strField t.args "replace") with
        | .error _ => s
        | .ok re => Ag.RuleRegex.replace re s (strField t.args "by")
      | "convert" => convert t.args s
      | "rewrite" => rewrite rw render d h t s
      | _ => s
    h := {h with transformed := h.transformed ++ [(t.var,out)]}
  let marks := r.markConfig.map fun spec => spec.pairs.flatMap fun (k,v) =>
    let spans := (h.single.lookup k).elim ((h.multi.lookup k).getD []) (fun x => [x])
    spans.map (fun sp => ({span := sp,style := (v.get "style").scalar,message := (v.get? "message").map Val.scalar} : Mark))
  return {h with
    marks, metadataValue := r.metaData?,
    replacement := r.fix?.map (fun s => render s d.src h), ruleId := some r.id, severity := r.severity,
    note := r.note, message := render r.message d.src h, metadata := r.metadata}

end Ag.RuleEdit
