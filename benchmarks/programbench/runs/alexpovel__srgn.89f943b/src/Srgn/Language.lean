import Srgn.Types
import Srgn.LangLex
import Srgn.LangModel
import Srgn.CRefine
import Srgn.GtRefine
import Srgn.LangPy
import Srgn.LangRust
import Srgn.LangGo
import Srgn.LangC
import Srgn.LangCs
import Srgn.LangTs
import Srgn.LangHcl
import Srgn.LangPattern
import Srgn.LangQuery
namespace Srgn.Language

open Srgn.Types Srgn.LangLex Srgn.LangModel

def canonical (l : String) :=
  match l with
  | "py" => "python"
  | "rs" => "rust"
  | "cs" | "c#" => "csharp"
  | "ts" => "typescript"
  | _ => l

def rootType (l : String) :=
  match l with
  | "python" => "module"
  | "typescript" => "program"
  | "c" => "translation_unit"
  | "csharp" => "compilation_unit"
  | "hcl" => "config_file"
  | _ => "source_file"

def structural (l : String) (g : Grid) (rootLevel : Bool) : Nodes :=
  match l with
  | "python" => Srgn.LangPy.parse g rootLevel
  | "rust" => Srgn.LangRust.parse g
  | "go" => Srgn.LangGo.parse g
  | "c" => Srgn.LangC.parse g
  | "csharp" => Srgn.LangCs.parse g
  | "typescript" => Srgn.LangTs.parse g
  | "hcl" => Srgn.LangHcl.parse g
  | _ => #[]

-- In a Python replacement field, conversions and literal format specifiers are not
-- expressions. Nested replacement fields in a format specifier still are.
def expressions (l : String) (cs : Chars) (h : Span) : List Span := Id.run do
  if l != "python" && l != "csharp" then return [h]
  let mut p := h.start
  let mut depth := 0
  let mut es := []
  for _ in [h.start:h.stop] do
    if p ≥ h.stop then break
    let c := ch cs p
    if c == '\'' || c == '"' then p := skipSimpleQuote cs p h.stop
    else if ['[','(','{'].contains c then
      depth := depth+1
      p := p+1
    else if [']',')','}'].contains c then
      depth := depth-1
      p := p+1
    else if depth == 0 && ((c == ':' && (l != "csharp" || (ch cs (p-1) != ':' && ch cs (p+1) != ':'))) || (l == "python" && c == '!' && ch cs (p+1) != '=')) then
      if h.start < p then es := (⟨h.start,p⟩ : Span) :: es
      if l == "csharp" then return es.reverse
      for _ in [p:h.stop] do
        if p ≥ h.stop then break
        if ch cs p == '{' then
          let z := closeHole cs (p+1) h.stop 1
          if p+1 < z then es := ⟨p+1,z⟩ :: es
          p := z+1
        else p := p+1
      return es.reverse
    else p := p+1
  return [h]

def fastSpans (l key : String) (cs : Chars) : Nat → Nat → Nat → List Span
  | 0, _, _ => []
  | fuel+1, lo, hi => Id.run do
    let mut spans := []
    for t in lex l cs lo hi do
      if (key == "comments" && t.k == "comment") || (key == "doc-comments" && t.k == "doc") then
        spans := t.toSpan :: spans
      if key == "strings" && t.k == "str" then
        if l == "c" then spans := t.toSpan :: spans
        else if l == "csharp" then spans := csharpText t ++ spans
        else spans := t.parts ++ spans
      for h in t.holes do
        for e in expressions l cs h do spans := fastSpans l key cs fuel e.start e.stop ++ spans
    return spans

def collect (l : String) (cs : Chars) (lines : Array Nat) :
    Nat → Nat → Nat → Bool → Nodes
  | 0, _, _, _ => #[]
  | fuel+1, lo, hi, rootLevel => Id.run do
    let ts := lex l cs lo hi
    let g := grid cs ts lines
    let mut ns := lexical l g ++ structural l g rootLevel
    ns := Srgn.CRefine.refine l g ns
    ns := Srgn.GtRefine.refine l g ns
    for t in ts do
      for h in t.holes do
        for e in expressions l cs h do ns := ns ++ collect l cs lines fuel e.start e.stop false
    if rootLevel then ns := ns.push (node ⟨lo,hi⟩ (rootType l))
    return ns

-- The prepared Rust selectors predicate entire adjacent line-comment runs.
-- A true /// or //! syntax node includes its LF, unlike an ordinary // node.
def rustComments (key : String) (cs : Chars) : List Span := Id.run do
  let ts := lex "rust" cs 0 cs.size
  let mut i := 0
  let mut spans := []
  let docs := key == "doc-comments"
  for _ in [0:ts.size] do
    if i ≥ ts.size then break
    let t := ts[i]!
    if t.val.startsWith "//" then
      let mut j := i
      let mut keep := true
      for _ in [i:ts.size] do
        let v := ts[j]!.val
        if !v.startsWith "//" then break
        if docs then keep := keep && (v.startsWith "///" || v.startsWith "//!")
        else keep := keep && !v.startsWith "///"
        j := j+1
      if keep then
        for k in [i:j] do spans := ts[k]!.toSpan :: spans
      else if !docs && ts[j]?.any (fun b => b.val.startsWith "/*") then j := j+1
      i := j
    else
      if !docs && t.val.startsWith "/*" then spans := t.toSpan :: spans
      i := i+1
  return Srgn.LangQuery.union spans

def ranges (testName : String → String → Bool) (q : LangScope) (s : String) : Except String (List Span) := do
  let l := canonical q.lang.toLower
  let cs := s.toList.toArray
  if q.kind == "query" then
    let form ← Srgn.LangPattern.parseQuery l q.value.toList.toArray
    let ns := collect l cs (lineMap cs) (cs.size+1) 0 cs.size true
    return Srgn.LangQuery.execute testName cs ns form (q.value.length+2)
  let parts := q.value.splitOn "~"
  let key := parts.head?.getD ""
  let pat := String.intercalate "~" (parts.drop 1)
  let dynamicName := parts.length > 1
  if l == "rust" && ["comments","doc-comments"].contains key then return rustComments key cs
  let fast := (l != "rust" && ["comments","doc-comments"].contains key) || (key == "strings" && !["go","hcl"].contains l)
  if fast && !dynamicName then return Srgn.LangQuery.union (fastSpans l key cs (cs.size+1) 0 cs.size)
  let ns := collect l cs (lineMap cs) (cs.size+1) 0 cs.size true
  let spans := ns.toList.filterMap fun n =>
    if n.tags.contains key && (!dynamicName || testName pat n.label) then some n.toSpan else none
  return Srgn.LangQuery.union spans

end Srgn.Language
