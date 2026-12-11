import Melody.Types
import Melody.Syntax
import Std.Data.HashMap.Basic
namespace Melody.Compiler

open Melody.Types Melody.Syntax

inductive QuantLead where
  | miss
  | fault (pos : Nat) (rules : List String)
  | hit (modify : Fragment → Fragment) (next : Nat)

structure Readers where
  atomic : Source → Nat → AtomScan
  quant : Source → Nat → QuantLead

structure ErrorAt where
  pos : Nat
  rules : List String

def ruleOrder : List String :=
  ["EOI", "amount", "literal", "raw", "not", "class_content", "range", "ascii_range_start",
   "ascii_range_end", "quantifier_range", "quantifier_quantity", "some", "any", "option", "over",
   "group_declaration", "assertion_declaration", "assertion_type", "variable_declaration",
   "variable_invocation", "block", "identifier", "symbol_identifier"]

def farther (a b : ErrorAt) : ErrorAt :=
  if a.pos < b.pos then b else if b.pos < a.pos then a else
    let rs := a.rules ++ b.rules
    ⟨a.pos, (ruleOrder.filter (rs.contains ·)) ++ (rs.filter (!ruleOrder.contains ·)).eraseDups⟩

def atomFailure (s : Source) (i : Nat) (a : AtomScan) : ErrorAt :=
  let c := peek s i
  match a with
  | .fault p rs => ⟨p, rs⟩
  | .incomplete =>
    if c == '"' || c == '\'' then ⟨i, []⟩
    else if c == '`' || c == '<' then ⟨i, ["literal", "not", "range"]⟩
    else if c.isDigit then ⟨i, ["literal", "not"]⟩
    else ⟨i, ["amount", "literal", "not"]⟩
  | _ => ⟨i, if c.isDigit then ["literal", "raw", "not"] else ["literal", "raw", "not", "range"]⟩

def varRule (i : Nat) (a : AtomScan) (h : Head) : List String :=
  match a with
  | .incomplete => []
  | .fault pos _ => if pos == i then [] else ["variable_invocation"]
  | _ =>
    match h with
    | .no true => []
    | _ => ["variable_invocation"]

inductive Step where
  | token (f : Fragment) (next : Nat)
  | nest (g : Group) (next : Nat)
  | quant (modify : Fragment → Fragment) (next : Nat)
  | err (e : ErrorAt)

abbrev Vars := Std.HashMap String String

def scan (r : Readers) (v : Vars) (s : Source) (i : Nat) (quantOK eoi : Bool) : Step := Id.run do
  let a := r.atomic s i
  if let .hit f next := a then return .token f next
  let h := head s i
  match h with
  | .openBlock g next => return .nest g next
  | .invoke name next =>
    match a with
    | .incomplete => pure ()
    | _ => match v[name]? with
      | none => return .token {error := some "usage of an uninitialized variable"} next
      | some rx => return .token {regex := rx, quantError := some "unexpected variable invocation in quantifier"} next
  | _ => pure ()
  let q := if quantOK then r.quant s i else .miss
  if let .hit applyQ next := q then return .quant applyQ next
  let ae := atomFailure s i a
  let hs := ["group_declaration", "assertion_declaration", "variable_declaration"] ++ varRule i a h
  let mut e := farther ae ⟨i, hs ++ (if eoi then ["EOI"] else [])⟩
  if let .fault p rs := h then e := farther e ⟨p, rs⟩
  if quantOK then
    match q with
    | .fault p rs => e := farther e ⟨p,rs⟩
    | _ =>
      let exact := (peek s i).isDigit && !(starts s (skip s (span s Char.isDigit i)) "to")
      e := farther e ⟨i, [if exact then "quantifier_range" else "quantifier_quantity"]⟩
  if e.pos == 0 then return .err ⟨0, ["root"]⟩
  return .err e

structure Frame where
  g : Group := .sequence
  after : Fragment → Fragment := id
  revParts : List String := []
  error : Option String := none

def Frame.add (fr : Frame) (f : Fragment) : Frame :=
  {fr with revParts := f.regex :: fr.revParts, error := fr.error <|> f.error}

def Frame.finish (fr : Frame) (vars : Vars) : Fragment × Vars := Id.run do
  let parts := fr.revParts.reverse
  let body := String.join parts
  let mut f : Fragment := {error := fr.error}
  let mut v := vars
  match fr.g with
  | .sequence => f := {f with regex := "(?:" ++ body ++ ")"}
  | .either => f := {f with regex := "(?:" ++ String.intercalate "|" parts ++ ")"}
  | .capture name =>
    let cap := if name.isEmpty then "(" else "(?<" ++ name ++ ">"
    f := {f with regex := cap ++ body ++ ")"}
  | .assertion ahead pos =>
    let pre := if ahead then (if pos then "(?=" else "(?!") else (if pos then "(?<=" else "(?<!")
    f := {f with regex := pre ++ body ++ ")", quantError := some "unexpected assertion in quantifier"}
  | .variable name =>
    f := {f with quantError := some "unexpected skipped node in quantifier"}
    v := v.insert name body
  return (fr.after f, v)

def compile (r : Readers) (input : String) : Except String String := Id.run do
  let s := source input
  let mut cur : Frame := {}
  let mut outer : List Frame := []
  let mut vars : Vars := {}
  let mut i := 0
  for _ in [0:s.size+2] do
    i := skip s i
    if i >= s.size && outer.isEmpty then
      if let some err := cur.error then return .error err
      return .ok (String.join cur.revParts.reverse)
    if peek s i == '}' && !outer.isEmpty && !cur.revParts.isEmpty then
      if let p :: ps := outer then
        let (f, v) := cur.finish vars
        vars := v
        outer := ps
        cur := p.add f
        i := i + 1
        continue
    let mut step := scan r vars s i true outer.isEmpty
    let mut modify : Fragment → Fragment := id
    if let .quant op next := step then
      modify := op
      step := scan r vars s next false false
    match step with
    | .token f next =>
      cur := cur.add (modify f)
      i := next
    | .nest g next =>
      outer := cur :: outer
      cur := { g := g, after := modify }
      i := next
    | .err e => return .error (diagnostic s e.pos e.rules)
    | .quant .. => break
  return .error (diagnostic s i ["root"])

end Melody.Compiler
