import Reviser.Types
import Reviser.Lex
import Reviser.Groups
namespace Reviser.Rewrite
open Reviser.Types Reviser.Lex Reviser.Groups

structure Decl where
  start : Nat
  stop : Nat
  tailPos : Nat
  block : Bool
  imports : List ImportSpec
  deriving Inhabited, Repr

def cgo (d : Decl) : Bool :=
  match d.imports with
  | [i] => i.path == "C"
  | _ => false

def trimPath (s : String) : String :=
  if s.startsWith "\"" then ((s.drop 1).dropEnd 1).toString else s

/-- Go attaches an end-of-line comment after an explicit or inserted
    semicolon. A block comment followed by more code is not a line note. -/
def trailing (ts : Array Token) (i : Nat) (line : Nat) : String := Id.run do
  let mut notes := []
  let mut ln := line
  for j in [i+1:ts.size] do
    let t := ts[j]?.getD default
    if t.line != ln then break
    if t.val == ";" then
      notes := []
      continue
    if !t.comment then return ""
    notes := t.val.replace "\r" "" :: notes
    ln := ln + (t.val.splitOn "\n").length - 1
  return String.intercalate " " notes.reverse

/-- Read the import region of a validated source file, retaining the spelling
    and extent of each declaration and the trailing comment on each spec. -/
def declarations (ts : Array Token) : List Decl := Id.run do
  let mut ds : List Decl := []
  let mut active := false
  let mut start := 0
  let mut block := false
  let mut name := ""
  let mut specs : List ImportSpec := []
  for i in [:ts.size] do
    let t := ts[i]?.getD default
    if t.comment then continue
    let v := t.val
    if !active then
      if ["var","type","func","const"].contains v then break
      if v == "import" then
        active := true
        start := t.start
        block := false
        name := ""
        specs := []
      continue
    if v == "(" then
      block := true
      continue
    if v == ";" then continue
    let next := ts[i+1]?.getD default
    let inlineNote := next.comment && next.line == t.line
    if v.startsWith "\"" || v.startsWith "`" then
      let after := trailing ts i t.line
      specs := {path := trimPath v, name, after, raw := v.startsWith "`"} :: specs
      name := ""
      if block then continue
    else if v != ")" then
      name := v
      continue
    ds := ⟨start,t.stop,if inlineNote then next.stop else t.stop,block,specs.reverse⟩ :: ds
    active := false
  return ds.reverse

abbrev Names := List (String × String)

def adjust (cfg : Config) (ts : Array Token) (pkgs : Names) (xs : List ImportSpec) : List ImportSpec := Id.run do
  let check := cfg.rmUnused && !xs.any (fun i => i.name == "_" || i.name == ".")
  let used := if check then selectors ts else []
  let mut result : List ImportSpec := []
  for i in xs.reverse do
    let base := (i.path.splitOn "/").getLast?.getD ""
    let found := pkgs.lookup i.path
    if check && found.isNone then continue
    let actual := found.getD base
    if check && !used.contains actual && (i.name.isEmpty || !used.contains i.name) then
      continue
    let name := if cfg.setAlias && i.name.isEmpty && actual != base then actual else i.name
    if !result.any (fun old => old.path == i.path && old.name == name) then
      result := {i with name} :: result
  return result

def renderSpec (i : ImportSpec) : String :=
  let path := if i.raw then i.path else "\"" ++ i.path ++ "\""
  (if i.name.isEmpty then "" else i.name ++ " ") ++ path ++
  (if i.after.isEmpty then "" else " " ++ i.after)

def render (cfg : Config) (block : Bool) (xs : List ImportSpec) : String :=
  let lines := (groups cfg xs).map (fun g => String.intercalate "\n" (g.map renderSpec))
  match lines with
  | [] => "import ()"
  | [s] => if !block && xs.length == 1 then "import " ++ s else "import (\n" ++ s ++ "\n)"
  | ls => "import (\n" ++ String.intercalate "\n\n" ls ++ "\n)"

def extract (s : String) (a b : Nat) : String := ((s.drop a).take (b-a)).toString

/-- Keep the first declaration's parenthesisation. Standalone cgo declarations
    do not participate in merging and keep their preambles. -/
def replaceImports (cfg : Config) (s : String) (ts : Array Token) (pkgs : Names)
    (ds : List Decl) : String := Id.run do
  let regular := ds.filter (fun d => !cgo d)
  let some first := regular.head? | return s
  let revised := adjust cfg ts pkgs (regular.flatMap Decl.imports)
  let body := if revised.isEmpty && ds.length == regular.length then ""
    else render cfg first.block revised
  let mut out := (s.take first.start).toString ++ body
  let mut pos := first.stop
  for d in ds do
    if d.start <= first.start then continue
    if cgo d then
      out := out ++ extract s pos d.tailPos
    else
      let mid := extract s pos d.start
      if (mid.trimAscii.toString).startsWith "//" && !out.endsWith "\n" then out := out ++ "\n"
    pos := d.tailPos
  if ds.length == 1 && !first.block && !body.isEmpty && first.tailPos > first.stop then
    let note := (extract s first.stop first.tailPos).trimAsciiStart.toString
    if first.tailPos == first.stop + note.length then
      return out ++ "\n" ++ (s.drop first.tailPos).toString
    if note.startsWith "//" then
      return out ++ "\t" ++ note ++ (s.drop first.tailPos).toString
  if body.isEmpty && ((s.drop pos).trimAsciiStart).startsWith ";" then
    return out ++ (((s.drop pos).trimAsciiStart).drop 1).toString
  return out ++ (s.drop pos).toString

end Reviser.Rewrite
