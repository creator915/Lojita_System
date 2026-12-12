import Tags.Types
namespace Tags.More
open Tags.Types

def lastId (x : String) : String :=
  String.ofList (((trim x).toList.reverse.takeWhile isIdent).reverse)

def arglist (x : String) : String :=
  if x.contains "(" then "(" ++ left (right x "(") ")" ++ ")" else ""

def objcMethod (line : String) (n : Nat) : Tag := Id.run do
  let body := trim (right (left (left line ";") "{") ")")
  let k := if line.startsWith "+" then "c" else "m"
  let parts := body.splitOn ":"
  let ps := parts.drop 1
  let name := if ps.isEmpty then ident body else String.join (parts.dropLast.map (fun p => lastId p ++ ":"))
  let types := ps.map (fun p => trim (left (right p "(") ")"))
  return {tag name n k with signature := "(" ++ String.intercalate "," types ++ ")"}

def parse (s : Src) : List Tag := Id.run do
  let mut out : Array Tag := #[]
  let mut parent := ""
  let mut pk := ""
  let mut top := 0
  let mut level := 0
  let mut last := ""
  for raw in s.lines, i in [1:s.lines.size+1] do
    let l := trim raw
    let w := words l
    let x := w.headD ""
    let y := w[1]?.getD ""
    let name := ident y
    let key := x.toLower
    let attach := fun (t : Tag) => {t with scope := parent, scopeKind := pk, qual := some ""}
    let mut t : Tag := default
    match s.lang with
    | "ObjectiveC" =>
      if ["@interface","@implementation","@protocol"].contains x then
        pk := drop x 1
        parent := name
        let k := if x == "@interface" then "i" else if x == "@protocol" then "P" else "I"
        t := {tag name i k with inherits := ident (right l ":")}
        if l.contains "<" then t := {t with fields := [("protocols",left (right l "<") ">")]}
      else if x == "@end" then
        parent := ""
        pk := ""
      else if l.startsWith "@property" then t := attach (tag (lastId (left l ";")) i "p")
      else if (x.startsWith "+" || x.startsWith "-") && l.contains ")" then t := attach (objcMethod l i)
      else if x == "#define" then t := tag name i "M"
    | "MatLab" =>
      if key == "function" then t := tag (if l.contains "=" then ident (right l "=") else name) i "f"
      else if key == "classdef" then t := tag name i "c"
      else if l.contains "=" && ident l == trim (left l "=") then t := tag (ident l) i "v"
    | "Clojure" =>
      let nm := left y ")"
      if x == "(ns" then
        parent := nm
        pk := "namespace"
        t := tag nm i "n"
      else if x == "(defn" || x == "(defn-" then t := attach (tag nm i "f")
      else if x == "(defmacro" then t := attach (tag nm i "m")
    | "Elixir" =>
      if x == "defmodule" || x == "defprotocol" then
        parent := (y.splitOn ".").getLast?.getD y
        pk := if x == "defmodule" then "module" else "protocol"
        top := out.size
        t := tag parent i (if x == "defmodule" then "m" else "p")
      else if ["def","defp","defmacro","defmacrop","defdelegate","defguard"].contains x then
        t := attach (tag name i (if x.startsWith "defmacro" then "a" else if x == "defdelegate" then "d" else if x == "defguard" then "g" else "f"))
      if l.endsWith " do" then level := level+1
      if x == "end" then
        level := level-1
        if level == 0 then
          out := out.modify top (fun a => {a with endLine := i})
          parent := ""
          pk := ""
    | "Erlang" =>
      if x.startsWith "-module(" then
        parent := ident (right x "(")
        pk := "module"
        t := tag parent i "m"
      else if x.startsWith "-record(" || x.startsWith "-define(" then
        t := attach (tag (ident (right x "(")) i (if x.startsWith "-record" then "r" else "d"))
      else if l.contains "->" && l.contains "(" && ident l != "" && ident l != last then
        t := attach (tag (ident l) i "f")
        last := ident l
    | "GoMod" => if x == "module" then t := tag y i "m"
    | "PowerShell" =>
      if ["function","filter","class","enum"].contains key then
        let k := if key == "class" then "c" else if key == "filter" then "i" else if key == "enum" then "g" else "f"
        t := {tag (left (left y "(") "{") i k with signature := arglist (left l "{")}
      else if x.startsWith "$" && l.contains "=" then t := tag (ident (drop x 1)) i "v"
    | "Asm" =>
      if !["global","extern","section","bits","align","default"].contains key &&
         (x.contains ":" || (raw == l && !x.startsWith ".")) then t := tag (ident x) i "l"
      if key == "#define" then t := tag name i "d"
      if key == "%macro" || key == ".macro" then t := tag name i "m"
    | "Forth" =>
      if x == ":" then t := tag y i "w"
      else if key == "variable" then t := tag y i "v"
      else if y.toLower == "constant" then t := tag (w[2]?.getD "") i "c"
    | "Tcl" =>
      if key == "namespace" && y == "eval" then
        let nm := w[2]?.getD ""
        parent := if nm.startsWith "::" then nm else "::" ++ nm
        pk := "namespace"
        top := out.size
        t := {tag nm i "n" with qual := some parent}
      else if key == "proc" then
        let sig := "{" ++ left (right l "{") "}" ++ "}"
        let full := joinScope parent y "::"
        t := {attach (tag y i "p") with signature := sig, qual := some full, endLine := i}
      if parent != "" then
        level := level + (l.splitOn "{").length - (l.splitOn "}").length
        if level == 0 then
          out := out.modify top (fun a => {a with endLine := i})
          parent := ""
          pk := ""
    | "Julia" =>
      let h := if key == "function" then y else x
      if key == "struct" || key == "module" then
        t := attach (tag name i (if key == "struct" then "s" else "n"))
        parent := joinScope parent name
        pk := key
      else if key == "end" then
        parent := ""
        pk := ""
      else if key == "function" || (h.contains "(" && l.contains "=") then
        t := {attach (tag (ident h) i "f") with signature := arglist l}
      else if key == "const" then t := attach (tag name i "c")
      else if pk == "struct" && ident l != "" then
        t := {attach (tag (ident l) i "g") with signature := drop l (ident l).length}
    | "OCaml" =>
      if i == 1 then
        let stem := left ((s.path.splitOn "/").getLast?.getD "") "."
        out := out.push (tag stem.capitalize 1 "M")
      if x == "module" then
        t := tag name i "M"
        parent := name
        pk := "module"
      else if x == "let" then
        let defn := trim (left (drop l (if y == "rec" then 7 else 3)) "=")
        t := attach (tag (ident defn) i (if defn.contains " " then "f" else "v"))
      else if x == "type" then
        out := out.push (attach (tag name i "t"))
        for part in (right l "=").splitOn "|" do
          let ctor := ident part
          if ctor != "" && ctor.capitalize == ctor then
            out := out.push {tag ctor i "C" with scope := joinScope parent name "/", scopeKind := "type", qual := some ""}
      else if x == "end" then
        parent := ""
        pk := ""
    | "Verilog" | "SystemVerilog" =>
      if x == "module" || x == "interface" || x == "class" then
        parent := name
        pk := x
        out := out.push (tag name i (if x == "module" then "m" else if x == "interface" then "I" else "C"))
        for p in (left (right l "(") ")").splitOn "," do
          let nm := lastId p
          if nm != "" then out := out.push {tag nm i "p" with scope := name, scopeKind := x}
      else if x.startsWith "end" then
        parent := ""
        pk := ""
      else if ["wire","reg","logic","input","output","parameter"].contains x then
        let k := if x == "wire" then "n" else if x == "input" || x == "output" then "p" else if x == "parameter" then "c" else "r"
        for p in (left (left l ";") "=").splitOn "," do
          let nm := lastId p
          if nm != "" then out := out.push {tag nm i k with scope := parent, scopeKind := pk}
    | "VHDL" =>
      if key == "entity" || key == "architecture" then
        top := out.size
        pk := key
        parent := name
        if key == "architecture" then
          let ent := w[3]?.getD ""
          parent := joinScope ent name
          out := out.push {tag name i "a" with scope := ent, scopeKind := "entity", qual := some ""}
          t := {tag ent i "e" with role := "desigend", fields := [("architecture",name)]}
        else t := tag name i "e"
      else if key == "end" then out := out.modify top (fun a => {a with endLine := i})
      else if key == "signal" then t := attach (tag name i "s")
    | "Prolog" =>
      if l.startsWith ":- module" then
        parent := ident (right l "(")
        pk := "module"
        t := tag parent i "m"
      else if ident l != "" && l.contains "(" then
        let nm := ident l
        let arity := toString ((left (right l "(") ")").splitOn ",").length
        let pred := {attach (tag nm i "p") with endLine := i, fields := [("arity",arity)], qual := some (joinScope parent nm ":")}
        out := out.push pred
        let alt := nm ++ "/" ++ arity
        t := {pred with name := alt, extra := "arityAppended", qual := some (joinScope parent alt ":")}
    | _ => pure ()
    if t.name != "" then out := out.push t
  return out.toList

end Tags.More
