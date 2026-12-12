import Quill.Types
import Quill.Wire
import Quill.Cli
import Quill.Text
namespace Quill.Notebook
open Quill.Types Quill.Cli

def source (v : J) := v.s ++ String.join (v.list.map J.s)

def fields (j : J) :=
  let md := (j.get "metadata").fields.map fun (k,x) => (k,Wire.encode x)
  let n := (j.get "execution_count").s
  if n.isEmpty then md else ("execution_count",n)::md

def output (o : Opt) (x : J) : J :=
  let typ := (x.get "output_type").s
  let cls := if typ == "stream" then ["output",typ,(x.get "name").s] else ["output",typ]
  let v := if typ == "stream" then source (x.get "text")
           else if typ == "error" then source (x.get "traceback")
           else source ((x.get "data").get "text/plain")
  let content := if o.get "ipynb-output" == "none" then [] else [node "CodeBlock" [noAttr,.str v]]
  node "Div" [attr "" cls (fields x),.arr content]

def metadata : Nat → J → J
  | 0,_ => .null
  | d+1,j =>
    match j with
    | .obj xs => tag "MetaMap" (.obj ((xs.mergeSort (fun a b => a.1 <= b.1)).map fun (k,v) => (k,metadata d v)))
    | .arr xs => node "MetaList" (xs.map (metadata d))
    | .bool b => tag "MetaBool" (.bool b)
    | _ => tag "MetaString" (.str j.s)

def read (md : String → Doc) (o : Opt) (s : String) : Check Doc := do
  let j ← (Wire.json (rtrim s ++ "\n\n")).mapError fun e => fail 93 ("ipynb decoding error: " ++ e)
  let .arr cells := j.get "cells" | throw (fail 93 "ipynb decoding error: Error in $: key \"worksheets\" not found")
  let m := j.get "metadata"
  let lang := ((m.get "kernelspec").get "language").s
  let a := attr "" [if lang.isEmpty then "python" else lang]
  let blocks := cells.map fun c =>
    let t := (c.get "cell_type").s
    let txt := source (c.get "source")
    let bs := if t == "markdown" then (md txt).blocks
      else if t == "raw" then [node "RawBlock" [.str "ipynb",.str txt]]
      else [node "CodeBlock" [a,.str txt]] ++ (c.get "outputs").list.map (output o)
    node "Div" [attr (c.get "id").s ["cell",t] (fields c),.arr bs]
  let extra := m.fields ++ [("nbformat",j.get "nbformat"),("nbformat_minor",j.get "nbformat_minor")]
  return {metadata := [("jupyter",metadata 64 (.obj extra))],blocks}

def lineArray (s : String) : J :=
  let lines := s.splitOn "\n"
  .arr (lines.dropLast.map (fun x => J.str (x ++ "\n")) ++ (if s.endsWith "\n" then [] else [.str (lines.getLast?.getD "")]))

def pretty : Nat → Nat → J → String
  | 0,_,x => Wire.encode x
  | d+1,n,x =>
    let go := pretty d (n+1)
    let group := fun l r xs =>
      let gap := "\n" ++ rep (n+1)
      if List.isEmpty xs then l ++ r else l ++ gap ++ String.intercalate ("," ++ gap) xs ++ "\n" ++ rep n ++ r
    match x with
    | .obj fields => group "{" "}" (fields.map fun (k,v) => Wire.quote k ++ ": " ++ go v)
    | .arr xs => group "[" "]" (xs.map go)
    | _ => Wire.encode x

def write (o : Opt) (doc : Doc) : String := Id.run do
  let opt := {o with writer := "gfm",standalone := false,wrap := "none",writerExt := ["raw_html","tex_math_dollars","pipe_tables"]}
  let mut cells := []
  let mut md := []
  for b in doc.blocks ++ [tag "End"] do
    if b.t == "End" || (b.t == "Div" && (b.arg 0).classes.contains "cell") then
      if !md.isEmpty then cells := (noAttr,md.reverse)::cells
      md := []
      if b.t == "Div" then cells := (b.arg 0,(b.arg 1).list)::cells
    else md := b::md
  let xs := cells.reverse.zipIdx.map fun ((a,bs),i) =>
    let first := bs.headD J.null
    let code := a.classes.contains "code" && first.t == "CodeBlock"
    let kind := if code then "code" else "markdown"
    let src := if code then (first.arg 1).s else Text.write opt {blocks := bs}
    let id' := if a.ident.isEmpty then "cell-" ++ toString i else a.ident
    J.obj ([("cell_type",.str kind)] ++
      (if code then [("execution_count",.null),("metadata",.obj []),("outputs",.arr [])] else [("metadata",.obj [])]) ++
      [("source",lineArray src),("id",.str id')])
  return pretty 64 0 (.obj [("cells",.arr xs),("nbformat",.num 4),("nbformat_minor",.num 5),("metadata",.obj [])])

end Quill.Notebook
