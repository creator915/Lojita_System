import Md.Types
import Md.Layout
import Md.TableDom
import Md.TableGrid
namespace Md.Table

open Md.Types

def trimSpace (s : String) : String :=
  let white := fun (c : Char) =>
    let n := c.toNat
    n == 32 || (9 <= n && n <= 13) || n == 133 || n == 160 || n == 5760 ||
    (8192 <= n && n <= 8202) || n == 8232 || n == 8233 || n == 8239 ||
    n == 8287 || n == 12288
  String.ofList ((s.toList.dropWhile white).reverse.dropWhile white).reverse

def childCtx (ctx : Ctx) (tag : String) : Ctx :=
  {ctx with parents := tag :: ctx.parents, prev := none, next := none}

def attrSpan (attrs : Attrs) (key : String) : Nat :=
  let s := attr attrs key
  let s := if s.startsWith "+" then (s.drop 1).toString else s
  match s.toNat? with
  | none => 1
  | some n => if n > 9223372036854775807 then 1 else max n 1

def escapeTextPipes (marker : String) (n : Node) : Node :=
  match n with
  | .txt s => .txt (s.replace "|" marker)
  | .el t a ns =>
    if ["pre","code","samp","kbd","tt","var","img","script","style","textarea"].contains t then n
    else .el t a (ns.map (escapeTextPipes marker))
  termination_by sizeOf n

/-- Use rendered output to choose a non-colliding marker. Only ordinary
    character data needs table escaping, not generated link destinations,
    image alternatives, title attributes or literal code. -/
def renderCellText (render : RenderKids) (ctx : Ctx) (ns : List Node) : String :=
  let normal := render ctx ns
  if !normal.contains '|' then trimSpace normal else
    let runs := normal.toList.foldl (fun (p : Nat × Nat) c =>
      let n := if c == '¦' then p.1+1 else 0
      (n, max n p.2)) (0,0)
    let marker := "|" ++ Md.TableGrid.repeated (runs.2 + 1) '¦'
    let marked := render ctx (ns.map (escapeTextPipes marker))
    trimSpace (marked.replace marker "\\|")

def openingFence (line : String) : String :=
  match line.toList with
  | [] => ""
  | c::cs =>
    if c != '`' && c != '~' then "" else
    let more := cs.takeWhile (fun x => x == c)
    if more.length < 2 then "" else String.ofList (c::more)

/-- Fenced code body newlines are literal content; only newlines generated
    by the Markdown renderer (including the two fence boundaries) become br. -/
def preserveLines (xs : List String) (fence acc : String) : String :=
  match xs with
  | [] => acc
  | [s] => acc ++ s
  | s::next::rest =>
    let after := if fence.isEmpty then openingFence s
                 else if s == fence then "" else fence
    let literal := !fence.isEmpty && !after.isEmpty && next != fence
    preserveLines (next::rest) after (acc ++ s ++ (if literal then "\n" else "<br />"))

def formatCell (ctx : Ctx) (render : RenderKids) (parents : List String) (n : Node) :
    Md.TableGrid.Cell :=
  let c := { ctx with rawCell := true, parents := n.tag :: parents, prev := none, next := none }
  let raw := renderCellText render c n.kids
  let value := if ctx.opt.newlines == "preserve" && raw.contains '\n' then
    preserveLines (raw.splitOn "\n") "" "" else raw
  ⟨value, attr n.attrs "align", attrSpan n.attrs "colspan", attrSpan n.attrs "rowspan"⟩

def wrap (s : String) : String := "\n\n" ++ s ++ "\n\n"

def dropStartBreaks : List Char → List Char
  | ' '::' '::'\n'::cs => dropStartBreaks cs
  | '\n'::cs => dropStartBreaks cs
  | cs => cs

def dropReversedBreaks : List Char → List Char
  | '\n'::' '::' '::cs => dropReversedBreaks cs
  | '\n'::cs => dropReversedBreaks cs
  | cs => cs

def trimBlockBreaks (s : String) : String :=
  String.ofList (dropReversedBreaks (dropStartBreaks s.toList).reverse).reverse

/-- Whitespace in the original HTML is collapsed before the new tr block
    boundaries take effect. Do not invent a space between adjacent td nodes;
    do keep a text-node's trailing space before its row break. -/
def joinChunks (chunks : List String) : String := Id.run do
  let mut parts := #[]
  let mut afterSpace := true
  for s in chunks do
    if !s.isEmpty then
      let raw := if afterSpace then s.trimAsciiStart.toString else s
      afterSpace := s.endsWith " " || s.endsWith "\n" || s.endsWith "\t"
      let chunk := trimBlockBreaks raw
      if !chunk.trimAscii.isEmpty then parts := parts.push chunk
  return (String.intercalate "\n\n" parts.toList).trimAscii.toString

def fallback (ctx : Ctx) (render : RenderKids) (ns : List Node) : String := Id.run do
  if !ctx.opt.table then return (render ctx ns).trimAscii.toString
  let contents := ns.flatMap (fun n => if Md.TableDom.isSection n.tag then
    n.kids.map (fun k => (childCtx ctx n.tag, k)) else [(ctx, n)])
  let mut chunks := #[]
  let mut run := #[]
  for (enclosing, n) in contents do
    if n.tag == "tr" then
      if !run.isEmpty then chunks := chunks.push (render ctx run.toList)
      run := #[]
      chunks := chunks.push (render (childCtx enclosing "tr") n.kids)
    else run := run.push n
  if !run.isEmpty then chunks := chunks.push (render ctx run.toList)
  return joinChunks chunks.toList

def renderTable (ctx : Md.Types.Ctx) (a : Attrs) (ns : List Node) (render : RenderKids) : String :=
  let (kids, outside) := Md.TableDom.repair ns
  let before := if outside.isEmpty then "" else render ctx outside
  let inside := childCtx ctx "table"
  let failTable := fun (_ : Unit) => Md.Layout.join [before, wrap (fallback inside render kids)]
  if !ctx.opt.table ||
      (!ctx.opt.presentation && attr a "role" == "presentation") ||
      ctx.parents.any Md.TableDom.inlineParent || kids.any (Md.TableDom.unsupported false false)
  then failTable ()
  else
    let physical := Md.TableDom.collectRows inside.parents kids
    let rows := physical.map (fun r => r.cells.map (formatCell ctx render r.parents))
    if ctx.opt.newlines != "preserve" && rows.any (fun r => r.any (fun c => c.value.contains '\n'))
    then failTable ()
    else
      let header := Md.TableDom.headerIndex physical
      let body := Md.TableGrid.format ctx.opt rows header
      let caption := match kids.find? (fun n => n.tag == "caption") with
        | some n => trimSpace (render (childCtx inside "caption") n.kids)
        | none => ""
      let content := if caption.isEmpty then body else if body.isEmpty then caption
                     else body ++ "\n\n" ++ caption
      Md.Layout.join [before, wrap content]

end Md.Table
