import Css.Types
import Css.Syntax
import Css.Model
import Css.Scope
namespace Css.Print
open Css.Types Css.Syntax Css.Model

def digits := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray

def vlqNat (n : Nat) : String := Id.run do
  let mut out := ""
  let mut n := n
  for _ in [:n.log2 / 5 + 1] do
    out := out.push <| digits[n%32 + (if n >= 32 then 32 else 0)]?.getD 'A'
    n := n/32
  return out

def delta (x y : Nat) := vlqNat (if x < y then 2*(y-x)+1 else 2*(x-y))

structure MapState where
  line : Nat := 0
  col : Nat := 0
  fileIdx : Nat := 0
  srcLine : Nat := 0
  srcCol : Nat := 0
  segments : List String := []
  deriving Inhabited

structure Render where
  chunks : List String := []
  line : Nat := 0
  col : Nat := 0
  marks : MapState := {}
  exports : Scope.Exports := []
  deriving Inhabited

abbrev Emit := StateM Render
def write (str : String) : Emit Unit :=
  modify fun r =>
    let (ln, col) := str.toList.foldl (fun (l,c) ch =>
      if ch == '\n' then (l+1,0) else (l,c + (if ch.toNat > 65535 then 2 else 1))) (r.line,r.col)
    {r with chunks := str :: r.chunks, line := ln, col}

def mark (ctx : Context) (loc : Site) : Emit Unit := do
  if !ctx.opts.sourcemap then return
  let r ← get
  let m := r.marks
  let idx := ctx.sources.findIdx (·.path == loc.file)
  let delim := if r.line != m.line then String.ofList (List.replicate (r.line-m.line) ';')
    else if m.segments.isEmpty then "" else ","
  let seg := delim ++ delta r.col (if r.line == m.line then m.col else 0) ++ delta idx m.fileIdx ++
    delta loc.line m.srcLine ++ delta (loc.col-1) m.srcCol
  set {r with marks := ⟨r.line,r.col,idx,loc.line,loc.col-1,seg :: m.segments⟩}

def indent (n : Nat) := String.ofList (List.replicate (n*2) ' ')

def withScope {α : Type} (f : StateM Scope.Exports α) : Emit α := do
  let r ← get
  let (v,xs) := f.run r.exports
  set {r with exports := xs}
  return v

def short (i : Info) :=
  i.kind == .statement && ["@namespace","@import","@layer"].contains (atName i.header)

def gridLines (o : Options) (p v : String) (depth : Nat) : String := Id.run do
  if !(p == "grid-template-areas" || p == "grid-template" || p == "grid") || !v.startsWith "\"" then return v
  let space := "\n" ++ indent depth ++ String.ofList (List.replicate (p.length+2) ' ')
  let mut out := ""
  let mut inside := false
  let mut afterQuote := false
  for c in v.toList do
    if c == '"' then
      if !inside && !out.isEmpty then
        out := out.trimAsciiEnd.toString ++ if o.mini then "" else space
      if inside then out := out.trimAsciiEnd.toString
      out := out.push c
      inside := !inside
      afterQuote := !inside
    else if c == '/' && !inside then
      out := out.trimAsciiEnd.toString ++ (if o.mini then "" else space) ++ "/"
      afterQuote := false
    else if c.isWhitespace && inside && (out.endsWith " " || out.endsWith "\"" || (o.mini && out.endsWith ".")) then continue
    else if c.isWhitespace && afterQuote && o.mini then continue
    else
      if inside && c == '.' && o.mini && !out.endsWith "." then out := out.trimAsciiEnd.toString
      out := out.push c
      afterQuote := false
  return out

def decls (ctx : Context) (i : Info) (depth : Nat) (more : Bool) : Emit Unit := do
  let o := ctx.opts
  let mut first := true
  let mut left := i.ds.length
  for (p,v) in i.ds do
    if !first && !o.mini then write ("\n" ++ indent depth)
    first := false
    left := left-1
    let (p,v) ← if o.modules then withScope (Scope.decl (Scope.names ctx i.loc.file) p v) else pure (p,v)
    write (p ++ ":" ++ sp o ++ gridLines o p v depth)
    if !o.mini || more || left > 0 || !i.compositions.isEmpty then write ";"

def rules (ctx : Context) (fuel depth : Nat) (items : List Rule) : Emit Unit := do
  match fuel with
  | 0 => return
  | fuel+1 =>
    let o := ctx.opts
    let mut prev := none
    let mut left := items.length
    for r in items do
      let i := info r
      let sub := kids r
      if !o.mini then
        if let some p := prev then write (if short p && short i then "\n" else "\n\n")
        write (indent depth)
      prev := some i
      left := left-1
      if i.kind == .props then
        decls ctx i depth (left > 0)
        continue
      if i.kind == .literal then
        write i.header
        continue
      if i.kind != .step then mark ctx i.loc
      if i.kind == .style then
        let sels ← if o.modules then withScope (i.sels.mapM (Scope.selector (Scope.names ctx i.loc.file))) else pure i.sels
        write (String.intercalate (comma o) sels)
        if o.modules then
          for child in sub do
            for (raw,_) in (info child).compositions do
              withScope (Scope.compose ctx i.loc.file (Scope.names ctx i.loc.file) i.sels raw)
      else
        let header ← if o.modules then withScope (Scope.atHeader (Scope.names ctx i.loc.file) i.header) else pure i.header
        write header
      if i.kind == .statement then
        write ";"
      else
        write (sp o ++ "{")
        if !o.mini && !sub.isEmpty then write "\n"
        rules ctx fuel (depth+1) sub
        if !o.mini then write ("\n" ++ indent depth)
        write "}"

def arrayJson (xs : List String) := "[" ++ String.intercalate "," (xs.map json) ++ "]"

def sourceMap (ctx : Context) (m : MapState) : String :=
  let sources := ctx.sources.map fun s =>
    let path := s.origin.replace "/./" "/"
    if path.startsWith "./" then (path.drop 2).toString else path
  "{\"version\":3,\"mappings\":" ++ json (String.join m.segments.reverse) ++ ",\"sources\":" ++
    arrayJson sources ++ ",\"sourcesContent\":" ++ arrayJson (ctx.sources.map (·.content)) ++ ",\"names\":[]}"

structure Product where
  code : String
  exports : String
  mappings : String
  warnings : String
  deriving Inhabited

def printSheet (ctx : Context) (rs : List Rule) (warnings : String) : Product :=
  let act : Emit Unit := do
    for s in ctx.sources do
      for comment in s.licenses do write (comment ++ "\n")
    rules ctx 512 0 rs
    if !ctx.opts.mini then write "\n"
  let r := (act.run {}).2
  let o := ctx.opts
  {code := String.join r.chunks.reverse
   exports := if o.modules then Scope.exportsJson r.exports (o.out != "" || o.dir != "") else ""
   mappings := if o.sourcemap then sourceMap ctx r.marks else ""
   warnings}

end Css.Print
