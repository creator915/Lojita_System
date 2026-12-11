import Srgn.Types
import Srgn.LangLex
namespace Srgn.LangModel

open Srgn.Types Srgn.LangLex

def lineMap (cs : Chars) : Array Nat := Id.run do
  let mut b := 0
  let mut bs := #[]
  for i in [0:cs.size] do
    bs := bs.push b
    if ch cs i == '\n' || (ch cs i == '\r' && ch cs (i+1) != '\n') then b := i+1
  return bs.push b

def opening (v : String) := ["(","[","{"].contains v
def closing (v : String) := [")","]","}"].contains v
def closeFor (v : String) := if v == "(" then ")" else if v == "[" then "]" else "}"

structure Grid where
  cs : Chars
  ts : Array Tok
  lines : Array Nat
  mates : Array Nat
  parents : Array Nat
  deriving Inhabited

def grid (cs : Chars) (ts : Array Tok) (lines : Array Nat) : Grid := Id.run do
  let n := ts.size
  let mut mates := Array.replicate n n
  let mut parents := #[]
  let mut stack : List Nat := []
  for i in [0:n] do
    let v := (ts[i]?.getD default).val
    if closing v then
      if let k :: ks := stack then
        if closeFor (ts[k]?.getD default).val == v then
          mates := mates.setIfInBounds i k
          mates := mates.setIfInBounds k i
          stack := ks
    parents := parents.push (stack.head?.getD n)
    if opening v then stack := i :: stack
  return ⟨cs,ts,lines,mates,parents⟩

def Grid.n (g : Grid) := g.ts.size
def Grid.t (g : Grid) (i : Nat) : Tok := g.ts[i]?.getD default
def Grid.v (g : Grid) (i : Nat) := (g.t i).val
def Grid.k (g : Grid) (i : Nat) := (g.t i).k
def Grid.pv (g : Grid) (i : Nat) := if i == 0 then "" else g.v (i-1)
def Grid.word (g : Grid) (i : Nat) := g.k i == "word"
def Grid.note (g : Grid) (i : Nat) := ["comment","doc"].contains (g.k i)
def Grid.bol (g : Grid) (c : Nat) := g.lines[c]?.getD 0
def Grid.row (g : Grid) (i : Nat) := g.bol (g.t i).start
def Grid.col (g : Grid) (i : Nat) := (g.t i).start - g.row i
def Grid.sameLine (g : Grid) (i j : Nat) :=
  g.bol ((g.t i).stop-1) == g.row j
def Grid.mate (g : Grid) (i : Nat) := g.mates[i]?.getD g.n
def Grid.par (g : Grid) (i : Nat) := g.parents[i]?.getD g.n

def Grid.after (g : Grid) (i : Nat) :=
  if opening (g.v i) && g.mate i < g.n then g.mate i + 1 else i+1
def Grid.before (g : Grid) (i : Nat) :=
  if closing (g.v i) && g.mate i < g.n then g.mate i else i

def Grid.sp (g : Grid) (i : Nat) := (g.t i).toSpan
def Grid.cover (g : Grid) (i j : Nat) : Span :=
  if i ≤ j && j < g.n then ⟨(g.t i).start,(g.t j).stop⟩ else default
def Grid.text (g : Grid) (s : Span) := substr g.cs s.start s.stop

def Grid.seek (g : Grid) (lo hi : Nat) (p : Nat → Bool) : Nat := Id.run do
  let mut i := lo
  for _ in [lo:hi] do
    if i ≥ hi then break
    if p i then return i
    i := g.after i
  return hi

def Grid.findVal (g : Grid) (lo hi : Nat) (vs : List String) :=
  g.seek lo hi fun i => vs.contains (g.v i)

def Grid.seekBack (g : Grid) (lo past : Nat) (p : Nat → Bool) : Option Nat := Id.run do
  let mut j := past
  for _ in [lo:past] do
    if j ≤ lo then break
    let i := g.before (j-1)
    if i < lo then break
    if p i then return some i
    j := i
  return none

def Grid.firstOnLine (g : Grid) (i : Nat) := i == 0 || !g.sameLine (i-1) i

def Grid.lineFirst (g : Grid) (i : Nat) : Nat := Id.run do
  let mut k := i
  for _ in [0:i] do
    if g.firstOnLine k then break
    k := k-1
  return k

-- End of a statement, passing over balanced groups; leaves an enclosing delimiter alone.
def Grid.stmtEnd (g : Grid) (i : Nat) (newline : Bool) : Nat := Id.run do
  let mut j := i
  let mut last := i
  for _ in [i:g.n] do
    if j ≥ g.n || closing (g.v j) then break
    if j > i && newline && (!g.sameLine last j || g.note j) then break
    if g.v j == ";" then return j
    last := min (g.n-1) (g.after j-1)
    j := last+1
  return last

def Grid.bodyClose (g : Grid) (i : Nat) : Nat :=
  let b := g.findVal i g.n ["{",";","}"]
  if g.v b == "{" && g.mate b < g.n then g.mate b else b

def Grid.nextCode (g : Grid) (i : Nat) : Nat := Id.run do
  for j in [i:g.n] do
    if !g.note j then return j
  return g.n

structure Node extends Span where
  typ : String
  tags : List String := []
  label : String := ""
  fields : List (String × Span) := []
  deriving Inhabited, Repr

abbrev Nodes := Array Node

def node (s : Span) (typ : String) (tags : List String := []) (label : String := "")
    (fields : List (String × Span) := []) : Node :=
  {toSpan := s, typ, tags, label, fields}

def containsSpan (outerS innerS : Span) := outerS.start ≤ innerS.start && innerS.stop ≤ outerS.stop

def isKey (l w : String) : Bool :=
  let ws : String := match l with
  | "python" => "False None True and as assert async await break class continue def del elif else except finally for from global if import in is lambda nonlocal not or pass raise return try while with yield"
  | "rust" => "as async await break const continue crate dyn else enum extern false fn for if impl in let loop match mod move mut pub ref return Self self static struct super trait true type unsafe use where while union macro_rules"
  | "go" => "break case chan const continue default defer else fallthrough for func go goto if import interface map package range return select struct switch type var"
  | "typescript" => "abstract any as async await boolean break case catch class const constructor continue debugger declare default delete do else enum export extends false finally for from function get if implements import in instanceof interface keyof let module namespace never new null number of override private protected public readonly return set static string super switch symbol this throw true try type typeof undefined unknown var void while with yield"
  | "csharp" => "abstract as base bool break byte case catch char checked class const continue decimal default delegate do double else enum event explicit extern false finally fixed float for foreach goto if implicit in int interface internal is lock long namespace new null object operator out override params private protected public readonly ref return sbyte sealed short sizeof stackalloc static string struct switch this throw true try typeof uint ulong unchecked unsafe ushort using virtual void volatile while async await get set init partial record"
  | "c" => "auto break case char const continue default do double else enum extern float for goto if inline int long register restrict return short signed sizeof static struct switch typedef union unsigned void volatile while _Atomic _Bool _Noreturn"
  | _ => "for in if true false null"
  (ws.splitOn " ").contains w

def wordType (l : String) (g : Grid) (i : Nat) : String := Id.run do
  let v := g.v i
  let prev := g.pv i
  if l == "go" && ["true","false","iota","nil"].contains v then return v
  if l == "go" && prev == "func" then return "identifier"
  if l == "c" && prev == "#" then return "preproc_directive"
  if l == "csharp" && ["int","bool","byte","char","decimal","double","float","long","object","sbyte","short","string","uint","ulong","ushort","void"].contains v then return "predefined_type"
  if l == "typescript" && ["any","bigint","boolean","never","number","object","string","symbol","unknown","void"].contains v then return "predefined_type"
  if l == "hcl" && ["true","false"].contains v then return "bool_lit"
  if l == "hcl" && v == "null" then return "null_lit"
  if l == "rust" && ["self","super","crate"].contains v then return v
  if l == "rust" && !isKey l v && ["fn","let","const","static","mod"].contains prev then return "identifier"
  if l == "go" && prev == "package" then return "package_identifier"
  if l == "c" && ["int","char","short","long","double","float","void","_Bool"].contains v then return "primitive_type"
  if l == "rust" && ["str","bool","char","usize","isize","u8","u16","u32","u64","u128","i8","i16","i32","i64","i128","f32","f64"].contains v then return "primitive_type"
  if isKey l v then
    if ["True","False","None","true","false","null"].contains v then return v.toLower
    if l == "typescript" && v == "constructor" then return "property_identifier"
    return "=" ++ v
  if l == "rust" && (["struct","enum","trait","union","type","impl","as",":","->","dyn"].contains prev ||
      ((v.toList.head?.getD 'a').isUpper && !(g.v (i+1) == "="))) then return "type_identifier"
  if l == "go" && prev == "type" then return "type_identifier"
  if l == "typescript" && ["class","interface","type","extends","implements"].contains prev then return "type_identifier"
  if l == "c" && ["struct","union","enum"].contains prev then return "type_identifier"
  if [".","->","?."].contains prev then
    if ["c","rust","go"].contains l then return "field_identifier"
    if l == "typescript" then return "property_identifier"
  return "identifier"

def stringType (l : String) (t : Tok) :=
  match l with
  | "rust" => if t.flavor == "raw" then "raw_string_literal" else "string_literal"
  | "go" => if t.flavor == "raw" then "raw_string_literal" else "interpreted_string_literal"
  | "typescript" => if t.flavor == "template" then "template_string" else "string"
  | "c" => if t.flavor == "include" then "system_lib_string" else "string_literal"
  | "csharp" => if t.flavor == "interp" then "interpolated_string_expression"
                else if t.flavor == "verbatim" then "verbatim_string_literal"
                else if t.flavor == "triple" then "raw_string_literal" else "string_literal"
  | "hcl" => if t.flavor == "heredoc" then "heredoc_template" else if t.holes.isEmpty then "string_lit" else "quoted_template"
  | _ => "string"

def holeSpan (l : String) (t : Tok) (h : Span) : Span :=
  ⟨h.start - (if ["typescript","hcl"].contains l then 2 else t.braces), min t.stop (h.stop+t.braces)⟩

def csharpText (t : Tok) : List Span := Id.run do
  let mut p := t.start
  let mut spans := []
  for h in t.holes do
    let hs := holeSpan "csharp" t h
    if p < hs.start then spans := (⟨p,hs.start⟩ : Span) :: spans
    p := hs.stop
  if p < t.stop then spans := ⟨p,t.stop⟩ :: spans
  return spans.reverse

def escapes (g : Grid) (l : String) (t : Tok) : List Span := Id.run do
  if ["include","heredoc","verbatim","raw"].contains t.flavor ||
      (l == "csharp" && (t.val.startsWith "$@" || t.val.startsWith "@$" || t.val.contains "\"\"\"")) ||
      (l == "python" && (substr g.cs t.start t.body.start).toLower.contains 'r') then return []
  let mut out := []
  for s in t.parts do
    let mut p := s.start
    for _ in [s.start:s.stop] do
      if p ≥ s.stop then break
      if ch g.cs p == '\\' then
        let d := ch g.cs (p+1)
        let len := if d == 'x' then 4 else if d == 'U' then 10 else if d == 'u' then
          (if ch g.cs (p+2) == '{' then scanTo g.cs (p+3) s.stop (· == '}') + 1 - p else 6) else 2
        let z := min s.stop (p+len)
        out := (⟨p,z⟩ : Span) :: out
        p := z
      else p := p+1
  return out.reverse

def lexical (l : String) (g : Grid) : Nodes := Id.run do
  let mut ns := #[]
  for i in [0:g.n] do
    let t := g.t i
    let s := t.toSpan
    if g.note i then
      let ty := if l == "rust" then (if t.val.startsWith "//" then "line_comment" else "block_comment") else "comment"
      ns := ns.push (node s ty [if t.k == "doc" then "doc-comments" else "comments"])
    else if t.k == "word" then
      let ty := wordType l g i
      let tags := if ty == "identifier" then (if l == "python" then ["identifiers"] else ["identifier"])
        else if ty == "type_identifier" then ["type-identifier"] else if l == "rust" && t.val == "unsafe" then ["unsafe"] else []
      ns := ns.push (node s ty tags t.val)
    else if t.k == "str" then
      let full := l == "c" || l == "csharp"
      ns := ns.push (node s (stringType l t) (if full && (t.holes.isEmpty || l == "c") then ["strings"] else []))
      let ty := if l == "typescript" then "string_fragment" else if l == "hcl" then "template_literal"
                else if l == "go" then (if t.flavor == "raw" then "raw_string_literal_content" else "interpreted_string_literal_content")
                else "string_content"
      let es := escapes g l t
      let fragTags := if ["python","rust","typescript"].contains l then ["strings"] else []
      for b in t.parts do
        if es.isEmpty || l == "python" || l == "hcl" then ns := ns.push (node b ty fragTags)
        else
          if !fragTags.isEmpty then ns := ns.push (node b "" fragTags)
          let mut p := b.start
          for e in es do
            if containsSpan b e then
              if p < e.start then ns := ns.push (node ⟨p,e.start⟩ ty)
              p := e.stop
          if p < b.stop then ns := ns.push (node ⟨p,b.stop⟩ ty)
        if l == "csharp" && t.flavor == "interp" then ns := ns.push (node b "interpolated_string_text")
      if l == "python" then
        ns := ns.push (node ⟨s.start,t.body.start⟩ "string_start")
        ns := ns.push (node ⟨t.body.stop,s.stop⟩ "string_end")
      for e in es do ns := ns.push (node e "escape_sequence")
      if l == "csharp" && !t.holes.isEmpty then
        for b in csharpText t do ns := ns.push (node b "" ["strings"])
      for h in t.holes do
        let hsp := holeSpan l t h
        let ty := if l == "typescript" then "template_substitution" else if l == "hcl" then "template_interpolation" else "interpolation"
        ns := ns.push (node hsp ty)
    else if t.k == "num" then
      let ty := if l == "typescript" then "number" else if l == "hcl" then "numeric_lit"
                else if l == "go" then "int_literal" else if l == "python" then (if t.val.contains '.' then "float" else "integer")
                else if l == "c" then "number_literal" else "integer_literal"
      ns := ns.push (node s ty)
    else if t.k == "char" then ns := ns.push (node s (if l == "go" then "rune_literal" else if l == "csharp" then "character_literal" else "char_literal"))
    else if t.k == "regex" then ns := ns.push (node s "regex")
    else ns := ns.push (node s ("=" ++ t.val))
  return ns

def addCall (g : Grid) (i fname op : Nat) (ty aty : String) (tags : List String := []) : Nodes :=
  let e := g.mate op
  if e ≥ g.n then #[] else
  #[node (g.cover i e) ty tags (g.v fname) [("function",g.cover i fname),("arguments",g.cover op e),("name",g.sp fname)],
    node (g.cover op e) aty]

end Srgn.LangModel
