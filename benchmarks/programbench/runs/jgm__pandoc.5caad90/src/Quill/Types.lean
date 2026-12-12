import Std.Data
namespace Quill.Types

/-- A lossless representation of the Pandoc AST, following its tagged JSON algebra.
    Object field order is retained so that we can emit the wire format directly. -/
inductive J where
  | str (s : String)
  | num (n : Nat)
  | bool (b : Bool)
  | null
  | arr (items : List J)
  | obj (fields : List (String × J))
  | decimal (s : String)
  deriving Inhabited

abbrev Meta := List (String × J)
def J.fields : J → Meta | .obj xs => xs | _ => []
def J.list : J → List J | .arr xs => xs | _ => []
def J.s : J → String
  | .str s | .decimal s => s
  | .num n => toString n
  | .bool b => toString b
  | _ => ""
def J.n : J → Nat | .num n => n | _ => 0
def J.get (j : J) (k : String) : J := (j.fields.lookup k).getD .null
def J.idx (j : J) (i : Nat) : J := j.list[i]?.getD .null
def J.t (j : J) : String := (j.get "t").s
def J.c (j : J) : J := j.get "c"
def J.arg (j : J) (i : Nat) : J := j.c.idx i

def tag (t : String) (c : J := .null) : J :=
  .obj (match c with | .null => [("t", .str t)] | _ => [("t", .str t), ("c", c)])
def node (t : String) (xs : List J) : J := tag t (.arr xs)
def str (s : String) : J := tag "Str" (.str s)
abbrev KV := List (String × String)
def attr (ident : String := "") (classes : List String := []) (pairs : KV := []) : J :=
  .arr [.str ident, .arr (classes.map J.str), .arr (pairs.map fun (k,v) => .arr [.str k,.str v])]
def noAttr := attr "" [] []
def J.ident (a : J) : String := (a.idx 0).s
def J.classes (a : J) : List String := (a.idx 1).list.map J.s
def J.kvs (a : J) : KV := (a.idx 2).list.map fun x => ((x.idx 0).s, (x.idx 1).s)
def J.withId (a : J) (id' : String) := attr id' a.classes a.kvs

structure Doc where
  metadata : Meta := []
  blocks : List J := []
  warnings : List String := []
  deriving Inhabited
def Doc.get (d : Doc) (k : String) : J := (d.metadata.lookup k).getD .null

structure Opt where
  reader : String := "markdown"
  writer : String := "html"
  readerExt : List String := []
  writerExt : List String := []
  opts : KV := []
  files : List String := []
  standalone : Bool := false
  columns : Nat := 72
  wrap : String := "auto"
  deriving Inhabited

-- opts is in command line order; names are full long options without "--".
def Opt.vals (o : Opt) (k : String) : List String :=
  o.opts.filterMap fun (key,v) => if key == k then some v else none
def Opt.get (o : Opt) (k : String) (d : String := "") : String := (o.opts.reverse.lookup k).getD d
def Opt.has (o : Opt) (k : String) : Bool := o.opts.any (·.1 == k)
def Opt.flag (o : Opt) (k : String) : Bool := o.get k == "true"
def Opt.ext (o : Opt) (k : String) : Bool := o.readerExt.contains k
def Opt.wext (o : Opt) (k : String) : Bool := o.writerExt.contains k

def trim (s : String) := s.trimAscii.toString
def ltrim (s : String) := s.trimAsciiStart.toString
def rtrim (s : String) := s.trimAsciiEnd.toString
def drop (n : Nat) (s : String) := (s.drop n).toString
def take (n : Nat) (s : String) := (s.take n).toString
def rep (n : Nat) (c : Char := ' ') := String.ofList (List.replicate n c)
def words (s : String) := (s.splitToList Char.isWhitespace).filter (· != "")
def splitOnce (sep s : String) : String × String :=
  match s.splitOn sep with
  | [] => ("","")
  | a :: rest => (a, String.intercalate sep rest)
def escapeHtml (s : String) : String :=
  (((s.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;").replace "\"" "&quot;"

def stringifyAux : Nat → J → String
  | 0, _ => ""
  | k+1, j =>
    let go := stringifyAux k
    match j with
    | .arr xs => String.join (xs.map go)
    | .obj _ =>
      match j.t with
      | "Space" | "SoftBreak" | "LineBreak" => " "
      | "Code" | "CodeBlock" | "Math" => (j.arg 1).s
      | "Note" | "RawInline" | "RawBlock" => ""
      | "Span" | "Div" | "Link" | "Image" | "Cite" => go (j.arg 1)
      | "Header" => go (j.arg 2)
      | "Quoted" =>
        let q := if (j.arg 0).t == "DoubleQuote" then ("“","”") else ("‘","’")
        q.1 ++ go (j.arg 1) ++ q.2
      | _ => go j.c
    | _ => j.s
def stringify := stringifyAux 256
def lowerLetter (c : Char) : Char :=
  let n := c.toNat
  if (192 <= n && n <= 222 && n != 215) || (913 <= n && n <= 939) || (1040 <= n && n <= 1071)
  then Char.ofNat (n+32)
  else if n == 1025 then Char.ofNat 1105 else c.toLower

def asciiLetter (c : Char) : Char :=
  let groups := [('a',"ÀÁÂÃÄÅàáâãäåĀāĂăĄą"),('c',"ÇçĆćĈĉĊċČč"),('d',"Ďď"),
    ('e',"ÈÉÊËèéêëĒēĔĕĖėĘęĚě"),('g',"ĜĝĞğĠġĢģ"),('h',"Ĥĥ"),('i',"ÌÍÎÏìíîïĨĩĪīĬĭĮįİ"),
    ('j',"Ĵĵ"),('k',"Ķķ"),('l',"ĹĺĻļĽľ"),('n',"ÑñŃńŅņŇň"),('o',"ÒÓÔÕÖòóôõöŌōŎŏŐő"),
    ('r',"ŔŕŖŗŘř"),('s',"ŚśŜŝŞşŠš"),('t',"ŢţŤť"),('u',"ÙÚÛÜùúûüŨũŪūŬŭŮůŰűŲų"),
    ('w',"Ŵŵ"),('y',"ÝýÿŶŷŸ"),('z',"ŹźŻżŽž")]
  ((groups.find? fun x => x.2.contains c).map Prod.fst).getD c

def slug (o : Opt) (s : String) : String := Id.run do
  let gfm := o.ext "gfm_auto_identifiers"
  let mut ident := ""
  for c in s.toList do
    let c := if c.toNat >= 128 && o.ext "ascii_identifiers" then asciiLetter c else c
    let wide := c.toNat ≥ 128 && !(o.ext "ascii_identifiers") &&
      !(c.toNat >= 0x2000 && c.toNat <= 0x206f)
    if c.isAlpha || wide then ident := ident.push (lowerLetter c)
    else if gfm || !ident.isEmpty then
      if c.isWhitespace then ident := ident.push '-'
      else if c.isDigit || c == '-' || c == '_' || (!gfm && c == '.') then ident := ident.push c
  return if ident == "" && !gfm then "section" else ident

-- Interface between the Markdown block and inline grammars.
structure Refs where
  links : List (String × (String × String × J)) := []
  notes : List (String × List J) := []
  deriving Inhabited
abbrev InlineParser := Opt → Refs → String → List J

end Quill.Types
