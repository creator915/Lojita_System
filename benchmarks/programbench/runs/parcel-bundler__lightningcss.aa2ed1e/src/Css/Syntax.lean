import Css.Types
namespace Css.Syntax
open Css.Types

structure Site where
  file : String
  line : Nat := 0
  col : Nat := 1
  pos : Nat := 0
  deriving Inhabited, Repr

def advance (l : Site) (c : Char) : Site :=
  if c == '\n' || c == '\x0c' then { l with line := l.line+1, col := 1, pos := l.pos+1 }
  else { l with col := l.col + (if c.toNat > 65535 then 2 else 1), pos := l.pos+1 }

def shifted (l : Site) (s : String) := s.toList.foldl advance l

def location (s : Site) : String :=
  "Some(ErrorLocation { filename: " ++ json s.file ++ ", line: " ++ toString s.line ++ ", column: " ++ toString s.col ++ " })"

def failAt (point kind : String) (loc : Option Site) : Response :=
  unwrapMsg point ("Error { kind: " ++ kind ++ ", loc: " ++ ((loc.map location).getD "None") ++ " }")

def ident (c : Char) : Bool := c.isAlphanum || c == '-' || c == '_' || c.toNat >= 128
def nameOf (s : String) := String.ofList (s.toList.takeWhile ident)
def atName (s : String) :=
  if s.startsWith "@" then "@" ++ (nameOf (s.drop 1).toString).toLower else ""
def afterName (s : String) := trim (s.drop (atName s).length).toString

structure Head where
  text : String
  loc : Site
  stop : Site
  semi : Bool := false
  deriving Inhabited, Repr

inductive Raw where
  | leaf (h : Head)
  | block (h : Head) (items : List Raw) (close : Site)
  deriving Inhabited

def top : Raw → Head
  | .leaf h | .block h _ _ => h

structure Frame where
  h : Head
  prev : List Raw
  deriving Inhabited

structure Scan where
  here : Site
  start : Option Site := none
  buf : List Char := []
  items : List Raw := []
  frames : List Frame := []
  curly : Nat := 0
  depth : Nat := 0
  str : Option Char := none
  esc : Bool := false
  leading : Bool := true
  licenses : List String := []
  deriving Inhabited

def headOf (s : Scan) (semi := false) : Head :=
  ⟨trim (String.ofList s.buf.reverse), s.start.getD s.here, s.here, semi⟩

def finish (s : Scan) (semi : Bool) : Scan :=
  if s.buf.isEmpty && !(semi && s.frames.isEmpty) then s
  else { s with buf := [], start := none, items := .leaf (headOf s semi) :: s.items }

def closeFrame (s : Scan) : Scan :=
  match s.frames with
  | [] => s
  | frame :: fs =>
    let s := finish s false
    { s with frames := fs, items := .block frame.h s.items.reverse s.here :: frame.prev }

def addChar (s : Scan) (c : Char) : Scan :=
  let blank := c.isWhitespace || c == '\x0c'
  if blank && s.buf.isEmpty then s
  else { s with start := s.start.or (some s.here), buf := c :: s.buf, leading := false }

def step (s : Scan) (c : Char) : Scan :=
  let next := advance s.here c
  let s :=
    if s.esc then addChar { s with esc := false } c
    else if c == '\\' then addChar { s with esc := true } c
    else if let some q := s.str then
      addChar {s with str := if c == q || c == '\n' then none else some q} c
    else if c == '"' || c == '\'' then addChar {s with str := some c} c
    else if c == '(' || c == '[' then addChar {s with depth := s.depth + 1} c
    else if c == ')' || c == ']' then addChar {s with depth := s.depth - 1} c
    else if c == '{' && (s.depth > 0 || (s.buf.getLast? == some '-' &&
         (String.ofList s.buf.reverse).startsWith "--" && s.buf.contains ':')) then
      addChar {s with depth := s.depth+1, curly := s.curly+1} c
    else if c == '}' && s.curly > 0 then addChar {s with depth := s.depth-1, curly := s.curly-1} c
    else if s.depth > 0 then addChar s c
    else if c == ';' then finish s true
    else if c == '{' then
      { s with frames := ⟨headOf s, s.items⟩ :: s.frames, items := [], buf := [], start := none, leading := false }
    else if c == '}' && !s.frames.isEmpty then closeFrame s
    else addChar s c
  {s with here := next}

def scanChars : List Char → Scan → Option (List Char) → Scan
  | [], s, _ => s
  | '*' :: '/' :: cs, s, some rev =>
    let license := s.leading && rev.getLast? == some '!'
    let s := { s with here := advance (advance s.here '*') '/', leading := license, licenses := if license then ("/*" ++ String.ofList rev.reverse ++ "*/") :: s.licenses else s.licenses }
    scanChars cs s none
  | c :: cs, s, some rev => scanChars cs {s with here := advance s.here c} (some (c::rev))
  | '/' :: '*' :: cs, s, none =>
    if s.str.isSome || s.esc then scanChars cs (step (step s '/') '*') none
    else scanChars cs {s with here := advance (advance s.here '/') '*'} (some [])
  | c :: cs, s, none => scanChars cs (step s c) none

structure Source where
  path : String
  origin : String
  content : String
  chars : Array Char
  licenses : List String
  items : List Raw
  deriving Inhabited

def parse (file data : String) : Source :=
  let cs := ((data.replace "\r\n" "\n").replace "\r" "\n").toList
  let s := scanChars (if cs.head? == some (Char.ofNat 0xfeff) then cs.drop 1 else cs) {here := {file}} none
  let s := finish (s.frames.foldl (fun a _ => closeFrame a) s) false
  ⟨file,file,data,cs.toArray,s.licenses.reverse,s.items.reverse⟩

def sourceBody (sources : List Source) (h : Head) (stop : Site) :=
  match sources.find? (·.path == h.loc.file) with
  | none => ""
  | some f => trim <| String.ofList (f.chars.extract (h.stop.pos+1) stop.pos).toList

def importParts (h : String) : String × String :=
  let rest := afterName h
  if rest.toLower.startsWith "url(" then
    let parts := (rest.drop 4).toString.splitOn ")"
    (unquote (trim (parts.headD "")),trim (String.intercalate ")" (parts.drop 1)))
  else
    let q := rest.toList.headD ' '
    let parts := (rest.drop 1).toString.splitOn (String.singleton q)
    (parts.headD "", trim (String.intercalate (String.singleton q) (parts.drop 1)))

def pathDir (path : String) := String.intercalate "/" (path.splitOn "/").dropLast
def pathFile (path : String) := (path.splitOn "/").getLast?.getD ""
def joinPath (dir name : String) :=
  if dir.isEmpty || name.startsWith "/" then name
  else if dir.endsWith "/" then dir ++ name else dir ++ "/" ++ name

def resolve (path name : String) : String :=
  let joined := joinPath (pathDir path) name
  let parts := (joined.splitOn "/").foldl (fun (acc : List String) p =>
    if p == "." || p.isEmpty then acc
    else if p == ".." && !acc.isEmpty && acc.head? != some ".." then acc.drop 1
    else p :: acc) []
  (if joined.startsWith "/" then "/" else "") ++ String.intercalate "/" parts.reverse

def bareName (path : String) :=
  let ss := (pathFile path).splitOn "."
  if ss.length < 2 || ss.dropLast == [""] then pathFile path else String.intercalate "." ss.dropLast

-- In a modules bundle a composition also causes the defining stylesheet
-- to be included. Retain the source site for resolver diagnostics.
def compositionImports (fuel : Nat) (xs : List Raw) : List Raw :=
  match fuel with
  | 0 => []
  | n+1 => xs.flatMap fun r =>
    match r with
    | .block _ sub _ => compositionImports n sub
    | .leaf h =>
      if h.text.startsWith "composes" && h.text.contains " from " then
        let tail := trim (((h.text.splitOn " from ").getLast?).getD "")
        if tail.startsWith "\"" || tail.startsWith "'" then
          let l := shifted h.loc "composes:"
          [.leaf {h with text := "@import " ++ tail, loc := {l with line := l.line+1}}]
        else []
      else []

end Css.Syntax
