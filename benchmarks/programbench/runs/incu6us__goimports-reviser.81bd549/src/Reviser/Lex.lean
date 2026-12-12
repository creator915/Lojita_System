import Reviser.Types
namespace Reviser.Lex

/-- Offsets count characters; diagnostics below convert columns to UTF-8 bytes. -/
structure Token where
  val : String
  start : Nat
  stop : Nat
  line : Nat
  comment : Bool := false
  deriving Inhabited, Repr

inductive Mode where
  | normal
  | ident
  | quoted (delim : Char) (escaped : Bool)
  | block (star : Bool)
  | line

def isId (c : Char) : Bool := c.isAlphanum || c == '_' || (c.toNat > 127 && c.toNat != 65279)

def lex (s : String) : Array Token := Id.run do
  let mut mode := Mode.normal
  let mut ts : Array Token := #[]
  let mut buf := ""
  let mut pos := 0
  let mut ln := 1
  let mut first := 1
  let chars := s.toList.toArray
  for c in chars do
    let next := chars[pos+1]?.getD ' '
    let emit := match mode with
      | .ident => !isId c
      | .line => c == '\n'
      | _ => false
    if emit then
      ts := ts.push ⟨buf, pos-buf.length, pos, first, buf.startsWith "//"⟩
      mode := .normal
      buf := ""
    match mode with
    | .normal =>
      first := ln
      if c.isWhitespace || (pos == 0 && c.toNat == 65279) then pure ()
      else if c == '/' && next == '/' then
        mode := .line
        buf := "/"
      else if c == '/' && next == '*' then
        mode := .block false
        buf := "/"
      else if isId c then
        mode := .ident
        buf := String.singleton c
      else if c == '"' || c == '\'' || c == '`' then
        mode := .quoted c false
        buf := String.singleton c
      else
        ts := ts.push ⟨String.singleton c,pos,pos+1,ln,false⟩
    | .ident | .line => buf := buf.push c
    | .quoted d esc =>
      buf := buf.push c
      if c == d && !esc then
        ts := ts.push ⟨buf, pos+1-buf.length,pos+1,first,false⟩
        buf := ""
        mode := .normal
      else mode := .quoted d (!esc && c == '\\' && d != '`')
    | .block star =>
      buf := buf.push c
      if star && c == '/' then
        ts := ts.push ⟨buf,pos+1-buf.length,pos+1,first,true⟩
        buf := ""
        mode := .normal
      else mode := .block (c == '*' && buf.length > 2)
    if c == '\n' then ln := ln+1
    pos := pos+1
  if !buf.isEmpty then
    ts := ts.push ⟨buf,pos-buf.length,pos,first,buf.startsWith "/"⟩
  return ts

def isGenerated (ts : Array Token) : Bool := Id.run do
  for t in ts do
    if !t.comment then return false
    if t.val.startsWith "// Code generated " && (t.val.replace "\r" "").endsWith " DO NOT EDIT." then
      return true
  return false

def keywords := "break default func interface select case defer go map struct chan else goto package switch const fallthrough if range type continue for import return var".splitOn " "

private def atVal (ts : Array Token) (i : Nat) : String :=
  (ts[i]?.map Token.val).getD ""

private def nameToken (s : String) : Bool :=
  s != "" && isId (s.toList.headD ' ') && !keywords.contains s

private def endingNames (ts : Array Token) (i : Nat) : List String := Id.run do
  let mut names := []
  let mut j := i
  for _ in [:i+1] do
    let n := atVal ts j
    if !nameToken n then break
    names := n :: names
    if j < 2 || atVal ts (j-1) != "," then break
    j := j-2
  return names

private def leadingNames (ts : Array Token) (i : Nat) : List String := Id.run do
  let mut names := []
  let mut j := i
  for _ in [:ts.size-i] do
    let n := atVal ts j
    if !nameToken n then break
    names := n :: names
    if atVal ts (j+1) != "," then break
    j := j+2
  return names

private def parameters (ts : Array Token) (i : Nat) : List String := Id.run do
  let mut names := []
  let mut parens := 0
  for j in [i+1:ts.size] do
    let v := atVal ts j
    if v == "{" then return names
    if parens == 0 && [";","func","type","const","var","}"].contains v then break
    if v == "(" then parens := parens + 1
    if v == ")" then parens := parens - 1
    if parens == 1 && nameToken v && ["(",","].contains (atVal ts (j-1)) then
      let next := atVal ts (j+1)
      if nameToken next || ["*","[","chan","func","struct","map","interface","<-","("].contains next ||
           (next == "." && atVal ts (j+2) == ".") then
        names := endingNames ts j ++ names
  return []

private def canEnd (s : String) : Bool :=
  nameToken s || [")","]","}"].contains s || s.startsWith "\"" || s.startsWith "`" || s.startsWith "'"

/-- Resolve the root identifier of selectors. A short declaration binds at the
    end of the statement (the RHS of x := x.F still sees the outer x). Names
    in receivers, parameters and control initializers last through the body. -/
def selectors (tokens : Array Token) : List String := Id.run do
  let ts := tokens.filter (fun t => !t.comment)
  let mut used : List String := []
  let mut depth := 0
  let mut shadow : List (String × Nat) := []
  let mut pending : List (String × Nat) := []
  let mut params : List String := []
  let mut global : List String := []
  let mut control := false
  let mut line := 0
  let mut prev := ""
  for i in [:ts.size] do
    let t := ts[i]?.getD default
    let v := t.val
    let next := atVal ts (i+1)
    if v == ";" || (line != t.line && canEnd prev) || (control && v == "{") then
      shadow := pending ++ shadow
      pending := []
    if v == "{" then
      depth := depth + 1
      shadow := params.map (fun n => (n,depth)) ++ shadow
      params := []
      control := false
    if v == "}" then
      depth := depth-1
      shadow := shadow.filter (fun s => s.2 <= depth)
      pending := pending.filter (fun s => s.2 <= depth)
    if ["if","for","switch"].contains v then control := true
    if v == "func" then
      params := parameters ts i
      if depth == 0 && nameToken next then global := next :: global
    if ["var","const","type"].contains v then
      let names := leadingNames ts (i+1)
      if depth == 0 then global := names ++ global
      else pending := names.map (fun n => (n,depth)) ++ pending
    if v == ":" && next == "=" && depth > 0 then
      let names := endingNames ts (i-1)
      let level := if control then depth+1 else depth
      pending := names.map (fun n => (n,level)) ++ pending
    if next == "." && prev != "." && nameToken v && atVal ts (i+2) != "." then
      if !used.contains v && !shadow.any (fun p => p.1 == v) then used := v :: used
    line := t.line
    prev := v
  return used.filter (fun n => !global.contains n)

/-- gofmt aligns compact declarations on adjacent lines. The additional
    formatting mode first gives each top-level declaration its own paragraph. -/
def spaceDecls (s : String) : String := Id.run do
  let mut lines := (s.splitOn "\n").toArray
  let mut prev := 0
  let mut commentLine := 0
  for t in lex s do
    if t.comment then commentLine := t.line
    if t.line == prev then continue
    prev := t.line
    let i := t.line - 1
    if i == 0 then continue
    if !["func","type","var","const","import"].contains t.val then continue
    let line := lines[i]?.getD ""
    if !line.startsWith (t.val ++ " ") then continue
    let above := (lines[i-1]?.getD "").trimAscii.toString
    if above.isEmpty || above.startsWith "//" || above.endsWith "*/" then continue
    if commentLine == i then continue
    lines := lines.setIfInBounds i ("\n" ++ line)
  return String.intercalate "\n" lines.toList

end Reviser.Lex
