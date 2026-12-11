import Ws.Core
namespace Ws.Xml
open Ws.Core

structure Cursor where
  rest : List Char
  line : Nat := 1

abbrev Scan := StateT Cursor (Except String)

def syntaxErr {α : Type} (msg : String) : Scan α := do
  throw ("XML syntax error on line " ++ toString (← get).line ++ ": " ++ msg)

def peek : Scan (Option Char) := do return (← get).rest.head?

def pop : Scan Char := do
  let s ← get
  match s.rest with
  | [] => syntaxErr "unexpected EOF"
  | c :: cs =>
    set ({rest := cs, line := if c == '\n' then s.line+1 else s.line} : Cursor)
    return c

def eat (str : String) : Scan Bool := do
  if (← get).rest.take str.length == str.toList then
    for _ in str.toList do
      let _ ← pop
    return true
  return false

def gather (p : Char → Bool) (acc : String) : Cursor → Cursor × String
  | ⟨[], n⟩ => (⟨[], n⟩, acc)
  | ⟨c::cs, n⟩ =>
    if p c then gather p (acc.push c) ⟨cs, if c == '\n' then n+1 else n⟩
    else (⟨c::cs,n⟩, acc)
termination_by s => s.rest.length
decreasing_by simp

def span (p : Char → Bool) : Scan String := do
  let (s,v) := gather p "" (← get)
  set s
  return v

def blank (c : Char) := c == ' ' || c == '\t' || c == '\r' || c == '\n'
def space : Scan Unit := do
  let _ ← span blank

def initial (c : Char) :=
  c.isAlpha || c == '_' || c == ':' ||
  (c.toNat >= 192 && c.toNat < 0xD800 && c != '×' && c != '÷') ||
  (c.toNat >= 0xF900 && c.toNat <= 0xFFFD)

def nameChar (c : Char) :=
  c.isAlphanum || c == '_' || c == ':' || c == '.' || c == '-' || c.toNat >= 128

def name (err : String) (qualified := true) : Scan String := do
  if (← peek).isNone then syntaxErr "unexpected EOF"
  let s ← span nameChar
  if s.isEmpty then syntaxErr err
  if !(s.toList.head?.any initial) then syntaxErr ("invalid XML name: " ++ s)
  if qualified && (s.splitOn ":").length > 2 then syntaxErr err
  return s

def digit (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48
  else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then c.toLower.toNat - 87
  else 16

def entity : Scan Char := do
  let numeric ← eat "#"
  let hex ← if numeric then eat "x" else pure false
  let base := if hex then 16 else 10
  let s ← span (if numeric then fun c => digit c < base else nameChar)
  let semi ← eat ";"
  if semi then
    if numeric && !s.isEmpty then
      let n := s.toList.foldl (fun a c => min 0x110000 (a*base + digit c)) 0
      if n ≤ 0x10FFFF then
        return if 0xD800 ≤ n && n ≤ 0xDFFF then '�' else Char.ofNat n
    else
      match s with
      | "lt" => return '<'
      | "gt" => return '>'
      | "amp" => return '&'
      | "apos" => return '\''
      | "quot" => return '"'
      | _ => pure ()
  let head := if hex then "&#x" else if numeric then "&#" else "&"
  syntaxErr ("invalid character entity " ++ head ++ s ++
    (if semi then ";" else " (no semicolon)"))

def valid (c : Char) : Bool :=
  blank c || (c.toNat >= 32 && c.toNat != 65534 && c.toNat != 65535)

def checked (s : String) : Scan String := do
  if let some bad := s.toList.find? (!valid ·) then
    let digits := "0123456789ABCDEF".toList
    let code := String.ofList ([4096,256,16,1].map fun k =>
      digits[bad.toNat / k % 16]?.getD '0')
    syntaxErr ("illegal character code U+" ++ code)
  return s

-- Delimited data for processing instructions, comments, and CDATA.
def sectionBody (stop : String) (acc : String) : Nat → Scan String
  | 0 => syntaxErr "unexpected EOF"
  | n+1 => do
    if ← eat stop then return acc
    if stop == "-->" then
      if ← eat "--" then syntaxErr "invalid sequence \"--\" not allowed in comments"
    if (← peek).isNone && stop == "]]>" then syntaxErr "unexpected EOF in CDATA section"
    sectionBody stop (acc.push (← pop)) n

def quoted (c : Char) := c == '"' || c == '\''

def directive (depth : Nat) : Nat → Scan Unit
  | 0 => syntaxErr "unexpected EOF"
  | n+1 => do
    if ← eat "<!--" then
      let _ ← sectionBody "-->" "" n
      directive depth n
    else
      let c ← pop
      if c == '>' then
        if depth == 0 then return ()
        directive (depth-1) n
      else
        if quoted c then
          let _ ← span (· != c)
          let _ ← pop
        directive (if c == '<' then depth+1 else depth) n

def normalize (s : String) := (s.replace "\r\n" "\n").replace "\r" "\n"

def chars (q : Option Char) (acc : String) : Nat → Scan String
  | 0 => syntaxErr "unexpected EOF"
  | n+1 => do
    let c ← peek
    if q.isNone && (c.isNone || c == some '<') then return ← checked acc
    if c == q then
      let _ ← pop
      return ← checked acc
    if q.isNone then
      if ← eat "]]>" then syntaxErr "unescaped ]]> not in CDATA section"
    let ch ← pop
    if ch == '<' then syntaxErr "unescaped < inside quoted string"
    let v ← if ch == '&' then entity else if ch == '\r' then do
      let _ ← eat "\n"
      pure '\n'
    else pure ch
    chars q (acc.push v) n

def attributes (rev : Attrs) : Nat → Scan (Attrs × Bool)
  | 0 => syntaxErr "unexpected EOF"
  | n+1 => do
    space
    if ← eat ">" then return (rev.reverse, false)
    if ← eat "/" then
      if (← pop) != '>' then syntaxErr "expected /> in element"
      return (rev.reverse, true)
    let k ← name "expected attribute name in element"
    space
    if (← pop) != '=' then syntaxErr "attribute name without = in element"
    space
    let q ← pop
    if !quoted q then syntaxErr "unquoted or missing attribute value in element"
    let v ← chars (some q) "" n
    attributes ((k,v)::rev) n

def declValue (s key : String) : String :=
  match (s.splitOn key).drop 1 with
  | t::_ =>
    match t.toList.dropWhile blank with
    | '='::cs =>
      match cs.dropWhile blank with
      | q::xs =>
        if quoted q && xs.contains q then String.ofList (xs.takeWhile (· != q)) else ""
      | _ => ""
    | _ => ""
  | _ => ""

def instruction (n : Nat) : Scan Unit := do
  let target ← name "expected target name after <?" false
  space
  let s ← sectionBody "?>" "" n
  if target == "xml" then
    let ver := declValue s "version"
    if ver != "" && ver != "1.0" then
      throw ("xml: unsupported version \"" ++ ver ++ "\"; only version 1.0 is supported")
    let enc := declValue s "encoding"
    if enc != "" && enc.toLower != "utf-8" then
      throw ("xml: encoding \"" ++ enc ++ "\" declared but Decoder.CharsetReader is nil")

def parts (s : String) : String × String :=
  match s.splitOn ":" with
  | [p,t] => if p != "" && t != "" then (p,t) else ("",s)
  | _ => ("",s)

structure Frame where
  pre : String
  env : Attrs
  tag : String
  ns : String
  attrs : Attrs
  val : String := ""
  rev : List Node := []

def frame (outer : Attrs) (s : String) (a : Attrs) : Frame :=
  let env := a.foldl (fun e (k,v) =>
    if k == "xmlns" then ("",v)::e
    else if k.startsWith "xmlns:" then (unqual k,v)::e
    else e) outer
  let (p,t) := parts s
  let ns := if p == "xml" then "http://www.w3.org/XML/1998/namespace"
            else (env.lookup p).getD p
  { pre := p, env := env, tag := t, ns := ns, attrs := a }

def addText (s : String) : List Frame → List Frame
  | [] => []
  | f::fs => {f with val := f.val ++ s}::fs

def bang (fs : List Frame) (n : Nat) : Scan (List Frame) := do
  if ← eat "-" then
    if (← pop) != '-' then syntaxErr "invalid sequence <!- not part of <!--"
    let _ ← sectionBody "-->" "" n
    return fs
  if ← eat "[" then
    if !(← eat "CDATA[") then syntaxErr "invalid sequence <![ not part of <![CDATA["
    let raw ← sectionBody "]]>" "" n
    return addText (← checked (normalize raw)) fs
  directive 0 n
  return fs

def closing (fs : List Frame) : Scan (Frame × List Frame) := do
  let s ← name "expected element name after </"
  space
  if (← pop) != '>' then syntaxErr "invalid characters between </ and >"
  let (p,t) := parts s
  let f::rest := fs | syntaxErr ("unexpected end element </" ++ t ++ ">")
  let first := "element <" ++ f.tag ++ ">"
  let last := " closed by </" ++ t ++ ">"
  if t != f.tag then syntaxErr (first ++ last)
  if f.pre != p then
    syntaxErr (first ++ " in space " ++ f.pre ++ last ++ " in space " ++ p)
  return (f,rest)

-- Each iteration consumes at least one character. Explicit frames keep
-- namespace bindings local and avoid recursive descent through children.
def readRoot (fs : List Frame) : Nat → Scan Node
  | 0 => syntaxErr "unexpected EOF"
  | n+1 => do
    if (← peek).isNone then
      if fs.isEmpty then throw "EOF"
      syntaxErr "unexpected EOF"
    if !(← eat "<") then
      let s ← chars none "" (n+1)
      return ← readRoot (addText s fs) n
    if ← eat "?" then
      instruction n
      return ← readRoot fs n
    if ← eat "!" then return ← readRoot (← bang fs n) n
    let (f,rest,done) ← if ← eat "/" then do
      let (g,gs) ← closing fs
      pure (g,gs,true)
    else do
      let s ← name "expected element name after <"
      let (a,empty) ← attributes [] n
      let f := frame ((fs.head?.map Frame.env).getD []) s a
      pure (f,fs,empty)
    if !done then return ← readRoot (f::fs) n
    let node := Node.mk f.tag f.ns f.attrs f.val f.rev.reverse
    match rest with
    | [] => return node
    | g::gs => readRoot ({g with rev := node::g.rev}::gs) n

def parse (xml : String) : Except String Node :=
  ((readRoot [] (xml.length+1)).run {rest := xml.toList}).map Prod.fst

end Ws.Xml
