import Yq.Types
import Std.Data.HashMap.Basic
namespace Yq.OtherFmt

open Yq.Types

private def trim (s : String) := s.trimAscii.toString
private abbrev Chars := List Char

-- Return the initial run satisfying p and the unconsumed suffix.
private def spanC (p : Char → Bool) (cs : Chars) : Chars × Chars :=
  let rec loop (acc : Chars) : Chars → Chars × Chars
    | [] => (acc.reverse, [])
    | c :: more => if p c then loop (c :: acc) more else (acc.reverse, c :: more)
  loop [] cs

private def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n % 16 < 10 then '0'.toNat + n % 16 else 'A'.toNat + n % 16 - 10)

private def hexValue (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def need {α : Type} (x : Option α) (msg : String) : Except String α :=
  match x with | some a => .ok a | none => .error msg

private def utf8String (bs : List UInt8) : Except String String :=
  need (String.fromUTF8? ⟨bs.toArray⟩) "decoded value is not valid UTF-8"

private def b64Digit (n : Nat) : Char :=
  let i := n % 64
  if i < 26 then Char.ofNat ('A'.toNat + i)
  else if i < 52 then Char.ofNat ('a'.toNat + (i - 26))
  else if i < 62 then Char.ofNat ('0'.toNat + (i - 52))
  else if i == 62 then '+' else '/'

private def b64Value (c : Char) : Option Nat :=
  if 'A' ≤ c && c ≤ 'Z' then some (c.toNat - 'A'.toNat)
  else if 'a' ≤ c && c ≤ 'z' then some (c.toNat - 'a'.toNat + 26)
  else if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat + 52)
  else if c == '+' then some 62 else if c == '/' then some 63 else none

private def b64Encode (s : String) : String :=
  let rec loop (acc : Chars) : List UInt8 → Chars
    | [] => acc.reverse
    | [x] =>
      ('=' :: '=' :: b64Digit (x.toNat * 16) :: b64Digit (x.toNat / 4) :: acc).reverse
    | [x,y] =>
      ('=' :: b64Digit (y.toNat * 4) :: b64Digit (x.toNat * 16 + y.toNat / 16) ::
        b64Digit (x.toNat / 4) :: acc).reverse
    | x :: y :: z :: more =>
      loop (b64Digit z.toNat :: b64Digit (y.toNat * 4 + z.toNat / 64) ::
        b64Digit (x.toNat * 16 + y.toNat / 16) :: b64Digit (x.toNat / 4) :: acc) more
  String.ofList (loop [] s.toUTF8.data.toList)

private def badB64 (i : Nat) : String := "illegal base64 data at input byte " ++ toString i

private def b64Decode (s : String) : Except String String := do
  -- Store original offsets even across the CR/LF allowed by standard base64.
  let s := s.trimAscii.toString
  let s := s ++ String.ofList (List.replicate ((4 - s.utf8ByteSize % 4) % 4) '=')
  let chars := (s.toList.zipIdx).filter (fun x => x.1 != '\n' && x.1 != '\r')
  let rec loop (out : List UInt8) : List (Char × Nat) → Except String String
    | [] => utf8String out.reverse
    | (a,i) :: (b,j) :: (c,k) :: (d,l) :: rest => do
      let x ← need (b64Value a) (badB64 i)
      let y ← need (b64Value b) (badB64 j)
      let out := UInt8.ofNat (x * 4 + y / 16) :: out
      if c == '=' then
        if d != '=' then throw (badB64 k)
        if let (_,m) :: _ := rest then throw (badB64 m)
        utf8String out.reverse
      else
        let z ← need (b64Value c) (badB64 k)
        let out := UInt8.ofNat (y * 16 + z / 4) :: out
        if d == '=' then
          if let (_,m) :: _ := rest then throw (badB64 m)
          utf8String out.reverse
        else
          let w ← need (b64Value d) (badB64 l)
          loop (UInt8.ofNat (z * 64 + w) :: out) rest
    | (_,i) :: _ => throw (badB64 i)
  loop [] chars

private def uriEncode (s : String) : String :=
  let chars := s.toUTF8.data.toList.flatMap fun b =>
    let c := Char.ofNat b.toNat
    if c.isAlphanum || c == '-' || c == '_' || c == '.' || c == '~' then [c]
    else if c == ' ' then ['+'] else ['%', hexDigit (b.toNat / 16), hexDigit b.toNat]
  String.ofList chars

private def uriDecode (s : String) : Except String String :=
  let rec loop (out : List UInt8) : List UInt8 → Except String String
    | [] => utf8String out.reverse
    | x :: rest => do
      if x == 37 then
        match rest with
        | a :: b :: more =>
          match hexValue (Char.ofNat a.toNat), hexValue (Char.ofNat b.toNat) with
          | some m, some n => loop (UInt8.ofNat (m*16+n) :: out) more
          | _, _ => throw ("invalid URL escape \"%" ++ String.ofList [Char.ofNat a.toNat, Char.ofNat b.toNat] ++ "\"")
        | _ => throw ("invalid URL escape \"%" ++ String.ofList (rest.map (fun t => Char.ofNat t.toNat)) ++ "\"")
      else loop ((if x == 43 then 32 else x) :: out) rest
  loop [] s.toUTF8.data.toList

-- XML: the reader scans delimiters in context (quoted attributes, CDATA,
-- processing instructions and the bracketed internal subset of a DOCTYPE).
-- It never resolves external identifiers or expands declared entities.
private def untilSeq (stop : Chars) (xs : Chars) : Option (Chars × Chars) :=
  let rec loop (rev : Chars) : Chars → Option (Chars × Chars)
    | [] => none
    | c :: cs =>
      if stop.isPrefixOf (c :: cs) then some (rev.reverse, (c :: cs).drop stop.length)
      else loop (c :: rev) cs
  loop [] xs

private def untilGt (decl : Bool) (xs : Chars) : Option (Chars × Chars) :=
  let rec loop (q : Option Char) (depth : Nat) (rev : Chars) : Chars → Option (Chars × Chars)
    | [] => none
    | c :: cs =>
      if q.isSome then loop (if q == some c then none else q) depth (c :: rev) cs
      else if c == '"' || c == '\'' then loop (some c) depth (c :: rev) cs
      else if c == '[' && decl then loop none (depth + 1) (c :: rev) cs
      else if c == ']' && decl then loop none (depth - 1) (c :: rev) cs
      else if c == '>' && depth == 0 then some (rev.reverse, cs)
      else loop none depth (c :: rev) cs
  loop none 0 [] xs

private def digitsToNat (radix : Nat) (xs : Chars) : Option Nat := do
  if xs.isEmpty then none
  else xs.foldlM (fun n c => do
    let d ← hexValue c
    if d < radix && n <= 0x10ffff then some (n*radix+d) else none) 0

private def entity? (name : String) : Option Char :=
  match name with
  | "amp" => some '&'
  | "lt" => some '<'
  | "gt" => some '>'
  | "quot" => some '"'
  | "apos" => some '\''
  | _ => do
    let n ← match name.toList with
      | '#' :: 'x' :: ds | '#' :: 'X' :: ds => digitsToNat 16 ds
      | '#' :: ds => digitsToNat 10 ds
      | _ => none
    if n == 9 || n == 10 || n == 13 || (32 ≤ n && n ≤ 0xd7ff) ||
        (0xe000 ≤ n && n ≤ 0xfffd) || (0x10000 ≤ n && n ≤ 0x10ffff)
    then some (Char.ofNat n) else none

private def xmlUnescape (strict : Bool) (xs : Chars) : Except String String :=
  let rec loop (rev : Chars) : Nat → Chars → Except String String
    | _, [] => .ok (String.ofList rev.reverse)
    | 0, _ => .error "invalid XML entity"
    | n+1, '&' :: cs => do
      let (name, rest) := spanC (fun c => c.isAlphanum || c == '#' || c == '_' || c == '-' || c == ':' || c == '.') cs
      if let ';' :: rest' := rest then
        if let some v := entity? (String.ofList name) then loop (v :: rev) n rest'
        else if strict then throw ("invalid character entity &" ++ String.ofList name ++ ";")
        else loop (';' :: name.reverse ++ '&' :: rev) n rest'
      else if strict then throw ("invalid character entity &" ++ String.ofList name ++ " (no semicolon)")
      else loop ('&' :: rev) n cs
    | n+1, c :: cs => loop (c :: rev) n cs
  loop [] (xs.length + 1) xs

private structure XmlOpts where
  attr : String
  content : String
  proc : String
  directive : String
  keepNs : Bool
  strict : Bool
  skipProc : Bool
  skipDir : Bool

private def xmlOpts (cfg : Settings) : XmlOpts :=
  ⟨opt cfg "xml-attribute-prefix" "+@", opt cfg "xml-content-name" "+content",
   opt cfg "xml-proc-inst-prefix" "+p_", opt cfg "xml-directive-name" "+directive",
   flag cfg "xml-keep-namespace" true, flag cfg "xml-strict-mode",
   flag cfg "xml-skip-proc-inst", flag cfg "xml-skip-directives"⟩

private def XmlOpts.name (o : XmlOpts) (s : String) :=
  if o.keepNs then s else ((s.splitOn ":").getLast?).getD s

private def nameChar (c : Char) : Bool :=
  !c.isWhitespace && !("/=<>'\"!?".toList.contains c)

private def readAttrs (o : XmlOpts) (input : Chars) : Except String (List (String × Val)) :=
  let rec loop (acc : List (String × Val)) : Nat → Chars → Except String (List (String × Val))
    | 0, _ => .error "invalid attribute list"
    | n+1, xs => do
      let xs := xs.dropWhile Char.isWhitespace
      if xs.isEmpty then return acc.reverse
      let (nm, tl) := spanC nameChar xs
      if nm.isEmpty then throw "expected attribute name in element"
      let key := o.attr ++ o.name (String.ofList nm)
      let ('=' :: afterEq) := tl.dropWhile Char.isWhitespace
        | if o.strict then throw "attribute name without = in element"
          else loop ((key, str (String.ofList nm)) :: acc) n tl
      let (c :: more) := afterEq.dropWhile Char.isWhitespace | throw "unquoted or missing attribute value in element"
      let (value, rest) ← if c == '"' || c == '\'' then do
          let (value, tail') := spanC (· != c) more
          let (_ :: rest) := tail' | throw "unclosed attribute value"
          pure (value, rest)
        else if o.strict then throw "unquoted or missing attribute value in element"
        else pure (spanC (fun t => !t.isWhitespace) (c :: more))
      let v ← xmlUnescape o.strict value
      loop ((key, str v) :: acc) n rest
  loop [] (input.length + 1) input

private inductive XTok where
  | start (name : String) (attrs : List (String × Val)) (empty : Bool)
  | stop (name : String)
  | chars (s : String)
  | special (key value : String)
  | comment (s : String)
  | skip

private def nextX (o : XmlOpts) : Chars → Except String (XTok × Chars)
  | [] => .error "unexpected EOF"
  | '<' :: '!' :: '-' :: '-' :: cs => do
    let (body, r) ← need (untilSeq "-->".toList cs) "unexpected EOF in comment"
    return (.comment (String.ofList body), r)
  | '<' :: '!' :: '[' :: 'C' :: 'D' :: 'A' :: 'T' :: 'A' :: '[' :: cs => do
    let (body, r) ← need (untilSeq "]]>".toList cs) "unexpected EOF in CDATA section"
    return (.chars (String.ofList body), r)
  | '<' :: '!' :: cs => do
    let (body, r) ← need (untilGt true cs) "unexpected EOF in directive"
    return (if o.skipDir then .skip else .special o.directive (String.ofList body), r)
  | '<' :: '?' :: cs => do
    let (body, r) ← need (untilSeq "?>".toList cs) "unexpected EOF in processing instruction"
    let (name, value) := spanC nameChar body
    if name.isEmpty then throw "expected target name after <?"
    return (if o.skipProc then .skip else .special (o.proc ++ String.ofList name)
      (String.ofList (value.dropWhile Char.isWhitespace)), r)
  | '<' :: '/' :: cs => do
    let (body, r) ← need (untilGt false cs) "unexpected EOF in end element"
    let (name, ws) := spanC nameChar body
    if name.isEmpty || !(ws.all Char.isWhitespace) then throw "invalid closing tag"
    return (.stop (String.ofList name), r)
  | '<' :: cs => do
    let (body, r) ← need (untilGt false cs) "unexpected EOF in start element"
    let (empty, body) := match body.reverse with
      | '/' :: head => (true, head.reverse)
      | _ => (false, body)
    let (name, tail') := spanC nameChar body
    if name.isEmpty then throw "expected element name after <"
    let attrs ← readAttrs o tail'
    return (.start (String.ofList name) attrs empty, r)
  | cs => do
    let (body, r) := spanC (· != '<') cs
    let s ← xmlUnescape o.strict body
    return (.chars s, r)

-- Accumulate children before grouping: singleton children remain singleton
-- values, and the first occurrence fixes a key's position even if it recurs.
private structure XFrame where
  name : String := ""
  attrs : List (String × Val) := []
  children : List (Val × Val) := []
  textRev : List String := []   -- adjacent pieces in the current text run
  runsRev : List String := []   -- non-blank runs separated by child nodes
  pending : List String := []

private def commentText (rev : List String) : String :=
  String.intercalate "\n" (rev.reverse.map trim)

private def flushText (f : XFrame) : XFrame :=
  let s := trim (String.join f.textRev.reverse)
  {f with textRev := [], runsRev := if s.isEmpty then f.runsRev else s :: f.runsRev}

private def addChild (f : XFrame) (key : String) (v : Val) : XFrame :=
  let f := flushText f
  let k := Val.scalar key {head := commentText f.pending}
  {f with children := (k, v) :: f.children, pending := []}

private def groupedChildren (rev : List (Val × Val)) : List (Val × Val) := Id.run do
  let mut groups : Std.HashMap String (List Val) := {}
  let mut orderRev : List Val := []
  for (k,v) in rev.reverse do
    match groups[k.text]? with
    | some vs =>
      -- The first occurrence supplies the mapping key and its head comment;
      -- comments before later occurrences belong to those sequence entries.
      let v := if k.ann.head.isEmpty then v else v.withAnn {v.ann with head := k.ann.head}
      groups := groups.insert k.text (v :: vs)
    | none =>
      groups := groups.insert k.text [v]
      orderRev := k :: orderRev
  return orderRev.reverse.map fun k =>
    (k, match groups.getD k.text [] with | [v] => v | vs => arr vs.reverse)

private def xValue (o : XmlOpts) (frame : XFrame) : Val := Id.run do
  let f := flushText frame
  let runs := f.runsRev.reverse
  let content := match runs with
    | [] => emptyV
    | [s] => str s
    | ss => arr (ss.map str)
  let v := if f.name != "" && f.attrs.isEmpty && f.children.isEmpty && runs.length <= 1 then content
    else Id.run do
      let textPair := if runs.isEmpty then [] else [(str o.content, content)]
      let attrs := f.attrs.map fun (k, x) => (str k, x)
      return Val.obj (textPair ++ attrs ++ groupedChildren f.children) {}
  return if f.pending.isEmpty then v else v.withAnn {v.ann with foot := commentText f.pending}

private def decodeXml (cfg : Settings) (file input : String) : Except String (List Item) :=
  let o := xmlOpts cfg
  let cs := ((input.replace "\r\n" "\n").replace "\r" "\n").toList
  let cs := match cs with | '\uFEFF' :: rest => rest | _ => cs
  let errAt (rest : Chars) (e : String) :=
    let line := 1 + ((cs.take (cs.length - rest.length)).count '\n')
    "XML syntax error on line " ++ toString line ++ ": " ++ e
  let rec loop (f : XFrame) (stack : List XFrame) : Nat → Chars → Except String (List Item)
    | _, [] =>
      if let some root := stack.getLast? then
        -- The default reader commits an element on its end tag. At EOF in
        -- raw-token mode, discard the unfinished branch, not completed roots.
        if o.strict || !flag cfg "xml-raw-token" true then .error (errAt [] "unexpected EOF")
        else .ok [{v := if root.children.isEmpty then emptyV else xValue o root, file}]
      else if f.children.isEmpty then .ok []
      else .ok [{v := xValue o f, file}]
    | 0, rest => .error (errAt rest "invalid token")
    | n+1, rest => do
      let (tok, cs') ← (nextX o rest).mapError (errAt rest)
      match tok with
      | .start name attrs empty =>
        let child : XFrame := {name, attrs}
        if empty then loop (addChild f (o.name name) (xValue o child)) stack n cs'
        else loop child (f :: stack) n cs'
      | .stop name =>
        let (parent :: stack') := stack | throw (errAt rest ("unexpected end element </" ++ name ++ ">"))
        if name != f.name then throw (errAt rest ("element <" ++ f.name ++ "> closed by </" ++ name ++ ">"))
        loop (addChild parent (o.name name) (xValue o f)) stack' n cs'
      | .chars s =>
        if stack.isEmpty then
          if !(trim s).isEmpty then throw ("invalid XML: Encountered chardata [" ++ trim s ++ "] outside of XML node")
          else loop f stack n cs'
        else loop {f with textRev := s :: f.textRev} stack n cs'
      | .special k v => loop (addChild f k (str v)) stack n cs'
      | .comment s =>
        let f := flushText f
        loop {f with pending := s :: f.pending} stack n cs'
      | .skip => loop f stack n cs'
  loop {} [] (cs.length + 1) cs

private def spaces (n : Nat) := String.ofList (List.replicate n ' ')

private def xmlEsc (attr : Bool) (s : String) : String :=
  String.join <| s.toList.map fun c =>
    match c with
    | '&' => "&amp;"
    | '<' => "&lt;"
    | '>' => "&gt;"
    | '"' => "&#34;"
    | '\'' => "&#39;"
    | '\r' => "&#xD;"
    | '\t' => if attr then "&#x9;" else "\t"
    | '\n' => if attr then "&#xA;" else "\n"
    | _ => String.singleton c

private def xmlNameOK (s : String) : Bool :=
  let first (c : Char) := c.isAlpha || c == '_' || c == ':' || c.toNat >= 128
  match s.toList with
  | [] => false
  | c :: cs => first c && cs.all (fun d => first d || d.isDigit || d == '-' || d == '.')

private def startsWithKey (key pre : String) : Bool := !pre.isEmpty && key.startsWith pre

-- Text pieces do not introduce whitespace. Tags are indented independently;
-- sequences merely contribute more pieces under the *same* element name.
private inductive XPiece where
  | tag (s : String)
  | text (s : String)

-- When +content contains several text runs, writing them adjacently would
-- collapse them on the next read. Place children between the runs, retaining
-- the order of the runs and the order of child elements.
private def mixedPieces (pieces : List XPiece) : List XPiece :=
  let (txt,tags) := pieces.partition fun | .text _ => true | _ => false
  let rec weave : List XPiece → List XPiece → List XPiece
    | t :: ts, k :: ks => t :: k :: weave ts ks
    | ts, [] => ts
    | [], ks => ks
  if txt.length <= 1 || tags.isEmpty then pieces else weave txt tags

private def xmlJoin (pieces : List XPiece) (gap : String) (root : Bool) : String × Bool :=
  let rec loop (first : Bool) (hasTag : Bool) (rev : List String) : List XPiece → String × Bool
    | [] => (String.join rev.reverse, hasTag)
    | .text s :: rest => loop false hasTag (s :: rev) rest
    | .tag s :: rest => loop false true (s :: (if root && first then "" else gap) :: rev) rest
  loop true false [] (mixedPieces pieces)

private def xmlScalar (v : Val) : Except String String :=
  match v with
  | .scalar s _ => .ok s
  | _ => .error ("expected XML text, got " ++ v.tag)

private def elementAttrs (o : XmlOpts) (fields : List (Val × Val)) : Except String String := do
  let parts ← fields.mapM fun (k,v) => do
    if !(startsWithKey k.text o.attr) then return ""
    let n := (k.text.drop o.attr.length).toString
    if !xmlNameOK n then throw ("invalid XML attribute name: " ++ n)
    let s ← xmlScalar v
    return " " ++ n ++ "=\"" ++ xmlEsc true s ++ "\""
  return String.join parts

private def xmlComment (s : String) : List XPiece :=
  if s.isEmpty then [] else [.tag ("<!-- " ++ s ++ " -->")]

mutual
private def xmlPieces (o : XmlOpts) (unit pad name : String) (v : Val) : Except String (List XPiece) := do
  let result ← match v with
    | .seq xs _ => xmlSequence o unit pad name xs
    | .scalar .. => do
      let t ← xmlScalar v
      if name.isEmpty || name == o.content then pure [.text (xmlEsc false t)]
      else if name == o.directive then pure [.tag ("<!" ++ t ++ ">")]
      else if startsWithKey name o.proc then
        let target := (name.drop o.proc.length).toString
        if !xmlNameOK target || t.contains "?>" then throw "invalid XML processing instruction"
        else pure [.tag ("<?" ++ target ++ (if t.isEmpty then "" else " " ++ t) ++ "?>")]
      else if !xmlNameOK name then throw ("invalid XML element name: " ++ name)
      else pure [.tag ("<" ++ name ++ ">" ++ xmlEsc false t ++ "</" ++ name ++ ">")]
    | .obj xs _ => do
      let root := name.isEmpty
      if !root && !xmlNameOK name then throw ("invalid XML element name: " ++ name)
      let attrs ← elementAttrs o xs
      if root && !attrs.isEmpty then throw "XML attributes need a parent element"
      let pad' := if root then pad else pad ++ unit
      let pieces ← xmlFields o unit pad' xs
      if root then pure pieces else
        let gap := if unit.isEmpty then "" else "\n" ++ pad'
        let (body, hasTag) := xmlJoin pieces gap false
        let closeGap := if hasTag && !unit.isEmpty then "\n" ++ pad else ""
        pure [.tag ("<" ++ name ++ attrs ++ ">" ++ body ++ closeGap ++ "</" ++ name ++ ">")]
  return xmlComment v.ann.head ++ result ++ xmlComment v.ann.foot

private def xmlSequence (o : XmlOpts) (unit pad name : String) : List Val → Except String (List XPiece)
  | [] => .ok []
  | v :: vs => do
    let first ← xmlPieces o unit pad name v
    let rest ← xmlSequence o unit pad name vs
    return first ++ rest

private def xmlFields (o : XmlOpts) (unit pad : String) : List (Val × Val) → Except String (List XPiece)
  | [] => .ok []
  | (k,v) :: rest => do
    if startsWithKey k.text o.attr then xmlFields o unit pad rest
    else
      if k.kind != "scalar" || k.text.isEmpty then throw "expected non-empty scalar XML element name"
      let first ← xmlPieces o unit pad k.text v
      let other ← xmlFields o unit pad rest
      return xmlComment k.ann.head ++ first ++ xmlComment k.ann.foot ++ other
end

private def encodeXml (cfg : Settings) (v : Val) : Except String String := do
  let unit := spaces (ind cfg)
  let pieces ← xmlPieces (xmlOpts cfg) unit "" "" v
  return (xmlJoin pieces (if unit.isEmpty then "" else "\n") true).1

private inductive Dialect where
  | lua | kyaml | hcl
  deriving BEq

private def doubleQuote (lang : Dialect) (s : String) : String :=
  let enc (c : Char) := match c with
    | '"' => "\\\""
    | '\\' => "\\\\"
    | '\n' => "\\n"
    | '\r' => "\\r"
    | '\t' => "\\t"
    | _ =>
      if c.toNat < 32 || c.toNat == 127 then
        let esc := if lang == .lua then "\\x" else "\\u00"
        esc ++ String.ofList [hexDigit (c.toNat / 16), hexDigit c.toNat]
      else String.singleton c
  let body := String.join (s.toList.map enc)
  "\"" ++ body ++ "\""

private def litScalar (lang : Dialect) (v : Val) : String :=
  match v.tag with
  | "!!int" => if lang == .hcl then toString (v.text.toInt?.getD 0) else v.text
  | "!!float" => v.text
  | "!!bool" => if lang == .hcl then toString (v.text == "true") else v.text.toLower
  | "!!null" => if lang == .lua then "nil" else "null"
  | _ => doubleQuote lang v.text

private def ident (lang : Dialect) (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs =>
    (c.isAlpha || c == '_') &&
    cs.all (fun t => t.isAlphanum || t == '_' || (lang != .lua && t == '-')) &&
    (lang != .lua || !(["and","break","do","else","elseif","end","false","for","function","goto","if",
      "in","local","nil","not","or","repeat","return","then","true","until","while"] : List String).contains s) &&
    (lang != .kyaml || (plain s).tag == "!!str")

private structure Layout where
  lang : Dialect
  tab : String
  luaBare : Bool := false

private def litKey (o : Layout) (k : Val) : Except String String := do
  if k.kind != "scalar" then throw ("cannot encode " ++ k.tag ++ " as a field name")
  if o.lang == .lua then
    if o.luaBare && k.tag == "!!str" && ident .lua k.text then return k.text
    return "[" ++ litScalar .lua k ++ "]"
  if ident o.lang k.text then return k.text
  return doubleQuote o.lang k.text

private def blockLines (l r pad tab : String) (lines : List String) : String :=
  if lines.isEmpty then l ++ r
  else l ++ "\n" ++ String.intercalate "\n" (lines.map (pad ++ tab ++ ·)) ++ "\n" ++ pad ++ r

-- Shared traversal of literal values; field and entry punctuation is chosen
-- separately. In particular a Lua sequence entry ends in ',' even in a map
-- whose *fields* end in ';'.
mutual
private def literal (o : Layout) (pad : String) : Val → Except String String
  | .scalar s a => .ok (litScalar o.lang (.scalar s a))
  | .seq xs _ => do
    let vals ← litEntries o (pad ++ o.tab) xs
    if o.lang == .hcl then return "[" ++ String.intercalate ", " vals ++ "]"
    let (l,r) := if o.lang == .lua then ("{","}") else ("[","]")
    return blockLines l r pad o.tab (vals.map (· ++ ","))
  | .obj xs _ => do
    let fields ← litFields o (pad ++ o.tab) xs
    let fields := if o.lang == .hcl then fields.mergeSort (· <= ·) else fields
    return blockLines "{" "}" pad o.tab fields

private def litEntries (o : Layout) (pad : String) : List Val → Except String (List String)
  | [] => .ok []
  | x :: xs => do
    let v ← literal o pad x
    let vs ← litEntries o pad xs
    return v :: vs

private def litFields (o : Layout) (pad : String) : List (Val × Val) → Except String (List String)
  | [] => .ok []
  | (k,v) :: xs => do
    let name ← litKey o k
    let value ← literal o pad v
    let vs ← litFields o pad xs
    let line := match o.lang with
      | .lua => name ++ " = " ++ value ++ ";"
      | .kyaml => name ++ ": " ++ value ++ ","
      | .hcl => name ++ " = " ++ value
    return line :: vs
end

private def encodeLua (cfg : Settings) (v : Val) : Except String String := do
  let o : Layout := { lang := .lua, tab := "\t", luaBare := flag cfg "lua-unquoted-keys" }
  if flag cfg "lua-globals" then
    let .obj fields _ := v | throw "cannot output Lua globals from a non-map value"
    let lines ← fields.mapM fun (k,x) => do
      let value ← literal o "" x
      if !ident .lua k.text then return "_G[" ++ doubleQuote .lua k.text ++ "] = " ++ value ++ ";"
      return k.text ++ " = " ++ value ++ ";"
    return String.intercalate "\n" lines
  let value ← literal o "" v
  return opt cfg "lua-prefix" "return " ++ value ++ opt cfg "lua-suffix" ";"

private inductive HField where
  | assign (key value : String)
  | block (s : String)

private def hclLines (pad : String) (xs : List HField) : List String :=
  xs.map fun | .assign k v => pad ++ k ++ " = " ++ v | .block t => t

private def rawAttr (t : String) : Except String String := do
  let s := trim t
  let mut chunks : List String := []
  let mut w : List Char := []
  for c in s.toList do
    if c == '\n' then throw "failed to encode HCL: unsupported character '\\n' in raw HCL expression"
    if c == ':' then throw "failed to encode HCL: unsupported character ':' in raw HCL expression"
    if ['+','/','*','='].contains c then
      chunks := (" " ++ String.singleton c ++ " ") :: (String.ofList w.reverse).trimAsciiEnd.toString :: chunks
      w := []
    else if !c.isWhitespace || !w.isEmpty || chunks.isEmpty then w := c :: w
  return String.join ((String.ofList w.reverse :: chunks).reverse)

private def hclFields (o : Layout) (pad : String) : List (Val × Val) → Except String (List HField)
  | [] => .ok []
  | (k,v) :: rest => do
    let field ← match v with
      | .obj [] _ => pure (HField.assign k.text "{}")
      | .obj children a => do
        if a.style == "flow" then pure (HField.assign k.text (← literal o pad v)) else
        let (label,inner) ← match children with
          | [(l,.obj rows _)] => do pure (" " ++ doubleQuote .hcl l.text, ← hclFields o (pad ++ o.tab) rows)
          | rows => do pure ("", ← hclFields o (pad ++ o.tab) rows)
        let lines := hclLines (pad ++ o.tab) inner
        pure (HField.block (pad ++ k.text ++ label ++ " {\n" ++ String.join (lines.map (· ++ "\n")) ++ pad ++ "}"))
      | _ => do
        let rhs ← if v.tag == "!!str" && v.ann.style != "single" && v.ann.style != "double" then
                    rawAttr v.text else literal o pad v
        pure (HField.assign k.text rhs)
    let fields ← hclFields o pad rest
    return field :: fields
termination_by fs => sizeOf fs
decreasing_by all_goals simp_wf <;> omega

private def encodeHcl (_cfg : Settings) (v : Val) : Except String String := do
  let .obj fields _ := v | throw ("cannot encode " ++ v.tag ++ " as HCL, can only operate on maps")
  let fs ← hclFields {lang := .hcl, tab := "  "} "" fields
  return String.intercalate "\n" (hclLines "" fs)

-- Data-only readers. HCL bodies distinguish attributes from labelled blocks;
-- values use the literal subset (no host evaluation or function calls). The
-- KYAML reader accepts flow maps/sequences including their trailing commas.
private inductive Lexeme where
  | atom (s : String)
  | quoted (s : String)
  | punct (c : Char)
  deriving BEq

private def dqEscape (c : Char) : Option Char :=
  match c with
  | '"' => some '"' | '\\' => some '\\' | '/' => some '/'
  | 'n' => some '\n' | 'r' => some '\r' | 't' => some '\t'
  | 'b' => some (Char.ofNat 8) | 'f' => some (Char.ofNat 12)
  | _ => none

private def unicodeEscape (width : Nat) (cs : Chars) : Except String (Char × Chars) := do
  let ds := cs.take width
  if ds.length != width then throw "short Unicode escape"
  let n ← need (digitsToNat 16 ds) "invalid Unicode escape"
  let more := cs.drop width
  if n >= 0xd800 && n <= 0xdbff then
    let ('\\' :: 'u' :: rest) := more | throw "missing low surrogate"
    let low := rest.take 4
    let m ← need (digitsToNat 16 low) "invalid low surrogate"
    if low.length != 4 || m < 0xdc00 || m > 0xdfff then throw "invalid low surrogate"
    return (Char.ofNat (0x10000 + (n-0xd800)*1024 + (m-0xdc00)), rest.drop 4)
  if n > 0x10ffff || (n >= 0xdc00 && n <= 0xdfff) then throw "invalid Unicode scalar value"
  return (Char.ofNat n, more)

private def readQuoted (lang : Dialect) (q : Char) (fuel : Nat) (cs : Chars) : Except String (String × Chars) :=
  let rec loop (rev : Chars) : Nat → Chars → Except String (String × Chars)
    | 0, _ | _, [] => .error "unterminated quoted string"
    | n+1, c :: rest => do
      if c == q then
        if q == '\'' && rest.head? == some '\'' then loop ('\'' :: rev) n (rest.drop 1)
        else
          let s := String.ofList rev.reverse
          return (if lang == .hcl then (s.replace "$${" "${").replace "%%{" "%{" else s, rest)
      else if q == '"' && c == '\\' then
        let (d :: more) := rest | throw "unterminated escape sequence"
        if d == 'u' || d == 'U' then
          let (u, suffix') ← unicodeEscape (if d == 'u' then 4 else 8) more
          loop (u :: rev) n suffix'
        else
          let x ← need (dqEscape d) ("invalid escape sequence: \\" ++ String.singleton d)
          loop (x :: rev) n more
      else loop (c :: rev) n rest
  loop [] fuel cs

private def delim (c : Char) := "{}[],:=;".toList.contains c

private def lexData (lang : Dialect) (input : String) : Except String (List Lexeme) :=
  let rec loop (rev : List Lexeme) : Nat → Chars → Except String (List Lexeme)
    | _, [] => .ok rev.reverse
    | 0, _ => .error "invalid data token"
    | n+1, c :: cs => do
      if c.isWhitespace || c == '\uFEFF' then loop rev n cs
      else if c == '#' || (lang == .hcl && c == '/' && cs.head? == some '/') then
        loop rev n (cs.dropWhile (· != '\n'))
      else if lang == .hcl && c == '/' && cs.head? == some '*' then
        let (_, rest) ← need (untilSeq "*/".toList (cs.drop 1)) "unterminated HCL comment"
        loop rev n rest
      else if c == '"' || (lang == .kyaml && c == '\'') then
        let (s,rest) ← readQuoted lang c (n+1) cs
        loop (.quoted s :: rev) n rest
      else if delim c then loop (.punct c :: rev) n cs
      else
        let (s,rest) := spanC (fun d => !d.isWhitespace && !delim d && d != '"' &&
          d != '#' && (lang != .hcl || d != '/') && (lang != .kyaml || d != '\'')) cs
        loop (.atom (String.ofList (c :: s)) :: rev) n rest
  let cs := input.toList
  loop [] (cs.length+1) cs

private abbrev LexRest (α : Type) := α × List Lexeme

mutual
private def readData (lang : Dialect) : Nat → List Lexeme → Except String (LexRest Val)
  | 0, _ => .error "too few tokens for literal"
  | n+1, .punct '[' :: rest => do
    let (xs,tl) ← readDataList lang n rest
    return (arr xs, tl)
  | n+1, .punct '{' :: rest => do
    let (xs,tl) ← readDataMap lang n rest
    return (.obj xs (if lang == .hcl then {style := "flow"} else {}), tl)
  | _+1, .quoted s :: rest => .ok (if lang == .hcl then .scalar s {style := "double"} else str s, rest)
  | _+1, .atom s :: rest =>
    let v := plain s
    .ok (v,rest)
  | _, _ => .error "expected a literal value"

private def readDataList (lang : Dialect) : Nat → List Lexeme → Except String (LexRest (List Val))
  | _, .punct ']' :: tl => .ok ([],tl)
  | 0, _ => .error "unterminated sequence"
  | n+1, ts => do
    let (v,rest) ← readData lang n ts
    match rest with
    | .punct ']' :: tl => return ([v],tl)
    | .punct ',' :: tl =>
      let (vs,suffix') ← readDataList lang n tl
      return (v :: vs,suffix')
    | _ => throw "expected ',' or ']' in sequence"

private def readDataMap (lang : Dialect) : Nat → List Lexeme → Except String (LexRest (List (Val × Val)))
  | _, .punct '}' :: tl => .ok ([],tl)
  | 0, _ => .error "unterminated map"
  | n+1, ts => do
    let (k, sep, afterKey) ← match ts with
      | .atom k :: .punct sep :: tl =>
        pure (if lang == .kyaml then plain k else str k, sep, tl)
      | .quoted k :: .punct sep :: tl => pure (str k, sep, tl)
      | _ => throw "expected a map field"
    if sep != ':' && !(lang == .hcl && sep == '=') then throw "expected key/value separator"
    let (v,rest) ← readData lang n afterKey
    match rest with
    | .punct '}' :: tl => return ([(k,v)], tl)
    | .punct ',' :: tl =>
      let (vs,suffix') ← readDataMap lang n tl
      return ((k,v) :: vs, suffix')
    | _ =>
      if lang != .hcl then throw "expected ',' or '}' in map"
      let (vs,suffix') ← readDataMap lang n rest
      return ((k,v) :: vs, suffix')
end

private def hclLabels (ts : List Lexeme) : Except String (LexRest (List String)) :=
  let rec loop (rev : List String) : List Lexeme → Except String (LexRest (List String))
    | .punct '{' :: rest => .ok (rev.reverse,rest)
    | .atom label :: rest | .quoted label :: rest => loop (label :: rev) rest
    | _ => .error "expected a block label or '{'"
  loop [] ts

private def alterField (key : String) (f : Option Val → Except String Val) :
    List (Val × Val) → Except String (List (Val × Val))
  | [] => do return [(str key, ← f none)]
  | (k,v) :: rest => do
    if k.text == key then return (k, ← f (some v)) :: rest
    return (k,v) :: (← alterField key f rest)

private def insertHBlock (v : Val) (path : List String) (prev : Option Val) : Except String Val :=
  match path with
  | [] =>
    match prev with
    | none => .ok v
    | some (.seq xs _) => .ok (arr (xs ++ [v]))
    | some old => .ok (arr [old,v])
  | k :: ks => do
    let fields ← match prev with
      | none => pure []
      | some (.obj xs _) => pure xs
      | _ => throw "conflicting HCL block labels"
    return .obj (← alterField k (insertHBlock v ks) fields) {}

private def readHBody (nested : Bool) (fields : List (Val × Val)) : Nat → List Lexeme → Except String (LexRest Val)
  | _, [] => if nested then .error "unterminated HCL block" else .ok (.obj fields {}, [])
  | _, .punct '}' :: tl =>
    if nested then .ok (.obj fields {}, tl) else .error "unexpected closing brace"
  | 0, _ => .error "invalid HCL body"
  | n+1, .atom name :: tl => do
    if !ident .hcl name then throw ("invalid HCL identifier: " ++ name)
    match tl with
    | .punct '=' :: afterEq =>
      let (v,rest) ← readData .hcl n afterEq
      let fields' ← alterField name (fun old =>
        if old.isSome then .error ("duplicate HCL attribute: " ++ name) else .ok v) fields
      readHBody nested fields' n rest
    | _ =>
      let (labels, afterBrace) ← hclLabels tl
      let (v,rest) ← readHBody true [] n afterBrace
      let fields' ← alterField name (insertHBlock v labels) fields
      readHBody nested fields' n rest
  | _, _ => .error "expected an HCL attribute or block"

private def decodeHcl (file input : String) : Except String (List Item) := do
  let ts ← lexData .hcl input
  let (v,_) ← readHBody false [] (ts.length*2 + 2) ts
  return [{file, v}]

private def decodeK (file input : String) : Except String (List Item) := do
  let ts ← lexData .kyaml input
  let ts := match ts with | .atom "---" :: rest => rest | _ => ts
  if ts.isEmpty then return []
  let (v,rest) ← readData .kyaml (ts.length*2 + 2) ts
  if !rest.isEmpty && rest != [.atom "..."] then throw "unexpected tokens after KYAML value"
  return [{file, v}]

-- A data grammar for Lua input, not an interpreter. Tokens carry only literal
-- values, identifiers and punctuation; no call, load, operator dispatch or
-- access to a Lua environment is possible.
private inductive LuaTok where
  | name (s : String)
  | lit (v : Val)
  | sym (c : Char)

private abbrev LuaRest (α : Type) := α × List LuaTok

private def pushUtf8Rev (c : Char) (rev : List UInt8) : List UInt8 :=
  if c.toNat < 128 then UInt8.ofNat c.toNat :: rev
  else (String.singleton c).toUTF8.data.toList.reverse ++ rev

private def luaEscape : Char → Option Char
  | '\'' => some '\'' | '"' => some '"' | '\\' => some '\\'
  | 'a' => some (Char.ofNat 7) | 'b' => some (Char.ofNat 8)
  | 'f' => some (Char.ofNat 12) | 'v' => some (Char.ofNat 11)
  | 'n' | '\n' => some '\n' | 'r' => some '\r' | 't' => some '\t'
  | _ => none

private def luaString (q : Char) (fuel : Nat) (cs : Chars) : Except String (String × Chars) :=
  let rec loop (rev : List UInt8) : Nat → Chars → Except String (String × Chars)
    | 0, _ | _, [] => .error "unterminated Lua string"
    | n+1, '\\' :: d :: more => do
      if d == 'z' then loop rev n (more.dropWhile Char.isWhitespace)
      else if d == 'x' then
        let a :: b :: rest := more | throw "short hex escape"
        let x ← need (hexValue a) "invalid hex escape"
        let y ← need (hexValue b) "invalid hex escape"
        loop (UInt8.ofNat (x*16+y) :: rev) n rest
      else if d.isDigit then
        let ds := (more.take 2).takeWhile Char.isDigit
        let v ← need (digitsToNat 10 (d :: ds)) "invalid decimal escape"
        if v > 255 then throw "decimal escape exceeds one byte"
        loop (UInt8.ofNat v :: rev) n (more.drop ds.length)
      else if d == 'u' then
        let '{' :: rest := more | throw "expected '{' in Unicode escape"
        let (ds, tl) := spanC (fun c => (hexValue c).isSome) rest
        let '}' :: after := tl | throw "unterminated Unicode escape"
        let v ← need (digitsToNat 16 ds) "invalid Unicode escape"
        if v > 0x10ffff || (0xd800 ≤ v && v ≤ 0xdfff) then throw "invalid Unicode scalar value"
        loop (pushUtf8Rev (Char.ofNat v) rev) n after
      else
        let ch ← need (luaEscape d) ("unsupported escape: \\" ++ String.singleton d)
        loop (pushUtf8Rev ch rev) n more
    | n+1, c :: more => do
      if c == q then return (← utf8String rev.reverse, more)
      if c == '\n' then throw "newline in quoted Lua string"
      loop (pushUtf8Rev c rev) n more
  loop [] fuel cs

-- The caller has seen '['. The same long-bracket grammar delimits both
-- strings and block comments, including [=[ ... ]=] with arbitrary levels.
private def luaLongOpen (cs : Chars) : Option (Chars × Chars) := do
  let (eqs, rest) := spanC (· == '=') cs
  let '[' :: more := rest | none
  return (']' :: eqs ++ [']'], more)

private def luaSkipComment (cs : Chars) : Except String Chars := do
  if let '[' :: after := cs then
    if let some (stop,body) := luaLongOpen after then
      let (_,tl) ← need (untilSeq stop body) "unterminated block comment"
      return tl
  return cs.dropWhile (· != '\n')

-- Canonical decimal literals. An exponent is not an allocation size:
-- for large displacements keep the scientific representation.
private def luaDecimal (whole frac : Chars) (exponent : Int) : Val := Id.run do
  let ds := (whole ++ frac).dropWhile (· == '0')
  if ds.isEmpty then return num 0
  let sig := (ds.reverse.dropWhile (· == '0')).reverse
  let power := exponent - Int.ofNat frac.length + Int.ofNat (ds.length - sig.length)
  let point := power + Int.ofNat sig.length
  if power >= 0 && power <= 32 then
    return .scalar (String.ofList (sig ++ List.replicate power.toNat '0')) {tag := "!!int"}
  let spelling := if power < 0 && point > 0 then
      String.ofList (sig.take point.toNat ++ '.' :: sig.drop point.toNat)
    else if point <= 0 && point >= -6 then
      String.ofList (['0','.'] ++ List.replicate (-point).toNat '0' ++ sig)
    else
      let mant := if sig.length == 1 then sig else sig.take 1 ++ '.' :: sig.drop 1
      String.ofList mant ++ "e" ++ toString (point-1)
  return .scalar spelling {tag := "!!float"}

private def luaNumber (cs : Chars) : Except String (Val × Chars) := do
  if let '0' :: x :: after := cs then
    if x == 'x' || x == 'X' then
      let (ds,tl) := spanC (fun c => (hexValue c).isSome) after
      if ds.isEmpty then throw "expected hexadecimal digits"
      return (num (ds.foldl (fun n c => n*16 + (hexValue c).getD 0) 0 : Nat), tl)
  let (whole,r) := spanC Char.isDigit cs
  let (frac,r) := match r with
    | '.' :: rest => spanC Char.isDigit rest
    | _ => ([],r)
  if whole.isEmpty && frac.isEmpty then throw "expected decimal digits"
  let (exponent,tl) ← match r with
    | 'e' :: rest | 'E' :: rest => do
      let (neg,rest) := match rest with
        | '-' :: ds => (true,ds)
        | '+' :: ds => (false,ds)
        | ds => (false,ds)
      let (ds,tl) := spanC Char.isDigit rest
      let e ← need (String.ofList ds).toNat? "expected exponent digits"
      pure (if neg then -(Int.ofNat e) else Int.ofNat e, tl)
    | tl => pure (0,tl)
  return (luaDecimal whole frac exponent, tl)

private def lexLua (input : String) : Except String (List LuaTok) :=
  let rec loop (rev : List LuaTok) : Nat → Chars → Except String (List LuaTok)
    | _, [] => .ok rev.reverse
    | 0, _ => .error "invalid Lua token"
    | n+1, '-' :: '-' :: cs => do
      let rest ← luaSkipComment cs
      loop rev n rest
    | n+1, c :: cs => do
      if c.isWhitespace then loop rev n cs
      else if c == '"' || c == '\'' then
        let (s,rest) ← luaString c (n+1) cs
        loop (.lit (str s) :: rev) n rest
      else if c == '[' then
        if let some (stop,body) := luaLongOpen cs then
          let (raw,tl) ← need (untilSeq stop body) "unterminated long string"
          let raw := match raw with | '\n' :: rest => rest | _ => raw
          loop (.lit (str (String.ofList raw)) :: rev) n tl
        else loop (.sym c :: rev) n cs
      else if c.isAlpha || c == '_' then
        let (ds,rest) := spanC (fun x => x.isAlphanum || x == '_') cs
        let tok := match String.ofList (c :: ds) with
          | "true" => LuaTok.lit (boolV true)
          | "false" => .lit (boolV false)
          | "nil" => .lit nullV
          | name => .name name
        loop (tok :: rev) n rest
      else if c.isDigit || (c == '.' && cs.head?.any Char.isDigit) then
        let (v,rest) ← luaNumber (c :: cs)
        if rest.head?.any (fun x => x.isAlpha || x == '_') then throw "malformed numeral"
        loop (.lit v :: rev) n rest
      else if "{}],;=()-.".toList.contains c then loop (.sym c :: rev) n cs
      else throw ("unexpected character: " ++ String.singleton c)
  let cs := ((input.replace "\r\n" "\n").replace "\r" "\n").toList
  let cs := match cs with | '\uFEFF' :: rest => rest | _ => cs
  loop [] (cs.length+1) cs

-- Do not allocate up to the largest numeric index. Keep the keys that were
-- actually written, and remember their first insertion order separately.
private structure LuaTable where
  slots : Std.HashMap (String × String) (Option Val) := {}
  orderRev : List Val := []

private def LuaTable.put (t : LuaTable) (k v : Val) : LuaTable :=
  let id' := (k.tag,k.text)
  if v.tag == "!!null" then
    if t.slots.contains id' then {t with slots := t.slots.insert id' none} else t
  else
    let keys := if t.slots.contains id' then t.orderRev else k :: t.orderRev
    ⟨t.slots.insert id' (some v), keys⟩

private def arrayIndex (k : Val) : Option Nat := do
  if k.tag != "!!int" then none else
    let i ← k.text.toNat?
    if i == 0 then none else some i

private def LuaTable.finish (t : LuaTable) : Val := Id.run do
  let fields := t.orderRev.reverse.filterMap fun k =>
    (t.slots.getD (k.tag,k.text) none).map fun v => (k,v)
  let indexed := fields.filterMap fun kv => (arrayIndex kv.1).map (fun i => (i,kv))
  let sorted := indexed.mergeSort fun a b => a.1 <= b.1
  let others := fields.filter fun kv => (arrayIndex kv.1).isNone
  if others.isEmpty && sorted.zipIdx.all (fun (kv,n) => kv.1 == n+1) then
    return arr (sorted.map fun kv => kv.2.2)
  return .obj (sorted.map Prod.snd ++ others) {}

mutual
private def luaValue : Nat → List LuaTok → Except String (LuaRest Val)
  | 0, _ => .error "invalid Lua literal"
  | _+1, .lit v :: rest => .ok (v,rest)
  | n+1, .sym '{' :: rest => luaFields 1 {} n rest
  | n+1, .sym '(' :: rest => do
    let (v, after) ← luaValue n rest
    let .sym ')' :: tl := after | throw "expected ')'"
    return (v,tl)
  | n+1, .sym '-' :: rest => do
    let (v,tl) ← luaValue n rest
    if v.tag != "!!int" && v.tag != "!!float" then throw "expected a numeric literal after '-'"
    let s := if v.text == "0" then "0"
      else if v.text.startsWith "-" then (v.text.drop 1).toString else "-" ++ v.text
    return (.scalar s v.ann,tl)
  | _, _ => .error "expected a Lua literal"

private def luaFields (next : Nat) (t : LuaTable) : Nat → List LuaTok → Except String (LuaRest Val)
  | _, .sym '}' :: tl => .ok (t.finish,tl)
  | _, [] => .error "unterminated Lua table"
  | 0, _ => .error "invalid Lua table"
  | n+1, ts => do
    let (key, rhs, next') ← match ts with
      | .name name :: .sym '=' :: tl => do
        if !ident .lua name then throw ("invalid field name: " ++ name)
        pure (str name, tl, next)
      | .sym '[' :: tl => do
        let (k,r) ← luaValue n tl
        if k.kind != "scalar" || k.tag == "!!null" then throw "expected a non-nil scalar Lua table key"
        let .sym ']' :: .sym '=' :: right := r | throw "expected ']=' after Lua table key"
        pure (k,right,next)
      | _ => pure (num next, ts, next+1)
    let (v,rest) ← luaValue n rhs
    let t' := t.put key v
    match rest with
    | .sym '}' :: tl => return (t'.finish,tl)
    | .sym ',' :: tl | .sym ';' :: tl => luaFields next' t' n tl
    | _ => throw "expected ',', ';' or '}' after Lua table field"
end

private def luaValues : Nat → List LuaTok → Except String (LuaRest (List Val))
  | 0, _ => .error "missing Lua value"
  | n+1, ts => do
    let (v, rest) ← luaValue n ts
    match rest with
    | .sym ',' :: more =>
      let (vs,tl) ← luaValues n more
      return (v :: vs,tl)
    | tl => return ([v],tl)

private def luaGlobalName : List LuaTok → Except String (LuaRest Val)
  | .name "_G" :: .sym '[' :: .lit k :: .sym ']' :: rest =>
    if k.tag == "!!str" then .ok (k,rest) else .error "expected a string global name"
  | .name "_G" :: .sym '.' :: .name name :: rest
  | .name name :: rest =>
    if ident .lua name then .ok (str name,rest) else .error "expected a global name"
  | _ => .error "expected a literal return or a global binding"

private def luaNames : Nat → List LuaTok → Except String (LuaRest (List Val))
  | 0, _ => .error "expected a global name"
  | n+1, ts => do
    let (name,rest) ← luaGlobalName ts
    match rest with
    | .sym '=' :: tl => return ([name],tl)
    | .sym ',' :: more =>
      let (names,tl) ← luaNames n more
      return (name :: names,tl)
    | _ => throw "expected '=' in global binding"

private def bindGlobals (t : LuaTable) : List Val → List Val → LuaTable
  | [], _ => t
  | k :: ks, [] => bindGlobals (t.put k nullV) ks []
  | k :: ks, v :: vs => bindGlobals (t.put k v) ks vs

private def terminators (ts : List LuaTok) := ts.all fun | .sym ';' => true | _ => false

private def luaDocument (globals : LuaTable) : Nat → List LuaTok → Except String Val
  | _, [] => .ok globals.finish
  | 0, _ => .error "invalid Lua document"
  | n+1, .sym ';' :: rest => luaDocument globals n rest
  | n+1, .name "return" :: rest => do
    if terminators rest then return globals.finish
    let (vs,tl) ← luaValues n rest
    if !terminators tl then throw "unexpected tokens after returned literals"
    return vs.head?.getD nullV
  | n+1, ts => do
    let (names,rhs) ← luaNames n ts
    let (vs,tl) ← luaValues n rhs
    luaDocument (bindGlobals globals names vs) n tl

private def decodeLua (file input : String) : Except String (List Item) := do
  let err (s : String) := "invalid Lua: " ++ s
  let ts ← (lexLua input).mapError err
  let v ← (luaDocument {} (ts.length*2+4) ts).mapError err
  return [{file, v}]

private def oneString (file value : String) : List Item :=
  [{v := str value, file}]

def parse (cfg : Settings) (fmt file input : String) : Except String (List Item) :=
  match fmt.toLower with
  | "xml" | "x" => decodeXml cfg file input
  | "lua" | "l" => decodeLua file input
  | "hcl" | "h" => decodeHcl file input
  | "kyaml" | "ky" | "k" => decodeK file input
  | "base64" | "b64" => (b64Decode input).map (oneString file)
  | "uri" | "u" => (uriDecode input).map (oneString file)
  | _ => .error ("unsupported input format: " ++ fmt)

private def stringCodec (name hint : String) (encode : String → String) (v : Val) : Except String String :=
  match v with
  | .scalar s _ => if v.tag == "!!str" then .ok (encode s) else .error msg
  | _ => .error msg
where
  msg := "cannot encode " ++ v.tag ++ " as " ++ name ++ ", can only operate on strings" ++ hint

def render (cfg : Settings) (fmt : String) (v : Val) : Except String String :=
  match fmt.toLower with
  | "xml" | "x" => encodeXml cfg v
  | "lua" | "l" => encodeLua cfg v
  | "kyaml" | "ky" | "k" => literal {lang := .kyaml, tab := spaces (ind cfg)} "" v
  | "hcl" | "h" => encodeHcl cfg v
  | "base64" | "b64" => stringCodec "base64" "" b64Encode v
  | "uri" | "u" => stringCodec "URI"
      ". Please first pipe through another encoding operator to convert the value to a string" uriEncode v
  | _ => .error ("unsupported output format: " ++ fmt)

end Yq.OtherFmt
