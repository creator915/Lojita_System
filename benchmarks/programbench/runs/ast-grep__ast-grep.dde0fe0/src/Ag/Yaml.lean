import Std
namespace Ag.Yaml

inductive Val
  | str (s : String)
  | atom (s : String)
  | nil
  | obj (xs : List (String × Val))
  | arr (xs : List Val)
  deriving Inhabited

def Val.pairs : Val → List (String × Val) | .obj xs => xs | _ => []
def Val.items : Val → List Val | .arr xs => xs | _ => []
def Val.get? (v : Val) (k : String) := (v.pairs.lookup k)
def Val.get (v : Val) (k : String) := (v.get? k).getD .nil
def Val.has (v : Val) (k : String) := (v.get? k).isSome
def Val.scalar : Val → String | .str s | .atom s => s | _ => ""
def Val.string? : Val → Option String | .str s => some s | _ => none
def Val.map? : Val → Bool | .obj _ => true | _ => false
def Val.seq? : Val → Bool | .arr _ => true | _ => false
def Val.null? : Val → Bool | .nil => true | .atom s => s.toLower == "null" || s == "~" | _ => false

def trim (s : String) : String := s.trimAscii.toString
def fromChars := String.ofList
def stripL (s : String) := s.trimAsciiStart.toString
private def white (c : Char) := c == ' ' || c == '\t' || c == '\r' || c == '\n'

private def skipSpace (cs : List Char) := cs.dropWhile white

private def hexDigit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48)
  else if c.toLower >= 'a' && c.toLower <= 'f' then some (c.toLower.toNat - 87)
  else none

private def qPartsGo (quote : Char) : Nat → List Char → List Char → Except String (String × List Char)
  | 0, _, _ | _, _, [] => .error "quoted"
  | n+1, acc, c :: cs => do
    if c == quote then
      if c == '\'' && cs.head? == some '\'' then qPartsGo quote n ('\'' :: acc) (cs.drop 1)
      else return (fromChars acc.reverse,cs)
    else if c == '\\' && quote == '"' then
      let b :: rest := cs | throw "quoted"
      if "uxU".toList.contains b then
        let len := if b == 'x' then 2 else if b == 'u' then 4 else 8
        let digits := (rest.take len).filterMap hexDigit
        unless digits.length == len do throw ("hex:" ++ toString rest.length)
        let h := digits.foldl (fun a d => a * 16 + d) 0
        qPartsGo quote n (Char.ofNat h :: acc) (rest.drop len)
      else
        let val := match b with
          | 'n' => some '\n' | 'r' => some '\r' | 't' => some '\t' | '0' => some '\x00'
          | 'b' => some '\x08' | 'f' => some '\x0c' | 'v' => some '\x0b' | 'a' => some '\x07'
          | 'e' => some '\x1b' | 'N' => some (Char.ofNat 0x85) | '_' => some (Char.ofNat 0xa0)
          | 'L' => some (Char.ofNat 0x2028) | 'P' => some (Char.ofNat 0x2029)
          | ' ' | '"' | '\\' | '/' | '\t' => some b
          | _ => none
        let some v := val | throw ("escape:" ++ toString (rest.length + 2))
        qPartsGo quote n (v :: acc) rest
    else qPartsGo quote n (c::acc) cs

private def qParts (quote : Char) (acc cs : List Char) := qPartsGo quote (cs.length+1) acc cs

private def scanSep (acc : List Char) (quoted : Option Char) (escaped : Bool)
    (prevWhite : Bool) (sep : Bool) : List Char → (String × Option String)
  | [] => (fromChars acc.reverse, none)
  | c :: cs =>
    match quoted with
    | some q =>
      scanSep (c :: acc) (if !escaped && c == q then none else some q)
        (q == '"' && !escaped && c == '\\') (white c) sep cs
    | none =>
      if !sep && c == '#' && prevWhite then (fromChars acc.reverse, some "")
      else if sep && c == ':' && (cs.isEmpty || cs.head?.any white) then
        (fromChars acc.reverse, some (fromChars cs))
      else
        let atStart := prevWhite || acc.head?.any (fun t => t == ':' || t == ',' || t == '{' || t == '[')
        scanSep (c :: acc) (if atStart && (c == '"' || c == '\'') then some c else none)
          false (white c) sep cs

private def splitPair (s : String) : Option (String × String) :=
  let (k, v) := scanSep [] none false true true s.toList
  v.map (fun t => (trim k, stripL t))

private def withoutComment (s : String) := trim (scanSep [] none false true false s.toList).1

private def plain (s : String) : Val :=
  let floatLike := s.toList.any Char.isDigit && s.toList.all (fun c => c.isDigit || ".+-eE".toList.contains c) &&
    ((s.splitOn ".").length == 2 || (s.toLower.splitOn "e").length == 2)
  if s.isEmpty then .nil
  else if ["true", "false","null","~",".nan",".inf","-.inf"].contains s.toLower || s.toInt?.isSome || floatLike then .atom s
  else .str s

private def keyText (s : String) : String :=
  match (trim s).toList with
  | c :: cs => if (c == '"' || c == '\'') then
          ((qParts c [] cs).toOption.map Prod.fst).getD s else trim s
  | [] => ""

private def flowPlain (cs : List Char) : Val × List Char :=
  let (left, rest) := cs.span fun c => c != ',' && c != '}' && c != ']'
  (plain (trim (fromChars left)), rest)

private def flowKey (cs : List Char) : Except String (String × List Char) := do
  let cs := skipSpace cs
  let (k, cs) ← match cs with
    | '"' :: ys => qParts '"' [] ys
    | '\'' :: ys => qParts '\'' [] ys
    | _ =>
      let (a,b) := cs.span (fun c => c != ':' && c != ',' && c != '}')
      pure (trim (fromChars a), b)
  match skipSpace cs with
  | ':' :: ys => return (k, skipSpace ys)
  | _ => throw "flowKey"

mutual
private def flowVal : Nat → List Char → Except String (Val × List Char)
  | 0, _ => .error "flow"
  | n+1, cs => do
    match skipSpace cs with
    | '{' :: ys => flowMap n [] ys
    | '[' :: ys => flowList n [] ys
    | '"' :: ys => let (s,t) ← qParts '"' [] ys; return (.str s,t)
    | '\'' :: ys => let (s,t) ← qParts '\'' [] ys; return (.str s,t)
    | [] => throw "flow"
    | ys => return flowPlain ys
private def flowList : Nat → List Val → List Char → Except String (Val × List Char)
  | 0, _, _ => .error "flow"
  | n+1, acc, cs => do
    match skipSpace cs with
    | ']' :: ys => return (.arr acc.reverse, ys)
    | ys =>
      let (v,rest) ← flowVal n ys
      match skipSpace rest with
      | ',' :: zs => flowList n (v :: acc) zs
      | ']' :: zs => return (.arr (v :: acc).reverse, zs)
      | _ => throw "flowList"
private def flowMap : Nat → List (String × Val) → List Char → Except String (Val × List Char)
  | 0, _, _ => .error "flow"
  | n+1, acc, cs => do
    match skipSpace cs with
    | '}' :: ys => return (.obj acc.reverse,ys)
    | ys =>
      let (k,t) ← flowKey ys
      let (v,t) ← flowVal n t
      match skipSpace t with
      | ',' :: zs => flowMap n ((k,v)::acc) zs
      | '}' :: zs => return (.obj ((k,v)::acc).reverse,zs)
      | _ => throw "flowMap"
end

private def leaf (s : String) : Except String Val := do
  if ["[","{","\"","'"].any (fun p : String => s.startsWith p) then
    let (v,rest) ← flowVal (2 * s.length + 8) s.toList
    if !(skipSpace rest).isEmpty then throw "trailing"
    return v
  return plain s

structure Ln where
  ind : Nat
  body : String
  no : Nat
  block? : Option String := none
  eofNo : Nat := 1
  eofCol : Nat := 1
  deriving Inhabited, Repr

private def indent (s : String) := (s.toList.takeWhile (· == ' ')).length
private def dash (s : String) := s == "-" || s.startsWith "- " || s.startsWith "-\t"
private def afterDash (s : String) := stripL (s.drop 1).toString

private def foldBlock : List String → String
  | [] => ""
  | [s] => s ++ "\n"
  | s :: t :: rest =>
    let sep := if s.isEmpty || s.startsWith " " || t.startsWith " " then "\n" else if t.isEmpty then "" else " "
    s ++ sep ++ foldBlock (t :: rest)

private def inBlock (d : Nat) (s : String) := (trim s).isEmpty || indent s > d

private def mkLines (finalLF : Bool) (fuel : Nat) (no : Nat) (ls : List String) : List Ln :=
  match fuel,ls with
  | n+1, raw :: rest =>
    let t := withoutComment raw
    let i := indent raw
    if t.isEmpty then mkLines finalLF n (no+1) rest
    else
      let content := if dash t then afterDash t else t
      let v := ((splitPair content).map Prod.snd).getD content
      if ["|",">","|-",">-","|+",">+"].contains v then
        let threshold := if dash t && (splitPair content).isSome then i+2 else i
        let (part,remain) := rest.span (inBlock threshold)
        let d := ((part.find? (fun x => !(trim x).isEmpty)).map indent).getD (threshold + 1)
        let lines := part.map (fun x => (x.drop d).toString)
        let block := if v.startsWith "|" then String.join (lines.map (· ++ "\n")) else foldBlock lines
        let block := if remain.isEmpty && !finalLF then (block.dropEnd 1).toString else block
        let core := (block.dropEndWhile (· == '\n')).toString
        let s := if v.endsWith "-" then core else if v.endsWith "+" then block else
          if core.isEmpty || !block.endsWith "\n" then core else core ++ "\n"
        ⟨i,t,no,some s,1,1⟩ :: mkLines finalLF n (no+1+part.length) remain
      else ⟨i,t,no,none,1,1⟩ :: mkLines finalLF n (no+1) rest
  | _,_ => []

private def badAt (l : Ln) (s : String) :=
  s ++ " at line " ++ toString l.no ++ " column " ++ toString (l.ind + 1)

private def flowLike (s : String) := ["[","{","\"","'"].any (fun p : String => s.startsWith p)
private def location (no col : Nat) := " at line " ++ toString no ++ " column " ++ toString col

private def parseLeaf (l : Ln) (s : String) (rest : List Ln) : Except String Val := do
  match l.block? with
  | some b => return .str b
  | none =>
    let col := l.ind + (l.body.length - s.length) + 1
    let joined := trim <| String.intercalate " " (s :: rest.map Ln.body)
    if !flowLike s then
      for (no,st,txt) in ((l.no,col,s) :: rest.map (fun a => (a.no,a.ind+1,a.body))) do
        if let some (_,value) := splitPair txt then
          let pre := txt.toList.take (txt.length - value.length)
          let idx := ((fromChars pre).trimAsciiEnd).length
          throw ("mapping values are not allowed in this context" ++ location no (st+idx-1))
    match leaf joined with
    | .ok v => return v
    | .error e =>
      let eof := location l.eofNo l.eofCol
      let next := location (if l.eofCol == 1 then l.eofNo else l.eofNo+1) 1
      let quoteCol := col + joined.toList.findIdx (fun c => c == '"' || c == '\'')
      if e == "quoted" then
        throw ("found unexpected end of stream" ++ eof ++ ", while scanning a quoted scalar" ++ location l.no quoteCol)
      if e.startsWith "escape:" || e.startsWith "hex:" then
        let n := (((e.splitOn ":").getLast?.getD "").toNat?).getD 0
        let why := if e.startsWith "escape:" then "found unknown escape character" else "did not find expected hexadecimal number"
        throw (why ++ location l.no (col + joined.length - n) ++ ", while parsing a quoted scalar" ++ location l.no quoteCol)
      if e == "flowList" then throw ("did not find expected ',' or ']'" ++ next ++ ", while parsing a flow sequence" ++ location l.no col)
      if e == "flowMap" then throw ("did not find expected ',' or '}'" ++ next ++ ", while parsing a flow mapping" ++ location l.no col)
      throw ("did not find expected node content" ++ next ++ ", while parsing a flow node")

private def childLine (l : Ln) (t : String) : Ln :=
  { l with ind := l.ind + (l.body.length - t.length), body := t }

mutual
private def blockVal : Nat → List Ln → Except String Val
  | _, [] => .ok .nil
  | 0, _ => .error "excessive nesting"
  | n+1, l :: ls =>
    if dash l.body then blockSeq n [] (l :: ls)
    else if (splitPair l.body).isSome && !(l.body.startsWith "{" || l.body.startsWith "[") then blockMap n [] (l :: ls)
    else parseLeaf l l.body ls
private def blockSeq : Nat → List Val → List Ln → Except String Val
  | _, acc, [] => .ok (.arr acc.reverse)
  | 0, _, _ => .error "excessive nesting"
  | n+1, acc, l :: ls => do
    if !dash l.body then throw (badAt l "did not find expected '-' indicator")
    let t := afterDash l.body
    let (part,remain) := ls.span (fun x => x.ind > l.ind)
    let v ← if t.isEmpty then blockVal n part else blockVal n (childLine l t :: part)
    blockSeq n (v :: acc) remain
private def blockMap : Nat → List (String × Val) → List Ln → Except String Val
  | _, acc, [] => .ok (.obj acc.reverse)
  | 0, _, _ => .error "excessive nesting"
  | n+1, acc, l :: ls => do
    let some (k,s) := splitPair l.body | throw (badAt l "could not find expected ':'")
    let (part,remain) := ls.span (fun x => x.ind > l.ind || (s.isEmpty && x.ind == l.ind && dash x.body))
    if k.isEmpty then throw ("did not find expected key" ++ (if l.no == 1 && l.ind == 0 then "" else location l.no (l.ind+1)) ++ ", while parsing a block mapping")
    if let some first := part.head? then
      if s.isEmpty && part.any (fun ln => ln.ind < first.ind) then
        let bad := (part.find? (fun ln => ln.ind < first.ind)).getD first
        throw ("did not find expected key" ++ location bad.no (bad.ind+1) ++ ", while parsing a block mapping")
    let v ← if s.isEmpty then blockVal n part else parseLeaf l s part
    blockMap n ((keyText k,v)::acc) remain
end

private def flowDepth (s : String) : Bool := Id.run do
  let mut depth := 0
  let mut q := none
  let mut esc := false
  for c in s.toList do
    if let some quote := q then
      if esc then esc := false
      else if quote == '"' && c == '\\' then esc := true
      else if c == quote then q := none
    else if c == '"' || c == '\'' then q := some c
    else if c == '{' || c == '[' then depth := depth+1
    else if c == '}' || c == ']' then depth := depth-1
  return q.isSome || depth > 0

private def lineValue (l : Ln) :=
  let rest := if dash l.body then afterDash l.body else l.body
  if flowLike rest then rest else ((splitPair rest).map Prod.snd).getD rest

private def joinFlows : Nat → List Ln → List Ln
  | 0,ls => ls
  | _,[] => []
  | n+1,l::ls =>
    let v := lineValue l
    if l.block?.isNone && flowLike v && flowDepth v then
      match ls with
      | [] => [l]
      | x :: rest => joinFlows n ({l with body := l.body ++ " " ++ x.body} :: rest)
    else l :: joinFlows n ls

def parseLines (lines : List String) (firstLine := 1) (finalLF := true) : Except String Val :=
  let ls := mkLines finalLF (lines.length+1) firstLine lines
  let eof := if finalLF then firstLine + lines.length else firstLine + lines.length - 1
  let eCol := if finalLF then 1 else (lines.getLast?.getD "").length+1
  let ls := joinFlows (ls.length+1) <| ls.map (fun l => {l with eofNo := eof,eofCol := eCol})
  blockVal (4 * ls.length + 4) ls

private def docsGo (index first : Nat) (acc : List (Nat × List String)) (buf : List String) :
    List String → List (Nat × List String)
  | [] => ((first,buf.reverse)::acc).reverse
  | s :: ls =>
    let t := withoutComment s
    if indent s == 0 && t == "---" then
      let a := if first == 1 && buf.all (fun b => (withoutComment b).isEmpty) then acc else (first,buf.reverse)::acc
      docsGo (index+1) (index+1) a [] ls
    else if indent s == 0 && t == "..." then docsGo (index+1) first acc buf ls
    else docsGo (index+1) first acc (s::buf) ls

def documents (s : String) : List (Nat × Except String Val) :=
  let src := (s.replace "\r\n" "\n")
  let raw := src.splitOn "\n"
  let raw := if src.endsWith "\n" then raw.dropLast else raw
  (docsGo 1 1 [] [] raw).map fun (no,ls) =>
    (no + (ls.takeWhile (fun l => (withoutComment l).isEmpty)).length, parseLines ls no (no + ls.length <= raw.length || src.endsWith "\n"))

def docs (s : String) := (documents s).map Prod.snd

end Ag.Yaml
