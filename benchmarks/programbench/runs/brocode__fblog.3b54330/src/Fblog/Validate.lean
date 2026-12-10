import Fblog.Types
namespace Fblog.Validate

open Fblog.Types

def repeated (n : Nat) (c : Char) := String.ofList (List.replicate n c)

def segment (src : String) (line col : Nat) : String := Id.run do
  let lines := (src.splitOn "\n").toArray
  let count := lines.size - (if src.endsWith "\n" then 1 else 0)
  let mut out := ""
  for i in [line-3:min count (line+4)] do
    let s := (lines[i]?.getD "").dropEndWhile (· == '\r') |>.toString
    let label := toString i
    out := out ++ repeated (4-label.length) ' ' ++ label ++ " | " ++ s ++ "\n"
    if i + 1 == line then
      out := out ++ "     |" ++ repeated (min col s.length) '-' ++
        (if col < s.length then "^" ++ repeated (s.length - col - 1) '-' else "") ++ "\n"
  return out

def templateMsg (name fmt reason : String) (pos : Nat) : String :=
  let before := String.ofList (fmt.toList.take pos)
  let ls := before.splitOn "\n"
  let line := ls.length
  let col := (ls.getLast?.getD "").length + 1
  "Template invalid: TemplateError { reason: " ++ reason ++ ", template_name: Some(" ++ quote name ++
  "), line_no: Some(" ++ toString line ++ "), column_no: Some(" ++ toString col ++
  "), segment: Some(" ++ quote (segment fmt line col) ++ ") }"

def ident := "expected identifier, subexpression, leading_tilde_to_omit_whitespace, or path_inline"
def moreParam := "expected identifier, helper_parameter, or trailing_tilde_to_omit_whitespace"
def moreBlock := "expected identifier, helper_parameter, block_param, or trailing_tilde_to_omit_whitespace"
def moreBody (afterElse : Bool) := "expected escape, expression, html_expression, decorator_expression, partial_expression, " ++
  (if afterElse then "" else "invert_tag, invert_chain_tag, ") ++
  "helper_block_start, helper_block_end, decorator_block_start, partial_block_start, raw_block_start, hbs_comment, or hbs_comment_compact"

abbrev Fault := Nat × String
def syntaxErr (n : Nat) (s : String) : Option Fault := some (n, "InvalidSyntax(" ++ quote s ++ ")")

def readBody (del : List Char) : List Char → List Char → Option Char → Bool → List Char × List Char × Bool
  | [], acc, _, _ => (acc.reverse, [], false)
  | c :: cs, acc, q, esc =>
    if q.isNone && del.isPrefixOf (c::cs) then (acc.reverse, (c::cs).drop del.length,true)
    else
      let q' := match q with
        | some qc => if !esc && qc == c then none else q
        | none => if c == '"' || c == '\'' then some c else none
      readBody del cs (c::acc) q' (q.isSome && !esc && c == '\\')

def helperName (s : String) := String.ofList (s.toList.takeWhile fun c => !(c.isWhitespace || c == '(' || c == '~'))

def balancedArgs (s : List Char) : Bool :=
  let (depth,_,_) := s.foldl (fun (st : Nat × Option Char × Bool) c =>
    let (d,q,esc) := st
    match q with
    | some qc => if esc then (d,q,false) else if c == '\\' then (d,q,true) else (d,if c == qc then none else q,false)
    | none => if c == '(' then (d+1,none,false) else if c == ')' then (d-1,none,false)
              else (d,if c == '"' || c == '\'' then some c else none,false)) (0,none,false)
  depth == 0

def scan : Nat → List Char → Nat → List (String × Bool) → Option Fault
  | 0, _, _, _ => none
  | _+1, [], pos, blocks => match blocks with | [] => none | b::_ => syntaxErr pos (moreBody b.2)
  | n+1, '\\' :: '{' :: '{' :: rest, pos, blocks => scan n rest (pos+3) blocks
  | n+1, '{' :: '{' :: cs, pos, blocks =>
    let (beginPos,del,src) := match cs with
      | '{'::rest => (pos+3,['}','}','}'],rest)
      | _ => (pos+2,['}','}'],cs)
    let (body,rest,closed) := readBody del src [] none false
    let content := String.ofList body
    let s := (content.trimAscii.toString.dropWhile (· == '~') |>.toString).trimAscii.toString
    let start := beginPos + (body.takeWhile Char.isWhitespace).length
    let stop := beginPos + body.length
    let nextPos := stop + del.length
    if s.isEmpty || s == "." || s.startsWith "\"" || s.startsWith "'" then syntaxErr start ident
    else if s.startsWith "!" then if closed then scan n rest nextPos blocks else syntaxErr start ident
    else if s.startsWith "/" then
      match blocks with
      | [] => syntaxErr start ident
      | (openName,_)::bs =>
        let nm := helperName ((s.drop 1).trimAscii.toString)
        if !closed then syntaxErr stop "expected trailing_tilde_to_omit_whitespace"
        else if nm != openName then some (pos, "MismatchingClosedHelper(" ++ quote openName ++ ", " ++ quote nm ++ ")")
        else scan n rest nextPos bs
    else if s == "else" || s == "^" then
      match blocks with
      | (b,false)::bs => scan n rest nextPos ((b,true)::bs)
      | _ => syntaxErr start "unexpected invert_tag_item; expected leading_tilde_to_omit_whitespace"
    else if s.startsWith "#" then
      let nm := helperName ((s.drop 1).trimAscii.toString)
      if nm.isEmpty then syntaxErr stop "expected identifier"
      else if !closed then syntaxErr stop moreBlock
      else scan n rest nextPos ((nm,false)::blocks)
    else if !closed then
      if s.endsWith "(" then syntaxErr stop "expected identifier or path_inline"
      else if del.length == 3 && s.endsWith "}}" then syntaxErr (stop - 1) "expected trailing_tilde_to_omit_whitespace"
      else syntaxErr stop moreParam
    else if s.endsWith "=" then syntaxErr stop "expected helper_parameter"
    else if !balancedArgs body && !s.contains "[" then syntaxErr stop "expected identifier or helper_parameter"
    else scan n rest nextPos blocks
  | n+1, _::cs, pos, bs => scan n cs (pos+1) bs

def checkTemplate (name s : String) : Option String :=
  if s == defaultMain || s == defaultAdditional || !s.contains "{{" ||
     s.contains "{{{{" || s.contains "{{!--" || s.contains "{{#" && (s.contains "#>" || s.contains "#*" || s.contains "#[") then none
  else (scan (s.length+1) s.toList 0 []).map fun (p,m) => templateMsg name s m p

def templates (o : Opts) : Option (String × String) :=
  match checkTemplate "main_line" o.mainFmt with
  | some m => some ("src/template.rs:96:65",m)
  | none => (checkTemplate "additional_value" o.additionalFmt).map fun m => ("src/template.rs:99:10",m)

def placeholder (o : Opts) : Option (String × String) :=
  match o.placeholderFormat with
  | some f => if f.contains "key" then none else some ("src/main.rs:68:23","Invalid placeholder format: The identifier `key` is missing")
  | none => none

end Fblog.Validate
