import Htmlq.Types
import Htmlq.Entities
namespace Htmlq.Tokenizer

open Htmlq.Types

abbrev Attrs := List (String × String)
inductive Token where
  | start (tag : String) (attrs : Attrs) (selfClose : Bool)
  | stop (tag : String)
  | chars (data : String)
  | comment (data : String)
  | doctype (name payload : String) (quirks : Bool)
  | ignore
  deriving Inhabited, Repr

def clean (c : Char) := if c.toNat == 0 then '�' else c

private def crlf (c : Char) := if c == '\r' then '\n' else c

private def lines : List Char → List Char → List Char
  | [], acc => acc.reverse
  | '\r'::'\n'::cs, acc => lines cs ('\n'::acc)
  | c::cs, acc => lines cs (c::acc)

def input (s : String) : List Char :=
  match s.toList with
  | c::cs => lines (if c.toNat == 0xfeff then cs else c::cs) []
  | [] => []

private def gather (p : Char → Bool) : List Char → List Char → String × List Char
  | [], acc => (String.ofList acc.reverse, [])
  | c::cs, acc =>
    if p c then gather p cs (c::acc) else (String.ofList acc.reverse, c::cs)

private def eat (foldCase : Bool) : List Char → List Char → Option (List Char)
  | [], cs => some cs
  | _::_, [] => none
  | x::xs, c::cs =>
    if (if foldCase then c.toLower else c) == x then eat foldCase xs cs else none

private def delim (c : Char) := asciiWhite c || c == '>' || c == '/'
private def keepAttr (acc : Attrs) (name value : String) : Attrs :=
  if acc.any (fun p => p.1 == name) then acc else (name,value)::acc

private def bareValue : Nat → List Char → List Char → String × List Char
  | 0, _, acc | _+1, [], acc => (String.ofList acc.reverse, [])
  | n+1, '&'::cs, acc =>
    match Entities.reference true cs with
    | some (s, tail) => bareValue n tail (s.toList.reverse ++ acc)
    | none => bareValue n cs ('&'::acc)
  | n+1, c::cs, acc =>
    if asciiWhite c || c == '>' then (String.ofList acc.reverse, c::cs)
    else bareValue n cs (clean c :: acc)

private def attrsLoop : Nat → List Char → Attrs → Option (Attrs × Bool × List Char)
  | 0, _, _ => none
  | n+1, cs, acc =>
    match cs.dropWhile asciiWhite with
    | [] => none
    | '>' :: rest => some (acc.reverse,false,rest)
    | '/' :: '>' :: rest => some (acc.reverse,true,rest)
    | '/' :: rest => attrsLoop n rest acc
    | c :: rest =>
      let (name,tail) := gather (fun x => !delim x && x != '=') rest [c]
      let name := (name.map clean).map Char.toLower
      match tail.dropWhile asciiWhite with
      | '=' :: vs =>
        match vs.dropWhile asciiWhite with
        | q::qs =>
          if q == '"' || q == '\'' then
            let (v,after) := gather (· != q) qs []
            match after with
            | [] => none
            | _::more => attrsLoop n more (keepAttr acc name (Entities.decode (v.map clean) true))
          else
            let (v,after) := bareValue (n+1) (q::qs) []
            attrsLoop n after (keepAttr acc name v)
        | [] => none
      | after => attrsLoop n after (keepAttr acc name "")

private def readTag (fuel : Nat) (isEnd : Bool) (cs : List Char) : Token × List Char :=
  let (name,tail) := gather (fun c => !delim c) cs []
  let name := (name.map clean).map Char.toLower
  match attrsLoop fuel tail [] with
  | none => (.ignore, [])
  | some (as,sc,rest) => (if isEnd then .stop name else .start name as sc, rest)

private def throughGt (cs : List Char) : String × List Char :=
  let (s,tail) := gather (· != '>') cs []
  ((s.map (crlf ∘ clean)), tail.drop 1)

private def bogus (cs : List Char) : Token × List Char :=
  let (s,tail) := throughGt cs
  (.comment s,tail)

private def commentBody : List Char → List Char → Token × List Char
  | '-'::'-'::'>'::cs, acc | '-'::'-'::'!'::'>'::cs, acc =>
    (.comment (String.ofList acc.reverse), cs)
  | [], acc | ['-'], acc | ['-','-'], acc | ['-','-','!'], acc =>
    (.comment (String.ofList acc.reverse), [])
  | c::cs, acc => commentBody cs (crlf (clean c)::acc)

private def cdata : List Char → List Char → Token × List Char
  | ']'::']'::'>'::cs, acc => (.chars (String.ofList acc.reverse),cs)
  | [], acc => (.chars (String.ofList acc.reverse),[])
  | c::cs, acc => cdata cs (crlf c::acc)

private def quirksPrefixes : Array String := #[
  "+//silmaril//dtd html pro v0r11 19970101//",
  "-//as//dtd html 3.0 aswedit + extensions//",
  "-//advasoft ltd//dtd html 3.0 aswedit + extensions//",
  "-//ietf//dtd html 2.0 level 1//",
  "-//ietf//dtd html 2.0 level 2//",
  "-//ietf//dtd html 2.0 strict level 1//",
  "-//ietf//dtd html 2.0 strict level 2//",
  "-//ietf//dtd html 2.0 strict//",
  "-//ietf//dtd html 2.0//",
  "-//ietf//dtd html 2.1e//",
  "-//ietf//dtd html 3.0//",
  "-//ietf//dtd html 3.2 final//",
  "-//ietf//dtd html 3.2//",
  "-//ietf//dtd html 3//",
  "-//ietf//dtd html level 0//",
  "-//ietf//dtd html level 1//",
  "-//ietf//dtd html level 2//",
  "-//ietf//dtd html level 3//",
  "-//ietf//dtd html strict level 0//",
  "-//ietf//dtd html strict level 1//",
  "-//ietf//dtd html strict level 2//",
  "-//ietf//dtd html strict level 3//",
  "-//ietf//dtd html strict//",
  "-//ietf//dtd html//",
  "-//metrius//dtd metrius presentational//",
  "-//microsoft//dtd internet explorer 2.0 html strict//",
  "-//microsoft//dtd internet explorer 2.0 html//",
  "-//microsoft//dtd internet explorer 2.0 tables//",
  "-//microsoft//dtd internet explorer 3.0 html strict//",
  "-//microsoft//dtd internet explorer 3.0 html//",
  "-//microsoft//dtd internet explorer 3.0 tables//",
  "-//netscape comm. corp.//dtd html//",
  "-//netscape comm. corp.//dtd strict html//",
  "-//o'reilly and associates//dtd html 2.0//",
  "-//o'reilly and associates//dtd html extended 1.0//",
  "-//o'reilly and associates//dtd html extended relaxed 1.0//",
  "-//sq//dtd html 2.0 hotmetal + extensions//",
  "-//softquad software//dtd hotmetal pro 6.0::19990601::extensions to html 4.0//",
  "-//softquad//dtd hotmetal pro 4.0::19971010::extensions to html 4.0//",
  "-//spyglass//dtd html 2.0 extended//",
  "-//sun microsystems corp.//dtd hotjava html//",
  "-//sun microsystems corp.//dtd hotjava strict html//",
  "-//w3c//dtd html 3 1995-03-24//",
  "-//w3c//dtd html 3.2 draft//",
  "-//w3c//dtd html 3.2 final//",
  "-//w3c//dtd html 3.2//",
  "-//w3c//dtd html 3.2s draft//",
  "-//w3c//dtd html 4.0 frameset//",
  "-//w3c//dtd html 4.0 transitional//",
  "-//w3c//dtd html experimental 19960712//",
  "-//w3c//dtd html experimental 970421//",
  "-//w3c//dtd w3 html//",
  "-//w3o//dtd w3 html 3.0//",
  "-//webtechs//dtd mozilla html 2.0//",
  "-//webtechs//dtd mozilla html//"
]

private def legacyQuirks (pubId sysId : String) : Bool :=
  let pubId := lower pubId
  ["html","-//w3o//dtd w3 html strict 3.0//en//","-/w3c/dtd html 4.0 transitional/en"].contains pubId ||
  lower sysId == "http://www.ibm.com/data/dtd/v11/ibmxhtml1-transitional.dtd" ||
  quirksPrefixes.any (fun key => pubId.startsWith key) ||
  (sysId.isEmpty && (pubId.startsWith "-//w3c//dtd html 4.01 frameset//" ||
                     pubId.startsWith "-//w3c//dtd html 4.01 transitional//"))

private def quotedId (cs : List Char) : Option (String × List Char × Bool) :=
  match cs.dropWhile asciiWhite with
  | q::rest =>
    if q == '"' || q == '\'' then
      let (v,tail) := gather (· != q) rest []
      some (v.map clean,tail.drop 1,!tail.isEmpty)
    else none
  | _ => none

private def idsAfterName (cs : List Char) : Option String × Option String × Bool :=
  let cs := cs.dropWhile asciiWhite
  if cs.isEmpty then (none,none,false) else
    match eat true "public".toList cs with
    | some rest =>
      match quotedId rest with
      | none => (none,none,true)
      | some (p,tail,closed) =>
        if !closed || (tail.dropWhile asciiWhite).isEmpty then (some p,none,!closed)
        else match quotedId tail with
          | none => (some p,none,true)
          | some (sysId,_,doneId) => (some p,some sysId,!doneId)
    | none =>
      match (eat true "system".toList cs).bind quotedId with
      | none => (none,none,true)
      | some (sysId,_,doneId) => (none,some sysId,!doneId)

private def quoteId (s : String) :=
  let q := if s.contains '"' then "'" else "\""
  q ++ s ++ q

private def readDoctype (cs : List Char) : Token × List Char :=
  let (chunk,tail) := gather (· != '>') (cs.dropWhile asciiWhite) []
  let (name,ids) := gather (fun c => !asciiWhite c) chunk.toList []
  let name := lower (name.map clean)
  let (pubId,sysId,force) := idsAfterName ids
  let payload := match pubId, sysId with
    | some p, some s => name ++ " PUBLIC " ++ quoteId p ++ " " ++ quoteId s
    | some p, none => name ++ " PUBLIC " ++ quoteId p
    | none, some s => name ++ " SYSTEM " ++ quoteId s
    | none, none => name
  let quirks := force || tail.isEmpty || name != "html" || legacyQuirks (pubId.getD "") (sysId.getD "")
  (.doctype name payload quirks, tail.drop 1)

private def decl (foreign : Bool) (cs : List Char) : Token × List Char :=
  match cs with
  | '-'::'-'::rest =>
    match rest with
    | '>'::tail | '-'::'>'::tail => (.comment "", tail)
    | _ => commentBody rest []
  | _ =>
    match eat true "doctype".toList cs with
    | some rest => readDoctype rest
    | none =>
      match eat false "[CDATA[".toList cs with
      | some rest => if foreign then cdata rest [] else bogus cs
      | none => bogus cs

private def markupAhead : List Char → Bool
  | '!'::_ | '?'::_ | '/'::_ => true
  | c::_ => Entities.alpha c
  | [] => false

private def dataRun : List Char → List Char → String × List Char
  | [], acc => (String.ofList acc.reverse,[])
  | '<'::rest, acc =>
    if markupAhead rest then (String.ofList acc.reverse,'<'::rest)
    else dataRun rest ('<'::acc)
  | c::cs, acc => dataRun cs (c::acc)

private def dataToken (fuel : Nat) (foreign : Bool) (cs : List Char) : Token × List Char :=
  match cs with
  | '<'::'!'::rest => decl foreign rest
  | '<'::'?'::rest => bogus ('?'::rest)
  | '<'::'/'::rest =>
    match rest with
    | '>'::tail => (.ignore,tail)
    | c::_ => if Entities.alpha c then readTag fuel true rest else bogus rest
    | [] => (.chars "</",[])
  | '<'::c::rest =>
    if Entities.alpha c then readTag fuel false (c::rest)
    else
      let (s,tail) := dataRun (c::rest) ['<']
      (.chars (Entities.decode s),tail)
  | _ =>
    let (s,tail) := dataRun cs []
    (.chars (Entities.decode s),tail)

private def startsTag (tag : List Char) (cs : List Char) : Bool :=
  match eat true tag cs with
  | some (c::_) => delim c
  | _ => false

-- esc=1 is script-escaped, esc=2 is script-double-escaped. In the
-- latter state the first </script delimiter is data, not an end token.
private def rawRun (tag : List Char) (script : Bool) :
    List Char → List Char → Nat → String × List Char
  | [], acc, _ => (String.ofList acc.reverse,[])
  | '<' :: rest, acc, esc =>
    let isEnd := match rest with | '/'::r => startsTag tag r | _ => false
    if isEnd && esc != 2 then (String.ofList acc.reverse,'<'::rest)
    else
      let next := if isEnd then 1
        else if script && esc == 0 && (eat false ['!','-','-'] rest).isSome then 1
        else if script && esc == 1 && startsTag tag rest then 2 else esc
      rawRun tag script rest ('<'::acc) next
  | '-'::'-'::'>'::cs, acc, _ => rawRun tag script cs ('>'::'-'::'-'::acc) 0
  | c::cs, acc, esc => rawRun tag script cs (clean c::acc) esc

-- raw is the currently open HTML text element (empty in the data state).
def next (fuel : Nat) (raw : String) (foreign : Bool) (cs : List Char) : Token × List Char :=
  if raw.isEmpty then dataToken fuel foreign cs
  else if raw == "plaintext" then (.chars ((String.ofList cs).map (crlf ∘ clean)),[])
  else
    let tag := raw.toList
    let atEnd := match cs with | '<'::'/'::rs => startsTag tag rs | _ => false
    if atEnd then dataToken fuel foreign cs
    else
      let (s,rest) := rawRun tag (raw == "script") cs [] 0
      let decode := raw == "title" || raw == "textarea"
      (.chars (if decode then Entities.decode s else s.replace "\r" "\n"),rest)

end Htmlq.Tokenizer


