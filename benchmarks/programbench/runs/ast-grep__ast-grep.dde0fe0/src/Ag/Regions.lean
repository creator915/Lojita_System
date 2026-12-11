import Std
import Ag.Types
import Ag.Lang
namespace Ag.Regions
open Ag.Types

structure Region where
  lang : String
  span : Span
  deriving Inhabited, Repr

def attrWords (s : List Char) : List String :=
  (((String.ofList s).replace "'" "\"" |>.replace "=" " = " |>.toLower).splitOn " ").map (fun x => x.trimAscii.toString) |>.filter (!·.isEmpty)

def attrLang (s : List Char) (defaultLang : String) : String := Id.run do
  let words := attrWords s
  for i in [:words.length] do
    match words.drop i with
    | "lang" :: "=" :: val :: _ => return (Ag.Lang.canon ((val.replace "\"" "").trimAscii.toString)).getD ""
    | _ => pure ()
  return defaultLang

private def tagHead : List Char → (List Char × List Char)
  | [] => ([],[])
  | c :: cs =>
    if c == '>' then ([c],cs)
    else let (a,b) := tagHead cs; (c::a,b)

private def startsCI (word : List Char) (cs : List Char) :=
  word == (cs.take word.length).map Char.toLower

private def beforeTag (stop : List Char) (cs : List Char) : List Char × List Char :=
  match cs with
  | [] => ([],[])
  | c::tl =>
    if c == '<' && startsCI stop cs then ([],cs)
    else let (a,b) := beforeTag stop tl; (c::a,b)

private def htmlRegions (fuel atByte : Nat) (xs : List Char) : List Region :=
  match fuel,xs with
  | n+1, '<' :: rest =>
    let (openTag,after) := tagHead rest
    let tagName := String.ofList ((openTag.takeWhile (fun c => c.isAlphanum || c == '-' || c == '_')).map Char.toLower)
    let offset := atByte + 1 + (String.ofList openTag).utf8ByteSize
    if tagName == "script" || tagName == "style" then
      let (body,ending) := beforeTag ("</" ++ tagName).toList after
      let byteEnd := offset + (String.ofList body).utf8ByteSize
      let lang := attrLang (openTag.dropLast.drop tagName.length) (if tagName == "script" then "JavaScript" else "Css")
      let restRegions := htmlRegions n byteEnd ending
      if lang.isEmpty || body.isEmpty then restRegions
      else ⟨lang,⟨offset,byteEnd⟩⟩ :: restRegions
    else htmlRegions n offset after
  | n+1, c::rest => htmlRegions n (atByte+c.utf8Size) rest
  | _, _ => []

def injections (d : Doc) : List Region :=
  if d.lang == "Html" then htmlRegions (d.src.length+1) 0 d.src.toList else []

def addSpan (n : Nat) (s : Span) : Span := ⟨n+s.lo,n+s.hi⟩

def shift (n : Nat) (h : Hit) : Hit :=
  {h with
    marks := h.marks.map (List.map fun m => {m with span := addSpan n m.span})
    explicitEdit := h.explicitEdit.map (addSpan n)
    matchedPart := h.matchedPart.map (addSpan n)
    span := addSpan n h.span
    single := h.single.map (fun (k,s) => (k, addSpan n s)),
    multi := h.multi.map (fun (k,ss) => (k,ss.map (addSpan n))),
    secondary := h.secondary.map (addSpan n)}

def project (d : Doc) (reg : Region) : Doc :=
  {d with lang := reg.lang, src := slice d.src reg.span}

end Ag.Regions
