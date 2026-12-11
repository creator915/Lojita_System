import Md.Types
import Md.HtmlEntities
namespace Md.HtmlLex
open Md.Types

inductive Tok where
  | start (tag : String) (attrs : Attrs) (selfClose : Bool)
  | close (tag : String)
  | chars (s : String)
  | doc (standard : Bool)
  | skip
  deriving Inhabited

def space (c : Char) : Bool := c == ' ' || c == '\n' || c == '\r' || c == '\t' || c.toNat == 12

def normalized : List Char → List Char → List Char
  | [], acc => acc.reverse
  | '\r' :: '\n' :: cs, acc => normalized cs ('\n' :: acc)
  | '\r' :: cs, acc => normalized cs ('\n' :: acc)
  | c :: cs, acc => normalized cs (c :: acc)

private def lower (c : Char) := if c >= 'A' && c <= 'Z' then Char.ofNat (c.toNat + 32) else c

private def spanRev (pred : Char → Bool) : List Char → List Char → List Char × List Char
  | [], acc => (acc, [])
  | c :: rest, acc =>
    if pred c then spanRev pred rest (c :: acc) else (acc, c :: rest)

private def dropToGt : List Char → List Char
  | [] => []
  | '>' :: rest => rest
  | _ :: rest => dropToGt rest

private def skipComment : List Char → List Char
  | '-' :: '-' :: '>' :: rest | '-' :: '-' :: '!' :: '>' :: rest => rest
  | _ :: rest => skipComment rest
  | [] => []

private def cdataText : List Char → List Char → String × List Char
  | ']' :: ']' :: '>' :: rest, acc => (String.ofList acc.reverse, rest)
  | a :: rest, acc => cdataText rest (a :: acc)
  | [], acc => (String.ofList acc.reverse, [])

private def prefixCI : List Char → List Char → Option (List Char)
  | [], cs => some cs
  | a :: as, c :: cs => if lower c == a then prefixCI as cs else none
  | _ :: _, [] => none

private def tagHead (name : List Char) (cs : List Char) := match prefixCI name cs with
  | some (c :: _) => c == '>' || c == '/' || space c
  | _ => false

private def attrVal (cs : List Char) : String × List Char :=
  match cs.dropWhile space with
  | [] => ("", [])
  | c :: rest =>
    if c == '"' || c.toNat == 39 then
      let (v, tail) := spanRev (· != c) rest []
      (Md.HtmlEntities.decode true v.reverse, tail.drop 1)
    else
      let (v, tail) := spanRev (fun a => !space a && a != '>') (c :: rest) []
      (Md.HtmlEntities.decode true v.reverse, tail)

private def attrNameChar (c : Char) := !space c && c != '/' && c != '>' && c != '='

private def attrsLoop (name : String) (endTag : Bool) :
    Nat → List Char → Attrs → Tok × List Char
  | 0, _, _ => (.skip, [])
  | _+1, [], _ => (.skip, [])
  | _+1, '/' :: '>' :: tail, acc => (if endTag then .close name else .start name acc.reverse true, tail)
  | _+1, '>' :: tail, acc => (if endTag then .close name else .start name acc.reverse false, tail)
  | n+1, c :: rest, acc =>
    if space c || c == '/' then attrsLoop name endTag n rest acc else
    let (revKey, tail) := spanRev attrNameChar rest [c]
    let key := String.ofList (revKey.reverse.map lower)
    let rem := tail.dropWhile space
    let (v, rem) := match rem with
      | '=' :: rhs => attrVal rhs
      | _ => ("", rem)
    let acc := if endTag then acc else (key, v) :: acc
    attrsLoop name endTag n rem acc

private def tagToken (budget : Nat) (endTag : Bool) (cs : List Char) : Tok × List Char :=
  let (name, tail) := spanRev (fun c => !(space c) && c != '/' && c != '>') cs []
  attrsLoop (String.ofList (name.reverse.map lower)) endTag budget tail []

private def markup : List Char → Bool
  | '/' :: _ :: _ | '!' :: _ | '?' :: _ => true
  | c :: _ => Md.HtmlEntities.alpha c
  | [] => false

private def dataText : List Char → List Char → List Char × List Char
  | [], acc => (acc.reverse, [])
  | '<' :: cs, acc =>
    if markup cs then (acc.reverse, '<' :: cs) else dataText cs ('<' :: acc)
  | c :: cs, acc => dataText cs (c :: acc)

/-- Scan script data in the normal, escaped, and double-escaped states. Other raw
    elements need only the appropriate-end-tag check. -/
private def rawText (name : List Char) (script : Bool) :
    List Char → List Char → Nat → List Char × List Char
  | [], acc, _ => (acc.reverse, [])
  | '<' :: rest, acc, mode =>
    let closed := match rest with | '/' :: cs => tagHead name cs | _ => false
    if closed && mode != 2 then (acc.reverse, '<' :: rest)
    else
      let mode := if !script then mode else
        match rest with
        | '!' :: '-' :: '-' :: _ => if mode == 0 then 1 else mode
        | _ => if mode == 1 && tagHead name rest then 2 else if mode == 2 && closed then 1 else mode
      rawText name script rest ('<' :: acc) mode
  | '-' :: rest, acc, mode =>
    let mode := match rest with | '-' :: '>' :: _ => 0 | _ => mode
    rawText name script rest ('-' :: acc) mode
  | c :: rest, acc, mode => rawText name script rest (c :: acc) mode

def nulToRune (c : Char) := if c.toNat == 0 then Char.ofNat 65533 else c

private def nextRaw (budget : Nat) (raw : String) (cs : List Char) : Tok × List Char :=
  if raw == "plaintext" then (.chars (String.ofList (cs.map nulToRune)), []) else
  let closing := match cs with | '<' :: '/' :: rest => tagHead raw.toList rest | _ => false
  if closing then tagToken budget true (cs.drop 2) else
  let (v, rest) := rawText raw.toList (raw == "script") cs [] 0
  let v := v.map nulToRune
  (.chars (if raw == "title" || raw == "textarea" then Md.HtmlEntities.decode false v else String.ofList v), rest)

private def quoted (cs : List Char) : Option (String × List Char) := do
  let q :: rest := cs.dropWhile space | none
  if q != '"' && q.toNat != 39 then none else
    let (data, tail) := spanRev (· != q) rest []
    let _ :: rem := tail | none
    some (String.ofList data.reverse, rem)

private def oldPublic (p : String) : Bool :=
  ["+//silmaril//dtd html pro", "-//advasoft ltd//dtd", "-//as//dtd html 3",
   "-//ietf//dtd html", "-//metrius//dtd", "-//microsoft//dtd", "-//netscape comm. corp.//dtd",
   "-//o'reilly and associates//dtd", "-//softquad", "-//spyglass//dtd", "-//sq//dtd",
   "-//sun microsystems corp.//dtd", "-//w3c//dtd html 3", "-//w3c//dtd html 4.0 frameset",
   "-//w3c//dtd html 4.0 transitional", "-//w3c//dtd html experimental", "-//w3c//dtd w3 html",
   "-//w3o//dtd w3 html", "-//webtechs//dtd"].any (fun v => p.startsWith v) ||
    p == "html" || p == "-/w3c/dtd html 4.0 transitional/en"

private def stdDoctype (cs : List Char) : Bool := Id.run do
  let (name, tail) := spanRev (fun c => !space c) (cs.dropWhile space) []
  if String.ofList name.reverse != "html" then return false
  let rest := tail.dropWhile space
  if rest.isEmpty then return true
  let (isPub, ids) := match prefixCI "public".toList rest with
    | some ids => (true, ids)
    | none => (false, (prefixCI "system".toList rest).getD [])
  let some (id, more) := quoted ids | return false
  let badSys := "http://www.ibm.com/data/dtd/v11/ibmxhtml1-transitional.dtd"
  if !isPub then return more.isEmpty && id.toLower != badSys
  let some (sys, trailing) := quoted more | return false
  let p := id.toLower
  return trailing.isEmpty && !oldPublic p && sys.toLower != badSys &&
    !(sys.isEmpty && (p.startsWith "-//w3c//dtd html 4.01 frameset" || p.startsWith "-//w3c//dtd html 4.01 transitional"))

def next (budget : Nat) (raw : String) (allowCDATA : Bool) (cs : List Char) : Tok × List Char :=
  if !raw.isEmpty then nextRaw budget raw cs else
  match cs with
  | '<' :: '!' :: '-' :: '-' :: rest =>
    (.skip, match rest with | '>' :: cs | '-' :: '>' :: cs => cs | _ => skipComment rest)
  | '<' :: '!' :: tail =>
    if allowCDATA && tail.take 7 == "[CDATA[".toList then
      let (s, rest) := cdataText (tail.drop 7) []
      (.chars s, rest)
    else if (prefixCI "doctype".toList tail).isSome then
      let (data, rest) := spanRev (· != '>') (tail.drop 7) []
      (.doc (stdDoctype data.reverse), rest.drop 1)
    else (.skip, dropToGt tail)
  | '<' :: '?' :: tail => (.skip, dropToGt tail)
  | '<' :: '/' :: c :: rest =>
    if Md.HtmlEntities.alpha c then tagToken budget true (c :: rest)
    else (.skip, dropToGt (c :: rest))
  | '<' :: c :: rest =>
    if Md.HtmlEntities.alpha c then tagToken budget false (c :: rest)
    else
      let (t, r) := dataText (c :: rest) ['<']
      (.chars (Md.HtmlEntities.decode false t), r)
  | _ =>
    let (t, r) := dataText cs []
    (.chars (Md.HtmlEntities.decode false t), r)

end Md.HtmlLex
