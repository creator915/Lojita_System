import Clog.Types
import Clog.TextClass
namespace Clog.Subject
open Clog.Types Clog.TextClass

structure Change where
  tag : String
  scope : Option String
  subject : String
  hash : String
  closes : List String
  breaks : List String

private def splitHeading (s : String) : Option (String × Option String × String) := do
  let cs := s.toList
  let tag := cs.takeWhile (fun c => c != '(' && c != ':')
  if tag.isEmpty then none else
  match cs.drop tag.length with
  | ':' :: tail => some (String.ofList tag, none, String.ofList tail)
  | '(' :: rest =>
    let scope := rest.takeWhile (· != ')')
    let ')' :: ':' :: tail := rest.drop scope.length | none
    let sc := String.ofList scope
    some (String.ofList tag, if sc.isEmpty then none else some sc, String.ofList tail)
  | _ => none

-- Capture the last issue in a comma/whitespace separated repetition, stopping
-- at the first byte sequence that is not another ", #digits".
private def lastRef (winner digits : List Char) : List Char → String
  | [] => String.ofList (if digits.isEmpty then winner else digits.reverse)
  | c :: cs =>
    if decimal c then lastRef winner (c :: digits) cs
    else
      let result := if digits.isEmpty then winner else digits.reverse
      match c, cs with
      | ',', w :: '#' :: more =>
        if white w && !digits.isEmpty then lastRef result [] more else String.ofList result
      | _, _ => String.ofList result

private def afterKeyword (cs : List Char) (key : String) : Option String := do
  if !key.toList.isPrefixOf cs then none else
    let w :: '#' :: n :: more := cs.drop key.length | none
    if white w && decimal n then some (lastRef [] [n] more) else none

private def issueIn (keys : List String) : List Char → Option String
  | [] => none
  | c :: cs =>
    match keys.findSome? (afterKeyword (c :: cs)) with
    | some n => some n
    | none => issueIn keys cs

def parse (commit : Commit) : Option Change := do
  let (tag,scope,subject) ← splitHeading commit.subject
  let lines := commit.body.splitOn "\n"
  let closes := lines.filterMap (fun l => issueIn ["Closes","Fixes","Resolves"] l.toList)
  let breaks := lines.filterMap fun l =>
    issueIn ["Breaks"] l.toList <|> (if l.toLower.contains "breaking" then some "" else none)
  return {tag,scope,subject,hash := commit.hash,closes,breaks}

end Clog.Subject
