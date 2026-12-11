import Rich.Types
namespace Rich.Spans

open Rich.Types

-- Go RE2's \s includes form feed, but not vertical tab.
private def delimiter : Char → Bool
  | ':' | ' ' | '\t' | '\n' | '\r' | '\x0c' => true
  | _ => false

private def goName : List Char → Bool
  | 'o' :: 'g' :: '.' :: _ :: _ => true
  | _ => false

private def startsDigit : List Char → Bool
  | c :: _ => c.isDigit
  | [] => false

-- Both the pending capture and the committed output are in reverse order.
private abbrev Emit := List Char → List Char → List Char

private def styled (s : Style) : Emit :=
  if s.hide then fun _ out => out
  else
    let lead := s.codes.toList.reverse
    let reset := if lead.isEmpty then [] else "\x1b[0m".toList.reverse
    fun buf out => reset ++ (buf ++ (lead ++ out))

private inductive Phase where
  | name
  | nums (allowColumn : Bool)

private def scan (file line : Emit) : List Char → Phase → List Char → List Char → List Char
  | [], .name, buf, out => buf ++ out
  | [], .nums _, buf, out => line buf out
  | c :: cs, .name, buf, out =>
    if c == ':' && goName buf && startsDigit cs then
      scan file line cs (.nums true) [c] (file buf out)
    else if delimiter c then scan file line cs .name [] (c :: (buf ++ out))
    else scan file line cs .name (c :: buf) out
  | c :: cs, .nums allow, buf, out =>
    if c.isDigit then scan file line cs (.nums allow) (c :: buf) out
    else if allow && c == ':' && startsDigit cs then
      scan file line cs (.nums false) (c :: buf) out
    else if delimiter c then scan file line cs .name [] (c :: line buf out)
    else scan file line cs .name [c] (line buf out)

def highlight (c : Config) (resumeCodes : String) (input : String) : String :=
  let file := styled (c.style .file)
  let line := styled (c.style .line)
  let resume := resumeCodes.toList.reverse
  String.ofList (scan file (fun buf out => resume ++ line buf out) input.toList .name [] []).reverse

end Rich.Spans
