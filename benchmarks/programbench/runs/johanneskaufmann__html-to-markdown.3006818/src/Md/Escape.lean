import Md.Types
import Md.EscapeCtx
namespace Md.Escape

open Md.Types Md.EscapeCtx

private def tick (c : Char) : Bool := c.toNat == 96
private def fenceChar (c : Char) : Bool := tick c || c == '~'
private def digit (c : Char) : Bool := c >= '0' && c <= '9'

private def active : Char → Bool
  | '\\' | '<' | '>' | '[' | ']' | '!' | '*' | '_' | '~' | '#' | '+' | '-' | '.' | ')' | '=' => true
  | c => tick c

/-- Escape a normalized HTML text node, preserving its boundary spaces for the
    block/inline layout pass. Leading markers are judged against the logical
    line, not the raw HTML text-node boundary. -/
def text (ctx : Ctx) (s : String) : String := Id.run do
  if !s.any active then return s
  let v := view ctx
  let cs := s.toList
  let core := if v.trimTextEnd then rtrim cs else cs
  let tail := if v.trimTextEnd then cs.drop core.length else []
  let whole := v.left ++ core ++ v.right
  let arr := whole.toArray
  let body := whole.dropWhile (· == ' ')
  let start := arr.size - body.length
  let first := body.headD ' '
  let fence := (body.takeWhile fenceChar).length
  let hashes := (body.takeWhile (· == '#')).length
  let digits := (body.takeWhile digit).length
  let hashTerm := (arr[start + hashes]?).getD ' '
  let atx := 0 < hashes && hashes <= 6 && hashTerm == ' '
  let ruleChar := first == '-' || first == '_' || first == '*'
  let rule := ruleChar && body.all (fun c => c == first || c == ' ') &&
    (body.filter (· == first)).length >= 3
  -- If the first delimiter can open emphasis, each delimiter is handled
  -- separately. Otherwise an entire thematic-break line is quoted once.
  let quoteRule := rule && (first == '-' || arr[start + 1]? == some ' ')
  let untilClose := (whole.reverse.dropWhile (· != ']')).length
  let untilEnd := if v.headingMode then (whole.reverse.dropWhile space).length else 0
  let coreEnd := v.left.length + core.length
  let mut out : Array Char := #[]
  let mut j := v.left.length
  for c in core do
    let next := (arr[j + 1]?).getD ' '
    let bol := j == start
    let inFence := fence >= 3 && start <= j && j < start + fence
    let esc :=
      if inFence then bol
      else if quoteRule && start <= j then bol
      else if c == '\\' || tick c then true
      else if c == '[' then j + 1 < untilClose
      else if c == ']' then v.linkMode
      else if c == '!' then j + 1 == coreEnd && v.linkNext
      else if c == '#' then (bol && atx) || (v.headingMode && j + 1 == untilEnd)
      else if bol && v.hardBreak && (c == '-' || c == '=') then true
      else if bol && (c == '-' || c == '+' || c == '*') && asciiWS next then true
      else if digits > 0 && j == start + digits && (c == '.' || c == ')') && asciiWS next then true
      else (c == '*' || c == '_' || (c == '~' && ctx.opt.strike)) && !space next
    if esc then out := out.push '\\'
    if c == '<' then out := (out.push '&' |>.push 'l' |>.push 't' |>.push ';')
    else if c == '>' then out := (out.push '&' |>.push 'g' |>.push 't' |>.push ';')
    else out := out.push c
    j := j + 1
  return String.ofList (out.toList ++ tail)

end Md.Escape
