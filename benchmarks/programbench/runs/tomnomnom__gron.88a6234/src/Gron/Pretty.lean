import Gron.Types
namespace Gron.Pretty

open Gron.Types

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

-- Go's JSON encoder with HTML escaping disabled still quotes the two
-- Unicode line separators. Non-ASCII characters otherwise pass through.
private def escapeChar (out : String) (c : Char) : String :=
  match c with
  | '\\' => out ++ "\\\\"
  | '"' => out ++ "\\\""
  | '\x08' => out ++ "\\b"
  | '\x0c' => out ++ "\\f"
  | '\n' => out ++ "\\n"
  | '\r' => out ++ "\\r"
  | '\t' => out ++ "\\t"
  | '\u2028' => out ++ "\\u2028"
  | '\u2029' => out ++ "\\u2029"
  | _ =>
    let n := c.toNat
    if n < 32 then ((out ++ "\\u00").push (hexDigit (n / 16))).push (hexDigit (n % 16))
    else out.push c

private def escapeBody (s : String) : String :=
  s.foldl escapeChar ""

private inductive Ink where
  | bracket | punct | key | valueQuote | valueText | number | keyword

private def paint (color : Bool) (ink : Ink) (s : String) : String :=
  if color then
    let (onCode, offCode) := match ink with
      | .bracket    => ("\x1b[35m",   "\x1b[0m")
      | .punct      => ("\x1b[1m",    "\x1b[22m")
      | .key        => ("\x1b[34;1m", "\x1b[0;22m")
      | .valueQuote => ("\x1b[32m",   "\x1b[0m")
      | .valueText  => ("\x1b[33m",   "\x1b[0m")
      | .number     => ("\x1b[31m",   "\x1b[0m")
      | .keyword    => ("\x1b[36m",   "\x1b[0m")
    onCode ++ s ++ offCode
  else s

-- The quotes and body are three separate tokens, even for an empty string.
private def quoted (color : Bool) (quoteInk bodyInk : Ink) (s : String) : String :=
  let q := paint color quoteInk "\""
  q ++ paint color bodyInk (escapeBody s) ++ q

private def emitGroup {α : Type} (color : Bool) (indent out left right : String)
    (entries : List α) (emitOne : String → String → α → String) : String :=
  let out := out ++ paint color .bracket left
  let closeToken := paint color .bracket right
  match entries with
  | [] => out ++ closeToken
  | first :: rest =>
    let childIndent := if color then "" else indent ++ "  "
    let line := if color then "" else "\n" ++ childIndent
    let sep := paint color .punct "," ++ line
    let out := emitOne childIndent (out ++ line) first
    let out := rest.foldl (fun acc item => emitOne childIndent (acc ++ sep) item) out
    out ++ (if color then "" else "\n" ++ indent) ++ closeToken

private def emit (color : Bool) (indent out : String) : J → String
  | .null => out ++ paint color .keyword "null"
  | .bool b => out ++ paint color .keyword (if b then "true" else "false")
  | .num raw => out ++ paint color .number raw
  | .str s => out ++ quoted color .valueQuote .valueText s
  | .arr items =>
    emitGroup color indent out "[" "]" items.attach fun i acc item =>
      emit color i acc item.val
  | .obj fields =>
    let entries := fields.attach.mergeSort (fun a b => decide (a.val.1 ≤ b.val.1))
    let colon := if color then paint color .punct ":" else ": "
    emitGroup color indent out "{" "}" entries fun i acc f =>
      let acc := (acc ++ quoted color .key .key f.val.1) ++ colon
      emit color i acc f.val.2
termination_by j => sizeOf j
decreasing_by
  · have h := List.sizeOf_lt_of_mem item.property
    simp at *
    omega
  · obtain ⟨⟨_, _⟩, h⟩ := f
    have h' := List.sizeOf_lt_of_mem h
    simp at *
    omega

def render (color : Bool) (j : J) : String :=
  emit color "" "" j

end Gron.Pretty
