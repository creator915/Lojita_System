import LojitaCtx.CharClass
import Cheat.Regex
import Cheat.Unicode
namespace Cheat.PatternChar
open Cheat.Regex

abbrev Chars := List Char
abbrev Pred := Char → Bool
abbrev Res := Except String

def msg (kind : String) (part : Chars) : String :=
  "error parsing regexp: " ++ kind ++ ": \x60" ++ String.ofList part ++ "\x60"

def consumed (before after : Chars) : Chars := before.take (before.length - after.length)

def wordChar := asciiWord

def inRange (lo hi c : Char) : Bool := lo ≤ c && c ≤ hi
private def scalar (n : Nat) := Char.ofNat n
def folding (icase : Bool) (p : Pred) : Pred :=
  if icase then Cheat.Unicode.anyFold p else p

def literal (icase : Bool) (c : Char) := Expr.char (folding icase (· == c))

private def perlSpace (c : Char) := c == ' ' || c == '\t' || c == '\r' || c == '\n' || c.toNat == 12

private def hexVal? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48)
  else if inRange 'a' 'f' c.toLower then some (c.toLower.toNat - 87)
  else none

private def calcHex (ds : Chars) := ds.foldl (fun n c => 16*n + (hexVal? c).getD 0) 0

def perlClass? (icase : Bool) (c : Char) : Option Pred := do
  let p : Pred ← match c.toLower with
    | 'w' => some wordChar
    | 'd' => some Char.isDigit
    | 's' => some perlSpace
    | _ => none
  return fun x => folding icase p x != c.isUpper

private def posixClass? : String → Option Pred
  | "digit" => some Char.isDigit
  | "xdigit" => some (fun c => (hexVal? c).isSome)
  | "alpha" => some Char.isAlpha
  | "lower" => some Char.isLower
  | "upper" => some Char.isUpper
  | "alnum" => some Char.isAlphanum
  | "word" => some wordChar
  | "ascii" => some (fun c => c.toNat < 128)
  | "blank" => some (fun c => c == ' ' || c == '\t')
  | "cntrl" => some (fun c => c.toNat < 32 || c.toNat == 127)
  | "print" => some (inRange ' ' '~')
  | "graph" => some (inRange '!' '~')
  | "punct" => some (fun c => inRange '!' '~' c && !c.isAlphanum)
  | "space" => some (fun c => perlSpace c || c.toNat == 11)
  | _ => none

private def unicodeClass? := Cheat.Unicode.classPred?

def unicodeEsc (icase neg : Bool) (cs : Chars) : Res (Pred × Chars) := do
  let tag := if neg then 'P' else 'p'
  let (name, rest) ← match cs with
    | '{' :: xs =>
      let name := xs.takeWhile (· != '}')
      match xs.drop name.length with
      | '}' :: tl => pure (name, tl)
      | _ => throw (msg "invalid character class range" ('\\' :: tag :: cs))
    | x :: xs => pure ([x], xs)
    | [] => throw (msg "invalid character class range" ['\\', tag])
  let (inv,name) := match name with | '^' :: xs => (!neg, xs) | xs => (neg,xs)
  let some p := unicodeClass? (String.ofList name)
    | throw (msg "invalid character class range" ('\\' :: tag :: consumed cs rest))
  return (fun c => folding icase p c != inv, rest)

/-- Escaped scalar (also usable inside ranges). The input starts after '\\'. -/
def escaped : Chars → Res (Char × Chars)
  | [] => .error (msg "trailing backslash at end of expression" [])
  | c :: cs => do
    let bad := fun tail => msg "invalid escape sequence" ('\\' :: c :: tail)
    if c == 'x' then
      match cs with
      | '{' :: more =>
        let ds := more.takeWhile fun x => (hexVal? x).isSome
        let rest := more.drop ds.length
        if ds.isEmpty || rest.head? != some '}' || calcHex ds > 0x10ffff then
          throw (bad ('{' :: ds ++ rest.take 1))
        return (scalar (calcHex ds), rest.drop 1)
      | _ =>
        let ds := cs.take 2
        let valid := ds.takeWhile fun x => (hexVal? x).isSome
        if valid.length != 2 then throw (bad (ds.take (valid.length+1)))
        return (scalar (calcHex ds), cs.drop 2)
    if inRange '0' '7' c then
      let ds := (cs.take 2).takeWhile (inRange '0' '7')
      if ds.isEmpty && c != '0' then throw (bad [])
      let n := (c :: ds).foldl (fun n d => 8*n + d.toNat - 48) 0
      return (scalar n, cs.drop ds.length)
    match c with
    | 'a' => return (scalar 7,cs)
    | 'f' => return (scalar 12,cs)
    | 'n' => return ('\n',cs)
    | 't' => return ('\t',cs)
    | 'r' => return ('\r',cs)
    | 'v' => return (scalar 11,cs)
    | _ =>
      if c.toNat < 128 && !c.isAlphanum then return (c,cs)
      throw (bad [])

/-- One bracket atom; scalar cases carry the endpoint needed by x-y. -/
private def classUnit (icase : Bool) (input : Chars) : Res (Option Char × Pred × Chars) := do
  if let '[' :: ':' :: xs := input then
    let term := fun (l : Chars) => (String.ofList l).splitOn ":]"
    match term xs with
    | nm :: _ :: _ =>
      let key := if nm.startsWith "^" then (nm.drop 1).toString else nm
      let some p := posixClass? key
        | throw (msg "invalid character class range" (input.take (nm.length+4)))
      return (none, fun c => folding icase p c != nm.startsWith "^", xs.drop (nm.length+2))
    | _ => pure ()
  match input with
  | '\\' :: c :: xs =>
    if c == 'p' || c == 'P' then
      let (p, rest) ← unicodeEsc icase (c == 'P') xs
      return (none, p, rest)
    if let some p := perlClass? icase c then return (none,p,xs)
    let (x,rest) ← escaped (c::xs)
    return (some x, folding icase (· == x), rest)
  | ['\\'] => throw (msg "trailing backslash at end of expression" [])
  | x :: xs => return (some x, folding icase (· == x), xs)
  | [] => throw (msg "missing closing ]" [])

def bracket (icase : Bool) (input : Chars) : Res (Expr × Chars) :=
  let (negative, rest) := match input with | '^' :: xs => (true, xs) | xs => (false,xs)
  go negative (rest.length+1) true [] rest
where
  go (negative : Bool) : Nat → Bool → List Pred → Chars → Res (Expr × Chars)
    | 0, _, _, _ => .error (msg "missing closing ]" ('[' :: input))
    | _+1, _, _, [] => .error (msg "missing closing ]" ('[' :: input))
    | fuel+1, first, preds, xs => do
      if !first && xs.head? == some ']' then
        return (.char fun c => (preds.any (· c)) != negative, xs.drop 1)
      let (endpoint,p,rest) ← classUnit icase xs
      if let some lo := endpoint then
        if let '-' :: tail := rest then
          if !tail.isEmpty && tail.head? != some ']' then
            let (hi, after) ← match tail with
              | '\\' :: ds => escaped ds
              | y :: ys => pure (y,ys)
              | [] => throw (msg "missing closing ]" ('[' :: input))
            if hi < lo then throw (msg "invalid character class range" (consumed xs after))
            return ← go negative fuel false (folding icase (inRange lo hi) :: preds) after
      go negative fuel false (p :: preds) rest

end Cheat.PatternChar
