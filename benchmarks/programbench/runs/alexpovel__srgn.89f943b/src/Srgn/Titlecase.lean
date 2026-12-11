import Srgn.Types
import Srgn.ActionData
namespace Srgn.Titlecase

-- Non-ASCII decimal digits, so a leading numeral is treated the same
-- way in any script. Each pair is an inclusive Unicode Nd interval.
private def decimalRanges : Array (Nat × Nat) := #[
  (0x660, 0x669), (0x6F0, 0x6F9), (0x7C0, 0x7C9), (0x966, 0x96F),
  (0x9E6, 0x9EF), (0xA66, 0xA6F), (0xAE6, 0xAEF), (0xB66, 0xB6F),
  (0xBE6, 0xBEF), (0xC66, 0xC6F), (0xCE6, 0xCEF), (0xD66, 0xD6F),
  (0xDE6, 0xDEF), (0xE50, 0xE59), (0xED0, 0xED9), (0xF20, 0xF29),
  (0x1040, 0x1049), (0x1090, 0x1099), (0x17E0, 0x17E9), (0x1810, 0x1819),
  (0x1946, 0x194F), (0x19D0, 0x19D9), (0x1A80, 0x1A89), (0x1A90, 0x1A99),
  (0x1B50, 0x1B59), (0x1BB0, 0x1BB9), (0x1C40, 0x1C49), (0x1C50, 0x1C59),
  (0xA620, 0xA629), (0xA8D0, 0xA8D9), (0xA900, 0xA909), (0xA9D0, 0xA9D9),
  (0xA9F0, 0xA9F9), (0xAA50, 0xAA59), (0xABF0, 0xABF9), (0xFF10, 0xFF19),
  (0x104A0, 0x104A9), (0x10D30, 0x10D39), (0x10D40, 0x10D49), (0x11066, 0x1106F),
  (0x110F0, 0x110F9), (0x11136, 0x1113F), (0x111D0, 0x111D9), (0x112F0, 0x112F9),
  (0x11450, 0x11459), (0x114D0, 0x114D9), (0x11650, 0x11659), (0x116C0, 0x116C9),
  (0x116D0, 0x116E3), (0x11730, 0x11739), (0x118E0, 0x118E9), (0x11950, 0x11959),
  (0x11BF0, 0x11BF9), (0x11C50, 0x11C59), (0x11D50, 0x11D59), (0x11DA0, 0x11DA9),
  (0x11DE0, 0x11DE9), (0x11F50, 0x11F59), (0x16130, 0x16139), (0x16A60, 0x16A69),
  (0x16AC0, 0x16AC9), (0x16B50, 0x16B59), (0x16D70, 0x16D79), (0x1CCF0, 0x1CCF9),
  (0x1D7CE, 0x1D7FF), (0x1E140, 0x1E149), (0x1E2F0, 0x1E2F9), (0x1E4F0, 0x1E4F9),
  (0x1E5F1, 0x1E5FA), (0x1E950, 0x1E959), (0x1FBF0, 0x1FBF9)]

private def digit (c : Char) : Bool :=
  c.isDigit || (c.toNat >= 128 && decimalRanges.any (fun (a,b) => a <= c.toNat && c.toNat <= b))

private def nucleus (c : Char) : Bool :=
  if c.toNat < 128 then c.isAlpha || c.isDigit else ActionData.letter c || digit c

-- Attached punctuation belongs to the same spelling (e.g. a filename,
-- contraction, or hyphenated compound). Other separators are emitted literally.
private def attached : Char → Bool
  | '_' | '.' | ':' | '/' | '-' | '@' | '&' | '\'' | '’' | '‘' | '"' | '“'
  | '”' | '(' | ')' | '[' | ']' | '`' => true
  | _ => false

private def inSpelling (c : Char) : Bool :=
  attached c || nucleus c || (c.toNat >= 128 && ActionData.mark c)

private def changesWhenUpper (c : Char) : Bool :=
  if c.toNat < 128 then c.isLower
  else let s := String.singleton c; ActionData.upper s != s

private def changesWhenLower (c : Char) : Bool :=
  if c.toNat < 128 then c.isUpper
  else let s := String.singleton c; ActionData.lower s != s

private def small (s : String) : Bool :=
  match s with
  | "a" | "an" | "and" | "as" | "at" | "but" | "by" | "en" | "for" | "if"
  | "in" | "of" | "on" | "or" | "the" | "to" | "v" | "v." | "via" | "vs" | "vs." => true
  | _ => false

private def opening : Char → Bool
  | '(' | '"' | '“' | '‘' | '`' => true
  | _ => false

-- Capitalize just the first scalar, not the entire word. A case mapping
-- can have several output scalars. Internal capitals belong to the author.
private def initial (w : List Char) : String :=
  let rec go (pre : String) : List Char → String
    | [] => pre
    | c :: cs =>
      if opening c then go (pre.push c) cs
      else if !changesWhenUpper c || cs.any changesWhenLower then
        pre ++ String.ofList (c :: cs)
      else
        let cap := if c.toNat < 128 then String.singleton c.toUpper
                   else ActionData.upper (String.singleton c)
        pre ++ cap ++ String.ofList cs
  go "" w

private def word (force : Bool) (w : List Char) : String :=
  if !force && (w.drop 3).isEmpty then
    let key := (String.ofList w).toLower
    if small key then key else initial w
  else initial w

-- A period before a letter is different from the period in "v2.0".
-- Check the whole spelling before interpreting '/' and '-' as joiners.
private def protectedSpelling (w : List Char) : Bool :=
  let rec go (prev : Char) : List Char → Bool
    | [] => false
    | c :: cs =>
      c == '@' || ((prev == '.' || prev == ':') && ActionData.letter c) ||
        (prev == ':' && c == '/') || go c cs
  go ' ' w

private def joint (c : Char) := c == '-' || c == '/'

private def spelling (force : Bool) (w : List Char) : String :=
  if protectedSpelling w then String.ofList w
  else if !w.any joint then word force w
  else if (w.head?).any joint then String.ofList w
  else
    let rec parts (out : String) (rev : List Char) : List Char → String
      | [] => out ++ word true rev.reverse
      | c :: cs =>
        if joint c then parts ((out ++ word true rev.reverse).push c) [] cs
        else parts out (c :: rev) cs
    parts "" [] w

private inductive Chunk where
  | token (cs : List Char)
  | literal (cs : List Char)

private def chunks (s : List Char) : List Chunk :=
  let flush (lexical : Bool) (rev : List Char) (acc : List Chunk) :=
    if rev.isEmpty then acc
    else if lexical && rev.any nucleus then .token rev.reverse :: acc
    else .literal rev.reverse :: acc
  let rec go (lexical : Bool) (rev : List Char) (acc : List Chunk) : List Char → List Chunk
    | [] => (flush lexical rev acc).reverse
    | c :: cs =>
      let k := inSpelling c
      if k == lexical then go k (c :: rev) acc cs
      else go k [c] (flush lexical rev acc) cs
  go false [] [] s

-- A stop introduces a new title segment when followed by whitespace;
-- a bare dash, even with whitespace on both sides, does not.
private inductive Position where | inside | stop | fresh
  deriving BEq

private def advance (p : Position) (c : Char) : Position :=
  if ActionData.white c then
    if p == .inside then .inside else .fresh
  else match c with
    | '.' | ':' | ';' | '?' | '!' => .stop
    | ')' | ']' | '"' | '\'' | '”' | '’' | '`' => if p == .stop then .stop else .inside
    | _ => .inside

private def assemble (xs : List Chunk) : String :=
  let total := xs.foldl (fun n x => match x with | .token _ => n+1 | .literal _ => n) (0 : Nat)
  let rec go (out : String) (p : Position) (left : Nat) : List Chunk → String
    | [] => out
    | .literal cs :: more =>
      go (out ++ String.ofList cs) (cs.foldl advance p) left more
    | .token cs :: more =>
      let force := left == total || left == 1 || p == .fresh
      go (out ++ spelling force cs) (cs.foldl advance .inside) (left-1) more
  go "" .inside total xs

def convert (s : String) : String :=
  let trimmed := ((s.toList.dropWhile ActionData.white).reverse.dropWhile ActionData.white).reverse
  let cs := if trimmed.any changesWhenUpper then trimmed else (ActionData.lower (String.ofList trimmed)).toList
  assemble (chunks cs)

end Srgn.Titlecase
