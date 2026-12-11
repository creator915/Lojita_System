import LojitaCtx.Posix.Types
import Rg.Types
namespace Rg.Links
open LojitaCtx.Posix Rg.Types

-- POSIX expansions. The path already starts with a slash.
private def expand : String → String
  | "default" | "file" => "file://{host}{path}"
  | "grep+" => "grep+://{path}:{line}"
  | "kitty" => "file://{host}{path}#{line}"
  | "macvim" => "mvim://open?url=file://{path}&line={line}&column={column}"
  | "textmate" => "txmt://open?url=file://{path}&line={line}&column={column}"
  | "vscode" => "vscode://file{path}:{line}:{column}"
  | "vscode-insiders" => "vscode-insiders://file{path}:{line}:{column}"
  | "vscodium" => "vscodium://file{path}:{line}:{column}"
  | "none" => ""
  | fmt => fmt

private inductive Field where
  | path | line | column | host | wslprefix
  deriving BEq

private def parseField : String → Except String Field
  | "path" => .ok .path
  | "line" => .ok .line
  | "column" => .ok .column
  | "host" => .ok .host
  | "wslprefix" => .ok .wslprefix
  | s => .error ("invalid hyperlink format variable: '" ++ s ++
      "', choose from: path, line, column, host, wslprefix")

private inductive Piece where
  | lit (s : String)
  | var (f : Field)

private inductive Mode where
  | literal | variable

private def flush (revText : List Char) (revPieces : List Piece) : List Piece :=
  match revText with
  | [] => revPieces
  | _ => .lit (String.ofList revText.reverse) :: revPieces

-- Both accumulators run backwards. Doubled braces quote one literal brace;
-- they never open a field in the resulting text.
private def scan : List Char → Mode → List Char → List Piece → Except String (List Piece)
  | [], .literal, cs, ps => .ok (flush cs ps).reverse
  | [], .variable, _, _ =>
    .error "unclosed variable: found '{' without a corresponding '}' following it"
  | '{' :: '{' :: xs, .literal, cs, ps => scan xs .literal ('{' :: cs) ps
  | '}' :: '}' :: xs, .literal, cs, ps => scan xs .literal ('}' :: cs) ps
  | '{' :: xs, .literal, cs, ps => scan xs .variable [] (flush cs ps)
  | '}' :: _, .literal, _, _ =>
    .error "unopened variable: found '}' without a corresponding '{' preceding it"
  | '}' :: xs, .variable, cs, ps => do
    let f ← parseField (String.ofList cs.reverse)
    scan xs .literal [] (.var f :: ps)
  | c :: xs, m, cs, ps => scan xs m (c :: cs) ps

private def parse (fmt : String) := scan (expand fmt).toList .literal [] []

private def mentions (ps : List Piece) (f : Field) : Bool :=
  ps.any fun | .var g => g == f | .lit _ => false

def hasLine (fmt : String) : Bool :=
  match parse fmt with
  | .ok ps => mentions ps .line
  | .error _ => false

private def asciiAlnum (n : Nat) : Bool :=
  ('a'.toNat ≤ n && n ≤ 'z'.toNat) || ('A'.toNat ≤ n && n ≤ 'Z'.toNat) ||
    ('0'.toNat ≤ n && n ≤ '9'.toNat)

private def schemeChar (c : Char) : Bool :=
  asciiAlnum c.toNat || c == '+' || c == '-' || c == '.'

-- The scheme and its colon must be part of the initial literal (not a field).
private def startsWithScheme : List Piece → Bool
  | .lit s :: _ =>
    match s.toList with
    | [] => false
    | c :: cs => schemeChar c && (cs.dropWhile schemeChar).head? == some ':'
  | _ => false

private def compile (fmt : String) : Except String (List Piece) := do
  let ps ← parse fmt
  if ps.isEmpty then return []
  if !(ps.any fun | .var _ => true | .lit _ => false) then
    throw ("at least a {path} variable is required in a hyperlink format, or otherwise use a valid alias: " ++
      "default, file, grep+, kitty, macvim, none, textmate, vscode, vscode-insiders, vscodium")
  if !mentions ps .path then
    throw "the {path} variable is required in a hyperlink format"
  if mentions ps .column && !mentions ps .line then
    throw "the hyperlink format contains a {column} variable, but no {line} variable is present"
  if !startsWithScheme ps then
    throw "the hyperlink format must start with a valid URL scheme, i.e., [0-9A-Za-z+-.]+:"
  return ps

def validate (fmt : String) : Option String :=
  match compile fmt with
  | .ok _ => none
  | .error msg => some ("invalid hyperlink format: " ++ msg)

private def hexDigit (d : UInt8) : UInt8 :=
  if d < 10 then 0x30 + d else 0x41 + (d - 10)

-- Encode UTF-8 bytes, retaining RFC 3986 unreserved bytes and path separators.
private def pathBytes (path : String) : Bytes :=
  (b path).flatMap fun u =>
    if asciiAlnum u.toNat || u == 0x2D || u == 0x2E || u == 0x5F || u == 0x7E || u == 0x2F
    then [u] else [0x25, hexDigit (u / 16), hexDigit (u % 16)]

private def subst (host path line col : Bytes) : Piece → Bytes
  | .lit s => b s
  | .var .path => path
  | .var .line => line
  | .var .column => col
  | .var .host => host
  | .var .wslprefix => []

private def osc8 : Bytes := [0x1B, 0x5D, 0x38, 0x3B, 0x3B]
private def st : Bytes := [0x1B, 0x5C]

def span (fmt host absolutePath : String) (line col : Nat) (content : Bytes) : Bytes :=
  if absolutePath.isEmpty then content
  else
    match compile fmt with
    | .error _ | .ok [] => content
    | .ok ps =>
      let url := ps.flatMap (subst (b host) (pathBytes absolutePath) (b (toString line)) (b (toString col)))
      osc8 ++ url ++ st ++ content ++ osc8 ++ st

end Rg.Links
