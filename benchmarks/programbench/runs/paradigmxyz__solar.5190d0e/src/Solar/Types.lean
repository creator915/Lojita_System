import Std.Data.HashMap
namespace Solar.Types

structure Options where
  inputs : List String := []
  threads : Nat := 8
  evm : String := "prague"
  stop : String := ""
  outDir : Option String := none
  abi : Bool := false
  hashes : Bool := false
  basePath : Option String := none
  includes : List String := []
  allowPaths : List String := []
  color : String := "auto"
  verbose : Bool := false
  pretty : Bool := false
  prettyErr : Bool := false
  format : String := "human"
  human : String := "unicode"
  width : Nat := 140
  noWarnings : Bool := false
  unstable : List String := []
  deriving Inhabited, Repr

structure Output where
  code : UInt32 := 0
  out : String := ""
  err : String := ""
  deriving Inhabited, Repr

structure Source where
  file : String := ""
  data : String := ""
  realPath : String := ""
  deriving Inhabited, Repr

-- Offsets are zero-based UTF-8 byte indices; the end is exclusive.
structure Span where
  src : Source
  start : Nat
  stop : Nat
  deriving Inhabited, Repr

structure Note where
  level : String := "note"
  msg : String
  span : Option Span := none
  label : String := ""
  deriving Inhabited, Repr

structure Diag where
  level : String := "error"
  msg : String
  span : Option Span := none
  label : String := ""
  notes : List Note := []
  deriving Inhabited, Repr

structure Tok where
  val : String := ""
  start : Nat := 0
  stop : Nat := 0
  deriving Inhabited, Repr

def Tok.span (t : Tok) (src : Source) : Span := ⟨src, t.start, t.stop⟩

def repeats (s : String) (n : Nat) := String.join (List.replicate n s)

def hexDigit (n : Nat) : Char := Char.ofNat (if n < 10 then 48+n else 87+n)

def escape (c : Char) : String :=
  match c with
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\t' => "\\t"
  | '"' => "\\\""
  | '\\' => "\\\\"
  | _ => if c.toNat < 32 then "\\u00" ++ String.ofList [hexDigit (c.toNat/16), hexDigit (c.toNat%16)] else String.singleton c

def quote (s : String) := "\"" ++ String.join (s.toList.map escape) ++ "\""

def obj (xs : List (String × String)) := "{" ++ String.intercalate "," (xs.map fun (k,v) => quote k ++ ":" ++ v) ++ "}"
def arr (xs : List String) := "[" ++ String.intercalate "," xs ++ "]"

-- Format a compact JSON serialization, preserving field order.
def prettify (s : String) : String := Id.run do
  let mut out := ""
  let mut depth := 0
  let mut inStr := false
  let mut escaped := false
  let mut afterOpen := false
  for c in s.toList do
    if inStr then
      out := out.push c
      if !escaped && c == '"' then inStr := false
      escaped := !escaped && c == '\\'
    else if c == ']' || c == '}' then
      depth := depth - 1
      if !afterOpen then out := out ++ "\n" ++ repeats "  " depth
      out := out.push c
      afterOpen := false
    else
      if afterOpen then out := out ++ "\n" ++ repeats "  " depth
      afterOpen := c == '[' || c == '{'
      if afterOpen then depth := depth + 1
      inStr := c == '"'
      out := out.push c
      if c == ':' then out := out.push ' '
      if c == ',' then out := out ++ "\n" ++ repeats "  " depth
  return out

end Solar.Types
