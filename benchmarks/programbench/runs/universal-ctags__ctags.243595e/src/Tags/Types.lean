import Std.Data.HashMap
namespace Tags.Types

/-- Source context. Lines have CR and LF stripped. Parser line numbers start at 1. -/
structure Src where
  path : String
  lang : String
  lines : Array String
  content : String
  opts : List (String × String) := []
  kinds : String := ""
  extras : String := ""
  deriving Inhabited

def Src.line (s : Src) (n : Nat) : String := s.lines[n-1]?.getD ""
def Src.opt (s : Src) (key : String) (fallback := "") : String :=
  (s.opts.reverse.lookup key).getD fallback

/-- A definition or reference, before filtering, qualification and formatting. -/
structure Tag where
  name : String
  line : Nat
  k : String
  kind : String := ""
  scope : String := ""
  scopeKind : String := ""
  typeref : String := ""
  file : Bool := false
  signature : String := ""
  access : String := ""
  inherits : String := ""
  impl : String := ""
  endLine : Nat := 0
  nth : Option Nat := none
  role : String := ""
  extra : String := ""
  fields : List (String × String) := []
  xpath : String := ""
  truncate : Bool := false
  qual : Option String := none
  lang : String := ""
  deriving Inhabited, Repr

def tag (name : String) (line : Nat) (k : String) : Tag := { name, line, k }
def trim (s : String) : String := s.trimAscii.toString
def unlead (s : String) : String := s.trimAsciiStart.toString
def untrail (s : String) : String := s.trimAsciiEnd.toString
def drop (s : String) (n : Nat) : String := (s.drop n).toString
def take (s : String) (n : Nat) : String := (s.take n).toString
def left (s sep : String) : String := (s.splitOn sep).headD ""
def right (s sep : String) : String := String.intercalate sep ((s.splitOn sep).drop 1)
def words (s : String) : List String := (s.splitToList Char.isWhitespace).filter (· != "")
def compact (s : String) : String := String.intercalate " " (words s)
def isIdent (c : Char) : Bool := c.isAlphanum || c == '_' || c.toNat > 127
def ident (s : String) : String := String.ofList ((unlead s).toList.takeWhile isIdent)
def joinScope (sc name : String) (sep := ".") : String := if sc == "" then name else sc ++ sep ++ name

end Tags.Types
