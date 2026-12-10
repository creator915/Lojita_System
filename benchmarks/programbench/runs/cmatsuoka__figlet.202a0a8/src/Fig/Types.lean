import Std.Data.HashMap.Basic
namespace Fig.Types

abbrev Row := Array Char
abbrev Glyph := Array Row

structure Font where
  height : Nat
  hardblank : Char
  layout : Nat
  rtl : Bool
  tlf : Bool
  glyphs : Std.HashMap Int Glyph
  deriving Inhabited

inductive Layout where
  | font | full | kern | universal | force | explicit (n : Int)
  deriving Inhabited, BEq

inductive Justify where
  | auto | left | center | right
  deriving Inhabited, BEq

inductive Direction where
  | auto | ltr | rtl
  deriving Inhabited, BEq

structure Config where
  directory : String := "/usr/local/share/figlet"
  font : String := "standard"
  controls : List String := []
  german : Bool := false
  paragraph : Bool := false
  width : Nat := 80
  layout : Layout := .font
  justify : Justify := .auto
  direction : Direction := .auto
  info : Int := -1
  deriving Inhabited

def stripExt (s ext : String) : String :=
  if s.toLower.endsWith ext then (s.dropEnd ext.length).toString else s

def fontStem (s : String) : String :=
  if s.toLower.endsWith ".tlf" then stripExt s ".tlf" else stripExt s ".flf"

def bytes (s : String) : List UInt8 := s.toUTF8.data.toList

-- POSIX option arguments and pathnames are bytes, not necessarily UTF-8.
-- A one-codepoint-per-byte view lets the scanner use ASCII flag syntax
-- without decoding or replacing any bytes in its operands.
def argView (bs : List UInt8) : String := String.ofList (bs.map (fun b => Char.ofNat b.toNat))
def argBytes (s : String) : List UInt8 := s.toList.map (fun c => UInt8.ofNat c.toNat)

end Fig.Types
