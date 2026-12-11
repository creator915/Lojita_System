import LojitaCtx.Posix.Types
namespace Rich.Types

inductive Kind where
  | plain | build | start | pass | fail | skip
  | passPackage | failPackage | covered | uncovered | file | line
  deriving Inhabited, BEq, Repr, DecidableEq

structure Style where
  hide : Bool := false
  bg : String := ""
  fg : String := ""
  attrs : List Nat := []
  deriving Inhabited, Repr

def sgr (n : Nat) := "\x1b[" ++ toString n ++ "m"
def Style.codes (s : Style) := s.bg ++ s.fg ++ String.join (s.attrs.map sgr)

def defaults : Kind → Style
  | .build | .uncovered => { fg := sgr 33, attrs := [1] }
  | .start | .skip => { fg := sgr 90 }
  | .pass | .covered => { fg := sgr 32 }
  | .fail => { fg := sgr 31, attrs := [1] }
  | .passPackage => { fg := sgr 32, hide := true }
  | .failPackage => { fg := sgr 31, attrs := [1], hide := true }
  | .file => { fg := sgr 36 }
  | .line => { fg := sgr 35 }
  | .plain => {}

structure Config where
  labelType : String := "long"
  style : Kind → Style := defaults
  coverThreshold : Float := 50.0
  leaveTestPrefix : Bool := false
  removals : List String := []
  deriving Inhabited

end Rich.Types
