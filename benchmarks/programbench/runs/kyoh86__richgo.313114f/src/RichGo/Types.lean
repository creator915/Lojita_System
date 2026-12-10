import LojitaCtx.Posix.Types
namespace RichGo.Types

inductive Kind where
  | plain | build | start | pass | fail | skip | passPackage | failPackage
  | covered | uncovered | file | line
  deriving Repr, Inhabited, DecidableEq, BEq

structure Style where
  hide : Bool := false
  fg : String := ""
  bg : String := ""
  attrs : List Nat := []
  deriving Repr, Inhabited

def esc (code : String) : String := "\x1b[" ++ code ++ "m"

def Style.seq (s : Style) : String :=
  (if s.bg.isEmpty then "" else esc s.bg) ++
  (if s.fg.isEmpty then "" else esc s.fg) ++
  String.join (([1,2,3,4,5,6,7,8,9,51,52,53] : List Nat).filterMap
    fun n => if s.attrs.contains n then some (esc (toString n)) else none)

def defaultStyle : Kind → Style
  | .plain => {}
  | .build => { fg := "33", attrs := [1] }
  | .start | .skip => { fg := "90" }
  | .pass | .covered => { fg := "32" }
  | .fail => { fg := "31", attrs := [1] }
  | .passPackage => { fg := "32", hide := true }
  | .failPackage => { fg := "31", attrs := [1], hide := true }
  | .uncovered => { fg := "33", attrs := [1] }
  | .file => { fg := "36" }
  | .line => { fg := "35" }

structure Config where
  labelType : String := "long"
  leaveTestPrefix : Bool := false
  coverThreshold : Int := 50
  removals : List String := []
  style : Kind → Style := defaultStyle
  deriving Inhabited

def Config.setStyle (c : Config) (k : Kind) (v : Style) : Config :=
  { c with style := fun i => if i == k then v else c.style i }

end RichGo.Types
