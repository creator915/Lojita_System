import LojitaCtx.Posix.Types
namespace Richgo.Types
open LojitaCtx.Posix

abbrev Environment := List (Bytes × Bytes)

def bytes (s : String) : Bytes := s.toUTF8.data.toList
def string (b : Bytes) : String := (String.fromUTF8? b.toByteArray).getD ""
def value (env : Environment) (key : String) : Bytes :=
  ((env.find? (fun e => e.1 == bytes key)).map Prod.snd).getD []

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

structure Style where
  hide : Bool := false
  attrs : List String := []
  foreground : String := ""
  background : String := ""
  deriving Inhabited, Repr

def defaultStyle : String → Style
  | "buildStyle" | "uncoveredStyle" => { attrs := ["bold"], foreground := "yellow" }
  | "startStyle" | "skipStyle" => { foreground := "lightBlack" }
  | "passStyle" | "coveredStyle" => { foreground := "green" }
  | "failStyle" => { attrs := ["bold"], foreground := "red" }
  | "passPackageStyle" => { hide := true, foreground := "green" }
  | "failPackageStyle" => { hide := true, attrs := ["bold"], foreground := "red" }
  | "fileStyle" => { foreground := "cyan" }
  | "lineStyle" => { foreground := "magenta" }
  | _ => {}

structure Settings where
  labelType : String := "long"
  styles : List (String × Style) := []
  coverThreshold : Float := 50
  removals : List String := []
  leaveTestPrefix : Bool := false
  deriving Inhabited, Repr

def Settings.style (s : Settings) (key : String) : Style :=
  ((s.styles.find? (fun e => e.1 == key)).map Prod.snd).getD (defaultStyle key)

end Richgo.Types
