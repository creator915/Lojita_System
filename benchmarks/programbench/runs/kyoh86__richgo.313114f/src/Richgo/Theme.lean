import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Oracle.PosixFunctor
import Richgo.Types
import Richgo.Cli
import Richgo.Stream
import Richgo.Config
import Richgo.Regex
import Richgo.Format
namespace Richgo.Theme
open LojitaCtx.Posix LojitaCtx.Oracle Richgo.Types Richgo.Cli

structure Theme where
  outColor : Bool := false
  errColor : Bool := false
  settings : Settings := {}
  removals : List Richgo.Regex.Compiled := []

def load (i : Invocation) :=
  let out := i.color 1
  let err := i.color 2
  PosixMachine.doneOr (A := Theme) <|
    if modeOf i.args == .go || !(out || err) then .inl {}
    else .inr <| (Richgo.Config.load i.env).map fun s =>
      { outColor := out, errColor := err, settings := s,
        removals := s.removals.filterMap Richgo.Regex.compile }

/-- Pass redirected data through as bytes. Only decode a line for a sink
    requesting decoration; an ill-formed UTF-8 line remains byte-preserving. -/
def render (t : Theme) : Richgo.Stream.Render := fun fd b =>
  if !(if fd == 2 then t.errColor else t.outColor) then some b
  else match String.fromUTF8? b.toByteArray with
    | none => some b
    | some s =>
      if t.removals.any (fun re => Richgo.Regex.«matches» re s) then none
      else (Richgo.Format.line t.settings s).map bytes

end Richgo.Theme
