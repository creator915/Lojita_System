import Tparse.Types
import Tparse.Runtime
import Tparse.Parser
import Tparse.Follow
namespace Tparse.Feed

open Tparse.Types Tparse.Runtime Tparse.Follow

structure State where
  seen : Bool := false
  skipped : Nat := 0
  failed : List (String × String) := []
  rev : List Event := []
  cursor : LiveCursor := liveInit

def noEvents := "no parsable events: Make sure to run go test with -json flag"

-- The scanner tolerates a bounded preamble, but the JSON stream itself is strict.
def next (diagnose : String → String) (o : Options) (s : State) (line : String) : Except String (LineStep State) :=
  let parsed := (Tparse.Parser.event? line).bind fun e =>
    -- time.Time's custom decoder sees the quoted spelling, not the
    -- unescaped text. Ordinary JSON string fields are still unescaped.
    if !e.time.isEmpty && line.contains "\\u" && !(diagnose line).isEmpty then none else some e
  match parsed with
  | none =>
    if s.seen || s.skipped >= 50 then .error (diagnose line) else
      let raw := if o.follow then line ++ "\n" else ""
      let failed := match legacyBuild? line with
        | some info => info :: s.failed
        | none => s.failed
      .ok {state := {s with skipped := s.skipped+1, failed},
           rawEcho := true, out := if o.followOutput.isEmpty then raw else "",
           logText := if o.followOutput.isEmpty then "" else raw}
  | some e =>
    let (st, out, logText) := liveStep o s.cursor e
    let keep := keepEvent o e
    let es := if keep && e.importPath.isEmpty then e :: s.rev else s.rev
    let err := if keep && !e.importPath.isEmpty then e.output else ""
    .ok {state := {s with seen := true, cursor := st, rev := es}, out, logText, err}

end Tparse.Feed
