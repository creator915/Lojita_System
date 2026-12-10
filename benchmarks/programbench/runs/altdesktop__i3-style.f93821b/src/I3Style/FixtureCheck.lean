import I3Style.Types
import I3Style.Platform
import I3Style.Validator
import I3Style.Effects
import I3Style.Application
import I3Style.Main
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
import LojitaCtx.Io.FsLib
namespace I3Style.FixtureCheck

open I3Style.Types I3Style.Platform I3Style.Effects I3Style.Application LojitaCtx.Posix

def dir := "i3-style-fixture"
def file (name : String) := join dir name

/-- A native test peer, selected by argv. Both command endpoints are private
to this test's working directory; it never changes the environment or PATH of
the reference program. -/
def peer : List String → Script UInt32
  | ["-C", "-c", input] => .ask (.read input) fun
    | .ok cfg => if cfg.contains "reject-candidate" && cfg.contains "client.focused"
      then stop 1 "" "candidate rejected\n" else .done 0
    | .error e => fail e
  | ["reload"] => .ask (.write (file "reloaded") "yes") (andCheck (fun _ => .done 0))
  | _ => .done 2

def setup : Free Bool := do
  let made ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none (b dir) 0o700))).toSys hFs
  match made with
  | .ok () =>
    let link := fun path => FreeSys.call (PolyOp.mutate
      (.graph (.symlink (b "/proc/self/exe") none (b (file path))))).toSys hFs
    let a ← link "i3"
    let c ← link "i3-msg"
    match a, c with
    | .ok (), .ok () => return true
    | _, _ =>
      let _ ← unlink (file "i3")
      let _ ← unlink (file "i3-msg")
      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none (b dir) true))).toSys hFs
      return false
  | _ => return false

def cleanup : Free Unit := do
  let names := ["i3","i3-msg","config","reloaded","theme.yaml","saved"]
  for name in names do
    let _ ← unlink (file name)
    pure ()
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none (b dir) true))).toSys hFs
  return ()

def withTestEnv {A : Type} (env : Env) : Script A → Script A
  | .done a => .done a
  | .ask .environment k => withTestEnv env (k env)
  | .ask op k => .ask op fun a => withTestEnv env (k a)

def expected := "# test templating with a minimal config\nfont pango:Fira Mono 8\n\nbindsym Right focus right\n\nbar {\n  colors {\n    separator #dc322f\n    background #002b36\n    statusline #268bd2\n    focused_workspace #fdf6e3 #859900 #fdf6e3\n    active_workspace #fdf6e3 #6c71c4 #fdf6e3\n    inactive_workspace #586e75 #93a1a1 #002b36\n    urgent_workspace #d33682 #d33682 #fdf6e3\n  }\n}\nclient.focused #859900 #859900 #fdf6e3 #6c71c4\nclient.focused_inactive #073642 #073642 #eee8d5 #6c71c4\nclient.unfocused #073642 #073642 #93a1a1 #586e75\nclient.urgent #d33682 #d33682 #fdf6e3 #dc322f\n"

def input := "# test templating with a minimal config\nfont pango:Fira Mono 8\n\nbindsym Right focus right\n\nbar {\n}\n"

def runArgs (as : List String) : Script UInt32 :=
  match I3Style.Main.interface.parse as with
  | .stop rc out err => stop rc out err
  | .run opts => withTestEnv { path := [dir], tmp := dir } (dispatch I3Style.Main.interface opts)

def must (pred : Bool) (error : String) (next : Script UInt32) : Script UInt32 :=
  if pred then next else fail error

def fixture : Script UInt32 :=
  let cfg := file "config"
  let yml := file "theme.yaml"
  let saved := file "saved"
  .ask (.write cfg input) <| andCheck fun _ =>
    (runArgs ["-sr", "-c", cfg, "solarized"]).bind fun rc =>
    must (rc == 0) "apply+reload failed" <|
    .ask (.read cfg) <| andCheck fun applied =>
    must (applied == expected) ("wrong rendered config:\n" ++ applied) <|
    .ask (.read (file "reloaded")) <| andCheck fun r =>
    must (r == "yes") "missing reload" <|
    (runArgs ["--to-theme", cfg, "-o", yml]).bind fun exportRc =>
    must (exportRc == 0) "export failed" <|
    .ask (.write cfg input) <| andCheck fun _ =>
    (runArgs [yml, "-c", cfg, "-o", saved]).bind fun rc' =>
    must (rc' == 0) "theme import failed" <|
    .ask (.read saved) <| andCheck fun again =>
    must (again == applied) ("theme export changed colors:\n" ++ again) <|
    .ask (.write cfg ("# reject-candidate\n" ++ input)) <| andCheck fun _ =>
    (runArgs ["purple", "-c", cfg, "-o", saved]).bind fun rc'' =>
    must (rc'' != 0) "accepted rejected candidate" <|
    .ask (.read saved) <| andCheck fun final =>
    must (final == again) "failure changed output" (stop 0 "fixture checks passed\n" "")

def app :=
  (PosixMachine.ofFree args).bind fun argv =>
    if argv == ["run"] then
      (PosixMachine.ofFree setup).bind fun ready =>
        (interpret (if ready then fixture else fail "fixture setup failed")).bind fun rc =>
          PosixMachine.ofFree (A := UInt32) do
            if ready then cleanup
            return rc
    else
      (PosixMachine.ofFree (pure true : Free Bool)).bind fun _ =>
        (interpret (peer argv)).bind fun rc => PosixMachine.ofFree (pure rc : Free UInt32)

end I3Style.FixtureCheck
