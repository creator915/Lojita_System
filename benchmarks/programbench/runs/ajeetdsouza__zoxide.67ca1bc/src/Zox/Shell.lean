import Zox.Types
import Zox.ShellBase
import Zox.ShellSh
import Zox.ShellStructured
import Zox.ShellExtras
namespace Zox.Shell

open Zox.Types Zox.ShellBase

def script? (shell : String) (o : Options) : Option String :=
  match shell with
  | "bash" => some (ShellSh.bash o)
  | "elvish" => some (ShellStructured.elvish o)
  | "fish" => some (ShellStructured.fish o)
  | "nushell" => some (ShellStructured.nushell o)
  | "posix" | "ksh" => some (ShellSh.posix o)
  | "powershell" => some (ShellExtras.powershell o)
  | "tcsh" => some (ShellExtras.tcsh o)
  | "xonsh" => some (ShellExtras.xonsh o)
  | "zsh" => some (ShellSh.zsh o)
  | _ => none

-- The CLI parser supplies the positional shell and option/value pairs.
def run (ctx : Context) (c : Call) : Reply :=
  match c.args with
  | [shell] =>
    match script? shell (options ctx c) with
    | some script => {out := script}
    | none => fail ("unsupported shell: " ++ shell)
  | _ => fail "expected one shell for init"

theorem run_no_save (ctx : Context) (c : Call) : (run ctx c).save = none := by
  unfold run
  split <;> first | rfl | (split <;> rfl)

theorem run_env_congr (c : Call) (a b : Context)
    (he : a.var "_ZO_ECHO" = b.var "_ZO_ECHO")
    (hs : a.var "_ZO_RESOLVE_SYMLINKS" = b.var "_ZO_RESOLVE_SYMLINKS") :
    run a c = run b c := by
  have h : options a c = options b c := by simp [options, he, hs]
  unfold run
  rw [h]

end Zox.Shell
