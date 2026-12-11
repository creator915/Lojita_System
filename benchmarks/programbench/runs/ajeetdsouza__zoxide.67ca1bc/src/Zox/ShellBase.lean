import Zox.Types
namespace Zox.ShellBase

open Zox.Types

inductive Hook where
  | none
  | prompt
  | pwd
  deriving DecidableEq, Repr

structure Options where
  hook : Hook := .pwd
  cmd : Option String := some "z"
  echo : Bool := false
  resolveSymlinks : Bool := false
  doctor : Bool := true
  deriving Repr

-- The doctor switch is consulted by the emitted scripts at shell run time.
-- Unlike ECHO and RESOLVE_SYMLINKS it does not specialize the rendering.
def options (ctx : Context) (c : Call) : Options where
  hook := match c.opt "hook" with
    | some "none" => .none
    | some "prompt" => .prompt
    | _ => .pwd
  cmd := if c.has "no-cmd" || c.has "no-aliases" then none else some ((c.opt "cmd").getD "z")
  echo := ctx.var "_ZO_ECHO" == "1"
  resolveSymlinks := ctx.var "_ZO_RESOLVE_SYMLINKS" == "1"

def pwdFlag (o : Options) : String :=
  if o.resolveSymlinks then "-P" else "-L"

def banner : String := "# =============================================================================\n"

def heading (title : String) : String :=
  banner ++ "#\n# " ++ title ++ "\n#\n\n"

def utilityHeader : String := heading "Utility functions for zoxide."
def hookHeader : String := heading "Hook configuration for zoxide."
def internalHeader : String := heading "When using zoxide with --no-cmd, alias these internal functions as desired."
def commandsHeader : String := heading "Commands for zoxide. Disable these using --no-cmd."
def unconfigured : String := "# -- not configured --\n\n"

end Zox.ShellBase
