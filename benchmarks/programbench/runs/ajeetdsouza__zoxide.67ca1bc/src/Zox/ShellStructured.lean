import Zox.Types
import Zox.ShellBase
namespace Zox.ShellStructured

open Zox.Types Zox.ShellBase

-- Section bodies include their own trailing whitespace; headings are shared.

-- elvish

private def elvishUtilities (o : Options) : String :=
  r#"# cd + custom logic based on the value of _ZO_ECHO.
fn __zoxide_cd {|path|
    builtin:cd $path
"# ++
  (if o.echo then "    builtin:echo $pwd\n" else "") ++
  r#"}

"#

private def elvishHooks (o : Options) : String :=
  r#"# Initialize hook to track previous directory.
var oldpwd = $builtin:pwd
set builtin:before-chdir = [$@builtin:before-chdir {|_| set oldpwd = $builtin:pwd }]

# Initialize hook to add directories to zoxide.
"# ++
  (if o.hook = .none then
    unconfigured
  else
    r#"if (builtin:not (builtin:eq $E:__zoxide_shlvl $E:SHLVL)) {
    set E:__zoxide_shlvl = $E:SHLVL
"# ++
    (if o.hook = .prompt then
      "    set edit:before-readline = [$@edit:before-readline {|| zoxide add -- $pwd }]\n"
    else
      "    set builtin:after-chdir = [$@builtin:after-chdir {|_| zoxide add -- $pwd }]\n") ++
    r#"}

"#)

private def elvishNavigation : String :=
  r#"# Jump to a directory using only keywords.
fn __zoxide_z {|@rest|
    if (builtin:eq [] $rest) {
        __zoxide_cd ~
    } elif (builtin:eq [-] $rest) {
        __zoxide_cd $oldpwd
    } elif (and ('builtin:==' (builtin:count $rest) 1) (path:is-dir &follow-symlink=$true $rest[0])) {
        __zoxide_cd $rest[0]
    } else {
        var path
        try {
            set path = (zoxide query --exclude $pwd -- $@rest)
        } catch {
        } else {
            __zoxide_cd $path
        }
    }
}
edit:add-var __zoxide_z~ $__zoxide_z~

# Jump to a directory using interactive search.
fn __zoxide_zi {|@rest|
    var path
    try {
        set path = (zoxide query --interactive -- $@rest)
    } catch {
    } else {
        __zoxide_cd $path
    }
}
edit:add-var __zoxide_zi~ $__zoxide_zi~

"#

private def elvishCommands (o : Options) : String :=
  match o.cmd with
  | none => unconfigured
  | some cmd =>
    "edit:add-var " ++
    cmd ++
    "~ $__zoxide_z~\nedit:add-var " ++
    cmd ++
    r#"i~ $__zoxide_zi~

# Load completions.
fn __zoxide_z_complete {|@rest|
    if (!= (builtin:count $rest) 2) {
        builtin:return
    }
    edit:complete-filename $rest[1] |
        builtin:each {|completion|
            var dir = $completion[stem]
            if (path:is-dir $dir) {
                builtin:put $dir
            }
        }
}
set edit:completion:arg-completer["# ++
    cmd ++
    r#"] = $__zoxide_z_complete~

"#

private def elvishInstallNote : String :=
  r#"#
# To initialize zoxide, add this to your configuration (usually
# ~/.elvish/rc.elv):
#
#   eval (zoxide init elvish | slurp)
#
# Note: zoxide only supports elvish v0.18.0 and above.
"#

def elvish (o : Options) : String :=
  "use builtin\nuse path\n\n" ++
  utilityHeader ++ elvishUtilities o ++
  hookHeader ++ elvishHooks o ++
  internalHeader ++ elvishNavigation ++
  commandsHeader ++ elvishCommands o ++
  banner ++ elvishInstallNote

-- fish

private def fishUtilities (o : Options) : String :=
  r#"# pwd based on the value of _ZO_RESOLVE_SYMLINKS.
function __zoxide_pwd
    builtin pwd "# ++
  pwdFlag o ++
  r#"
end

# A copy of fish's internal cd function. This makes it possible to use
# `alias cd=z` without causing an infinite loop.
if ! builtin functions --query __zoxide_cd_internal
    if status list-files functions/cd.fish &>/dev/null
        status get-file functions/cd.fish | string replace --regex -- '^function cd\s' 'function __zoxide_cd_internal ' | source
    else
        string replace --regex -- '^function cd\s' 'function __zoxide_cd_internal ' <$__fish_data_dir/functions/cd.fish | source
    end
end

# cd + custom logic based on the value of _ZO_ECHO.
function __zoxide_cd
    if set -q __zoxide_loop
        builtin echo "zoxide: infinite loop detected"
        builtin echo "Avoid aliasing `cd` to `z` directly, use `zoxide init --cmd=cd fish` instead"
        return 1
    end
    __zoxide_loop=1 __zoxide_cd_internal $argv
"# ++
  (if o.echo then "    and __zoxide_pwd\n" else "") ++
  r#"end

"#

private def fishHooks (o : Options) : String :=
  if o.hook = .none then
    unconfigured
  else
    "# Initialize hook to add new entries to the database.\n" ++
    (if o.hook = .prompt then "function __zoxide_hook --on-event fish_prompt\n" else "function __zoxide_hook --on-variable PWD\n") ++
    r#"    test -z "$fish_private_mode"
    and command zoxide add -- (__zoxide_pwd)
end

"#

private def fishNavigation : String :=
  r#"# Jump to a directory using only keywords.
function __zoxide_z
    set -l argc (builtin count $argv)
    if test $argc -eq 0
        __zoxide_cd $HOME
    else if test "$argv" = -
        __zoxide_cd -
    else if test $argc -eq 1 -a -d $argv[1]
        __zoxide_cd $argv[1]
    else if test $argc -eq 2 -a $argv[1] = --
        __zoxide_cd -- $argv[2]
    else
        set -l result (command zoxide query --exclude (__zoxide_pwd) -- $argv)
        and __zoxide_cd $result
    end
end

# Completions.
function __zoxide_z_complete
    set -l tokens (builtin commandline --current-process --tokenize)
    set -l curr_tokens (builtin commandline --cut-at-cursor --current-process --tokenize)

    if test (builtin count $tokens) -le 2 -a (builtin count $curr_tokens) -eq 1
        # If there are < 2 arguments, use `cd` completions.
        complete --do-complete "'' "(builtin commandline --cut-at-cursor --current-token) | string match --regex -- '.*/$'
    else if test (builtin count $tokens) -eq (builtin count $curr_tokens)
        # If the last argument is empty, use interactive selection.
        set -l query $tokens[2..-1]
        set -l result (command zoxide query --exclude (__zoxide_pwd) --interactive -- $query)
        and __zoxide_cd $result
        and builtin commandline --function cancel-commandline repaint
    end
end
complete --command __zoxide_z --no-files --arguments '(__zoxide_z_complete)'

# Jump to a directory using interactive search.
function __zoxide_zi
    set -l result (command zoxide query --interactive -- $argv)
    and __zoxide_cd $result
end

"#

private def fishCommands (o : Options) : String :=
  match o.cmd with
  | none => unconfigured
  | some cmd =>
    "abbr --erase " ++
    cmd ++
    " &>/dev/null\ncomplete --erase --command " ++
    cmd ++
    "\nalias " ++
    cmd ++
    r#"=__zoxide_z

abbr --erase "# ++
    cmd ++
    "i &>/dev/null\ncomplete --erase --command " ++
    cmd ++
    "i\nalias " ++
    cmd ++
    r#"i=__zoxide_zi

"#

private def fishInstallNote : String :=
  r#"#
# To initialize zoxide, add this to your configuration (usually
# ~/.config/fish/config.fish):
#
#   zoxide init fish | source
"#

def fish (o : Options) : String :=
  utilityHeader ++ fishUtilities o ++
  hookHeader ++ fishHooks o ++
  internalHeader ++ fishNavigation ++
  commandsHeader ++ fishCommands o ++
  banner ++ fishInstallNote

-- nushell

private def nushellHooks (o : Options) : String :=
  if o.hook = .none then
    unconfigured
  else
    r#"# Initialize hook to add new entries to the database.
export-env {
  $env.config = (
    $env.config?
    | default {}
    | upsert hooks { default {} }
"# ++
    (if o.hook = .prompt then
      "    | upsert hooks.pre_prompt { default [] }\n"
    else
      r#"    | upsert hooks.env_change { default {} }
    | upsert hooks.env_change.PWD { default [] }
"#) ++
    r#"  )
  let __zoxide_hooked = (
"# ++
    (if o.hook = .prompt then
      "    $env.config.hooks.pre_prompt | any { try { get __zoxide_hook } catch { false } }\n"
    else
      r#"    $env.config.hooks.env_change.PWD | any { try { get __zoxide_hook } catch { false } }
"#) ++
    r#"  )
  if not $__zoxide_hooked {
"# ++
    (if o.hook = .prompt then
      "    $env.config.hooks.pre_prompt = ($env.config.hooks.pre_prompt | append {\n"
    else
      "    $env.config.hooks.env_change.PWD = ($env.config.hooks.env_change.PWD | append {\n") ++
    "      __zoxide_hook: true,\n" ++
    (if o.hook = .prompt then "      code: {|| ^zoxide add -- $env.PWD}\n" else "      code: {|_, dir| ^zoxide add -- $dir}\n") ++
    r#"    })
  }
}

"#

private def nushellNavigation (o : Options) : String :=
  r#"# Jump to a directory using only keywords.
def --env --wrapped __zoxide_z [...rest: string] {
  let path = match $rest {
    [] => {'~'},
    [ '-' ] => {'-'},
    [ $arg ] if ($arg | path expand | path type) == 'dir' => {$arg}
    _ => {
      ^zoxide query --exclude $env.PWD -- ...$rest | str trim -r -c "\n"
    }
  }
  cd $path
"# ++
  (if o.echo then "  echo $env.PWD\n" else "") ++
  r#"}

# Jump to a directory using interactive search.
def --env --wrapped __zoxide_zi [...rest:string] {
  cd $'(^zoxide query --interactive -- ...$rest | str trim -r -c "\n")'
"# ++
  (if o.echo then "  echo $env.PWD\n" else "") ++
  r#"}

"#

private def nushellCommands (o : Options) : String :=
  match o.cmd with
  | none => unconfigured
  | some cmd =>
    "alias " ++
    cmd ++
    " = __zoxide_z\nalias " ++
    cmd ++
    r#"i = __zoxide_zi

"#

private def nushellInstallNote : String :=
  r#"#
# Add this to your env file (find it by running `$nu.env-path` in Nushell):
#
#   zoxide init nushell | save -f ~/.zoxide.nu
#
# Now, add this to the end of your config file (find it by running
# `$nu.config-path` in Nushell):
#
#   source ~/.zoxide.nu
#
# Note: zoxide only supports Nushell v0.89.0+.
"#

def nushell (o : Options) : String :=
  "# Code generated by zoxide. DO NOT EDIT.\n\n" ++
  hookHeader ++ nushellHooks o ++
  internalHeader ++ nushellNavigation o ++
  commandsHeader ++ nushellCommands o ++
  banner ++ nushellInstallNote

end Zox.ShellStructured
