import Zox.Types
import Zox.ShellBase
namespace Zox.ShellSh

open Zox.Types Zox.ShellBase

-- Section bodies include their own trailing whitespace; headings are shared.

-- bash

private def bashZshUtilities (o : Options) : String :=
  r#"# pwd based on the value of _ZO_RESOLVE_SYMLINKS.
function __zoxide_pwd() {
    \builtin pwd "# ++
  pwdFlag o ++
  r#"
}

# cd + custom logic based on the value of _ZO_ECHO.
function __zoxide_cd() {
    # shellcheck disable=SC2164
    \builtin cd -- "$@""# ++
  (if o.echo then " && __zoxide_pwd" else "") ++
  r#"
}

"#

private def bashHooks (o : Options) : String :=
  (if o.hook = .none then
    r#"# Report common issues.
function __zoxide_doctor() {
    return 0
"#
  else
    "# Hook to add new entries to the database.\n" ++
    (if o.hook = .prompt then
      ""
    else
      r#"__zoxide_oldpwd="$(__zoxide_pwd)"

"#) ++
    r#"function __zoxide_hook() {
    \builtin local -r retval="$?"
"# ++
    (if o.hook = .prompt then
      r#"    # shellcheck disable=SC2312
    \command zoxide add -- "$(__zoxide_pwd)"
"#
    else
      r#"    \builtin local pwd_tmp
    pwd_tmp="$(__zoxide_pwd)"
    if [[ ${__zoxide_oldpwd} != "${pwd_tmp}" ]]; then
        __zoxide_oldpwd="${pwd_tmp}"
        \command zoxide add -- "${__zoxide_oldpwd}"
    fi
"#) ++
    r#"    return "${retval}"
}

# Initialize hook.
if [[ ${PROMPT_COMMAND:=} != *'__zoxide_hook'* ]]; then
    if [[ "$(declare -p PROMPT_COMMAND 2>&1)" == "declare -a"* ]]; then
        PROMPT_COMMAND=("${PROMPT_COMMAND[@]}" __zoxide_hook)
    else
        # shellcheck disable=SC2128,SC2178
        PROMPT_COMMAND="${PROMPT_COMMAND%"${PROMPT_COMMAND##*[![:space:];]}"}"
        # shellcheck disable=SC2128,SC2178
        PROMPT_COMMAND="${PROMPT_COMMAND:+${PROMPT_COMMAND};}__zoxide_hook"
    fi
fi

# Report common issues.
function __zoxide_doctor() {
    [[ ${_ZO_DOCTOR:-1} -eq 0 ]] && return 0
    # shellcheck disable=SC2199
    [[ ${PROMPT_COMMAND[@]:-} == *'__zoxide_hook'* ]] && return 0
    # shellcheck disable=SC2199
    [[ ${__vsc_original_prompt_command[@]:-} == *'__zoxide_hook'* ]] && return 0

    _ZO_DOCTOR=0
    \builtin printf '%s\n' \
        'zoxide: detected a possible configuration issue.' \
        'Please ensure that zoxide is initialized right at the end of your shell configuration file (usually ~/.bashrc).' \
        '' \
        'If the issue persists, consider filing an issue at:' \
        'https://github.com/ajeetdsouza/zoxide/issues' \
        '' \
        'Disable this message by setting _ZO_DOCTOR=0.' \
        '' >&2
"#) ++
  r#"}

"#

private def bashNavigation : String :=
  r#"__zoxide_z_prefix='z#'

# Jump to a directory using only keywords.
function __zoxide_z() {
    __zoxide_doctor

    # shellcheck disable=SC2199
    if [[ $# -eq 0 ]]; then
        __zoxide_cd ~
    elif [[ $# -eq 1 && $1 == '-' ]]; then
        __zoxide_cd "${OLDPWD}"
    elif [[ $# -eq 1 && -d $1 ]]; then
        __zoxide_cd "$1"
    elif [[ $# -eq 2 && $1 == '--' ]]; then
        __zoxide_cd "$2"
    elif [[ ${@: -1} == "${__zoxide_z_prefix}"?* ]]; then
        # shellcheck disable=SC2124
        \builtin local result="${@: -1}"
        __zoxide_cd "${result:${#__zoxide_z_prefix}}"
    else
        \builtin local result
        # shellcheck disable=SC2312
        result="$(\command zoxide query --exclude "$(__zoxide_pwd)" -- "$@")" &&
            __zoxide_cd "${result}"
    fi
}

# Jump to a directory using interactive search.
function __zoxide_zi() {
    __zoxide_doctor
    \builtin local result
    result="$(\command zoxide query --interactive -- "$@")" && __zoxide_cd "${result}"
}

"#

private def bashCommands (o : Options) : String :=
  match o.cmd with
  | none => unconfigured
  | some cmd =>
    "\\builtin unalias " ++
    cmd ++
    " &>/dev/null || \\builtin true\nfunction " ++
    cmd ++
    r#"() {
    __zoxide_z "$@"
}

\builtin unalias "# ++
    cmd ++
    "i &>/dev/null || \\builtin true\nfunction " ++
    cmd ++
    r#"i() {
    __zoxide_zi "$@"
}

# Load completions.
# - Bash 4.4+ is required to use `@Q`.
# - Completions require line editing. Since Bash supports only two modes of
#   line editing (`vim` and `emacs`), we check if either them is enabled.
# - Completions don't work on `dumb` terminals.
if [[ ${BASH_VERSINFO[0]:-0} -eq 4 && ${BASH_VERSINFO[1]:-0} -ge 4 || ${BASH_VERSINFO[0]:-0} -ge 5 ]] &&
    [[ :"${SHELLOPTS}": =~ :(vi|emacs): && ${TERM} != 'dumb' ]]; then

    function __zoxide_z_complete_helper() {
        READLINE_LINE=""# ++
    cmd ++
    r#" ${__zoxide_result@Q}"
        READLINE_POINT=${#READLINE_LINE}
        bind '"\e[0n": accept-line'
        \builtin printf '\e[5n' >/dev/tty
    }

    function __zoxide_z_complete() {
        # Only show completions when the cursor is at the end of the line.
        [[ ${#COMP_WORDS[@]} -eq $((COMP_CWORD + 1)) ]] || return

        # If there is only one argument, use `cd` completions.
        if [[ ${#COMP_WORDS[@]} -eq 2 ]]; then
            \builtin mapfile -t COMPREPLY < <(
                \builtin compgen -A directory -- "${COMP_WORDS[-1]}" || \builtin true
            )
        # If there is a space after the last word, use interactive selection.
        elif [[ -z ${COMP_WORDS[-1]} ]]; then
            # shellcheck disable=SC2312
            __zoxide_result="$(\command zoxide query --exclude "$(__zoxide_pwd)" --interactive -- "${COMP_WORDS[@]:1:${#COMP_WORDS[@]}-2}")" && {
                # In case the terminal does not respond to \e[5n or another
                # mechanism steals the response, it is still worth completing
                # the directory in the command line.
                COMPREPLY=("${__zoxide_z_prefix}${__zoxide_result}/")

                # Note: We here call "bind" without prefixing "\builtin" to be
                # compatible with frameworks like ble.sh, which emulates Bash's
                # builtin "bind".
                bind -x '"\e[0n": __zoxide_z_complete_helper'
                \builtin printf '\e[5n' >/dev/tty
            }
        fi
    }

    \builtin complete -F __zoxide_z_complete -o filenames -- "# ++
    cmd ++
    "\n    \\builtin complete -r " ++
    cmd ++
    r#"i &>/dev/null || \builtin true
fi

"#

private def bashInstallNote : String :=
  r#"#
# To initialize zoxide, add this to your shell configuration file (usually ~/.bashrc):
#
# eval "$(zoxide init bash)"
"#

def bash (o : Options) : String :=
  "# shellcheck shell=bash\n\n" ++
  utilityHeader ++ bashZshUtilities o ++
  hookHeader ++ bashHooks o ++
  internalHeader ++ bashNavigation ++
  commandsHeader ++ bashCommands o ++
  banner ++ bashInstallNote

-- posix

private def posixUtilities (o : Options) : String :=
  r#"# pwd based on the value of _ZO_RESOLVE_SYMLINKS.
__zoxide_pwd() {
    \command pwd "# ++
  pwdFlag o ++
  r#"
}

# cd + custom logic based on the value of _ZO_ECHO.
__zoxide_cd() {
    # shellcheck disable=SC2164
    \command cd "$@""# ++
  (if o.echo then " && __zoxide_pwd" else "") ++
  r#"
}

"#

private def posixHooks (o : Options) : String :=
  match o.hook with
  | .none => unconfigured
  | .prompt =>
    r#"# Hook to add new entries to the database.
__zoxide_hook() {
    \command zoxide add -- "$(__zoxide_pwd || \command true)"
}

# Initialize hook.
if [ "${PS1:=}" = "${PS1#*\$(__zoxide_hook)}" ]; then
    PS1="${PS1}\$(__zoxide_hook)"
fi

# Report common issues.
__zoxide_doctor() {
    [ "${_ZO_DOCTOR:-1}" -eq 0 ] && return 0
    case "${PS1:-}" in
    *__zoxide_hook*) return 0 ;;
    *) ;;
    esac

    _ZO_DOCTOR=0
    \command printf '%s\n' \
        'zoxide: detected a possible configuration issue.' \
        'Please ensure that zoxide is initialized right at the end of your shell configuration file.' \
        '' \
        'If the issue persists, consider filing an issue at:' \
        'https://github.com/ajeetdsouza/zoxide/issues' \
        '' \
        'Disable this message by setting _ZO_DOCTOR=0.' \
        '' >&2
}

"#
  | .pwd =>
    r#"\command printf "%s\n%s\n" \
    "zoxide: PWD hooks are not supported on POSIX shells." \
    "        Use 'zoxide init posix --hook prompt' instead."

"#

private def posixNavigation : String :=
  r#"# Jump to a directory using only keywords.
__zoxide_z() {
    __zoxide_doctor

    if [ "$#" -eq 0 ]; then
        __zoxide_cd ~
    elif [ "$#" -eq 1 ] && [ "$1" = '-' ]; then
        if [ -n "${OLDPWD}" ]; then
            __zoxide_cd "${OLDPWD}"
        else
            # shellcheck disable=SC2016
            \command printf 'zoxide: $OLDPWD is not set'
            return 1
        fi
    elif [ "$#" -eq 1 ] && [ -d "$1" ]; then
        __zoxide_cd "$1"
    else
        __zoxide_result="$(\command zoxide query --exclude "$(__zoxide_pwd || \command true)" -- "$@")" &&
            __zoxide_cd "${__zoxide_result}"
    fi
}

# Jump to a directory using interactive search.
__zoxide_zi() {
    __zoxide_doctor
    __zoxide_result="$(\command zoxide query --interactive -- "$@")" && __zoxide_cd "${__zoxide_result}"
}

"#

private def posixCommands (o : Options) : String :=
  match o.cmd with
  | none => unconfigured
  | some cmd =>
    "\\command unalias " ++
    cmd ++
    " >/dev/null 2>&1 || \\true\n" ++
    cmd ++
    r#"() {
    __zoxide_z "$@"
}

\command unalias "# ++
    cmd ++
    "i >/dev/null 2>&1 || \\true\n" ++
    cmd ++
    r#"i() {
    __zoxide_zi "$@"
}

"#

private def posixInstallNote : String :=
  r#"#
# To initialize zoxide, add this to your configuration:
#
# eval "$(zoxide init posix --hook prompt)"
"#

def posix (o : Options) : String :=
  "# shellcheck shell=sh\n\n" ++
  utilityHeader ++ posixUtilities o ++
  hookHeader ++ posixHooks o ++
  internalHeader ++ posixNavigation ++
  commandsHeader ++ posixCommands o ++
  banner ++ posixInstallNote

-- zsh

private def zshHooks (o : Options) : String :=
  r#"# Hook to add new entries to the database.
function __zoxide_hook() {
    # shellcheck disable=SC2312
    \command zoxide add -- "$(__zoxide_pwd)"
}

# Initialize hook.
\builtin typeset -ga precmd_functions
\builtin typeset -ga chpwd_functions
# shellcheck disable=SC2034,SC2296
precmd_functions=("${(@)precmd_functions:#__zoxide_hook}")
# shellcheck disable=SC2034,SC2296
chpwd_functions=("${(@)chpwd_functions:#__zoxide_hook}")
"# ++
  (if o.hook = .none then
    r#"
# Report common issues.
function __zoxide_doctor() {
    return 0
"#
  else
    (if o.hook = .prompt then "precmd_functions+=(__zoxide_hook)\n" else "chpwd_functions+=(__zoxide_hook)\n") ++
    r#"
# Report common issues.
function __zoxide_doctor() {
    [[ ${_ZO_DOCTOR:-1} -ne 0 ]] || return 0
"# ++
    (if o.hook = .prompt then
      "    [[ ${precmd_functions[(Ie)__zoxide_hook]:-} -eq 0 ]] || return 0\n"
    else
      "    [[ ${chpwd_functions[(Ie)__zoxide_hook]:-} -eq 0 ]] || return 0\n") ++
    r#"
    _ZO_DOCTOR=0
    \builtin printf '%s\n' \
        'zoxide: detected a possible configuration issue.' \
        'Please ensure that zoxide is initialized right at the end of your shell configuration file (usually ~/.zshrc).' \
        '' \
        'If the issue persists, consider filing an issue at:' \
        'https://github.com/ajeetdsouza/zoxide/issues' \
        '' \
        'Disable this message by setting _ZO_DOCTOR=0.' \
        '' >&2
"#) ++
  r#"}

"#

private def zshNavigation : String :=
  r#"# Jump to a directory using only keywords.
function __zoxide_z() {
    __zoxide_doctor
    if [[ "$#" -eq 0 ]]; then
        __zoxide_cd ~
    elif [[ "$#" -eq 1 ]] && { [[ -d "$1" ]] || [[ "$1" = '-' ]] || [[ "$1" =~ ^[-+][0-9]+$ ]]; }; then
        __zoxide_cd "$1"
    elif [[ "$#" -eq 2 ]] && [[ "$1" = "--" ]]; then
        __zoxide_cd "$2"
    else
        \builtin local result
        # shellcheck disable=SC2312
        result="$(\command zoxide query --exclude "$(__zoxide_pwd)" -- "$@")" && __zoxide_cd "${result}"
    fi
}

# Jump to a directory using interactive search.
function __zoxide_zi() {
    __zoxide_doctor
    \builtin local result
    result="$(\command zoxide query --interactive -- "$@")" && __zoxide_cd "${result}"
}

"#

private def zshCommands (o : Options) : String :=
  -- With aliases disabled, the completion helper falls back to cd.
  let cmd := o.cmd.getD "cd"
  (if o.cmd.isSome then
    "function " ++
    cmd ++
    r#"() {
    __zoxide_z "$@"
}

function "# ++
    cmd ++
    r#"i() {
    __zoxide_zi "$@"
}

"#
  else
    unconfigured) ++
  r#"# Completions.
if [[ -o zle ]]; then
    __zoxide_result=''

    function __zoxide_z_complete() {
        # Only show completions when the cursor is at the end of the line.
        # shellcheck disable=SC2154
        [[ "${#words[@]}" -eq "${CURRENT}" ]] || return 0

        if [[ "${#words[@]}" -eq 2 ]]; then
            # Show completions for local directories.
            _cd -/

        elif [[ "${words[-1]}" == '' ]]; then
            # Show completions for Space-Tab.
            # shellcheck disable=SC2086
            __zoxide_result="$(\command zoxide query --exclude "$(__zoxide_pwd || \builtin true)" --interactive -- ${words[2,-1]})" || __zoxide_result=''

            # Set a result to ensure completion doesn't re-run
            compadd -Q ""

            # Bind '\e[0n' to helper function.
            \builtin bindkey '\e[0n' '__zoxide_z_complete_helper'
            # Sends query device status code, which results in a '\e[0n' being sent to console input.
            \builtin printf '\e[5n'

            # Report that the completion was successful, so that we don't fall back
            # to another completion function.
            return 0
        fi
    }

    function __zoxide_z_complete_helper() {
        if [[ -n "${__zoxide_result}" ]]; then
            # shellcheck disable=SC2034,SC2296
            BUFFER=""# ++
  cmd ++
  r#" ${(q-)__zoxide_result}"
            __zoxide_result=''
            \builtin zle reset-prompt
            \builtin zle accept-line
        else
            \builtin zle reset-prompt
        fi
    }
    \builtin zle -N __zoxide_z_complete_helper
"# ++
  (if o.cmd.isSome then
    "\n    [[ \"${+functions[compdef]}\" -ne 0 ]] && \\compdef __zoxide_z_complete " ++
    cmd ++
    "\n"
  else
    "") ++
  r#"fi

"#

private def zshInstallNote : String :=
  r#"#
# To initialize zoxide, add this to your shell configuration file (usually ~/.zshrc):
#
# eval "$(zoxide init zsh)"
"#

def zsh (o : Options) : String :=
  "# shellcheck shell=bash\n\n" ++
  utilityHeader ++ bashZshUtilities o ++
  hookHeader ++ zshHooks o ++
  internalHeader ++ zshNavigation ++
  commandsHeader ++ zshCommands o ++
  banner ++ zshInstallNote

end Zox.ShellSh
