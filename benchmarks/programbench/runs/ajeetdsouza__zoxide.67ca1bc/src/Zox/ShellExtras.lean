import Zox.Types
import Zox.ShellBase
namespace Zox.ShellExtras

open Zox.Types Zox.ShellBase

-- Section bodies include their own trailing whitespace; headings are shared.

-- powershell

private def powershellUtilities (o : Options) : String :=
  r#"# Call zoxide binary, returning the output as UTF-8.
function global:__zoxide_bin {
    $encoding = [Console]::OutputEncoding
    try {
        [Console]::OutputEncoding = [System.Text.Utf8Encoding]::new()
        $result = zoxide @args
        return $result
    } finally {
        [Console]::OutputEncoding = $encoding
    }
}

# pwd based on zoxide's format.
function global:__zoxide_pwd {
    $cwd = Get-Location
    if ($cwd.Provider.Name -eq "FileSystem") {
        $cwd.ProviderPath
    }
}

# cd + custom logic based on the value of _ZO_ECHO.
function global:__zoxide_cd($dir, $literal) {
    $dir = if ($literal) {
        if ($null -eq $dir) {
            Set-Location
        } else {
            Set-Location -LiteralPath $dir -Passthru -ErrorAction Stop
        }
    } else {
        if ($dir -eq '-' -and ($PSVersionTable.PSVersion -lt 6.1)) {
            Write-Error "cd - is not supported below PowerShell 6.1. Please upgrade your version of PowerShell."
        }
        elseif ($dir -eq '+' -and ($PSVersionTable.PSVersion -lt 6.2)) {
            Write-Error "cd + is not supported below PowerShell 6.2. Please upgrade your version of PowerShell."
        }
        else {
            Set-Location -Path $dir -Passthru -ErrorAction Stop
        }
    }
"# ++
  (if o.echo then "    Write-Output $dir.Path\n" else "") ++
  r#"}

"#

private def powershellHooks (o : Options) : String :=
  if o.hook = .none then
    unconfigured
  else
    "# Hook to add new entries to the database.\n" ++
    (if o.hook = .prompt then "" else "$global:__zoxide_oldpwd = __zoxide_pwd\n") ++
    r#"function global:__zoxide_hook {
    $result = __zoxide_pwd
"# ++
    (if o.hook = .prompt then
      r#"    if ($null -ne $result) {
        zoxide add "--" $result
"#
    else
      r#"    if ($result -ne $global:__zoxide_oldpwd) {
        if ($null -ne $result) {
            zoxide add "--" $result
        }
        $global:__zoxide_oldpwd = $result
"#) ++
    r#"    }
}

# Initialize hook.
$global:__zoxide_hooked = (Get-Variable __zoxide_hooked -ErrorAction Ignore -ValueOnly)
if ($global:__zoxide_hooked -ne 1) {
    $global:__zoxide_hooked = 1
    $global:__zoxide_prompt_old = $function:prompt

    function global:prompt {
        if ($null -ne $__zoxide_prompt_old) {
            & $__zoxide_prompt_old
        }
        $null = __zoxide_hook
    }
}

"#

private def powershellNavigation : String :=
  r#"# Jump to a directory using only keywords.
function global:__zoxide_z {
    if ($args.Length -eq 0) {
        __zoxide_cd $null $true
    }
    elseif ($args.Length -eq 1 -and ($args[0] -eq '-' -or $args[0] -eq '+')) {
        __zoxide_cd $args[0] $false
    }
    elseif ($args.Length -eq 1 -and (Test-Path -PathType Container -LiteralPath $args[0])) {
        __zoxide_cd $args[0] $true
    }
    elseif ($args.Length -eq 1 -and (Test-Path -PathType Container -Path $args[0] )) {
        __zoxide_cd $args[0] $false
    }
    else {
        $result = __zoxide_pwd
        if ($null -ne $result) {
            $result = __zoxide_bin query --exclude $result "--" @args
        }
        else {
            $result = __zoxide_bin query "--" @args
        }
        if ($LASTEXITCODE -eq 0) {
            __zoxide_cd $result $true
        }
    }
}

# Jump to a directory using interactive search.
function global:__zoxide_zi {
    $result = __zoxide_bin query -i "--" @args
    if ($LASTEXITCODE -eq 0) {
        __zoxide_cd $result $true
    }
}

"#

private def powershellCommands (o : Options) : String :=
  match o.cmd with
  | none => unconfigured
  | some cmd =>
    "Set-Alias -Name " ++
    cmd ++
    " -Value __zoxide_z -Option AllScope -Scope Global -Force\nSet-Alias -Name " ++
    cmd ++
    r#"i -Value __zoxide_zi -Option AllScope -Scope Global -Force

"#

private def powershellInstallNote : String :=
  r#"#
# To initialize zoxide, add this to your configuration (find it by running
# `echo $profile` in PowerShell):
#
# Invoke-Expression (& { (zoxide init powershell | Out-String) })
"#

def powershell (o : Options) : String :=
  utilityHeader ++ powershellUtilities o ++
  hookHeader ++ powershellHooks o ++
  internalHeader ++ powershellNavigation ++
  commandsHeader ++ powershellCommands o ++
  banner ++ powershellInstallNote

-- tcsh

private def tcshHooks (o : Options) : String :=
  if o.hook = .none then
    ""
  else
    "# Hook to add new entries to the database.\n" ++
    (if o.hook = .prompt then
      "alias __zoxide_hook 'zoxide add -- \"`pwd " ++
      pwdFlag o ++
      "`\"'\n"
    else
      "set __zoxide_pwd_old = `pwd " ++
      pwdFlag o ++
      "`\nalias __zoxide_hook 'set __zoxide_pwd_tmp = \"`pwd " ++
      pwdFlag o ++
      r#"`"; test "$__zoxide_pwd_tmp" != "$__zoxide_pwd_old" && zoxide add -- "$__zoxide_pwd_tmp"; set __zoxide_pwd_old = "$__zoxide_pwd_tmp"'
"#) ++
    r#"
# Initialize hook.
alias precmd ';__zoxide_hook'

"#

private def tcshNavigation (o : Options) : String :=
  r#"# Jump to a directory using only keywords.
alias __zoxide_z 'set __zoxide_args = (\!*)\
if ("$#__zoxide_args" == 0) then\
    cd ~\
else\
    if ("$#__zoxide_args" == 1 && "$__zoxide_args[1]" == "-") then\
        cd -\
    else if ("$#__zoxide_args" == 1 && -d "$__zoxide_args[1]") then\
        cd "$__zoxide_args[1]"\
    else\
        set __zoxide_pwd = `pwd "# ++
  pwdFlag o ++
  r#"`\
        set __zoxide_result = "`zoxide query --exclude '"'"'$__zoxide_pwd'"'"' -- $__zoxide_args`" && cd "$__zoxide_result"\
    endif\
endif'

# Jump to a directory using interactive search.
alias __zoxide_zi 'set __zoxide_args = (\!*)\
set __zoxide_pwd = `pwd "# ++
  pwdFlag o ++
  r#"`\
set __zoxide_result = "`zoxide query --exclude '"'"'$__zoxide_pwd'"'"' --interactive -- $__zoxide_args`" && cd "$__zoxide_result"'

"#

private def tcshCommands (o : Options) : String :=
  match o.cmd with
  | none => unconfigured
  | some cmd =>
    "alias " ++
    cmd ++
    " __zoxide_z\nalias " ++
    cmd ++
    r#"i __zoxide_zi

"#

private def tcshInstallNote : String :=
  r#"#
# To initialize zoxide, add this to your shell configuration file (usually ~/.tcshrc):
#
#     zoxide init tcsh > ~/.zoxide.tcsh
#     source ~/.zoxide.tcsh
"#

def tcsh (o : Options) : String :=
  hookHeader ++ tcshHooks o ++
  internalHeader ++ tcshNavigation o ++
  commandsHeader ++ tcshCommands o ++
  banner ++ tcshInstallNote

-- xonsh

private def xonshPreamble : String :=
  "# pylint: disable=missing-module-docstring\n\nimport builtins  # pylint: disable=unused-import\nimport os\nimport os.path\nimport subprocess\nimport sys\nimport typing\n\nimport xonsh.dirstack  # type: ignore # pylint: disable=import-error\nimport xonsh.environ  # type: ignore # pylint: disable=import-error\n\n"

private def xonshUtilities (o : Options) : String :=
  r#"
def __zoxide_bin() -> str:
    """Finds and returns the location of the zoxide binary."""
    zoxide = typing.cast(str, xonsh.environ.locate_binary("zoxide"))
    if zoxide is None:
        zoxide = "zoxide"
    return zoxide


def __zoxide_env() -> dict[str, str]:
    """Returns the current environment."""
    return builtins.__xonsh__.env.detype()  # type: ignore  # pylint:disable=no-member


def __zoxide_pwd() -> str:
    """pwd based on the value of _ZO_RESOLVE_SYMLINKS."""
"# ++
  (if o.resolveSymlinks then
    "    pwd = os.getcwd()\n"
  else
    r#"    pwd = __zoxide_env().get("PWD")
    if pwd is None:
        raise RuntimeError("$PWD not found")
"#) ++
  r#"    return pwd


def __zoxide_cd(path: str | bytes | None = None) -> None:
    """cd + custom logic based on the value of _ZO_ECHO."""
    if path is None:
        args = []
    elif isinstance(path, bytes):
        args = [path.decode("utf-8")]
    else:
        args = [path]
    _, exc, _ = xonsh.dirstack.cd(args)
    if exc is not None:
        raise RuntimeError(exc)
"# ++
  (if o.echo then "    print(__zoxide_pwd())\n" else "") ++
  r#"

class ZoxideSilentException(Exception):
    """Exit without complaining."""


def __zoxide_errhandler(
    func: typing.Callable[[list[str]], None],
) -> typing.Callable[[list[str]], int]:
    """Print exception and exit with error code 1."""

    def wrapper(args: list[str]) -> int:
        try:
            func(args)
            return 0
        except ZoxideSilentException:
            return 1
        except Exception as exc:  # pylint: disable=broad-except
            print(f"zoxide: {exc}", file=sys.stderr)
            return 1

    return wrapper


"#

private def xonshHooks (o : Options) : String :=
  if o.hook = .none then
    unconfigured
  else
    r#"# Initialize hook to add new entries to the database.
if "__zoxide_hook" not in globals():

"# ++
    (if o.hook = .prompt then
      "    @builtins.events.on_post_prompt  # type: ignore  # pylint:disable=no-member\n"
    else
      "    @builtins.events.on_chdir  # type: ignore  # pylint:disable=no-member\n") ++
    r#"    def __zoxide_hook(**_kwargs: typing.Any) -> None:
        """Hook to add new entries to the database."""
        pwd = __zoxide_pwd()
        zoxide = __zoxide_bin()
        subprocess.run(
            [zoxide, "add", "--", pwd],
            check=False,
            env=__zoxide_env(),
        )


"#

private def xonshNavigation : String :=
  r#"
@__zoxide_errhandler
def __zoxide_z(args: list[str]) -> None:
    """Jump to a directory using only keywords."""
    if args == []:
        __zoxide_cd()
    elif args == ["-"]:
        __zoxide_cd("-")
    elif len(args) == 1 and os.path.isdir(args[0]):
        __zoxide_cd(args[0])
    else:
        try:
            zoxide = __zoxide_bin()
            cmd = subprocess.run(
                [zoxide, "query", "--exclude", __zoxide_pwd(), "--"] + args,
                check=True,
                env=__zoxide_env(),
                stdout=subprocess.PIPE,
            )
        except subprocess.CalledProcessError as exc:
            raise ZoxideSilentException() from exc

        result = cmd.stdout[:-1]
        __zoxide_cd(result)


@__zoxide_errhandler
def __zoxide_zi(args: list[str]) -> None:
    """Jump to a directory using interactive search."""
    try:
        zoxide = __zoxide_bin()
        cmd = subprocess.run(
            [zoxide, "query", "-i", "--"] + args,
            check=True,
            env=__zoxide_env(),
            stdout=subprocess.PIPE,
        )
    except subprocess.CalledProcessError as exc:
        raise ZoxideSilentException() from exc

    result = cmd.stdout[:-1]
    __zoxide_cd(result)


"#

private def xonshCommands (o : Options) : String :=
  match o.cmd with
  | none => unconfigured
  | some cmd =>
    "builtins.aliases[\"" ++
    cmd ++
    "\"] = __zoxide_z  # type: ignore  # pylint:disable=no-member\nbuiltins.aliases[\"" ++
    cmd ++
    r#"i"] = __zoxide_zi  # type: ignore  # pylint:disable=no-member

"#

private def xonshInstallNote : String :=
  r#"#
# To initialize zoxide, add this to your configuration (usually ~/.xonshrc):
#
# execx($(zoxide init xonsh), 'exec', __xonsh__.ctx, filename='zoxide')
"#

def xonsh (o : Options) : String :=
  xonshPreamble ++
  utilityHeader ++ xonshUtilities o ++
  hookHeader ++ xonshHooks o ++
  internalHeader ++ xonshNavigation ++
  commandsHeader ++ xonshCommands o ++
  banner ++ xonshInstallNote

end Zox.ShellExtras
