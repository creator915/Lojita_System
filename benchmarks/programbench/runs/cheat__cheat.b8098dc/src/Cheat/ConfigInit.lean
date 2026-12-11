import Cheat.Types
namespace Cheat.ConfigInit
open Cheat.Types

def otherwise (x fallback : String) := if x.isEmpty then fallback else x

def home (env : Env) (cwd : String) := otherwise (envVal env "HOME") cwd

def expandHome (env : Env) (cwd p : String) : Except String String :=
  if !p.startsWith "~" then .ok p
  else if p == "~" then .ok (home env cwd)
  else if p.startsWith "~/" || p.startsWith "~\\" then
    .ok (cleanPath (joinPath (home env cwd) (String.ofList (p.toList.drop 1))))
  else .error "failed to expand ~: cannot expand user-specific home dir"

def configPaths (env : Env) (cwd : String) : Except String (List String) := do
  let overridePath := envVal env "CHEAT_CONFIG_PATH"
  if !overridePath.isEmpty then return [← expandHome env cwd overridePath]
  let hd := home env cwd
  let xdg := envVal env "XDG_CONFIG_HOME"
  let userPaths := [cleanPath (joinPath hd ".config/cheat/conf.yml"), cleanPath (joinPath hd ".cheat/conf.yml")]
  let paths := if xdg.isEmpty then userPaths else cleanPath (joinPath xdg "cheat/conf.yml") :: userPaths
  return paths ++ ["/etc/cheat/conf.yml"]

def parentDir (p : String) : String :=
  let rev := (p.splitOn "/").reverse.drop 1
  let dir := "/".intercalate rev.reverse
  if dir.isEmpty && p.startsWith "/" then "/" else cleanPath dir

def baseDir (file : String) : String := cleanPath (joinPath (parentDir file) "cheatsheets")

def editorChoice (env : Env) (fallback : String) : String :=
  otherwise (envVal env "VISUAL") (otherwise (envVal env "EDITOR") fallback)

/-- Installer data has no final LF; the --init command adds exactly one. -/
def template (env : Env) (file : String) : String :=
  let editor := editorChoice env "EDITOR_PATH"
  let pager := otherwise (envVal env "PAGER") "/usr/bin/pager"
  let base := baseDir file
  "---\n# The editor to use with 'cheat -e <sheet>'. Overridden by $VISUAL or $EDITOR.\neditor: " ++
    editor ++
    "\n\n# Should 'cheat' always colorize output?\ncolorize: false\n\n# Which 'chroma' colorscheme should be applied to the output?\n# Options are available here:\n#   https://github.com/alecthomas/chroma/tree/master/styles\nstyle: monokai\n\n# Which 'chroma' \"formatter\" should be applied?\n# One of: \"terminal\", \"terminal256\", \"terminal16m\"\nformatter: terminal256\n\n# Through which pager should output be piped?\n# 'less -FRX' is recommended on Unix systems\n# 'more' is recommended on Windows\npager: " ++
    pager ++
    "\n\n# The paths at which cheatsheets are available. Tags associated with a cheatpath\n# are automatically attached to all cheatsheets residing on that path.\n#\n# Whenever cheatsheets share the same title (like 'tar'), the most local\n# cheatsheets (those which come later in this file) take precedence over the\n# less local sheets. This allows you to create your own \"overides\" for\n# \"upstream\" cheatsheets.\n#\n# But what if you want to view the \"upstream\" cheatsheets instead of your own?\n# Cheatsheets may be filtered by 'tags' in combination with the '--tag' flag.\n# \n# Example: 'cheat tar --tag=community' will display the 'tar' cheatsheet that\n# is tagged as 'community' rather than your own.\n#\n# Paths that come earlier are considered to be the most \"global\", and paths\n# that come later are considered to be the most \"local\". The most \"local\" paths\n# take precedence.\n#\n# See: https://github.com/cheat/cheat/blob/master/doc/cheat.1.md#cheatpaths\ncheatpaths:\n\n  # Cheatsheets that are tagged \"personal\" are stored here by default:\n  - name: personal\n    path: " ++
    base ++
    "/personal\n    tags: [ personal ]\n    readonly: false\n\n  # Cheatsheets that are tagged \"work\" are stored here by default:\n  - name: work\n    path: " ++
    base ++
    "/work\n    tags: [ work ]\n    readonly: false\n\n  # Community cheatsheets (https://github.com/cheat/cheatsheets):\n  # To install: git clone https://github.com/cheat/cheatsheets " ++
    base ++
    "/community\n  #- name: community\n  #  path: " ++
    base ++
    "/community\n  #  tags: [ community ]\n  #  readonly: true\n\n  # You can also use glob patterns to automatically load cheatsheets from all\n  # directories that match.\n  #\n  # Example: overload cheatsheets for projects under ~/src/github.com/example/*/\n  #- name: example-projects\n  #  path: ~/src/github.com/example/**/.cheat\n  #  tags: [ example ]\n  #  readonly: true"

def initReply (env : Env) (cwd : String) : Reply :=
  match configPaths env cwd with
  | .error msg => failMsg ("failed to read config paths: " ++ msg)
  | .ok paths => okMsg (template env (paths.head?.getD "") ++ "\n")

end Cheat.ConfigInit
