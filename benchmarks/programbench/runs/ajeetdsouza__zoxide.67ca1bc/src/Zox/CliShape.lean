import Zox.Types
namespace Zox.CliShape
open Zox.Types

inductive Scope where
  | root | add | edit | imp | initShell | query | remove
  | decrement | delete | increment | reload
  deriving BEq, Inhabited

def children : Scope → List (String × Scope)
  | .root => [("add", .add), ("edit", .edit), ("import", .imp), ("init", .initShell),
      ("query", .query), ("remove", .remove)]
  | .edit => [("decrement", .decrement), ("delete", .delete), ("increment", .increment),
      ("reload", .reload)]
  | _ => []

def cmdWords : Scope → List String
  | .root => []
  | .add => ["add"]
  | .edit => ["edit"]
  | .imp => ["import"]
  | .initShell => ["init"]
  | .query => ["query"]
  | .remove => ["remove"]
  | .decrement => ["edit", "decrement"]
  | .delete => ["edit", "delete"]
  | .increment => ["edit", "increment"]
  | .reload => ["edit", "reload"]

def positionalName : Scope → String
  | .add | .remove => "PATHS"
  | .query => "KEYWORDS"
  | .initShell => "SHELL"
  | .imp | .decrement | .delete | .increment => "PATH"
  | _ => ""

def manyPos (c : Scope) : Bool := c == .add || c == .query || c == .remove

def requiredPos (c : Scope) : Bool :=
  !((positionalName c).isEmpty || c == .query || c == .remove)

def regularKeys : Scope → List String
  | .add => ["score"]
  | .imp => ["from", "merge"]
  | .initShell => ["no-cmd", "cmd", "hook"]
  | .query => ["all", "interactive", "list", "score", "exclude", "base-dir"]
  | _ => []

def keyNames (c : Scope) : List String :=
  (regularKeys c).flatMap (fun k => if k == "no-cmd" then [k, "no-aliases"] else [k]) ++
    ["help", "version"]

def canonicalKey (k : String) : String := if k == "no-aliases" then "no-cmd" else k

def shortKey (c : Scope) : Char → Option String
  | 'h' => some "help"
  | 'V' => some "version"
  | 's' => if c == .add || c == .query then some "score" else none
  | 'a' => if c == .query then some "all" else none
  | 'i' => if c == .query then some "interactive" else none
  | 'l' => if c == .query then some "list" else none
  | _ => none

def metavar (c : Scope) : String → String
  | "score" => if c == .add then "SCORE" else ""
  | "from" => "FROM"
  | "cmd" => "CMD"
  | "hook" => "HOOK"
  | "exclude" | "base-dir" => "path"
  | _ => ""

def label (c : Scope) (k : String) : String :=
  let v := metavar c k
  "--" ++ k ++ (if v.isEmpty then "" else " <" ++ v ++ ">")

def enumVals : String → List String
  | "SHELL" => ["bash", "elvish", "fish", "nushell", "posix", "powershell", "tcsh", "xonsh", "zsh"]
  | "from" => ["autojump", "z"]
  | "hook" => ["none", "prompt", "pwd"]
  | _ => []

def canonicalVal : String → String → String
  | "SHELL", "ksh" => "posix"
  | "from", "fasd" => "z"
  | _, s => s

def renderPos (c : Scope) (present : Bool := false) : String :=
  let p := positionalName c
  if c == .root then "<COMMAND>"
  else if p.isEmpty then ""
  else (if present || requiredPos c then "<" ++ p ++ ">" else "[" ++ p ++ "]") ++
    (if manyPos c then "..." else "")

def words (xs : List String) : String := String.intercalate " " (xs.filter (!·.isEmpty))

def usagePrefix (c : Scope) := words ("executable" :: cmdWords c)

def defaultUsage (c : Scope) : String :=
  words [usagePrefix c, if (regularKeys c).isEmpty then "" else "[OPTIONS]",
    if c == .imp then label c "from" else "", renderPos c]

def contextUsage (c : Scope) (keys : List String) (hasPos : Bool) : String :=
  let ks := if c == .imp then "from" :: keys.erase "from" else keys
  words ([usagePrefix c] ++ ks.map (label c) ++ [renderPos c hasPos])

def version (c : Scope) := String.intercalate "-" ("zoxide" :: cmdWords c) ++ " 0.9.9\n"

private def summary : Scope → String
  | .root => "A smarter cd command for your terminal"
  | .add => "Add a new directory or increment its rank"
  | .edit => "Edit the database"
  | .imp => "Import entries from another application"
  | .initShell => "Generate shell configuration"
  | .query => "Search for a directory in the database"
  | .remove => "Remove a directory from the database"
  | _ => ""

private def sections : Scope → String
  | .root => "Commands:\n  add     Add a new directory or increment its rank\n  edit    Edit the database\n  import  Import entries from another application\n  init    Generate shell configuration\n  query   Search for a directory in the database\n  remove  Remove a directory from the database\n\nOptions:\n  -h, --help     Print help\n  -V, --version  Print version"
  | .add => "Arguments:\n  <PATHS>...  \n\nOptions:\n  -s, --score <SCORE>  The rank to increment the entry if it exists or initialize it with if it doesn't\n  -h, --help           Print help\n  -V, --version        Print version"
  | .edit => "Options:\n  -h, --help     Print help\n  -V, --version  Print version"
  | .imp => "Arguments:\n  <PATH>  \n\nOptions:\n      --from <FROM>  Application to import from [possible values: autojump, z]\n      --merge        Merge into existing database\n  -h, --help         Print help\n  -V, --version      Print version"
  | .initShell => "Arguments:\n  <SHELL>  [possible values: bash, elvish, fish, nushell, posix, powershell, tcsh, xonsh, zsh]\n\nOptions:\n      --no-cmd       Prevents zoxide from defining the `z` and `zi` commands\n      --cmd <CMD>    Changes the prefix of the `z` and `zi` commands [default: z]\n      --hook <HOOK>  Changes how often zoxide increments a directory's score [default: pwd] [possible values: none, prompt, pwd]\n  -h, --help         Print help\n  -V, --version      Print version"
  | .query => "Arguments:\n  [KEYWORDS]...  \n\nOptions:\n  -a, --all              Show unavailable directories\n  -i, --interactive      Use interactive selection\n  -l, --list             List all matching directories\n  -s, --score            Print score with results\n      --exclude <path>   Exclude the current directory\n      --base-dir <path>  Only search within this directory\n  -h, --help             Print help\n  -V, --version          Print version"
  | .remove => "Arguments:\n  [PATHS]...  \n\nOptions:\n  -h, --help     Print help\n  -V, --version  Print version"
  | .reload => "Options:\n  -h, --help     Print help\n  -V, --version  Print version"
  | _ => "Arguments:\n  <PATH>  \n\nOptions:\n  -h, --help     Print help\n  -V, --version  Print version"

private def environment : String := "Environment variables:\n  _ZO_DATA_DIR          Path for zoxide data files\n  _ZO_ECHO              Print the matched directory before navigating to it when set to 1\n  _ZO_EXCLUDE_DIRS      List of directory globs to be excluded\n  _ZO_FZF_OPTS          Custom flags to pass to fzf\n  _ZO_MAXAGE            Maximum total age after which entries start getting deleted\n  _ZO_RESOLVE_SYMLINKS  Resolve symlinks when storing paths\n"

def help (c : Scope) : String :=
  if (cmdWords c).length > 1 then
    "Usage: " ++ defaultUsage c ++ "\n\n" ++ sections c ++ "\n"
  else
    version c ++ "Ajeet D'Souza <98ajeet@gmail.com>\nhttps://github.com/ajeetdsouza/zoxide\n\n" ++
      summary c ++ "\n\nUsage:\n  " ++ defaultUsage c ++ "\n\n" ++ sections c ++
      "\n\n" ++ environment

end Zox.CliShape
