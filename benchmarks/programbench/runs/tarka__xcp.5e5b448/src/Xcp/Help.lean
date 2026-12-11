import Xcp.Types
namespace Xcp.Help
open Xcp.Types

structure Opt where
  short : String
  key : String
  tailText : String
  brief : String
  detail : String
  deriving Inhabited

def options : List Opt := [
  ⟨"v", "verbose", "...", "Verbosity", "Verbosity.\n          \n          Can be specified multiple times to increase logging."⟩,
  ⟨"r", "recursive", "", "Copy directories recursively", "Copy directories recursively"⟩,
  ⟨"L", "dereference", "", "Dereference symlinks in source", "Dereference symlinks in source\n          \n          Follow symlinks, possibly recursively, when copying source files."⟩,
  ⟨"w", "workers", " <WORKERS>", "Number of parallel workers [default: 4]", "Number of parallel workers.\n          \n          Default is 4; if the value is negative or 0 it uses the number of logical CPUs.\n          \n          [default: 4]"⟩,
  ⟨"", "block-size", " <BLOCK_SIZE>", "Block size for operations [default: 1MB]", "Block size for operations.\n          \n          Accepts standard size modifiers like \"M\" and \"GB\". Actual usage internally depends on the driver.\n          \n          [default: 1MB]"⟩,
  ⟨"n", "no-clobber", "", "Do not overwrite an existing file", "Do not overwrite an existing file"⟩,
  ⟨"f", "force", "", "Force (compatability only)", "Force (compatability only)\n          \n          Overwrite files; this is the default behaviour, this flag is for compatibility with `cp` only. See `--no-clobber` for the inverse flag. Using this in conjunction with `--no-clobber` will cause an error."⟩,
  ⟨"", "gitignore", "", "Use .gitignore if present", "Use .gitignore if present.\n          \n          NOTE: This is fairly basic at the moment, and only honours a .gitignore in the directory root for directory copies; global or sub-directory ignores are skipped."⟩,
  ⟨"g", "glob", "", "Expand file patterns", "Expand file patterns.\n          \n          Glob (expand) filename patterns natively (note; the shell may still do its own expansion first)"⟩,
  ⟨"", "no-progress", "", "Disable progress bar", "Disable progress bar"⟩,
  ⟨"", "no-perms", "", "Do not copy the file permissions", "Do not copy the file permissions"⟩,
  ⟨"", "no-timestamps", "", "Do not copy the file timestamps", "Do not copy the file timestamps"⟩,
  ⟨"o", "ownership", "", "Copy ownership", "Copy ownership.\n          \n          Whether to copy ownship (user/group).  This option requires root permissions or appropriate capabilities; if the attempt to copy ownership fails a warning is issued but the operation continues."⟩,
  ⟨"", "driver", " <DRIVER>", "Driver to use, defaults to 'file-parallel' [default: parfile]", "Driver to use, defaults to 'file-parallel'.\n          \n          Currently there are 2; the default \"parfile\", which parallelises copies across workers at the file level, and an experimental \"parblock\" driver, which parellelises at the block level. See also '--block-size'.\n          \n          [default: parfile]"⟩,
  ⟨"T", "no-target-directory", "", "Target should not be a directory", "Target should not be a directory.\n          \n          Analogous to cp's no-target-directory. Expected behavior is that when copying a directory to another directory, instead of creating a sub-folder in target, overwrite target."⟩,
  ⟨"", "target-directory", " <TARGET_DIRECTORY>", "Copy into a subdirectory of the target", "Copy into a subdirectory of the target"⟩,
  ⟨"", "fsync", "", "Sync each file to disk after writing", "Sync each file to disk after writing"⟩,
  ⟨"", "reflink", " <REFLINK>", "Reflink options [default: auto]", "Reflink options.\n          \n          Whether and how to use reflinks. 'auto' (the default) will attempt to reflink and fallback to a copy if it is not possible, 'always' will return an error if it cannot reflink, and 'never' will always perform a full data copy.\n          \n          Note: when using Linux accelerated copy operations (the default when available) the kernel may choose to reflink rather than perform a fully copy regardless of this setting.\n          \n          [default: auto]"⟩,
  ⟨"", "backup", " <BACKUP>", "Backup options [default: none]", "Backup options\n          \n          Whether to create backups of overwritten files. Current options are 'none'/'off', or 'numbered', or 'auto'. Numbered backups follow the semantics of `cp` numbered backups (e.g. `file.txt.~123~`). 'auto' will only create a numbered backup if a previous backups exists. Default is 'none'.\n          \n          [default: none]"⟩,
  ⟨"h", "help", "", "Print help (see more with '--help')", "Print help (see a summary with '-h')"⟩,
  ⟨"V", "version", "", "Print version", "Print version"⟩
]

def style (color : Bool) (code s : String) : String :=
  if color then "\x1b[" ++ code ++ "m" ++ s ++ "\x1b[0m" else s

def bold (color : Bool) := style color "1"
def sectionName (color : Bool) := style color "1m\x1b[4"
def yellow (color : Bool) := style color "33"
def green (color : Bool) := style color "32"

def Opt.label (x : Opt) (color := false) : String :=
  bold color ("--" ++ x.key) ++ x.tailText

def usage (color : Bool) (used : List String := []) (paths := false) : String :=
  let flags := if used.isEmpty && !paths then ["[OPTIONS]"]
    else used.filterMap fun k => (options.find? (·.key == k)).map (·.label color)
  sectionName color "Usage:" ++ " " ++ bold color "executable" ++
    String.join (flags.map (" " ++ ·)) ++ (if paths then " <PATHS>..." else " [PATHS]...")

def help (color long : Bool) : String :=
  let rows := options.map fun x =>
    let pre := if x.short.isEmpty then "      " else "  " ++ bold color ("-" ++ x.short) ++ ", "
    pre ++ x.label color ++ "\n          " ++ (if long then x.detail else x.brief)
  "A (partial) clone of the Unix `cp` command with progress and pluggable drivers.\n\n" ++
  usage color ++ "\n\n" ++ sectionName color "Arguments:" ++ "\n  [PATHS]..." ++
  (if long then "\n          Path list.\n          \n          Source and destination files, or multiple source(s) to a directory." else "  Path list") ++
  "\n\n" ++ sectionName color "Options:" ++ "\n" ++
  String.intercalate (if long then "\n\n" else "\n") rows ++ "\n"

def cliError (color : Bool) (msg : String) : Output :=
  { code := 2, stderr := style color "1m\x1b[31" "error:" ++ " " ++ msg ++
    "\n\nFor more information, try '" ++ bold color "--help" ++ "'.\n" }

-- Rank long-option spelling suggestions by Jaro-Winkler similarity.
def similarity (s t : String) : Nat := Id.run do
  let a := s.toList.toArray
  let b := t.toList.toArray
  let radius := (max a.size b.size) / 2 - 1
  let mut used := Array.replicate b.size false
  let mut seen := #[]
  for i in [:a.size] do
    for j in [i-radius:min b.size (i+radius+1)] do
      if !used[j]! && a[i]! == b[j]! then
        used := used.set! j true
        seen := seen.push a[i]!
        break
  let m := seen.size
  if m == 0 then return 0
  let mut mismatches := 0
  let mut k := 0
  for j in [:b.size] do
    if used[j]! then
      if seen[k]! != b[j]! then mismatches := mismatches + 1
      k := k + 1
  let sim := (m * 100000 / a.size + m * 100000 / b.size + (m - mismatches / 2) * 100000 / m) / 3
  let mut common := 0
  for i in [:min 4 (min a.size b.size)] do
    if a[i]! != b[i]! then break
    common := common + 1
  return if sim > 70000 then sim + common * (100000 - sim) / 10 else sim

def suggest (key : String) : Option String :=
  (options.foldl (fun (best : Nat × Option String) o =>
    let score := similarity key o.key
    if score > best.1 then (score, some o.key) else best) (70000, none)).2

def unexpected (color : Bool) (arg : String) (used : List String) (paths : Bool) : Output :=
  let long := arg.startsWith "--"
  let near := if long then suggest (arg.drop 2).toString else none
  let tip := match near with
    | none => "to pass '" ++ yellow color arg ++ "' as a value, use '" ++ green color ("-- " ++ arg) ++ "'"
    | some key => "a similar argument exists: '" ++ green color ("--" ++ key) ++ "'"
  let how := if long then usage color (used ++ near.toList.filter (!used.contains ·)) paths else usage color
  cliError color ("unexpected argument '" ++ yellow color arg ++ "' found\n\n  " ++
    green color "tip:" ++ " " ++ tip ++ "\n\n" ++ how)

end Xcp.Help
