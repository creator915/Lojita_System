import FdFind.Types
namespace FdFind.CliOptions

inductive Key where
  | hidden | noHidden | noIgnore | ignore | noIgnoreVcs | ignoreVcs
  | noRequireGit | requireGit | noIgnoreParent | unrestricted
  | caseSensitive | ignoreCase | glob | regex | fixed | andPat
  | absolute | relative | listDetails | follow | noFollow | fullPath
  | maxDepth | minDepth | exactDepth | prune | exclude | filetype | extension
  | size | newer | older | owner | format | exec | batch | batchSize
  | color | hyperlink | ignoreFile | ignoreContain
  | oneFileSystem | print0 | threads | maxResults | first | quiet | showErrors
  | baseDir | searchPath | separator | strip | help | version
  | noGlobal | bufferTime | completion
  | pattern | path
  deriving BEq, Inhabited

inductive Mode where
  | flag
  | value (metavar : String)
  | optionalShell
  | optionalWhen
  | command
  | positional
  deriving Inhabited

structure Info where
  long : String
  short : Option Char := none
  mode : Mode := .flag
  aliases : List String := []

def Key.info : Key → Info
  | .hidden => ⟨"hidden", some 'H', .flag, []⟩
  | .noHidden => { long := "no-hidden" }
  | .noIgnore => ⟨"no-ignore", some 'I', .flag, []⟩
  | .ignore => { long := "ignore" }
  | .noIgnoreVcs => { long := "no-ignore-vcs" }
  | .ignoreVcs => { long := "ignore-vcs" }
  | .noRequireGit => { long := "no-require-git" }
  | .requireGit => { long := "require-git" }
  | .noIgnoreParent => { long := "no-ignore-parent" }
  | .unrestricted => ⟨"unrestricted", some 'u', .flag, []⟩
  | .caseSensitive => ⟨"case-sensitive", some 's', .flag, []⟩
  | .ignoreCase => ⟨"ignore-case", some 'i', .flag, []⟩
  | .glob => ⟨"glob", some 'g', .flag, []⟩
  | .regex => { long := "regex" }
  | .fixed => ⟨"fixed-strings", some 'F', .flag, []⟩
  | .andPat => { long := "and", mode := .value "pattern" }
  | .absolute => ⟨"absolute-path", some 'a', .flag, []⟩
  | .relative => { long := "relative-path" }
  | .listDetails => ⟨"list-details", some 'l', .flag, []⟩
  | .follow => ⟨"follow", some 'L', .flag, []⟩
  | .noFollow => { long := "no-follow" }
  | .fullPath => ⟨"full-path", some 'p', .flag, []⟩
  | .maxDepth => ⟨"max-depth", some 'd', .value "depth", ["maxdepth"]⟩
  | .minDepth => { long := "min-depth", mode := .value "depth", aliases := ["mindepth"] }
  | .exactDepth => { long := "exact-depth", mode := .value "depth" }
  | .prune => { long := "prune" }
  | .exclude => ⟨"exclude", some 'E', .value "pattern", []⟩
  | .filetype => ⟨"type", some 't', .value "filetype", []⟩
  | .extension => ⟨"extension", some 'e', .value "ext", []⟩
  | .size => ⟨"size", some 'S', .value "size", []⟩
  | .newer => ⟨"changed-within", none, .value "date|dur", ["newer", "change-newer-than", "changed-after"]⟩
  | .older => ⟨"changed-before", none, .value "date|dur", ["older", "change-older-than"]⟩
  | .owner => ⟨"owner", some 'o', .value "user:group", []⟩
  | .format => { long := "format", mode := .value "fmt" }
  | .exec => ⟨"exec", some 'x', .command, []⟩
  | .batch => ⟨"exec-batch", some 'X', .command, []⟩
  | .batchSize => { long := "batch-size", mode := .value "size" }
  | .color => ⟨"color", some 'c', .value "when", []⟩
  | .hyperlink => { long := "hyperlink", mode := .optionalWhen }
  | .ignoreFile => { long := "ignore-file", mode := .value "path" }
  | .ignoreContain => { long := "ignore-contain", mode := .value "name" }
  | .oneFileSystem => ⟨"one-file-system", none, .flag, ["mount", "xdev"]⟩
  | .print0 => ⟨"print0", some '0', .flag, []⟩
  | .threads => ⟨"threads", some 'j', .value "num", []⟩
  | .maxResults => { long := "max-results", mode := .value "count" }
  | .first => ⟨"", some '1', .flag, []⟩
  | .quiet => ⟨"quiet", some 'q', .flag, ["has-results"]⟩
  | .showErrors => { long := "show-errors" }
  | .baseDir => ⟨"base-directory", some 'C', .value "path", []⟩
  | .searchPath => { long := "search-path", mode := .value "search-path" }
  | .separator => { long := "path-separator", mode := .value "separator" }
  | .strip => { long := "strip-cwd-prefix", mode := .optionalWhen }
  | .help => ⟨"help", some 'h', .flag, []⟩
  | .version => ⟨"version", some 'V', .flag, []⟩
  | .noGlobal => {long := "no-global-ignore-file"}
  | .bufferTime => {long := "max-buffer-time", mode := .value "MAX_BUFFER_TIME"}
  | .completion => {long := "gen-completions", mode := .optionalShell}
  | .pattern => { long := "[pattern]", mode := .positional }
  | .path => { long := "[path]...", mode := .positional }

def options : List Key :=
  [.hidden, .noHidden, .noIgnore, .ignore, .noIgnoreVcs, .ignoreVcs,
   .noRequireGit, .requireGit, .noIgnoreParent, .unrestricted,
   .caseSensitive, .ignoreCase, .glob, .regex, .fixed, .andPat,
   .absolute, .relative, .listDetails, .follow, .noFollow, .fullPath,
   .maxDepth, .minDepth, .exactDepth, .prune, .exclude, .filetype, .extension,
   .size, .newer, .older, .owner, .format, .exec, .batch, .batchSize,
   .color, .hyperlink, .ignoreFile, .ignoreContain,
   .oneFileSystem, .print0, .threads, .maxResults, .first, .quiet, .showErrors,
   .baseDir, .searchPath, .separator, .strip, .help, .version, .bufferTime, .noGlobal, .completion]

def longKey? (s : String) : Option Key :=
  if s.isEmpty then none else options.find? (fun k => k.info.long == s || k.info.aliases.contains s)

def shortKey? (c : Char) : Option Key :=
  options.find? (fun k => k.info.short == some c)

def Key.label (k : Key) : String :=
  let i := k.info
  let name := if i.long.isEmpty then "-" ++ String.singleton (i.short.getD '1') else "--" ++ i.long
  match i.mode with
  | .flag => name
  | .value metavar => name ++ " <" ++ metavar ++ ">"
  | .optionalShell => name ++ " [<GEN_COMPLETIONS>]"
  | .optionalWhen => name ++ "[=<when>]"
  | .command => name ++ " <cmd>..."
  | .positional => i.long

private def alternate (k : Key) : Option Key :=
  match k with
  | .hidden => some .noHidden | .noHidden => some .hidden
  | .noIgnore => some .ignore | .ignore => some .noIgnore
  | .noIgnoreVcs => some .ignoreVcs | .ignoreVcs => some .noIgnoreVcs
  | .noRequireGit => some .requireGit | .requireGit => some .noRequireGit
  | .caseSensitive => some .ignoreCase | .ignoreCase => some .caseSensitive
  | .glob => some .regex | .regex => some .glob
  | .absolute => some .relative | .relative => some .absolute
  | .follow => some .noFollow | .noFollow => some .follow
  | _ => none

def remember (seen : List Key) (k : Key) : List Key :=
  let seen := match alternate k with
    | none => seen
    | some other => seen.erase other
  let seen := if k == .noHidden || k == .ignore then seen.erase .unrestricted
              else if k == .unrestricted then (seen.erase .noHidden).erase .ignore
              else if k == .first then seen.erase .maxResults
              else if k == .maxResults then seen.erase .first else seen
  if seen.contains k then seen else seen ++ [k]

def typeValues : List String :=
  ["file", "directory", "symlink", "block-device", "char-device", "executable", "empty", "socket", "pipe"]

def Key.choices (k : Key) : List String :=
  match k with
  | .filetype => typeValues
  | .completion => ["bash","elvish","fish","powershell","zsh"]
  | .color | .hyperlink | .strip => ["auto", "always", "never"]
  | _ => []

end FdFind.CliOptions
