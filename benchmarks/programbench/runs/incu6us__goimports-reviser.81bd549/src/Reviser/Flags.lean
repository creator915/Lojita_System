import Reviser.Types
namespace Reviser.Flags
open Reviser.Types

def usage : String :=
  "Usage of /workspace/executable:\n" ++
  "  -apply-to-generated-files\n" ++
  "    \tApply imports sorting and formatting(if the option is set) to generated files. Generated file is a file with first comment which starts with comment '// Code generated'. Optional parameter.\n" ++
  "  -company-prefixes string\n" ++
  "    \tCompany package prefixes which will be placed after 3rd-party group by default(if defined). Values should be comma-separated. Optional parameters.\n" ++
  "  -excludes string\n" ++
  "    \tExclude files or dirs, example: '.git/,proto/*.go'.\n" ++
  "  -file-path string\n" ++
  "    \tDeprecated. Put file name as an argument(last item) of command line.\n" ++
  "  -format\n" ++
  "    \tOption will perform additional formatting. Optional parameter.\n" ++
  "  -imports-order string\n" ++
  "    \tYour imports groups can be sorted in your way. \n" ++
  "    \tstd - std import group; \n" ++
  "    \tgeneral - libs for general purpose; \n" ++
  "    \tcompany - inter-org or your company libs(if you set '-company-prefixes'-option, then 4th group will be split separately. In other case, it will be the part of general purpose libs); \n" ++
  "    \tproject - your local project dependencies;\n" ++
  "    \tblanked - imports with \"_\" alias;\n" ++
  "    \tdotted - imports with \".\" alias.\n" ++
  "    \tOptional parameter. (default \"std,general,company,project\")\n" ++
  "  -list-diff\n" ++
  "    \tOption will list files whose formatting differs from goimports-reviser. Optional parameter.\n" ++
  "  -local string\n" ++
  "    \tDeprecated\n" ++
  "  -output string\n" ++
  "    \tCan be \"file\", \"write\" or \"stdout\". Whether to write the formatted content back to the file or to stdout. When \"write\" together with \"-list-diff\" will list the file name and write back to the file. Optional parameter. (default \"file\")\n" ++
  "  -project-name string\n" ++
  "    \tYour project name(ex.: github.com/incu6us/goimports-reviser). Optional parameter.\n" ++
  "  -recursive\n" ++
  "    \tApply rules recursively if target is a directory. In case of ./... execution will be recursively applied by default. Optional parameter.\n" ++
  "  -rm-unused\n" ++
  "    \tRemove unused imports. Optional parameter.\n" ++
  "  -separate-named\n" ++
  "    \tOption will separate named imports from the rest of the imports, per group. Optional parameter.\n" ++
  "  -set-alias\n" ++
  "    \tSet alias for versioned package names, like 'github.com/go-pg/pg/v9'. In this case import will be set as 'pg \"github.com/go-pg/pg/v9\"'. Optional parameter.\n" ++
  "  -set-exit-status\n" ++
  "    \tset the exit status to 1 if a change is needed/made. Optional parameter.\n" ++
  "  -use-cache\n" ++
  "    \tUse cache to improve performance. Optional parameter.\n" ++
  "  -version\n" ++
  "    \tShow version information\n" ++
  "  -version-only\n" ++
  "    \tShow only the version string\n"

private inductive Setter where
  | switch (set : Config → Bool → Config)
  | value (set : Config → String → Config)

private def flag : String → Option Setter
  | "apply-to-generated-files" => some (.switch (fun c b => { c with generated := b }))
  | "company-prefixes" => some (.value (fun c s => { c with company := s }))
  | "excludes" => some (.value (fun c s => { c with excludes := s }))
  | "file-path" => some (.value (fun c s => { c with filePath := s }))
  | "format" => some (.switch (fun c b => { c with format := b }))
  | "imports-order" => some (.value (fun c s => { c with order := if s.isEmpty then ({} : Config).order else (s.splitOn ",").map (fun u => u.trimAscii.toString) }))
  | "list-diff" => some (.switch (fun c b => { c with listDiff := b }))
  | "local" => some (.value (fun c s => { c with localPkg := s }))
  | "output" => some (.value (fun c s => { c with output := s }))
  | "project-name" => some (.value (fun c s => { c with project := s }))
  | "recursive" => some (.switch (fun c b => { c with recursive := b }))
  | "rm-unused" => some (.switch (fun c b => { c with rmUnused := b }))
  | "separate-named" => some (.switch (fun c b => { c with separate := b }))
  | "set-alias" => some (.switch (fun c b => { c with setAlias := b }))
  | "set-exit-status" => some (.switch (fun c b => { c with setStatus := b }))
  | "use-cache" => some (.switch (fun c b => { c with cache := b }))
  | "version" => some (.switch (fun c b => { c with version := b }))
  | "version-only" => some (.switch (fun c b => { c with versionOnly := b }))
  | _ => none

private def version := "3.0.0-20260611193416-a37f51062178"

private def banner :=
  "version: " ++ version ++ "\nbuilt with: go1.26.0\ntag: v" ++ version ++
  "\ncommit: n/a\nsource: github.com/incu6us/goimports-reviser/v3\n"

private def parseBool : String → Option Bool
  | "1" | "t" | "T" | "true" | "True" | "TRUE" => some true
  | "0" | "f" | "F" | "false" | "False" | "FALSE" => some false
  | _ => none

private def syntaxError (s : String) : ExitInfo :=
  { code := 2, err := s ++ "\n" ++ usage }

private def validationError (s : String) : ExitInfo :=
  { code := 1, err := usage, logMsg := s }

private def finish (c : Config) (args : List String) : Except ExitInfo Config := do
  if c.versionOnly then throw { out := version ++ "\n" }
  if c.version then throw { out := banner }
  let paths := if c.filePath.isEmpty then args else args ++ [c.filePath]
  if paths.isEmpty then throw (validationError "no file(s) or directory(ies) specified on input")
  let groups := ["std", "general", "company", "project", "blanked", "dotted"]
  for group in c.order do
    if !groups.contains group then
      throw (validationError ("unknown order group type: " ++ reprStr group))
  for group in ({} : Config).order do
    if !c.order.contains group then
      throw (validationError "use default at least 4 parameters to sort groups of your imports: \"std,general,company,project\"")
  return { c with paths := if paths == ["-"] then ["<standard-input>"] else paths,
                  company := if c.localPkg.isEmpty || c.company.isEmpty then c.company else c.localPkg }

private def scan (c : Config) : List String → Except ExitInfo Config
  | [] => finish c []
  | arg :: rest =>
    if arg == "-" || !arg.startsWith "-" then finish c (arg :: rest)
    else if arg == "--" then finish c rest
    else
      let body := (arg.drop (if arg.startsWith "--" then 2 else 1)).toString
      let key := (body.takeWhile (· != '=')).toString
      let val := if key == body then none else some (body.drop (key.length + 1)).toString
      if key.isEmpty || key.startsWith "-" then
        .error (syntaxError ("bad flag syntax: " ++ arg))
      else if key == "help" || key == "h" then .error { err := usage }
      else match flag key with
      | none => .error (syntaxError ("flag provided but not defined: -" ++ key))
      | some f =>
        match f with
        | .switch set =>
          match parseBool (val.getD "true") with
          | some b => scan (set c b) rest
          | none => .error (syntaxError ("invalid boolean value " ++ reprStr (val.getD "") ++
              " for -" ++ key ++ ": parse error"))
        | .value set =>
          match val with
          | some s => scan (set c s) rest
          | none =>
            match rest with
            | [] => .error (syntaxError ("flag needs an argument: -" ++ key))
            | s :: tail => scan (set c s) tail

def parse (args : List String) : Except ExitInfo Config :=
  scan {} args

end Reviser.Flags
