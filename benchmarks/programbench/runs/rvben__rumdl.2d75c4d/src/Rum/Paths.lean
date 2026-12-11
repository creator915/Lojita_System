import Rum.Types
import Rum.Runtime
import Rum.Catalog
import Rum.Args
import Rum.Config
namespace Rum.Paths
open Rum.Types Rum.Args Rum.Runtime Rum.Catalog

def localPath (cwd s : String) :=
  let p := if s.startsWith (cwd ++ "/") then cut s (cwd.length+1) else s
  let p := if p.endsWith "/" then firstN p (p.length-1) else p
  if p == cwd || p == "" then "." else if p.startsWith "./" then cut p 2 else p

def markdown (s : String) : Bool :=
  [".md",".markdown",".mdx",".mdown",".mkd",".mkdn",".qmd",".mdwn",".rmd"].any fun x => s.endsWith x

-- Match successive wildcard atoms against the set of reachable input offsets.
def wildcard (pat path : String) : Bool := Id.run do
  if !pat.contains '*' && !pat.contains '?' then return pat == path
  let input := path.toList.toArray
  let mut reach := #[true] ++ Array.replicate input.size false
  for token in pat.toList do
    let mut next := #[token == '*' && reach[0]?.getD false]
    for i in [:input.size] do
      let bit := if token == '*' then (next[i]?.getD false || reach[i+1]?.getD false)
        else reach[i]?.getD false && (token == '?' || input[i]? == some token)
      next := next.push bit
    reach := next
  return reach[input.size]?.getD false

def pathMatches (path pattern : String) : Bool :=
  let pat := localPath "" pattern
  wildcard pat path || wildcard (pat.replace "**/" "") path ||
    (if pat.contains "/" then path.startsWith (pat ++ "/")
     else (path.splitOn "/").any (wildcard pat))

def ignored (file : String) (git : List String) :=
  git.foldl (fun old p => if p.startsWith "!" then old && !pathMatches file (cut p 1)
    else old || pathMatches file p) false

def forceMsg := "warning: --force-exclude is deprecated and has no effect\nExclude patterns are now always respected by default (as of v0.0.156)\nUse --no-exclude if you want to disable exclusions\n"

def select (c : Cli) (t : Tree) (cfg : Config.Data) (files : Options) (cwd : String) :
    Except Result (List String × String) := do
  let opts := c.opts ++ cfg.options
  let excl := if has opts "no-exclude" then [] else csv (get opts "exclude")
  let incl := csv (get opts "include")
  let git := if get opts "respect-gitignore" == "false" then [] else
    (((get files ".gitignore").splitOn "\n").map strip).filter fun s => !s.isEmpty && !s.startsWith "#"
  let mut found := #[]
  let mut msg := if has c.opts "force-exclude" then forceMsg else ""
  for arg in (if c.args.isEmpty then ["."] else c.args) do
    let p := localPath cwd arg
    if t.dirs.contains p then
      for file in t.files do
        if p != "." && !file.startsWith (p ++ "/") then continue
        if !markdown file || file.startsWith ".rumdl_cache/" || ignored file git then continue
        if !incl.isEmpty && !incl.any (pathMatches file) then continue
        if excl.any (pathMatches file) then continue
        found := found.push file
    else if t.files.contains p || t.links.contains p then
      if let some pat := excl.find? (pathMatches p) then
        msg := msg ++ s!"warning: {p} ignored because of exclude pattern '{pat}'. Use --no-exclude to override\n"
      else found := found.push p
    else
      throw { code := 1, err := msg ++ s!"Error: Failed to find markdown files: File not found: {arg}\n" }
  return (found.toList.eraseDups.mergeSort (· <= ·),msg)

def cachePath (cfg : Config.Data) (c : Cli) (env : Options) :=
  get c.opts "cache-dir" (get env "RUMDL_CACHE_DIR" (get cfg.options "cache-dir" ".rumdl_cache"))

def cacheFiles (t : Tree) (root : String) : Options :=
  [(root ++ "/CACHEDIR.TAG", "Signature: 8a477f597d28d172789f06886806bc55\n# This file is a cache directory tag created by rumdl.\n"),
   (root ++ "/.gitignore","# Automatically created by rumdl.\n*\n")].filter fun p =>
   !t.files.contains p.1 && !t.links.contains p.1

end Rum.Paths
