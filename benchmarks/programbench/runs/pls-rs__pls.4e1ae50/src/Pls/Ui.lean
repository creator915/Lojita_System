import Pls.Types
import Pls.Runtime
namespace Pls.Ui
open Pls.Types Pls.Runtime

structure Entry where
  arg : String
  desc : String
  extra : List String

def sections : List (String × List Entry) := [
    ("Arguments:", [
      ⟨"[PATHS]...", "the paths to list, each of which may be a file or directory", ["[default: .]"]⟩]),
    ("Options:", [
      ⟨"-h, --help", "Print help (see a summary with '-h')", []⟩,
      ⟨"-V, --version", "Print version", []⟩]),
    ("Detail view:", [
      ⟨"-d, --det <DETAILS>", "the data points to show about each node", ["[default: none]", "[possible values: dev, ino, nlink, typ, perm, oct, user, uid, group, gid, size, blocks, btime, ctime, mtime, atime, git, none, std, all]"]⟩,
      ⟨"-H, --header <HEADER>", "show headers above columnar data", ["[default: true]", "[possible values: true, false]"]⟩,
      ⟨"-u, --unit <UNIT>", "the type of units to use for the node sizes", ["[default: binary]", "[possible values: binary, decimal, none]"]⟩]),
    ("Grid view:", [
      ⟨"-g, --grid <GRID>", "display node names in multiple columns", ["[default: false]", "[possible values: true, false]"]⟩,
      ⟨"-D, --down <DOWN>", "display node names column-first", ["[default: false]", "[possible values: true, false]"]⟩]),
    ("Presentation:", [
      ⟨"-i, --icon <ICON>", "display icons next to node names", ["[default: true]", "[possible values: true, false]"]⟩,
      ⟨"-S, --suffix <SUFFIX>", "display node type suffixes after the node name", ["[default: true]", "[possible values: true, false]"]⟩,
      ⟨"-l, --sym <SYM>", "show symlink targets", ["[default: true]", "[possible values: true, false]"]⟩,
      ⟨"-c, --collapse <COLLAPSE>", "show dependent nodes as children of their principal nodes", ["[default: true]", "[possible values: true, false]"]⟩,
      ⟨"-a, --align <ALIGN>", "align items accounting for leading dots", ["[default: true]", "[possible values: true, false]"]⟩]),
    ("Filtering:", [
      ⟨"-t, --typ <TYPES>", "the set of node types to include in the output", ["[default: all]", "[possible values: dir, symlink, fifo, socket, block-device, char-device, file, none, all]"]⟩,
      ⟨"-I, --imp <IMP>", "the importance cutoff to dim or hide unimportant files", ["[default: 0]"]⟩,
      ⟨"-e, --exclude <EXCLUDE>", "the pattern of files to selectively hide from the output", []⟩,
      ⟨"-o, --only <ONLY>", "the pattern of files to exclusively show in the output", []⟩]),
    ("Sorting:", [
      ⟨"-s, --sort <SORT_BASES>", "the set of fields to sort by, trailing `_` reverses the direction", ["[default: cat cname]", "[possible values: dev, ino, nlink, typ, cat, user, uid, group, gid, size, blocks, btime, ctime, mtime, atime, name, cname, ext, inode_, nlinks_, typ_, cat_, user_, uid_, group_, gid_, size_, blocks_, btime_, ctime_, mtime_, atime_, name_, cname_, ext_, none]"]⟩])]

def spaces (n : Nat) := String.ofList (List.replicate n ' ')

def linesOf (width : Nat) (s : String) : List String := Id.run do
  let mut rev := []
  let mut ln := ""
  for word in s.splitOn " " do
    if !ln.isEmpty && ln.length + 1 + word.length > width then
      rev := ln :: rev
      ln := word
    else ln := (if ln.isEmpty then "" else ln ++ " ") ++ word
  return (ln :: rev).reverse

def flagText (on : Bool) (arg : String) : String :=
  if !arg.startsWith "-" then arg else
    String.intercalate " " ((arg.splitOn " ").map fun w =>
      if w.endsWith "," then sgr on "1" (w.dropEnd 1).toString ++ ","
      else if w.startsWith "-" then sgr on "1" w else w)

def heading (on : Bool) := sgr on "1m\x1b[4"

def entryText (on long stack : Bool) (width col : Nat) (e : Entry) : String :=
  let indent := if stack then 10 else col
  let label := "  " ++ flagText on e.arg
  let pad := spaces indent
  let first := if stack then label ++ "\n" ++ pad else label ++ spaces (indent - e.arg.length - 2)
  let desc := if !long && e.arg == "-h, --help" then "Print help (see more with '--help')" else e.desc
  let parts := if long then [desc] ++ (if e.extra.isEmpty then [] else "" :: e.extra)
               else [String.intercalate " " (desc :: e.extra)]
  first ++ String.intercalate ("\n" ++ pad) (parts.flatMap (linesOf (width - indent)))

def sectionText (on long : Bool) (width : Nat) (p : String × List Entry) : String :=
  let col := p.2.foldl (fun n e => max n (e.arg.length + 4)) 0
  let stack := long || (col ≤ width && col * 5 > width * 2)
  heading on p.1 ++ "\n" ++ String.intercalate (if long then "\n\n" else "\n")
    (p.2.map (entryText on long stack width col))

def about (c : Console) (long : Bool) (width : Nat) : String :=
  let title := String.intercalate "\n" (linesOf width "pls is a prettier and powerful ls(1) for the pros.")
  let title := if c.color && c.helpColor then sgr true "1;31" "pls" ++ (title.drop 3).toString else title
  if !long then title else Id.run do
    let mut ls := ""
    let mut used := 0
    let mut urlOver := false
    for (k,url) in [("Read docs:","https://pls.cli.rs/"),("Get source:","https://github.com/pls-rs/pls/"),("Sponsor:","https://github.com/sponsors/dhruvkb/")] do
      if !ls.isEmpty then
        ls := ls ++ "\n"
        used := used + 1
        if urlOver then
          ls := ls ++ (if c.color then "\n\n" else "\n")
          used := 0
      if !c.color then used := 0
      let mut words := ""
      for w in k.splitOn " " do
        let needsSpace := !words.isEmpty
        if used > 0 && used + (if needsSpace then 1 else 0) + w.length > width then
          words := words ++ (if c.color then "\n\n" else "\n")
          used := 0
        else if needsSpace then
          words := words ++ " "
          used := used + 1
        words := words ++ w
        used := used + w.length
      ls := ls ++ sgr (c.color && c.helpColor) "1" words
      let wrap := used + url.length + 1 > width
      ls := ls ++ (if c.color || !wrap then " " else " \n")
      let br := if wrap && c.color then "\n\n" else ""
      ls := ls ++ (if c.helpColor then "\x1b]8;;" ++ url ++ "\x1b\\" ++ br ++ url ++ "\x1b]8;;\x1b\\" else br ++ url)
      used := (if wrap then 0 else used + 1) + url.length
      urlOver := url.length > width
    return title ++ "\n\n" ++ ls

def usage (on : Bool) (s : String) : String :=
  String.intercalate " " ((s.splitOn " ").map fun w =>
    if w == "Usage:" then heading on w else if w == "executable" || w.startsWith "--" then sgr on "1" w else w)

def helpText (c : Console) (long : Bool) : String :=
  let w := c.helpWidth
  String.intercalate "\n\n" (about c long w :: usage c.helpColor "Usage: executable [OPTIONS] [PATHS]..." ::
    sections.map (sectionText c.helpColor long w)) ++ "\n"

def colorQuotes (line : String) (firstCode secondCode : String) : String :=
  let parts := (line.splitOn "'").zipIdx
  String.intercalate "'" (parts.map fun (s,i) =>
    if i % 2 == 0 then s else sgr true (if i == 1 then firstCode else secondCode) s)

def errorLine (isFirst : Bool) (line : String) : String :=
  if isFirst && line.startsWith "error:" then
    sgr true "1m\x1b[31" "error:" ++ colorQuotes (line.drop 6).toString "33" "1"
  else if line.startsWith "  [possible values: " then
    "  [possible values: " ++ String.intercalate ", "
      ((((line.drop 20).dropEnd 1).toString.splitOn ", ").map (sgr true "32")) ++ "]"
  else if line.startsWith "  tip:" then
    "  " ++ sgr true "32" "tip:" ++ colorQuotes (line.drop 6).toString
      (if line.startsWith "  tip: to pass " then "33" else "32") "32"
  else if line.startsWith "Usage:" then usage true line
  else if line.startsWith "For more information," then colorQuotes line "1" "1"
  else line

def decorate (c : Console) (r : Output) : Output :=
  if r.code == 0 && r.out.contains "Sorting:" && r.out.contains "Usage:" && (c.helpWidth != 100 || c.color || c.helpColor) then
    {r with out := helpText c (r.out.contains "Read docs:")}
  else if r.code == 2 && c.errColor then
    {r with err := String.intercalate "\n" ((r.err.splitOn "\n").zipIdx.map fun (l,i) => errorLine (i == 0) l)}
  else r

end Pls.Ui
