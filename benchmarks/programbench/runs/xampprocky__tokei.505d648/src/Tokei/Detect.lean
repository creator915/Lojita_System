import Tokei.Catalog
namespace Tokei.Detect

private def special (name : String) : Option String :=
  match name with
  | "build" | "workspace" => some "Bazel"
  | "cmakelists.txt" => some "CMake"
  | "dockerfile" => some "Dockerfile"
  | "justfile" => some "Just"
  | "makefile" | "gnumakefile" => some "Makefile"
  | "meson.build" | "meson_options.txt" => some "Meson"
  | "nuget.config" | "packages.config" => some "NuGet Config"
  | "pkgbuild" => some "Pacman's makepkg"
  | "rakefile" => some "Rakefile"
  | "sconstruct" | "sconscript" => some "Scons"
  | "snakefile" => some "Snakemake"
  | _ => none

private def envNames : List (String × String) := [
  ("bash", "BASH"), ("crystal", "Crystal"), ("csh", "C Shell"),
  ("cython", "Cython"), ("elvish", "Elvish"), ("fish", "Fish"),
  ("groovy", "Groovy"), ("just", "Just"), ("ksh", "Korn shell"),
  ("perl6", "Raku"), ("python", "Python"), ("racket", "Racket"),
  ("raku", "Raku"), ("ruby", "Ruby"), ("sh", "Shell")]

private def shellSpace (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 0x85 || n == 0xa0 || n == 0x1680 ||
  (0x2000 ≤ n && n ≤ 0x200a) || n == 0x2028 || n == 0x2029 || n == 0x202f ||
  n == 0x205f || n == 0x3000

private def shebang (content : String) : Option String := do
  let head := (content.toUTF8.extract 0 128).data.takeWhile (· != 10)
  let line ← String.fromUTF8? ⟨head⟩
  let args := line.toSlice.dropWhile shellSpace
  let prog := (args.takeWhile (!shellSpace ·)).toString
  match prog with
  | "#!/bin/bash" => some "BASH"
  | "#!/bin/csh" => some "C Shell"
  | "#!/bin/fish" => some "Fish"
  | "#!/bin/ksh" => some "Korn shell"
  | "#!/bin/sh" => some "Shell"
  | "#!/bin/zsh" => some "Zsh"
  | "#!/usr/bin/crystal" => some "Crystal"
  | "#!/usr/bin/perl" => some "Perl"
  | "#!/usr/bin/raku" | "#!/usr/bin/perl6" => some "Raku"
  | "#!/usr/bin/env" =>
    let rest := (args.dropWhile (!shellSpace ·)).dropWhile shellSpace
    let cmd := (rest.takeWhile (!shellSpace ·)).toString
    (envNames.find? (fun p => cmd.startsWith p.1)).map Prod.snd
  | _ => none

/-- Recognize an exact basename before looking at its last extension. Only
extensionless files (including simple dotfiles) are eligible for a shebang. -/
def language (path content : String) : Option String := Id.run do
  let name := ((path.splitOn "/").reverse.find? (fun x => x != "" && x != ".")).getD ""
  let name := name.toLower
  if let some lang := special name then return some lang
  match (name.splitOn ".").reverse with
  | _ :: "" :: [] => return shebang content
  | ext :: _ :: _ => return Tokei.Catalog.byExt ext
  | _ => return shebang content

end Tokei.Detect
