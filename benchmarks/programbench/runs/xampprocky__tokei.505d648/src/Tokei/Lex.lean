import Tokei.Types
namespace Tokei.Lex
open Tokei.Types

-- Comment and quotation spellings are grouped by (display) language name.
private def lineMarks (lang : String) : List String :=
  if ["ActionScript", "Arduino C++", "Ark TypeScript", "AsciiDoc", "GNU Style Assembly", "Astro", "ATS", "Bicep",
      "C", "C3", "C Header", "C#", "Cairo", "Cangjie", "Cassius", "Ceylon", "Chapel", "Circom", "CodeQL", "ColdFusion CFScript",
      "C++", "C++ Header", "C++ Module", "CSS", "CUDA", "CUE", "D", "Dart", "Device Tree", "Dream Maker", "F#",
      "FlatBuffers Schema", "F*", "GDShader", "Gleam", "Glimmer JS", "Glimmer TS", "GLSL", "Gml", "Go", "Groovy",
      "Haxe", "Headache", "HLSL", "HolyC", "JSLT", "JAI", "Java", "JavaScript", "JSX", "Julius", "Koka", "Kotlin",
      "LALRPOP", "LESS", "Lex", "Lucius", "Menhir", "Metal Shading Language", "Mlatu", "Modelica", "Monkey C",
      "MoonBit", "Nextflow", "Objective-C", "Objective-C++", "Odin", "OpenQASM", "OpenSCAD", "PSL Assertion",
      "Pascal", "Pest", "Pony", "PostCSS", "Processing", "Protocol Buffers", "Pug", "QCL", "QML", "Rusty Object Notation",
      "Razor", "ReScript", "Redscript", "Rust", "SIL", "Sass", "Scala", "ShaderLab", "Slang", "Slint", "Solidity",
      "SQF", "Stratego/XT", "Stylus", "Swift", "SWIG", "SystemVerilog", "Tact", "Templ", "TSX", "TTCN-3", "TypeScript",
      "Typst", "Unreal Script", "Unreal Shader", "Unreal Shader Header", "Vala", "Verilog", "Virgil", "Vue",
      "WebGPU Shader Language", "Xcode Config", "Xtend", "Zig", "ZoKrates"].contains lang then ["//"] else
  if ["AWK", "Automake", "BASH", "Bazel", "Bitbake", "BQN", "CMake", "C Shell", "CoffeeScript", "Crystal",
      "Cython", "D2", "Dockerfile", "EdgeDB Schema Definition", "Ebuild", "EdgeQL", "Elixir", "Elvish", "Fish",
      "GDB Script", "GDScript", "Gherkin (Cucumber)", "GraphQL", "Janet", "jq", "Julia", "Just", "Kaem", "Kakoune script",
      "Korn shell", "LiveScript", "Madlang", "Makefile", "Meson", "Mojo", "Nim", "Nix", "Not Quite Perl", "Nushell",
      "Open Policy Agent", "OpenType Feature File", "PRQL", "Pacman's makepkg", "Pan", "Perl", "PO File", "PowerShell",
      "Puppet", "Pyret", "Python", "R", "RPM Specfile", "Rakefile", "Raku", "Ren'Py", "Roc", "Ruby", "Scons",
      "Shell", "Snakemake", "TCL", "TOML", "Uiua", "Ur/Web Project", "YAML", "Zsh"].contains lang then ["#"] else
  if ["ABNF", "Arturo", "Assembly", "AutoHotKey", "Autoit", "Bean", "CIL (SELinux)", "Clojure", "ClojureC",
      "ClojureScript", "Edn", "Emacs Lisp", "Emacs Dev Env", "Fennel", "Hy", "LLVM", "Common Lisp", "Module-Definition",
      "Racket", "Scheme"].contains lang then [";"] else
  if ["Ada", "Agda", "ASN.1", "Cabal", "Cogent", "Dhall", "Elm", "Futhark", "Haskell", "Idris", "Isabelle",
      "Lean", "Lua", "MoonScript", "PureScript", "SQL", "Unison", "VHDL"].contains lang then ["--"] else
  if ["Ballerina", "HCL", "Jsonnet", "Lingua Franca", "PHP", "Stan", "Thrift", "ZenCode"].contains lang then ["//", "#"] else
  if ["Hex0", "Hex1", "Hex2", "hledger", "INI", "M1 Assembly"].contains lang then [";", "#"] else
  if ["Erlang", "Logtalk", "Oz", "Prolog", "TeX"].contains lang then ["%"] else
  if ["ASP", "BrightScript", "VBScript"].contains lang then ["REM", "'"] else
  if ["PlantUML", "VB6/VBA", "Visual Basic"].contains lang then ["'"] else
  if ["Alloy", "Specman e"].contains lang then ["--", "//"] else
  if ["Autoconf", "M4"].contains lang then ["dnl", "#"] else
  if ["COBOL", "Spice Netlist"].contains lang then ["*"] else
  if ["FORTRAN Modern", "UMPL"].contains lang then ["!"] else
  if ["K", "Q"].contains lang then ["/"] else
  if ["KV Language", "Org"].contains lang then ["# "] else
  if ["SRecode Template", "WebAssembly"].contains lang then [";;"] else
  if lang == "ABAP" then ["\"", "*"] else
  if lang == "APL" then ["⍝"] else
  if lang == "Batch" then ["REM", "::"] else
  if lang == "DAML" then ["-- "] else
  if lang == "8th" then ["-- ", "\\ "] else
  if lang == "Emojicode" then ["💭"] else
  if lang == "Factor" then ["#!", "!"] else
  if lang == "Forge Config" then ["#", "~"] else
  if lang == "Forth" then ["\\"] else
  if lang == "FORTRAN Legacy" then ["!", "*", "c", "C"] else
  if lang == "Gwion" then ["#!"] else
  if lang == "Haml" then ["-#"] else
  if lang == "HICAD" then ["rem", "REM"] else
  if lang == "LOLCODE" then ["BTW"] else
  if lang == "Lauterbach PRACTICE Script" then ["//", ";"] else
  if lang == "Phix" then ["--", "//", "#!"] else
  if lang == "Stata" then ["//", "*"] else
  if lang == "Apache Velocity" then ["##"] else
  if lang == "Vim Script" then ["\""] else
  []

private def blockMarks (lang : String) : List (String × String × Bool) :=
  if ["ActionScript", "Alloy", "Arduino C++", "Ark TypeScript", "ASN.1", "GNU Style Assembly", "AutoHotKey",
      "Bicep", "C", "C3", "C Header", "C#", "Cassius", "Ceylon", "Chapel", "Circom", "CodeQL", "ColdFusion CFScript",
      "C++", "C++ Header", "C++ Module", "CSS", "CUDA", "Dart", "Device Tree", "Factor", "FlatBuffers Schema",
      "GDShader", "GLSL", "Gml", "Go", "Groovy", "Haxe", "HCL", "Headache", "HLSL", "HolyC", "Java", "JavaScript",
      "Jsonnet", "JSX", "Julius", "LESS", "Lex", "LD Script", "LiveScript", "Logtalk", "Lucius", "Metal Shading Language",
      "Modelica", "Monkey C", "Nextflow", "Nix", "Objective-C", "Objective-C++", "Odin", "OpenCL", "OpenQASM",
      "OpenSCAD", "Oz", "PSL Assertion", "PHP", "Poke", "Pony", "PostCSS", "Processing", "Prolog", "QCL", "QML",
      "ReScript", "Sass", "Scala", "ShaderLab", "Slang", "Slint", "Solidity", "SQF", "SQL", "Stan", "Stata",
      "Stratego/XT", "Stylus", "SystemVerilog", "Tact", "Thrift", "TSX", "TTCN-3", "TypeScript", "Unreal Script",
      "Unreal Shader", "Unreal Shader Header", "Vala", "Verilog", "VHDL", "Virgil", "Xtend", "ZenCode", "ZoKrates"].contains lang then [("/*", "*/", false)] else
  if ["AXAML", ".NET Resource", "Hamlet", "HTML", "MSBuild", "NuGet Config", "Polly", "Ruby HTML", "Svelte",
      "SVG", "Visual Studio Project", "XSL", "XAML", "XML"].contains lang then [("<!--", "-->", false)] else
  if ["Cangjie", "Dream Maker", "JAI", "Koka", "Kotlin", "Lingua Franca", "Rusty Object Notation", "Redscript",
      "Rust", "Swift", "SWIG", "Typst"].contains lang then [("/*", "*/", true)] else
  if ["Agda", "Cabal", "DAML", "Dhall", "Elm", "Haskell", "Idris", "PureScript", "Unison"].contains lang then [("{-", "-}", true)] else
  if ["Coq", "F#", "F*", "OCaml", "Standard ML (SML)", "Ur/Web", "Wolfram"].contains lang then [("(*", "*)", false)] else
  if ["Astro", "Glimmer JS", "Glimmer TS", "Templ", "Vue"].contains lang then [("<!--", "-->", false), ("/*", "*/", false)] else
  if ["Common Lisp", "Pyret", "Racket", "Scheme"].contains lang then [("#|", "|#", true)] else
  if ["Not Quite Perl", "Rakefile", "Ruby"].contains lang then [("=begin", "=end", false)] else
  if ["Jinja2", "Madlang"].contains lang then [("{#", "#}", false)] else
  if ["Tera", "Twig"].contains lang then [("<!--", "-->", false), ("{#", "#}", false)] else
  if lang == "AsciiDoc" then [("////", "////", false)] else
  if lang == "ASP.NET" then [("<!--", "-->", false), ("<%--", "-->", false)] else
  if lang == "ATS" then [("(*", "*)", false), ("/*", "*/", false)] else
  if lang == "Autoit" then [("#comments-start", "#comments-end", false), ("#cs", "#ce", false)] else
  if lang == "CoffeeScript" then [("###", "###", false)] else
  if lang == "ColdFusion" then [("<!---", "--->", false)] else
  if lang == "D" then [("/*", "*/", false), ("/+", "+/", true)] else
  if lang == "D2" then [("\"\"\"", "\"\"\"", false)] else
  if lang == "Dust.js" then [("{!", "!}", false)] else
  if lang == "8th" then [("(*", "*)", true)] else
  if lang == "Emojicode" then [("📗", "📗", false), ("📘", "📘", false)] else
  if lang == "Forth" then [("( ", ")", false)] else
  if lang == "FreeMarker" then [("<#--", "-->", false)] else
  if lang == "Go HTML" then [("{{/*", "*/}}", false), ("<!--", "-->", false)] else
  if lang == "Handlebars" then [("{{!--", "--}}", false), ("<!--", "-->", false), ("{{!", "}}", false)] else
  if lang == "hledger" then [("comment", "end comment", false)] else
  if lang == "Isabelle" then [("\\<open>", "\\<close>", false), ("(*", "*)", false), ("{*", "*}", false), ("‹", "›", false)] else
  if lang == "Julia" then [("#=", "=#", true)] else
  if lang == "Lean" then [("/-", "-/", true)] else
  if lang == "Liquid" then [("{% comment %}", "{% endcomment %}", false), ("<!--", "-->", false)] else
  if lang == "LOLCODE" then [("OBTW", "TLDR", false)] else
  if lang == "Lua" then [("--[[", "]]", false)] else
  if lang == "Menhir" then [("(*", "*)", true), ("/*", "*/", true)] else
  if lang == "Mustache" then [("{{!", "}}", false)] else
  if lang == "Pascal" then [("(*", "*)", true), ("{", "}", true)] else
  if lang == "Perl" then [("=pod", "=cut", false)] else
  if lang == "Phix" then [("--/*", "--*/", true), ("/*", "*/", true)] else
  if lang == "PlantUML" then [("/'", "'/", false)] else
  if lang == "PowerShell" then [("<#", "#>", false)] else
  if lang == "Raku" then [("#`(", ")", true), ("#`[", "]", true), ("#`{", "}", true)] else
  if lang == "Razor" then [("<!--", "-->", false), ("@*", "*@", false), ("/*", "*/", false)] else
  if lang == "SIL" then [("/*", "*/", false), ("/+", "+/", false)] else
  if lang == "Smalltalk" then [("\"", "\"", false)] else
  if lang == "Specman e" then [("'>", "<'", false)] else
  if lang == "Apache Velocity" then [("#*", "*#", false)] else
  if lang == "The WenYan Programming Language" then [("批曰。", "。", false), ("疏曰。", "。", false)] else
  []

private def quoteMarks (lang : String) : List (String × String × Bool × Bool) :=
  if ["ActionScript", "Arduino C++", "Arturo", "GNU Style Assembly", "ATS", "Bean", "BrightScript", "C", "C3",
      "C Header", "CMake", "CIL (SELinux)", "Clojure", "ClojureC", "ClojureScript", "CodeQL", "ColdFusion CFScript",
      "Coq", "C++ Header", "CUDA", "Device Tree", ".NET Resource", "8th", "Fennel", "FlatBuffers Schema", "FORTRAN Modern",
      "F*", "Gleam", "GLSL", "Gml", "Go", "Groovy", "Gwion", "HCL", "Headache", "HLSL", "HolyC", "JSLT", "JAI",
      "Java", "jq", "K", "Koka", "Lingua Franca", "LD Script", "Logtalk", "LOLCODE", "M1 Assembly", "Menhir",
      "Metal Shading Language", "Mlatu", "Modelica", "Monkey C", "MoonBit", "Nextflow", "Nix", "OCaml", "Objective-C",
      "Objective-C++", "Oz", "Lauterbach PRACTICE Script", "PSL Assertion", "PlantUML", "Processing", "Prolog",
      "Q", "QCL", "Rusty Object Notation", "ReScript", "Redscript", "Scala", "ShaderLab", "Slang", "Slint",
      "Standard ML (SML)", "Solidity", "Stan", "Stratego/XT", "Swift", "SWIG", "SystemVerilog", "Tact", "TTCN-3",
      "Typst", "Uiua", "Unison", "Unreal Script", "Unreal Shader", "Unreal Shader Header", "Ur/Web", "Vala",
      "Verilog", "Virgil", "Visual Basic", "Wolfram", "Zig"].contains lang then [("\"", "\"", false, false)] else
  if ["ASN.1", "Assembly", "AXAML", "BASH", "Bitbake", "BQN", "Cairo", "Cassius", "Chapel", "CoffeeScript",
      "ColdFusion", "Crystal", "CSS", "D", "Dockerfile", "Dream Maker", "EdgeDB Schema Definition", "Ebuild",
      "EdgeQL", "Elvish", "Fish", "FORTRAN Legacy", "Go HTML", "Haml", "Hamlet", "Handlebars", "Haxe", "HTML",
      "Jsonnet", "Kakoune script", "Korn shell", "LLVM", "LESS", "Liquid", "LiveScript", "Lua", "Lucius", "MoonScript",
      "MSBuild", "Mustache", "Not Quite Perl", "NuGet Config", "Nushell", "Odin", "OpenSCAD", "PRQL", "Pacman's makepkg",
      "Pan", "Perl", "Pest", "PHP", "Polly", "PostCSS", "Puppet", "Pyret", "QML", "Rakefile", "Ruby", "Ruby HTML",
      "Sass", "Shell", "SQF", "Stylus", "Svelte", "SVG", "TCL", "Tera", "Thrift", "Twig", "Apache Velocity",
      "Vim Script", "Visual Studio Project", "WebAssembly", "XSL", "XAML", "Xcode Config", "XML", "YAML", "ZenCode",
      "Zsh"].contains lang then [("'", "'", false, false), ("\"", "\"", false, false)] else
  if ["Ark TypeScript", "Glimmer JS", "Glimmer TS", "Janet", "JavaScript", "JSX", "Julius", "Ren'Py", "SIL",
      "Templ", "TSX", "TypeScript", "Vue"].contains lang then [("'", "'", false, false), ("\"", "\"", false, false), ("`", "`", false, false)] else
  if ["Bazel", "Cython", "KV Language", "Mojo", "Python", "Snakemake"].contains lang then [("'''", "'''", false, true), ("\"\"\"", "\"\"\"", false, true), ("'", "'", false, false), ("\"", "\"", false, false)] else
  if ["Ceylon", "GraphQL", "Idris", "Julia", "Kotlin", "Nim"].contains lang then [("\"\"\"", "\"\"\"", false, false), ("\"", "\"", false, false)] else
  if ["APL", "Pascal", "Smalltalk", "SQL"].contains lang then [("'", "'", false, false)] else
  if ["Dart", "Elixir", "Scons", "TOML"].contains lang then [("'''", "'''", false, false), ("\"\"\"", "\"\"\"", false, false), ("'", "'", false, false), ("\"", "\"", false, false)] else
  if ["C#", "F#", "Razor"].contains lang then [("@\"", "\"", true, false), ("\"", "\"", false, false)] else
  if ["Ballerina", "Open Policy Agent"].contains lang then [("\"", "\"", false, false), ("`", "`", false, false)] else
  if ["Bicep", "Meson"].contains lang then [("'''", "'''", false, false), ("'", "'", false, false)] else
  if ["C++", "C++ Module"].contains lang then [("R\"(", ")\"", true, false), ("\"", "\"", false, false)] else
  if ["LALRPOP", "Rust"].contains lang then [("r##\"", "\"##", true, false), ("r#\"", "\"#", true, false), ("#\"", "\"#", false, false), ("\"", "\"", false, false)] else
  if lang == "Cangjie" then [("###\"", "\"###", true, false), ("\"\"\"", "\"\"\"", false, false), ("##\"", "\"##", true, false), ("#\"", "\"#", true, false), ("\"", "\"", false, false)] else
  if lang == "CUE" then [("\"\"\"", "\"\"\"", false, false), ("#\"", "\"#", true, false), ("'", "'", false, false), ("\"", "\"", false, false)] else
  if lang == "Dhall" then [("''", "''", false, false), ("\"", "\"", false, false)] else
  if lang == "GDScript" then [("\"\"\"", "\"\"\"", false, false), ("'", "'", false, false), ("\"", "\"", false, false)] else
  if lang == "Isabelle" then [("''", "''", false, false)] else
  if lang == "M4" then [("`", "'", true, false)] else
  if lang == "Phix" then [("\"\"\"", "\"\"\"", true, false), ("'", "'", false, false), ("\"", "\"", false, false)] else
  if lang == "Pony" then [("\"\"\"", "\"\"\"", false, true), ("\"", "\"", false, false)] else
  if lang == "PowerShell" then [("@'", "'@", false, false), ("'", "'", false, false), ("\"", "\"", false, false)] else
  if lang == "Raku" then [("=begin ", "=end ", false, true), ("'", "'", false, false), ("\"", "\"", false, false)] else
  if lang == "Roc" then [("\"\"\"", "\"\"\"", false, true), ("'", "'", false, false), ("\"", "\"", false, false)] else
  if lang == "UMPL" then [("`", "`", false, false)] else
  if lang == "Xtend" then [("'''", "'''", false, false), ("'", "'", false, false), ("\"", "\"", false, false)] else
  []

private structure QuoteMark where
  beginSeq : List Char
  endSeq : List Char
  raw : Bool
  doc : Bool

private structure BlockMark where
  beginSeq : List Char
  endSeq : List Char
  nested : Bool

private structure Lexicon where
  singles : List (List Char)
  blocks : List BlockMark
  quotes : List QuoteMark
  prose : Bool
  fixedColumns : Bool
  spaceMarks : Bool

private def rulesFor (l : String) : Lexicon :=
  { singles := (lineMarks l).map String.toList
    blocks := (blockMarks l).map fun (s, e, n) => ⟨s.toList, e.toList, n⟩
    quotes := (quoteMarks l).map fun (s, e, r, d) => ⟨s.toList, e.toList, r, d⟩
    prose := ["Plain Text", "Djot", "Markdown", "MDX"].contains l
    fixedColumns := l == "FORTRAN Legacy" || l == "FORTRAN Modern"
    spaceMarks := l == "Forth" || l == "Raku" }

private inductive ScanState where
  | normal
  | quoted (q : QuoteMark)
  | block (top : BlockMark) (prev : List BlockMark)

private def white (c : Char) : Bool :=
  c == ' ' || ('\t' ≤ c && c.toNat ≤ 13)

private def trimLine (cs : List Char) : List Char :=
  (((cs.dropWhile white).reverse).dropWhile white).reverse

private def anyMark (xs : List Char) (marks : List (List Char)) : Bool :=
  marks.any fun m => m.isPrefixOf xs

-- skip is the number of characters left in the token just consumed. The tail
-- of the input decreases regardless of which token or transition was chosen.
private def scan (lex : Lexicon) : List Char → ScanState → Nat → Bool → ScanState
  | [], st, _, _ => st
  | _ :: cs, st, n+1, _ => scan lex cs st n false
  | c :: cs, st, 0, esc =>
    let xs := c :: cs
    match st with
    | .normal =>
      match lex.quotes.find? (fun q => q.beginSeq.isPrefixOf xs) with
      | some q =>
        if esc && !q.raw then scan lex cs st 0 false
        else scan lex cs (.quoted q) (q.beginSeq.length - 1) false
      | none =>
        match lex.blocks.find? (fun b => b.beginSeq.isPrefixOf xs) with
        | some b => scan lex cs (.block b []) (b.beginSeq.length - 1) false
        | none =>
          if anyMark xs lex.singles then .normal
          else scan lex cs .normal 0 (c == '\\' && !esc)
    | .quoted q =>
      if (!esc || q.raw) && q.endSeq.isPrefixOf xs then
        scan lex cs .normal (q.endSeq.length - 1) false
      else scan lex cs st 0 (c == '\\' && !esc)
    | .block b prev =>
      if b.endSeq.isPrefixOf xs then
        let next := match prev with
          | [] => ScanState.normal
          | t :: ts => ScanState.block t ts
        scan lex cs next (b.endSeq.length - 1) false
      else
        -- A non-nesting opener still consumes the entire token, so its
        -- final character cannot also be the start of a closer.
        match lex.blocks.find? (fun b' => b'.beginSeq.isPrefixOf xs) with
        | some t =>
          let next := if t.nested then ScanState.block t (b :: prev) else st
          scan lex cs next (t.beginSeq.length - 1) false
        | none => scan lex cs st 0 false

private def isNormal : ScanState → Bool
  | .normal => true
  | _ => false

private def hasClose (cs : List Char) : ScanState → Bool
  | .block b _ => b.endSeq == cs
  | _ => false

private def isCommentState (docStrings : Bool) : ScanState → Bool
  | .block _ _ => true
  | .quoted q => docStrings && q.doc
  | .normal => false

private def containsOpener (lex : Lexicon) : List Char → Bool
  | [] => false
  | c :: cs =>
    let xs := c :: cs
    lex.quotes.any (fun q => q.beginSeq.isPrefixOf xs) ||
      lex.blocks.any (fun b => b.beginSeq.isPrefixOf xs) || containsOpener lex cs

private def moreCode (c : Counts) : Counts := { c with code := c.code + 1 }
private def moreComment (c : Counts) : Counts := { c with comments := c.comments + 1 }
private def moreBlank (c : Counts) : Counts := { c with blanks := c.blanks + 1 }

private def countLine (lex : Lexicon) (docStrings : Bool)
    (acc : ScanState × Counts) (line : String) : ScanState × Counts :=
  let (initial, counts) := acc
  let full := line.toList
  let chars := trimLine full
  if chars.isEmpty then
    let result := match initial with
      | .normal => moreBlank counts
      | _ => if isCommentState docStrings initial then moreComment counts else moreCode counts
    (initial, result)
  else if lex.prose then (.normal, moreComment counts)
  else if lex.blocks.isEmpty && lex.quotes.isEmpty then
    (.normal, if anyMark chars lex.singles then moreComment counts else moreCode counts)
  else
    -- Only an already-active state or a visible opener starts the detailed
    -- scan. Once active, a space belonging to a delimiter is significant.
    let scanChars := if lex.spaceMarks && (!isNormal initial || containsOpener lex chars)
                     then full else chars
    let final := scan lex scanChars initial 0 false
    let headChars := if lex.fixedColumns && isNormal initial &&
                          !lex.quotes.any (fun q => q.beginSeq.any (fun c => chars.contains c))
                     then full else chars
    -- An unfinished literal determines the kind of this line, including
    -- blank interiors. Otherwise a previously open comment owns its closing
    -- line, and an inline opener after code need not make the line a comment.
    let comment := match final with
      | .quoted q => docStrings && q.doc
      | _ => isCommentState docStrings initial || anyMark headChars lex.singles ||
              lex.blocks.any (fun b => b.beginSeq.isPrefixOf chars &&
                (hasClose b.endSeq final || b.endSeq.isSuffixOf chars))
    (final, if comment then moreComment counts else moreCode counts)

-- One count for each LF-terminated physical line and for any unterminated
-- final line; the empty suffix after the final LF is not itself a line.
def countDecoded (lang src : String) (docStrings : Bool) : Counts :=
  if lang == "Jupyter Notebooks" then {} else
  let lines := src.splitOn "\n"
  let physical := if src.isEmpty || src.endsWith "\n" then lines.dropLast else lines
  (physical.foldl (countLine (rulesFor lang) docStrings) (.normal, {})).2

def count (lang content : String) (docStrings : Bool) : Counts :=
  countDecoded lang (if content.startsWith "\uFEFF" then (content.drop 1).toString else content) docStrings

end Tokei.Lex
