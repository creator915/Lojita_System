import Std.Data.HashSet.Basic
namespace Scc.Lexicon

-- Public syntax descriptions use strings; the lexer indexes the byte patterns by their first byte.
structure Grammar where
  lineMarks : List String := []
  blocks : List (String × String × Bool) := []
  docs : List (String × String × Bool) := []
  quotes : List (String × String × Bool) := []
  deriving Inhabited

private def grammar0 : List (List String × Grammar) :=
  [
    (["ABAP", "COBOL", "Spice Netlist"], ⟨["*"], [], [], []⟩),
    (["ABNF", "Clojure", "ClojureScript", "Emacs Dev Env", "Emacs Lisp", "Module-Definition"], ⟨[";"], [], [], []⟩),
    (["ActionScript", "Android Interface Definition Language", "Blueprint", "C", "C Header", "C++", "C++ Header", "Cassius", "Ceylon", "Closure Template", "CodeQL", "ColdFusion CFScript", "CSS", "Cuda", "Dart", "Device Tree", "FIDL", "Flow9", "Fragment Shader File", "Game Maker Language", "GLSL", "Groovy", "Haxe", "IDL", "Java", "JSONC", "JSX", "Julius", "LD Script", "LESS", "Lucius", "Metal", "Monkey C", "MQL Header", "MQL4", "MQL5", "Objective C", "Objective C++", "Odin", "Opalang", "OpenQASM", "Pony", "Processing", "PSL Assertion", "QCL", "QML", "ReasonML", "ReScript", "Sass", "Scala", "Scallop", "Slang", "Slint", "Solidity", "Stylus", "SystemVerilog", "Tact", "TTCN-3", "Unreal Script", "Verilog", "Vertex Shader File", "Windows Resource-Definition Script", "Xtend"], ⟨["//"], [("/*", "*/", false)], [], [("\"", "\"", true)]⟩),
    (["Ada", "Cogent", "Futhark", "VHDL"], ⟨["--"], [], [], []⟩),
    (["Agda", "Cabal", "DAML", "Haskell", "PureScript"], ⟨["--"], [("{-", "-}", false)], [], []⟩),
    (["Alchemist", "Bitbucket Pipeline", "BuildStream", "C Shell", "Cap'n Proto", "CloudFormation (YAML)", "D2", "Gherkin Specification", "gitignore", "ignore", "m4", "Makefile", "Properties File", "R", "RAML", "sed", "Systemd", "Ur/Web Project", "YAML"], ⟨["#"], [], [], []⟩),
    (["Alex", "AsciiDoc", "Avro", "Brainfuck", "CloudFormation (JSON)", "Creole", "CSV", "Document Type Definition", "Extensible Stylesheet Language Transformations", "Game Maker Project", "Godot Scene", "Happy", "HEX", "Intel HEX", "Jenkins Buildfile", "JSON", "JSONL", "Jupyter", "License", "Macromedia eXtensible Markup Language", "Markdown", "Max", "MDX", "Patch", "PKGBUILD", "Plain Text", "ReStructuredText", "Rich Text Format", "Robot Framework", "SPDX", "SRecode Template", "TaskPaper", "Textile", "Twig Template", "Verilog Args File", "W.I.S.E. Jobfile", "wenyan", "XML Schema", "Yarn"], ⟨[], [], [], []⟩),
    (["Algol 68"], ⟨[], [("#", "#", false), ("CO", "CO", false), ("COMMENT", "COMMENT", false)], [], [("\"", "\"", false)]⟩),
    (["Alloy"], ⟨["//", "--"], [("/*", "*/", false)], [], []⟩),
    (["Amber", "EmiT", "Gleam", "MLIR", "Mog", "Moonbit", "Q#"], ⟨["//"], [], [], [("\"", "\"", true)]⟩),
    (["Apex", "Bicep"], ⟨["//"], [("/*", "*/", false)], [], [("'", "'", true)]⟩),
    (["APL"], ⟨["⍝"], [], [], [("'", "'", true)]⟩)
  ]

private def grammar1 : List (List String × Grammar) :=
  [
    (["AppleScript"], ⟨["#", "--"], [("(*", "*)", false)], [], [("\"", "\"", true)]⟩),
    (["ArkTs", "JavaScript", "TypeScript", "TypeScript Typings"], ⟨["//"], [("/*", "*/", false)], [], [("'", "'", true), ("\"", "\"", true), ("`", "`", true)]⟩),
    (["Arturo"], ⟨[";"], [], [], [("'", "'", true), ("\\\"", "\\\"", true)]⟩),
    (["ASP"], ⟨["'"], [], [], []⟩),
    (["ASP.NET"], ⟨[], [("<!--", "-->", false), ("<%--", "-->", false)], [], []⟩),
    (["Assembly"], ⟨[";"], [("/*", "*/", false)], [], [("'", "'", true), ("\\\"", "\\\"", true)]⟩),
    (["Astro", "Vue"], ⟨["//"], [("/*", "*/", false), ("<!--", "-->", false)], [], [("'", "'", true), ("\"", "\"", true)]⟩),
    (["ATS"], ⟨["//"], [("/*", "*/", false), ("(*", "*)", false)], [], [("\"", "\"", true)]⟩),
    (["Autoconf"], ⟨["#", "dnl"], [], [], []⟩),
    (["AutoHotKey"], ⟨[";"], [("/*", "*/", false)], [], []⟩),
    (["AWK", "Bazel", "Bitbake", "GN", "Janet", "jq"], ⟨["#"], [], [], [("\"", "\"", true)]⟩),
    (["bait"], ⟨["//"], [("/*", "*/", true)], [], [("'", "'", true), ("\"", "\"", true), ("`", "`", true)]⟩)
  ]

private def grammar2 : List (List String × Grammar) :=
  [
    (["BASH", "Crystal", "Dockerfile", "Expect", "Fish", "Gemfile", "Korn Shell", "Luna", "Shell", "TCL", "Zsh"], ⟨["#"], [], [], [("'", "'", true), ("\\\"", "\\\"", true)]⟩),
    (["Basic", "Softbridge Basic", "Visual Basic", "Visual Basic for Applications"], ⟨["'"], [], [], [("\\\"", "\\\"", true)]⟩),
    (["Batch"], ⟨["::", "REM"], [], [], []⟩),
    (["Bean", "Fennel", "LLVM IR", "MUMPS", "Racket"], ⟨[";"], [], [], [("\"", "\"", true)]⟩),
    (["Blade template"], ⟨[], [("<!--", "-->", false), ("{{--", "--}}", false)], [], []⟩),
    (["Boo"], ⟨["//"], [("/*", "*/", false)], [], [("'", "'", true), ("\"", "\"", true), ("\"\"\"", "\"\"\"", true)]⟩),
    (["Bosque", "Gradle", "Gremlin"], ⟨["//"], [], [], [("'", "'", true), ("\"", "\"", true)]⟩),
    (["Bru", "Gwion", "SPL", "TOON"], ⟨[], [], [], [("\"", "\"", true)]⟩),
    (["C#"], ⟨["//"], [("/*", "*/", false)], [], [("\"", "\"", true), ("@\"", "\"", false), ("$@\"", "\"", false)]⟩),
    (["C3", "Go", "Templ"], ⟨["//"], [("/*", "*/", false)], [], [("\"", "\"", true), ("`", "`", false)]⟩),
    (["Cairo"], ⟨["//"], [], [], [("'", "'", true)]⟩),
    (["Cangjie"], ⟨["//"], [("/*", "*/", false)], [], [("'", "'", true), ("\"", "\"", true), ("'''", "'''", true), ("\"\"\"", "\"\"\"", true)]⟩)
  ]

private def grammar3 : List (List String × Grammar) :=
  [
    (["Chapel", "Clipper", "Cypher", "JavaServer Pages"], ⟨["//"], [("/*", "*/", false)], [], [("'", "'", true), ("\"", "\"", true)]⟩),
    (["Circom", "Protocol Buffers", "TL", "WebGPU Enhanced Shading Language", "WebGPU Shading Language", "ZoKrates"], ⟨["//"], [("/*", "*/", false)], [], []⟩),
    (["CMake"], ⟨["#"], [("#[[", "]]", false)], [], [("\"", "\"", true)]⟩),
    (["CoffeeScript"], ⟨["#"], [("###", "###", false)], [], [("'", "'", true), ("\\\"", "\\\"", true)]⟩),
    (["ColdFusion"], ⟨[], [("<!---", "--->", false)], [], [("'", "'", true), ("\\\"", "\\\"", true)]⟩),
    (["Coq", "F*", "OCaml", "Standard ML (SML)", "Ur/Web", "Wolfram"], ⟨[], [("(*", "*)", false)], [], [("\"", "\"", true)]⟩),
    (["Cython", "Scons", "TOML"], ⟨["#"], [], [], [("'", "'", true), ("\\\"", "\\\"", true), ("'''", "'''", true)]⟩),
    (["D"], ⟨["//"], [("/*", "*/", true), ("/+", "+/", true)], [], [("'", "'", true), ("\"", "\"", true)]⟩),
    (["Dhall", "Elm"], ⟨["--"], [("{-", "-}", false)], [], [("\"", "\"", true)]⟩),
    (["DM"], ⟨["//"], [("/*", "*/", true)], [], [("'", "'", true), ("\"", "\"", true)]⟩),
    (["Docker ignore"], ⟨["#", "//"], [], [], []⟩),
    (["DOT", "OpenTofu", "Terraform", "Varnish Configuration"], ⟨["#", "//"], [("/*", "*/", false)], [], []⟩)
  ]

private def grammar4 : List (List String × Grammar) :=
  [
    (["Elixir"], ⟨["#"], [], [], [("'", "'", true), ("\"", "\"", true), ("'''", "'''", true), ("\"\"\"", "\"\"\"", true)]⟩),
    (["Elixir Template"], ⟨["#"], [("<!--", "-->", false)], [], [("'", "'", true), ("\"", "\"", true), ("'''", "'''", true), ("\"\"\"", "\"\"\"", true)]⟩),
    (["Erlang", "LaTeX", "TeX"], ⟨["%"], [], [], []⟩),
    (["F#"], ⟨["//"], [("(*", "*)", false)], [], []⟩),
    (["Factor"], ⟨["!"], [("/*", "*/", false)], [], [("\"", "\"", true)]⟩),
    (["Forth"], ⟨["\\\\"], [("( ", ")", false)], [], []⟩),
    (["FORTRAN Legacy"], ⟨["!", "*", "C", "c"], [], [], [("'", "'", true), ("\\\"", "\\\"", true)]⟩),
    (["Fortran Modern"], ⟨["!"], [], [], [("\\\"", "\\\"", true)]⟩),
    (["Freemarker Template"], ⟨[], [("<#--", "-->", false)], [], []⟩),
    (["FSL", "JSON5", "Teal", "Xcode Config"], ⟨["//"], [], [], []⟩),
    (["FXML", "Hamlet", "HTML", "MSBuild", "nuspec", "Polly", "POML", "Report Definition Language", "Ruby HTML", "SVG", "Web Services Description Language", "XAML", "XHTML", "XML"], ⟨[], [("<!--", "-->", false)], [], [("\"", "\"", true)]⟩),
    (["GDScript"], ⟨["#"], [], [], [("'", "'", true), ("\"", "\"", true), ("\"\"\"", "\"\"\"", true)]⟩)
  ]

private def grammar5 : List (List String × Grammar) :=
  [
    (["Go Template"], ⟨[], [("{{/*", "*/}}", false)], [], []⟩),
    (["Go+"], ⟨["#", "//"], [("/*", "*/", false)], [], [("\"", "\"", true), ("`", "`", false)]⟩),
    (["GraphQL"], ⟨["#"], [], [("\"\"\"", "\"\"\"", true)], [("\"", "\"", true)]⟩),
    (["HAML"], ⟨["-#"], [], [], []⟩),
    (["Handlebars"], ⟨[], [("{{!", "}}", false), ("<!--", "-->", false)], [], [("'", "'", true), ("\\\"", "\\\"", true)]⟩),
    (["Hare", "Up", "V"], ⟨["//"], [], [], [("\"", "\"", true), ("`", "`", true)]⟩),
    (["HCL", "Nix", "Sieve"], ⟨["#"], [("/*", "*/", false)], [], [("\"", "\"", true)]⟩),
    (["HEEx"], ⟨[], [("<%!--", "--%>", false)], [], [("\"", "\"", true)]⟩),
    (["hoon"], ⟨["::"], [], [], [("'", "'", true), ("\"", "\"", true)]⟩),
    (["Idris"], ⟨["--"], [("{-", "-}", true)], [], [("\\\"", "\\\"", true)]⟩),
    (["INI"], ⟨["#", ";"], [], [], []⟩),
    (["Isabelle"], ⟨["--"], [("(*", "*)", false)], [], []⟩)
  ]

private def grammar6 : List (List String × Grammar) :=
  [
    (["Jade"], ⟨["//-"], [], [], []⟩),
    (["JAI", "Kotlin", "LALRPOP", "Redscript", "Rust", "Swift", "Wren"], ⟨["//"], [("/*", "*/", true)], [], [("\"", "\"", true)]⟩),
    (["JCL"], ⟨["//*"], [], [], [("'", "'", true)]⟩),
    (["Jinja"], ⟨[], [("{#", "#}", false)], [], []⟩),
    (["Jsonnet", "Thrift"], ⟨["#", "//"], [("/*", "*/", false)], [], [("'", "'", true), ("\"", "\"", true)]⟩),
    (["Julia"], ⟨["#"], [("#=", "=#", true)], [], [("\\\"", "\\\"", true)]⟩),
    (["Just", "Nim"], ⟨["#"], [], [], [("\\\"", "\\\"", true)]⟩),
    (["K"], ⟨["/"], [], [], [("\"", "\"", true)]⟩),
    (["Koto", "Nushell", "Treetop"], ⟨["#"], [], [], [("'", "'", true), ("\"", "\"", true)]⟩),
    (["Lean"], ⟨["--"], [("/-", "-/", true)], [], []⟩),
    (["LEX"], ⟨[], [("/*", "*/", false)], [], []⟩),
    (["Lisp", "Scheme"], ⟨[";"], [("#|", "|#", true)], [], []⟩)
  ]

private def grammar7 : List (List String × Grammar) :=
  [
    (["LiveScript"], ⟨["#"], [("/*", "*/", false)], [], [("'", "'", true), ("\"", "\"", true)]⟩),
    (["LOLCODE"], ⟨["BTW"], [("OBTW", "TLDR", false)], [], [("\"", "\"", true)]⟩),
    (["Lua"], ⟨["--"], [("--[[", "]]", false), ("--[=[", "]=]", false), ("--[==[", "]==]", false), ("--[===[", "]===]", false), ("--[====[", "]====]", false), ("--[=====[", "]=====]", false)], [], [("'", "'", true), ("\"", "\"", true)]⟩),
    (["Luau"], ⟨["--"], [("--[[", "]]", false), ("--[=[", "]=]", false), ("--[==[", "]==]", false), ("--[===[", "]===]", false), ("--[====[", "]====]", false), ("--[=====[", "]=====]", false)], [], [("'", "'", true), ("\"", "\"", true), ("`", "`", true)]⟩),
    (["Madlang"], ⟨["#"], [("{#", "#}", false)], [], []⟩),
    (["Mako"], ⟨["##"], [("<%doc>", "</%doc>", false)], [], []⟩),
    (["MATLAB"], ⟨["%"], [("%{", "}%", false)], [], [("'", "'", true)]⟩),
    (["Meson"], ⟨["#"], [], [], [("'", "'", true), ("'''", "'''", true)]⟩),
    (["Modula3", "Seed7"], ⟨["#"], [("(*", "*)", false)], [], [("\"", "\"", true)]⟩),
    (["Mojo"], ⟨["#"], [], [("'''", "'''", true), ("\"\"\"", "\"\"\"", true), ("r\"\"\"", "\"\"\"", true), ("r'''", "'''", true)], [("'", "'", true), ("\"", "\"", true), ("r\"", "\"", false)]⟩),
    (["Mustache"], ⟨[], [("{{!", "}}", false)], [], [("'", "'", true), ("\\\"", "\\\"", true)]⟩),
    (["Nature"], ⟨["//"], [("/*", "*/", false)], [], [("'", "'", true), ("\"", "\"", true), ("`", "`", false)]⟩)
  ]

private def grammar8 : List (List String × Grammar) :=
  [
    (["Nial"], ⟨["%"], [], [], [("'", "'", true)]⟩),
    (["Org"], ⟨["# "], [], [], []⟩),
    (["Oz", "Picat", "Prolog"], ⟨["%"], [("/*", "*/", false)], [], [("\"", "\"", true)]⟩),
    (["Pascal"], ⟨["//"], [("{", "}", false), ("(*", "*)", false)], [], [("'", "'", true)]⟩),
    (["Perl"], ⟨["#"], [("=pod", "=cut", false)], [], [("'", "'", true), ("\"", "\"", true)]⟩),
    (["Phoenix LiveView"], ⟨["#"], [("<!--", "-->", false)], [], [("'", "'", true), ("\\\"", "\\\"", true), ("'''", "'''", true)]⟩),
    (["PHP"], ⟨["#", "//"], [("/*", "*/", false)], [], [("'", "'", true), ("\\\"", "\\\"", true)]⟩),
    (["Pkl", "TypeSpec", "Vala"], ⟨["//"], [("/*", "*/", false)], [], [("\"", "\"", true), ("\"\"\"", "\"\"\"", true)]⟩),
    (["PL/SQL", "SQL"], ⟨["--"], [("/*", "*/", false)], [], [("'", "'", true)]⟩),
    (["PostScript"], ⟨["%"], [], [], [("(", ")", true), ("<", ">", true)]⟩),
    (["Powershell"], ⟨["#"], [("<#", "#>", false)], [], [("\"", "\"", true)]⟩),
    (["PRQL", "Snakemake"], ⟨["#"], [], [("'''", "'''", true), ("\"\"\"", "\"\"\"", true), ("r\"\"\"", "\"\"\"", true), ("r'''", "'''", true)], [("'", "'", true), ("\"", "\"", true)]⟩)
  ]

private def grammar9 : List (List String × Grammar) :=
  [
    (["Puppet", "Rakefile", "Raku", "Ruby"], ⟨["#"], [("=begin", "=end", false)], [], [("'", "'", true), ("\\\"", "\\\"", true)]⟩),
    (["Python"], ⟨["#"], [], [("'''", "'''", true), ("\"\"\"", "\"\"\"", true), ("r\"\"\"", "\"\"\"", true), ("r'''", "'''", true), ("f\"\"\"", "\"\"\"", true), ("f'''", "'''", true)], [("'", "'", true), ("\"", "\"", true), ("r'", "'", false), ("r\"", "\"", false)]⟩),
    (["Razor"], ⟨[], [("@*", "*@", false), ("<!--", "-->", false)], [], []⟩),
    (["Rebol"], ⟨[";"], [("{", "}", false)], [], [("\"", "\"", true)]⟩),
    (["SAS"], ⟨["*"], [("/*", "*/", false)], [], [("'", "'", true), ("\"", "\"", true)]⟩),
    (["SKILL"], ⟨[";"], [("/*", "*/", false)], [], [("\"", "\"", true)]⟩),
    (["Smalltalk"], ⟨[], [("\"", "\"", false)], [], [("'", "'", true)]⟩),
    (["Smarty Template"], ⟨[], [("{*", "*}", false)], [], []⟩),
    (["SNOBOL"], ⟨["*"], [], [], [("'", "'", true), ("\"", "\"", true)]⟩),
    (["Specman e"], ⟨["//", "--"], [], [], []⟩),
    (["Stan"], ⟨["#", "//"], [("/*", "*/", false)], [], [("\"", "\"", true)]⟩),
    (["Stata"], ⟨["*", "//"], [("/*", "*/", false)], [], [("\"", "\"", true)]⟩)
  ]

private def grammar10 : List (List String × Grammar) :=
  [
    (["Svelte"], ⟨["//"], [("/*", "*/", false), ("<!--", "-->", false)], [], [("\"", "\"", true)]⟩),
    (["Swig"], ⟨[], [("/*", "*/", false)], [], [("\"", "\"", true)]⟩),
    (["TemplateToolkit"], ⟨[], [("[%#", "%]", false)], [], []⟩),
    (["Tera"], ⟨[], [("{#", "#}", false), ("<!--", "-->", false)], [], []⟩),
    (["Typst"], ⟨["//"], [("/*", "*/", true)], [], [("\\\"", "\\\"", true)]⟩),
    (["Vim Script"], ⟨["#", "\""], [], [], [("'", "'", true), ("\\\"", "\\\"", true)]⟩),
    (["XMake"], ⟨["--"], [("--[[", "]]", false), ("--[=[", "]=]", false), ("--[==[", "]==]", false), ("--[===[", "]===]", false), ("--[====[", "]====]", false), ("--[=====[", "]=====]", false)], [], [("\"", "\"", true)]⟩),
    (["Zig"], ⟨["//"], [], [], [("\\\"", "\\\"", true)]⟩)
  ]

def grammar (language : String) : Grammar :=
  ([ grammar0, grammar1, grammar2, grammar3, grammar4, grammar5, grammar6, grammar7, grammar8, grammar9, grammar10 ] : List (List (List String × Grammar))).findSome? (fun chunk =>
    (chunk.find? (fun g => g.1.contains language)).map Prod.snd) |>.getD default

private def decisions0 : List (List String × List String) :=
  [
    (["ABAP", "ActionScript", "Ada", "Agda", "Android Interface Definition Language", "ASP", "ASP.NET", "Assembly", "Astro", "Autoconf", "AutoHotKey", "BASH", "Batch", "Bazel", "Bitbake", "C Shell", "Cabal", "Cassius", "Ceylon", "ClojureScript", "COBOL", "CoffeeScript", "Cogent", "ColdFusion", "ColdFusion CFScript", "Coq", "Crystal", "CSS", "D", "Dart", "Device Tree", "Dockerfile", "Elm", "Emacs Dev Env", "Emacs Lisp", "Erlang", "Expect", "F*", "FIDL", "Fish", "Forth", "FORTRAN Legacy", "Fortran Modern", "Fragment Shader File", "GDScript", "GLSL", "Groovy", "Hamlet", "Handlebars", "Haxe", "IDL", "Idris", "Isabelle", "JAI", "JavaServer Pages", "JSX", "Julius", "Just", "Korn Shell", "LD Script", "Lean", "Lisp", "Lucius", "Madlang", "Makefile", "Modula3", "Module-Definition", "Monkey C", "MQL Header", "MQL4", "MQL5", "MUMPS", "Mustache", "Nim", "Nix", "Objective C", "Objective C++", "OCaml", "Opalang", "Org", "Oz", "PHP", "Polly", "Processing", "Prolog", "Protocol Buffers", "PSL Assertion", "Puppet", "PureScript", "QCL", "QML", "R", "Rakefile", "Razor", "ReasonML", "Ruby", "Ruby HTML", "Sass", "Scheme", "Scons", "Shell", "SKILL", "Slang", "Solidity", "Specman e", "Spice Netlist", "SQL", "SRecode Template", "Standard ML (SML)", "Svelte", "SVG", "TCL", "TeX", "TOML", "Treetop", "Unreal Script", "Ur/Web", "Ur/Web Project", "V", "Verilog", "Vertex Shader File", "VHDL", "Vim Script", "Vue", "Wolfram", "Wren", "XAML", "Xtend", "Zsh"], ["if ", "if(", "else ", "for ", "for(", "while ", "switch ", "&& ", "|| ", "== ", "!= "]),
    (["F#"], ["if ", "if(", "else ", "for ", "for(", "while ", "match ", "&& ", "|| ", "== ", "!= "]),
    (["Scala"], ["if ", "if(", "else ", "for ", "for(", "while ", "switch ", "&& ", "|| ", "== ", "!= ", "< ", "> ", "<= ", ">= "]),
    (["Smarty Template"], ["if ", "if(", "else ", "for ", "for(", "while ", "switch ", "&& ", "|| ", "== ", "!= ", "include "]),
    (["ABNF", "Alex", "AsciiDoc", "Avro", "Bean", "Bitbucket Pipeline", "Blueprint", "Bru", "BuildStream", "Cap'n Proto", "Clojure", "CloudFormation (JSON)", "CloudFormation (YAML)", "Creole", "CSV", "Cypher", "D2", "Dhall", "Docker ignore", "Document Type Definition", "DOT", "Extensible Stylesheet Language Transformations", "Fennel", "FXML", "Game Maker Project", "Gemfile", "gitignore", "Go Template", "Godot Scene", "Gradle", "GraphQL", "Gremlin", "HAML", "Happy", "HEX", "HTML", "ignore", "INI", "Intel HEX", "Janet", "JCL", "Jenkins Buildfile", "Jinja", "JSON", "JSON5", "JSONC", "JSONL", "Jupyter", "LaTeX", "LESS", "LEX", "License", "LOLCODE", "Luna", "m4", "Macromedia eXtensible Markup Language", "Mako", "Markdown", "Max", "MDX", "MSBuild", "nuspec", "Patch", "PKGBUILD", "Plain Text", "POML", "Properties File", "Racket", "RAML", "Report Definition Language", "ReStructuredText", "Rich Text Format", "Robot Framework", "SPDX", "Stan", "Swig", "Systemd", "TaskPaper", "TemplateToolkit", "Tera", "Textile", "Thrift", "TL", "TOON", "Twig Template", "TypeSpec", "Typst", "Varnish Configuration", "Verilog Args File", "W.I.S.E. Jobfile", "Web Services Description Language", "wenyan", "Windows Resource-Definition Script", "Xcode Config", "XHTML", "XML", "XML Schema", "YAML", "Yarn"], []),
    (["Brainfuck"], ["<", ">", "->"]),
    (["FSL"], ["->", "<-"]),
    (["SNOBOL"], [":("]),
    (["Alchemist"], ["->", "!"]),
    (["Algol 68"], ["IF ", "ELSE ", "FOR ", "WHILE ", "CASE ", "AND ", "OR ", "~= "]),
    (["Alloy"], ["else ", "for ", "&& ", "|| ", "== ", "!= ", "<= ", ">= "]),
    (["Nushell"], ["if ", "for ", "&& ", "|| ", "== ", "!= "])
  ]

private def decisions1 : List (List String × List String) :=
  [
    (["Amber"], ["if ", "else ", "else:", "for ", "while ", "loop ", "and ", "or ", "then ", "== ", "!= "]),
    (["Apex", "Java"], ["if ", "if(", "else ", "else{", "for ", "for(", "while ", "while(", "switch ", "switch(", "catch ", "catch(", "try ", "try{", "finally ", "finally{", "&& ", "|| ", "== ", "!= "]),
    (["Kotlin"], ["if ", "if(", "else ", "else{", "for ", "for(", "while ", "while(", "catch ", "catch(", "try ", "try{", "finally ", "finally{", "when ", "when(", "&& ", "|| ", "== ", "!= "]),
    (["APL"], ["=", ":", "~"]),
    (["AppleScript"], ["if ", "else ", "while ", "try ", "and ", "or ", "repeat "]),
    (["Nial"], ["if ", "for ", "while ", "case ", "and ", "or ", "repeat ", "= ", "~= "]),
    (["ArkTs", "TypeScript", "TypeScript Typings"], ["if ", "if(", "else ", "for ", "for(", "while ", "switch ", "case ", "case(", "&& ", "|| ", "?? ", "??= ", "?.", "=== ", "== ", "!= ", "!== "]),
    (["Arturo"], ["if ", "while ", "select ", "loop ", "<> ", "= ", "function ", "map "]),
    (["ATS"], ["if ", "if(", "and ", "let "]),
    (["AWK", "Metal"], ["if ", "if(", "else ", "for ", "for(", "while ", "while(", "switch ", "switch(", "&& ", "|| ", "== ", "!= "]),
    (["OpenQASM"], ["if ", "if(", "else ", "else(", "for ", "while ", "while(", "switch ", "switch(", "&& ", "|| ", "== ", "!= "]),
    (["bait"], ["if ", "else ", "for ", "== ", "!= "])
  ]

private def decisions2 : List (List String × List String) :=
  [
    (["Basic", "Softbridge Basic", "Visual Basic", "Visual Basic for Applications"], ["if ", "if(", "else ", "elseif ", "for ", "for(", "while ", "switch ", "&& ", "|| ", "== ", "!= "]),
    (["Bicep"], ["if(", "func "]),
    (["Blade template"], ["&& ", "|| ", "== ", "!= ", "@if ", "@if(", "@elseif ", "@elseif(", "@else ", "@for ", "@for(", "@each ", "@while ", "@while("]),
    (["Scallop"], ["&& ", "|| ", "== ", "!= ", "< ", "> ", "<= ", ">= "]),
    (["Boo"], ["if ", "else ", "elif ", "for ", "while ", "unless ", "&& ", "|| ", "== ", "!= "]),
    (["Bosque"], ["if ", "if(", "switch ", "case ", "match ", "&& ", "|| ", "=== ", "== ", "!= ", "!== ", "| ", "& "]),
    (["C", "Cuda"], ["if ", "if(", "else ", "else{", "for ", "for(", "while ", "while(", "switch ", "switch(", "&& ", "|| ", "== ", "!= "]),
    (["Vala"], ["if ", "if(", "else ", "for ", "for(", "foreach ", "foreach(", "while ", "while(", "switch ", "switch(", "&& ", "|| ", "== ", "!= "]),
    (["C Header"], ["if ", "if(", "else ", "else{", "for ", "for(", "while ", "while(", "switch ", "switch(", "case ", "&& ", "|| ", "== ", "!= "]),
    (["C3"], ["if ", "if(", "else ", "for ", "for(", "foreach ", "foreach(", "while ", "while(", "switch ", "switch(", "case ", "&& ", "|| ", "== ", "!= ", "defer "]),
    (["C#"], ["if ", "if(", "else ", "for ", "for(", "foreach ", "foreach(", "while ", "switch ", "&& ", "|| ", "== ", "!= "]),
    (["C++", "C++ Header"], ["if ", "if(", "else ", "else{", "for ", "for(", "while ", "while(", "switch ", "switch(", "catch ", "catch(", "try ", "try{", "&& ", "|| ", "== ", "!= "])
  ]

private def decisions3 : List (List String × List String) :=
  [
    (["Cairo"], ["if ", "if(", "else ", "match ", "match(", "loop ", "&& ", "|| ", "== ", "!= "]),
    (["Cangjie"], ["if ", "if(", "else ", "for ", "for(", "while ", "&& ", "|| ", "== ", "!= "]),
    (["Chapel"], ["if ", "else ", "for ", "while ", "switch ", "do ", "&& ", "|| ", "== ", "!= "]),
    (["Circom"], ["if ", "if(", "else ", "else(", "for ", "for(", "while ", "while(", "switch ", "&& ", "|| ", "== ", "!= "]),
    (["Clipper"], ["if ", "if(", "else ", "else(", "elseif ", "for ", "for(", "while ", "switch ", "case ", "catch ", "try ", "finally ", "&& ", "|| ", "== ", "!= ", "otherwise "]),
    (["Closure Template"], ["if ", "if(", "else ", "for ", "for(", "while ", "switch ", "&& ", "|| ", "== ", "!= ", "?: ", "<= ", ">= "]),
    (["CMake"], ["if ", "if(", "else ", "else(", "elseif ", "elseif(", "foreach ", "foreach(", "while ", "while(", "AND ", "OR "]),
    (["CodeQL"], ["if ", "else ", "and ", "or ", "in ", "not "]),
    (["Cython", "sed"], ["if ", "if(", "else ", "for ", "for(", "while ", "switch ", "and ", "or ", "in ", "not "]),
    (["DAML"], ["if ", "else ", "case ", "then ", "&& ", "|| ", "== ", "/= "]),
    (["Haskell"], ["if ", "else ", "case ", "then ", "&& ", "|| ", "== ", "/= ", "otherwise "]),
    (["DM"], ["if ", "if(", "else ", "for ", "for(", "while ", "while(", "switch ", "switch(", "in ", "&&", "||", "==", "!=", "<>"])
  ]

private def decisions4 : List (List String × List String) :=
  [
    (["Elixir", "Elixir Template", "HEEx", "Phoenix LiveView"], ["if ", "else ", "for ", "case ", "catch ", "try ", "and ", "or ", "with ", "rescue ", "&& ", "|| ", "== ", "!= ", "not ", "cond "]),
    (["EmiT"], ["if ", "if(", "&& ", "|| ", "== ", "!= "]),
    (["Factor"], ["if", "while", "case", "when", "loop", "until", "and", "or", "unless", "&&", "||", "?", "=", "xor", "cond"]),
    (["Flow9"], ["if ", "if(", "else ", "else{", "switch ", "switch(", "&& ", "|| ", "== ", "!= "]),
    (["Freemarker Template"], ["== ", "!= "]),
    (["Futhark"], ["if ", "else ", "for ", "while ", "loop ", "then ", "&& ", "|| ", "!= ", "<= ", ">= "]),
    (["Game Maker Language"], ["if ", "if(", "else ", "for ", "for(", "while ", "switch ", "and ", "or ", "repeat ", "repeat(", "&& ", "|| ", "== ", "!= "]),
    (["Gherkin Specification"], ["when", "and", "then", "given"]),
    (["Gleam"], ["if ", "case ", "-> "]),
    (["GN"], ["if(", "else(", "&& ", "|| ", "== ", "!= "]),
    (["Go"], ["if ", "if(", "else ", "else{", "for ", "for(", "for{", "switch ", "switch(", "switch{", "select ", "select{", "&& ", "|| ", "== ", "!= "]),
    (["Go+"], ["if ", "if(", "else ", "for ", "for(", "switch ", "select ", "&& ", "|| ", "?:", "== ", "!= ", "?:"])
  ]

private def decisions5 : List (List String × List String) :=
  [
    (["Gwion"], ["if(", "while(", "repeat("]),
    (["Hare"], ["if ", "else ", "for ", "switch ", "match ", "&& ", "|| ", "== ", "!= "]),
    (["HCL"], ["for ", "&& ", "|| ", "== ", "!= ", "< ", "> "]),
    (["hoon"], ["?.(", "!=(", "?:(", "|(", "=(", "&("]),
    (["Jade"], ["if ", "unless "]),
    (["JavaScript"], ["if ", "if(", "else ", "for ", "for(", "while ", "switch ", "&& ", "|| ", "?? ", "??= ", "?.", "== ", "!= "]),
    (["jq"], ["if ", "else ", "elif ", "try ", "and ", "or ", "== ", "!= ", "< ", "> ", "<= ", ">= ", "not ", "break "]),
    (["Jsonnet"], ["if", "else", "for", "&&", "||", "==", "!="]),
    (["Julia"], ["if ", "if(", "else ", "elseif ", "elseif(", "for ", "for(", "while ", "catch ", "try ", "finally ", "&& ", "|| "]),
    (["K"], ["|", "=", "\\", "&", "!"]),
    (["Koto"], ["if ", "else ", "for ", "while ", "switch ", "match ", "loop ", "until ", "and ", "or ", "then", "&& ", "|| ", "== ", "!= ", "not ", "break ", "continue "]),
    (["LALRPOP"], ["if ", "if(", "else ", "for ", "for(", "while ", "switch ", "match ", "&& ", "|| ", "== ", "!= "])
  ]

private def decisions6 : List (List String × List String) :=
  [
    (["LiveScript"], ["if ", "if(", "else ", "for ", "for(", "while ", "switch ", "case ", "when ", "and ", "or ", "&& ", "|| ", "== ", "!= ", "!== ", "xor "]),
    (["LLVM IR"], ["switch ", "and ", "or ", "xor "]),
    (["Lua", "Luau", "XMake"], ["if ", "if(", "else ", "else(", "elseif ", "elseif(", "for ", "for(", "while ", "while(", "until ", "until(", "and ", "or ", "== ", "~= "]),
    (["MATLAB"], ["if ", "elseif ", "for ", "while ", "case ", "try", "otherwise "]),
    (["Meson"], ["if ", "else ", "elif ", "foreach ", "and ", "or ", "unless "]),
    (["MLIR"], ["else ", "else{"]),
    (["Mog"], ["if ", "if(", "else ", "for ", "while ", "while(", "catch ", "catch(", "try ", "match ", "and ", "or ", "&& ", "|| ", "== ", "!= "]),
    (["Mojo"], ["if ", "if(", "else ", "else:", "elif ", "elif(", "for ", "for(", "while ", "while(", "try ", "try:", "finally ", "finally:", "except ", "except:", "and ", "and(", "or ", "or(", "with ", "== ", "!= "]),
    (["Moonbit"], ["if ", "else ", "for ", "while ", "switch ", "match ", "loop ", "guard ", "&& ", "|| ", "== ", "!= "]),
    (["Nature"], ["if ", "if(", "else ", "else{", "for ", "for(", "catch ", "catch(", "match ", "match(", "match{", "select ", "select{", "&& ", "|| ", "== ", "!= "]),
    (["Odin"], ["if ", "if(", "else ", "for ", "for(", "switch ", "when ", "&& ", "|| ", "== ", "!= ", "defer "]),
    (["OpenTofu", "Terraform"], ["if", "for", "&& ", "|| ", "? ", "== ", "!= ", "< ", "> ", "<= ", ">= ", ": "])
  ]

private def decisions7 : List (List String × List String) :=
  [
    (["Pascal"], ["if ", "if(", "else ", "for ", "for(", "while ", "switch ", "&& ", "|| ", "== ", "!= ", "IF ", "ELSE ", "AND ", "OR "]),
    (["Perl"], ["if ", "if(", "else ", "elsif ", "elsif(", "for ", "for(", "foreach ", "foreach(", "while ", "while(", "catch ", "catch(", "when ", "when(", "until ", "until(", "and ", "or ", "unless ", "unless(", "&& ", "|| ", "== ", "!= ", "given ", "given("]),
    (["Picat"], ["if ", "if(", "else ", "foreach ", "foreach(", "while ", "while(", "switch ", "do ", "&& ", "|| ", "== ", "!= "]),
    (["Pkl"], ["if ", "for ", "when ", "?? ", "?.", "function "]),
    (["PL/SQL"], ["if ", "if(", "else ", "else(", "elseif ", "elseif(", "loop ", "and ", "and(", "or ", "or(", "<> ", "<>(", "= ", "=(", "not ", "not("]),
    (["Pony"], ["if ", "else ", "elseif ", "for ", "while ", "match ", "repeat", "&& ", "|| ", "== ", "!= ", "| "]),
    (["PostScript"], ["if", "for", "loop", "and", "or", "repeat", "not", "next"]),
    (["Powershell"], ["if ", "else ", "elseif ", "for ", "for(", "foreach ", "foreach(", "while ", "while(", "switch", "until ", "until("]),
    (["PRQL"], ["case ", "&& ", "|| ", "== ", "!= ", "~= "]),
    (["Python"], ["if ", "if(", "else ", "else:", "elif ", "elif(", "for ", "for(", "while ", "while(", "try ", "try:", "finally ", "finally:", "except ", "except:", "match ", "match(", "and ", "and(", "or ", "or(", "with "]),
    (["Q#"], ["if ", "if(", "else ", "else{", "elif ", "elif{", "for ", "for(", "until(", "repeat ", "repeat{", "== ", "!= ", "&&& ", "||| "]),
    (["Raku"], ["if ", "else ", "elsif ", "for ", "while ", "when ", "until ", "and ", "or ", "unless ", "default ", "with ", "repeat ", "=== ", "== ", "!= ", "!== ", "CATCH ", "< ", "> ", "<= ", ">= ", "given ", "next ", "last ", "redo "])
  ]

private def decisions8 : List (List String × List String) :=
  [
    (["Rebol"], ["if ", "if(", "for ", "for(", "foreach ", "while ", "while(", "switch ", "switch(", "case ", "case(", "loop ", "until ", "until(", "and ", "or ", "repeat ", "<> ", "= ", "either ", "either(", "forever "]),
    (["Redscript"], ["else ", "for ", "while ", "switch ", "-> ", "@if(", "func "]),
    (["ReScript"], ["if ", "if(", "else ", "for ", "for(", "while ", "switch ", "&& ", "|| ", "=== ", "== ", "!= "]),
    (["Rust"], ["if ", "if(", "else ", "else{", "for ", "for(", "while ", "while(", "match ", "match(", "loop ", "loop{", "&& ", "|| ", "== ", "!= "]),
    (["SAS"], ["if", "else", "case", "do", "and", "or", "~=", "next"]),
    (["Seed7"], ["if ", "else", "elsif ", "for ", "while ", "case ", "catch ", "until ", "and ", "or ", "<> ", "= "]),
    (["Sieve"], ["if", "elsif", "anyof", "allof"]),
    (["Slint"], ["if ", "if(", "else ", "for ", "&& ", "|| ", "== ", "!= "]),
    (["Smalltalk"], ["switch "]),
    (["Snakemake"], ["if ", "if(", "else ", "else:", "elif ", "elif(", "for ", "for(", "while ", "while(", "try ", "try:", "finally ", "finally:", "except ", "except(", "match ", "match(", "and ", "and(", "or ", "or(", "with "]),
    (["SPL"], ["if", "foreach", "while", "catch", "and", "or", "<{", "not", "map", "include", "call"]),
    (["Stata"], ["if", "else", "foreach", "while", "switch", "==", "!=", "|", "&"])
  ]

private def decisions9 : List (List String × List String) :=
  [
    (["Stylus"], ["if ", "else ", "for ", "unless ", "&& ", "|| ", "== ", "!= "]),
    (["Swift"], ["if ", "if(", "else ", "for ", "for(", "while ", "switch ", "catch ", "guard ", "&& ", "|| ", "?", "== ", "!= "]),
    (["SystemVerilog"], ["if ", "if(", "else ", "for ", "for(", "foreach ", "foreach(", "while ", "switch ", "case ", "case(", "with", "== ", "!= ", "!== ", "| ", "& "]),
    (["Tact"], ["if ", "if(", "else ", "foreach ", "foreach(", "while ", "while(", "catch ", "catch(", "try ", "do ", "until ", "until(", "repeat ", "repeat(", "&& ", "|| ", "== ", "!= "]),
    (["Teal"], ["loop:", "&&", "||", "==", "<=", ">="]),
    (["Templ"], ["if ", "for ", "switch ", "case ", "default:", "&& ", "|| ", "== ", "!= "]),
    (["TTCN-3"], ["if ", "if(", "else ", "for ", "for(", "while ", "case ", "select ", "do ", "&& ", "|| ", "== ", "!= ", "break ", "goto "]),
    (["Up"], ["if ", "else ", "for ", "while ", "switch ", "try ", "&& ", "|| ", "== ", "!= ", "func "]),
    (["WebGPU Enhanced Shading Language"], ["if ", "if(", "else ", "for(", "while ", "while(", "switch ", "&& ", "|| ", "== ", "!= ", "@if("]),
    (["WebGPU Shading Language"], ["if ", "if(", "else ", "for(", "while ", "while(", "switch ", "&& ", "|| ", "== ", "!= "]),
    (["Zig"], ["if ", "else ", "for ", "while ", "switch ", "catch ", "try ", "&&", "||", "==", "!=", "orelse "]),
    (["ZoKrates"], ["if ", "else ", "for ", "while ", "switch ", "&& ", "|| ", "== ", "!= "])
  ]

def decisions (language : String) : List String :=
  ([ decisions0, decisions1, decisions2, decisions3, decisions4, decisions5, decisions6, decisions7, decisions8, decisions9 ] : List (List (List String × List String))).findSome? (fun chunk =>
    (chunk.find? (fun g => g.1.contains language)).map Prod.snd) |>.getD default

end Scc.Lexicon

