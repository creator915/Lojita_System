import Std
namespace Ag.Lang

def alias : String → Option String
  | "js" | "jsx" | "javascript" => some "JavaScript"
  | "py" | "python" => some "Python"
  | "ts" | "typescript" => some "TypeScript"
  | "tsx" => some "Tsx"
  | "bash" => some "Bash"
  | "c" => some "C"
  | "cc" | "c++" | "cxx" | "cpp" => some "Cpp"
  | "csharp" | "cs" => some "CSharp"
  | "css" => some "Css"
  | "dart" => some "Dart"
  | "ex" | "elixir" => some "Elixir"
  | "go" | "golang" => some "Go"
  | "hs" | "haskell" => some "Haskell"
  | "html" => some "Html"
  | "java" => some "Java"
  | "json" => some "Json"
  | "kt" | "kotlin" => some "Kotlin"
  | "lua" => some "Lua"
  | "nix" => some "Nix"
  | "php" => some "Php"
  | "rs" | "rust" => some "Rust"
  | "rb" | "ruby" => some "Ruby"
  | "scala" => some "Scala"
  | "solidity" | "sol" => some "Solidity"
  | "swift" => some "Swift"
  | "yaml" | "yml" => some "Yaml"
  | "hcl" => some "Hcl"
  | _ => none

def canon (s : String) : Option String := alias s.toLower

def byExtension : String → Option String
  | "ex" | "exs" => some "Elixir"
  | "cxx" | "hpp" | "hh" | "cu" | "cpp" | "cc" | "c++" => some "Cpp"
  | "json" => some "Json"
  | "cs" => some "CSharp"
  | "html" | "htm" => some "Html"
  | "hs" => some "Haskell"
  | "sol" => some "Solidity"
  | "php" => some "Php"
  | "sc" | "scala" => some "Scala"
  | "yaml" | "yml" => some "Yaml"
  | "scss" | "css" => some "Css"
  | "nix" => some "Nix"
  | "h" | "c" => some "C"
  | "java" => some "Java"
  | "jsx" | "cjs" | "mjs" | "js" => some "JavaScript"
  | "lua" => some "Lua"
  | "bash" | "zsh" | "sh" => some "Bash"
  | "py" | "pyi" | "bzl" | "py3" => some "Python"
  | "rs" => some "Rust"
  | "tf" | "hcl" | "tfvars" => some "Hcl"
  | "swift" => some "Swift"
  | "kt" | "kts" => some "Kotlin"
  | "cts" | "ts" | "mts" => some "TypeScript"
  | "rb" | "gemspec" | "rbw" => some "Ruby"
  | "go" => some "Go"
  | "tsx" => some "Tsx"
  | "dart" => some "Dart"
  | _ => none

def baseName (s : String) : String := (s.splitOn "/").getLastD s

def infer (path : String) : String :=
  let pieces := (baseName path).splitOn "."
  if pieces.length < 2 || (pieces.length == 2 && pieces.head? == some "") then ""
  else (byExtension (pieces.getLastD "")).getD ""

def canContain (host lang : String) : Bool :=
  host == lang || (host == "Html" && ["JavaScript", "TypeScript", "Tsx", "Css"].contains lang)

end Ag.Lang
