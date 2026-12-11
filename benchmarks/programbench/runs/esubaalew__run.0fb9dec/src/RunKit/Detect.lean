import RunKit.Types
namespace RunKit.Detect

private structure Language where
  name : String
  aliases : List String
  extensions : List String

-- File suffixes are a separate allowlist, not another spelling of --lang.
private def languages : List Language := [
  ⟨"bash", ["sh", "shell", "zsh"], ["bash", "sh", "zsh"]⟩,
  ⟨"c", [], ["c"]⟩,
  ⟨"cpp", ["c++"], ["cc", "cpp", "cxx", "hpp", "hxx"]⟩,
  ⟨"csharp", ["c#", "cs", "dotnet"], ["cs"]⟩,
  ⟨"crystal", ["cr", "crystal-lang"], ["cr"]⟩,
  ⟨"dart", ["dartlang"], ["dart"]⟩,
  ⟨"elixir", ["ex", "exs", "iex"], ["ex", "exs"]⟩,
  ⟨"go", ["golang"], ["go"]⟩,
  ⟨"groovy", ["groovysh"], ["groovy"]⟩,
  ⟨"haskell", ["hs", "ghci"], ["hs"]⟩,
  ⟨"java", [], ["java"]⟩,
  ⟨"javascript", ["js", "node", "nodejs", "ecmascript"], ["js", "mjs", "cjs", "jsx"]⟩,
  ⟨"julia", ["jl"], ["jl"]⟩,
  ⟨"kotlin", ["kt", "kts"], ["kt", "kts"]⟩,
  ⟨"lua", ["luajit"], ["lua"]⟩,
  ⟨"nim", ["nimlang"], ["nim"]⟩,
  ⟨"perl", ["pl"], ["pl", "pm", "perl"]⟩,
  ⟨"php", ["php-cli"], ["php"]⟩,
  ⟨"python", ["py", "py3", "python3"], ["py", "pyw"]⟩,
  ⟨"r", ["rscript"], ["r"]⟩,
  ⟨"ruby", ["rb", "irb"], ["rb"]⟩,
  ⟨"rust", ["rs"], ["rs"]⟩,
  ⟨"swift", ["swiftlang"], ["swift"]⟩,
  ⟨"typescript", ["ts", "deno", "ts-node"], ["ts", "tsx"]⟩,
  ⟨"zig", ["ziglang"], ["zig"]⟩
]

def canonical (input : String) : Option String :=
  let key := (RunKit.Types.trimName input).toLower
  (languages.find? fun l => l.name.toLower == key || l.aliases.contains key).map Language.name

private def suffix? (path : String) : Option String := do
  let base ← (path.splitOn "/").getLast?
  match base.splitOn "." with
  | [] | [_] | ["", _] => none
  | parts => return (← parts.getLast?).toLower

def extensionLang (path : String) : Option String := do
  let key ← suffix? path
  (languages.find? fun l => l.extensions.contains key).map Language.name

/-- Deciding that a *nonexistent* positional operand names a file uses
    a different suffix list than choosing an interpreter for a known file. -/
def operandHint (path : String) : Option String := do
  let key ← suffix? path
  if ["bash","sh","zsh","c","h","cc","cpp","hpp","cs","ex","exs","go","hs",
      "java","js","mjs","cjs","jsx","jl","kt","lua","pl","php","py","pyw","rb","rs",
      "swift","ts","tsx","fs","ps1","scala","ml","clj"].contains key then some key else none

private structure Hint where
  rank : Nat
  lang : String

private def noHint : Hint := ⟨0, "python"⟩

-- The runner chooses the highest-priority language having *any* match.
-- Python is both the fallback and, when recognized, the strongest signal.
private def hint (lang : String) : Hint :=
  let order := ["nim","zig","crystal","elixir","haskell","julia","perl","swift","dart","r","bash",
       "lua","php","kotlin","ruby","javascript","typescript","groovy","java","cpp","csharp",
       "go","rust","python"]
  ⟨1 + order.idxOf lang, lang⟩

private def whenTrue (b : Bool) (lang : String) : Hint := if b then hint lang else noHint

private def nameStart (c : Char) : Bool := c.isAlpha || c == '_'
private def nameChar (c : Char) : Bool := nameStart c || c.isDigit
private def word (s : String.Slice) : String := (s.takeWhile nameChar).toString
private def skip (s : String.Slice) := s.dropWhile RunKit.Types.textSpace
private def afterWord (s : String.Slice) := skip (s.dropWhile nameChar)
private def quoted (s : String.Slice) : Bool := s.startsWith "\"" || s.startsWith "'"

private def assignment (s : String.Slice) : Bool :=
  s.startsWith nameStart && (afterWord s).startsWith "="

private def callHead (s : String.Slice) : Bool :=
  s.startsWith nameStart && (afterWord s).startsWith "("

private def calls (s : String.Slice) (name : String) : Bool :=
  word s == name && (afterWord s).startsWith "("

private def nonspace (c : Char) : Bool := !RunKit.Types.textSpace c

private def execName (s : String.Slice) : String :=
  (((s.takeWhile nonspace).toString.splitOn "/").getLast?).getD ""

-- Only shell and Perl interpreter lines are positive hints. In particular
-- an env line is not a --lang argument, even when its word is a known alias.
private def shebang (line : String.Slice) : Hint :=
  let args := skip (line.drop 2)
  let first := execName args
  let prog := if first == "env" then execName (skip (args.dropWhile nonspace)) else first
  match prog with
  | "sh" | "bash" => hint "bash"
  | "perl" => hint "perl"
  | _ => noHint

private def usingHint (args : String.Slice) : Hint :=
  if word args == "namespace" && (afterWord args).startsWith "std;" then hint "cpp"
  else if args.startsWith "System" then hint "csharp"
  else hint "julia"

private def zigImport (args : String.Slice) : Bool :=
  let rhs := skip ((afterWord args).drop 1)
  assignment args && rhs.startsWith "@import(\"std\")"

private def goImport (s : String.Slice) : Bool :=
  let path := (s.drop 1).takeWhile (· != '"')
  !path.isEmpty && (s.drop (1 + path.toString.length)).startsWith "\""

private def mainIO (s : String.Slice) : Bool :=
  let ty := skip (s.drop 2)
  let arg := skip (ty.drop 2)
  s.startsWith "::" && ty.startsWith "IO" && arg.startsWith "(" &&
    (skip (arg.drop 1)).startsWith ")"

private def dotted (c : Char) : Bool := nameChar c || c == '.'

private def codeHint (s : String.Slice) : Hint :=
  let tail := s.dropWhile nameChar
  let args := skip tail
  let spaced := tail.startsWith RunKit.Types.textSpace
  if s.startsWith nameStart && (skip (s.dropWhile dotted)).startsWith "<-" then hint "r"
  else match word s with
  | "print" =>
    if args.startsWith "(" then hint "lua"
    else whenTrue spaced "perl"
  | "println" =>
    if tail.startsWith "(" then hint "julia"
    else whenTrue spaced "groovy"
  | "echo" =>
    if quoted args && spaced then hint "php"
    else whenTrue spaced "bash"
  | "export" | "read" => whenTrue spaced "bash"
  | "puts" => whenTrue spaced "ruby"
  | "require" => if tail.startsWith "(" then hint "r" else whenTrue (spaced && quoted args) "ruby"
  | "say" => whenTrue spaced "perl"
  | "use" =>
    if (args.dropWhile nameChar).startsWith "::" then hint "rust"
    else if ["strict", "warnings", "feature"].contains (word args) then hint "perl"
    else whenTrue (args.startsWith Char.isUpper) "elixir"
  | "my" | "our" => whenTrue (spaced && args.startsWith "$") "perl"
  | "console" => whenTrue (tail.startsWith ".log") "javascript"
  | "function" => if callHead args then hint "javascript" else whenTrue (args.startsWith nameStart) "lua"
  | "local" => whenTrue (word args == "function") "lua"
  | "module" => whenTrue spaced "ruby"
  | "sub" => whenTrue (spaced && args.startsWith nameStart) "perl"
  | "var" => whenTrue (spaced && (afterWord args).startsWith ":") "nim"
  | "struct" => if (afterWord args).startsWith "{" then hint "swift" else whenTrue spaced "julia"
  | "record" | "macro" | "enum" => whenTrue spaced "crystal"
  | "alias" => whenTrue (args.startsWith Char.isUpper) "elixir"
  | "data" => whenTrue (assignment args) "haskell"
  | "import" =>
    if !spaced then noHint
    else if args.startsWith "\"" && goImport args then hint "go"
    else if quoted args then hint "javascript"
    else if args.startsWith "{" then hint "typescript"
    else if args.startsWith dotted then hint "python"
    else hint "kotlin"
  | "from" =>
    let next := skip (args.dropWhile nonspace)
    whenTrue (word next == "import") "python"
  | "class" => whenTrue (args.startsWith nameStart) "python"
  | "def" =>
    if assignment args then hint "groovy"
    else if callHead args then hint "python"
    else whenTrue ((afterWord args).startsWith ":") "crystal"
  | "interface" => whenTrue (args.startsWith nameStart) "typescript"
  | "type" => if assignment args then hint "typescript" else whenTrue spaced "haskell"
  | "val" => whenTrue (assignment args) "kotlin"
  | "let" => whenTrue (assignment args) "haskell"
  | "main" => whenTrue (args.startsWith "=" || mainIO args) "haskell"
  | "package" =>
    if args.startsWith "main" then hint "go"
    else if (args.dropWhile dotted).startsWith ";" then hint "java" else whenTrue spaced "groovy"
  | "func" => whenTrue (calls args "main") "go"
  | "fn" => whenTrue (calls args "main") "rust"
  | "int" => whenTrue (calls args "main") "cpp"
  | "std" => whenTrue (tail.startsWith "::") "cpp"
  | "using" => if spaced then usingHint args else noHint
  | "namespace" => whenTrue (args.startsWith dotted && (skip (args.dropWhile dotted)).startsWith "{") "csharp"
  | "public" => whenTrue (word args == "class") "java"
  | "fun" => whenTrue (calls args "main") "kotlin"
  | "cat" | "library" => whenTrue (tail.startsWith "(") "r"
  | "IO" => whenTrue (tail.startsWith "." && ["puts", "inspect"].contains (word (tail.drop 1))) "elixir"
  | "defmodule" => whenTrue (args.startsWith nameStart) "elixir"
  | "proc" => whenTrue (callHead args) "nim"
  | "void" => whenTrue (calls args "main") "dart"
  | "const" => whenTrue (zigImport args) "zig"
  | "pub" => whenTrue (word args == "fn" && calls (afterWord args) "main") "zig"
  | _ => noHint

private def lineHint (s : String.Slice) : Hint :=
  if s.startsWith "#!" then shebang s
  else if s.startsWith "#include" && (s.drop 8).startsWith RunKit.Types.textSpace &&
          (skip (s.drop 8)).startsWith "<" then hint "cpp"
  else if s.startsWith "#" then hint "r"
  else if s.startsWith "<?php" then hint "php"
  else codeHint s

/-- Match at line starts, skipping initial whitespace only on the entire input.
    Keep the suffix instead of isolated lines because whitespace within a match
    can span line breaks (e.g. `int main\n(`). -/
def detectHint (text : String) : Option String := Id.run do
  let mut rest := text.dropWhile RunKit.Types.textSpace
  let mut best := noHint
  for _ in [:text.utf8ByteSize] do
    if rest.isEmpty then break
    let candidate := lineHint rest
    if candidate.rank > best.rank then best := candidate
    rest := (rest.dropWhile (· != '\n')).drop 1
  return if best.rank > 0 then some best.lang else none

def detect (text : String) : String := (detectHint text).getD "python"

end RunKit.Detect
