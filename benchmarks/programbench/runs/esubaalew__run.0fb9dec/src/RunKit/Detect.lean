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
  ⟨"perl", ["pl"], ["pl", "pm"]⟩,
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

-- Priority matters even for hints on different lines: e.g. a Python import
-- wins over a print call, while #include and int main are C++ signatures.
private def strength (lang : String) : Nat :=
  1 + ["nim","zig","crystal","elixir","haskell","julia","perl","swift","dart","r","bash",
       "lua","php","kotlin","ruby","javascript","typescript","groovy","java","cpp","csharp",
       "go","rust","python"].idxOf lang

private def statement (lang : String) : Hint := ⟨strength lang, lang⟩
private def contextHint := statement
private def signature := statement
private def hashComment := statement "r"

private def hintIf (b : Bool) (hint : Hint) : Hint := if b then hint else noHint

private def nameStart (c : Char) : Bool := c.isAlpha || c == '_'
private def nameChar (c : Char) : Bool := nameStart c || c.isDigit
private def word (s : String.Slice) : String := (s.takeWhile nameChar).toString
private def afterWord (s : String.Slice) : String.Slice := (s.dropWhile nameChar).trimAsciiStart
private def quoted (s : String.Slice) : Bool := s.startsWith "\"" || s.startsWith "'"

private def assignment (s : String.Slice) : Bool :=
  s.startsWith nameStart && (afterWord s).startsWith "="

private def callHead (s : String.Slice) : Bool :=
  s.startsWith nameStart && (afterWord s).startsWith "("

private def calls (s : String.Slice) (name : String) : Bool :=
  word s == name && (afterWord s).startsWith "("

private def nonspace (c : Char) : Bool := !c.isWhitespace

private def execName (s : String.Slice) : String :=
  (((s.takeWhile nonspace).toString.splitOn "/").getLast?).getD ""

-- Only shell and Perl interpreter lines are positive hints. In particular
-- an env line is not a --lang argument, even when its word is a known alias.
private def shebang (line : String.Slice) : Hint :=
  let args := (line.drop 2).trimAsciiStart
  let first := execName args
  let prog := if first == "env" then execName ((args.dropWhile nonspace).trimAsciiStart) else first
  match prog with
  | "sh" | "bash" => signature "bash"
  | "perl" => signature "perl"
  | _ => noHint

private def usingHint (args : String.Slice) : Hint :=
  let name := word args
  let tail := afterWord args
  if name == "namespace" && tail.startsWith "std;" then signature "cpp"
  else if args.startsWith "System" then signature "csharp"
  else contextHint "julia"

private def zigImport (args : String.Slice) : Bool :=
  let eq := afterWord args
  let rhs := (eq.drop 1).trimAsciiStart
  assignment args && rhs.startsWith "@" && calls (rhs.drop 1) "import"

private def codeHint (s : String.Slice) : Hint :=
  let tail := s.dropWhile nameChar
  let args := tail.trimAsciiStart
  let spaced := tail.startsWith Char.isWhitespace
  if s.startsWith nameStart && ((s.dropWhile (fun c => nameChar c || c == '.')).trimAsciiStart.startsWith "<-") then statement "r"
  else match word s with
  | "print" =>
    if args.startsWith "(" then statement "lua"
    else hintIf spaced (statement "perl")
  | "println" =>
    if args.startsWith "(" then statement "julia"
    else hintIf spaced (statement "groovy")
  | "echo" =>
    if quoted args && spaced then statement "php"
    else hintIf spaced (statement "bash")
  | "export" | "read" => hintIf spaced (statement "bash")
  | "puts" => hintIf spaced (statement "ruby")
  | "require" => if args.startsWith "(" then statement "r" else hintIf (spaced && quoted args) (contextHint "ruby")
  | "say" => hintIf spaced (statement "perl")
  | "use" =>
    if (args.dropWhile nameChar).startsWith "::" then signature "rust"
    else if ["strict", "warnings", "feature"].contains (word args) then contextHint "perl"
    else hintIf (args.startsWith Char.isUpper) (statement "elixir")
  | "my" | "our" => hintIf (spaced && args.startsWith "$") (statement "perl")
  | "console" =>
    hintIf (s.startsWith "console.log") (signature "javascript")
  | "function" => if callHead args then contextHint "javascript" else hintIf (args.startsWith nameStart) (statement "lua")
  | "local" => hintIf (word args == "function") (statement "lua")
  | "module" => hintIf spaced (statement "ruby")
  | "sub" => hintIf (spaced && args.startsWith nameStart) (statement "perl")
  | "var" => hintIf (spaced && (afterWord args).startsWith ":") (statement "nim")
  | "struct" => if (afterWord args).startsWith "{" then statement "swift" else hintIf spaced (statement "julia")
  | "record" | "macro" | "enum" => hintIf spaced (statement "crystal")
  | "alias" => hintIf spaced (statement "elixir")
  | "data" => hintIf (assignment args) (statement "haskell")
  | "import" =>
    if spaced && args.startsWith "\"" then signature "go"
    else if spaced && quoted args then contextHint "javascript"
    else if spaced && (args.startsWith nameStart || args.startsWith ".") then contextHint "python"
    else hintIf spaced (statement "kotlin")
  | "from" =>
    let next := (args.dropWhile nonspace).trimAsciiStart
    hintIf (word next == "import") (contextHint "python")
  | "class" => hintIf (args.startsWith nameStart) (signature "python")
  | "def" =>
    if assignment args then signature "groovy"
    else if callHead args then signature "python"
    else hintIf ((afterWord args).startsWith ":") (statement "crystal")
  | "interface" => hintIf (args.startsWith nameStart) (signature "typescript")
  | "type" => if assignment args then signature "typescript" else hintIf spaced (statement "haskell")
  | "let" => hintIf (assignment args) (statement "haskell")
  | "main" => hintIf (args.startsWith "=" || (args.startsWith "::" && args.contains "IO")) (signature "haskell")
  | "package" =>
    if word args == "main" then signature "go"
    else if args.contains ";" then signature "java" else hintIf spaced (statement "groovy")
  | "func" => hintIf (calls args "main") (signature "go")
  | "fn" => hintIf (calls args "main") (signature "rust")
  | "int" => hintIf (calls args "main") (signature "cpp")
  | "std" => hintIf (args.startsWith "::") (signature "cpp")
  | "using" => if spaced then usingHint args else noHint
  | "public" =>
    hintIf (word args == "class") (signature "java")
  | "fun" => hintIf (calls args "main") (signature "kotlin")
  | "cat" | "library" => hintIf (args.startsWith "(") (statement "r")
  | "IO" => hintIf (args.startsWith "." && ["puts", "inspect"].contains (word (args.drop 1))) (signature "elixir")
  | "defmodule" => hintIf (args.startsWith nameStart) (signature "elixir")
  | "proc" => hintIf (callHead args) (signature "nim")
  | "void" => hintIf (calls args "main") (signature "dart")
  | "const" => hintIf (zigImport args) (signature "zig")
  | "pub" => hintIf (word args == "fn" && calls (afterWord args) "main") (signature "zig")
  | _ => noHint

private def lineHint (s : String.Slice) : Hint :=
  if s.startsWith "#!" then shebang s
  else if s.startsWith "#include " && (s.drop 8).trimAsciiStart.startsWith "<" then signature "cpp"
  else if s.startsWith "#" then hashComment
  else if s.startsWith "<?php" then signature "php"
  else codeHint s

/-- Match line starts after leading whitespace on the complete source is skipped. Don't search
    inside string literals or restart the matcher after a semicolon. -/
def detect (text : String) : String :=
  let lines := (text.dropWhile RunKit.Types.textSpace).toString.splitOn "\n"
  let best := lines.zip (lines.drop 1 ++ [""])
  let (_, out) := best.foldr (fun (raw, next) (n, acc) =>
    let s := raw.toSlice
    -- Whitespace after a keyword can span a line separator.
    let h := if n > 0 && word s == raw.trimAsciiEnd.toString then
               lineHint ((raw ++ " " ++ next.trimAsciiStart.toString).toSlice)
             else lineHint s
    (n+1, if h.rank > acc.rank then h else acc)) (0, noHint)
  out.lang

end RunKit.Detect
