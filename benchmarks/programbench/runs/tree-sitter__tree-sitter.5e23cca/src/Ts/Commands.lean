import Ts.Types
namespace Ts.Commands
open Ts.Types

structure Flag where
  short : String
  key : String
  arg : String
  desc : String
  deriving Inhabited

def commands : List String := ["init-config","init","generate","build","parse","test","version","fuzz","query","highlight","tags","playground","dump-languages","complete"]

def aliases : Assoc := [("i","init"), ("g","generate"), ("gen","generate"), ("b","build"), ("p","parse"), ("t","test"), ("f","fuzz"), ("q","query"), ("hi","highlight"), ("play","playground"), ("pg","playground"), ("langs","dump-languages"), ("comp","complete")]

def flags : String → List Flag
  | "init-config" => [
      ⟨"h", "help", "", "Print help"⟩]
  | "init" => [
      ⟨"u", "update", "", "Update outdated files"⟩,
      ⟨"p", "grammar-path", "<GRAMMAR_PATH>", "The path to the tree-sitter grammar directory"⟩,
      ⟨"h", "help", "", "Print help"⟩]
  | "generate" => [
      ⟨"l", "log", "", "Show debug log during generation"⟩,
      ⟨"", "abi", "<VERSION>", "Select the language ABI version to generate (default 15).\nUse --abi=latest to generate the newest supported version (15). [env: TREE_SITTER_ABI_VERSION=]"⟩,
      ⟨"", "no-parser", "", "Only generate `grammar.json` and `node-types.json`"⟩,
      ⟨"b", "build", "", "Deprecated: use the `build` command"⟩,
      ⟨"0", "debug-build", "", "Deprecated: use the `build` command"⟩,
      ⟨"", "libdir", "<PATH>", "Deprecated: use the `build` command"⟩,
      ⟨"o", "output", "<DIRECTORY>", "The path to output the generated source files"⟩,
      ⟨"", "report-states-for-rule", "<REPORT_STATES_FOR_RULE>", "Produce a report of the states for the given rule, use `-` to report every rule"⟩,
      ⟨"", "json", "", "Deprecated: use --json-summary"⟩,
      ⟨"", "json-summary", "", "Report conflicts in a JSON format"⟩,
      ⟨"", "js-runtime", "<EXECUTABLE>", "The name or path of the JavaScript runtime to use for generating parsers, specify `native` to use the native `QuickJS` runtime [env: TREE_SITTER_JS_RUNTIME=] [default: node]"⟩,
      ⟨"", "disable-optimizations", "", "Disable optimizations when generating the parser. Currently, this only affects the merging of compatible parse states"⟩,
      ⟨"h", "help", "", "Print help"⟩]
  | "build" => [
      ⟨"w", "wasm", "", "Build a Wasm module instead of a dynamic library"⟩,
      ⟨"o", "output", "<OUTPUT>", "The path to output the compiled file"⟩,
      ⟨"", "reuse-allocator", "", "Make the parser reuse the same allocator as the library"⟩,
      ⟨"0", "debug", "", "Compile a parser in debug mode"⟩,
      ⟨"v", "verbose", "", "Display verbose build information"⟩,
      ⟨"h", "help", "", "Print help"⟩]
  | "parse" => [
      ⟨"", "paths", "<PATHS_FILE>", "The path to a file with paths to source file(s)"⟩,
      ⟨"p", "grammar-path", "<GRAMMAR_PATH>", "The path to the tree-sitter grammar directory, implies --rebuild"⟩,
      ⟨"l", "lib-path", "<LIB_PATH>", "The path to the parser's dynamic library"⟩,
      ⟨"", "lang-name", "<LANG_NAME>", "If `--lib-path` is used, the name of the language used to extract the library's language function"⟩,
      ⟨"", "scope", "<SCOPE>", "Select a language by the scope instead of a file extension"⟩,
      ⟨"d", "debug", "[<DEBUG>]", "Show parsing debug log [possible values: quiet, normal, pretty]"⟩,
      ⟨"0", "debug-build", "", "Compile a parser in debug mode"⟩,
      ⟨"D", "debug-graph", "", "Produce the log.html file with debug graphs"⟩,
      ⟨"", "dot", "", "Output the parse data with graphviz dot"⟩,
      ⟨"x", "xml", "", "Output the parse data in XML format"⟩,
      ⟨"c", "cst", "", "Output the parse data in a pretty-printed CST format"⟩,
      ⟨"s", "stat", "", "Show parsing statistic"⟩,
      ⟨"", "timeout", "<TIMEOUT>", "Interrupt the parsing process by timeout (µs)"⟩,
      ⟨"t", "time", "", "Measure execution time"⟩,
      ⟨"q", "quiet", "", "Suppress main output"⟩,
      ⟨"", "edits", "<EDITS>...", "Apply edits in the format: \\\"row,col|position delcount insert_text\\\", can be supplied multiple times"⟩,
      ⟨"", "encoding", "<ENCODING>", "The encoding of the input files [possible values: utf8, utf16-le, utf16-be]"⟩,
      ⟨"", "open-log", "", "Open `log.html` in the default browser, if `--debug-graph` is supplied"⟩,
      ⟨"", "json", "", "Deprecated: use --json-summary"⟩,
      ⟨"j", "json-summary", "", "Output parsing results in a JSON format"⟩,
      ⟨"", "config-path", "<CONFIG_PATH>", "The path to an alternative config.json file"⟩,
      ⟨"n", "test-number", "<TEST_NUMBER>", "Parse the contents of a specific test"⟩,
      ⟨"r", "rebuild", "", "Force rebuild the parser"⟩,
      ⟨"", "no-ranges", "", "Omit ranges in the output"⟩,
      ⟨"h", "help", "", "Print help"⟩]
  | "test" => [
      ⟨"i", "include", "<INCLUDE>", "Only run corpus test cases whose name matches the given regex"⟩,
      ⟨"e", "exclude", "<EXCLUDE>", "Only run corpus test cases whose name does not match the given regex"⟩,
      ⟨"", "file-name", "<FILE_NAME>", "Only run corpus test cases from a given filename"⟩,
      ⟨"p", "grammar-path", "<GRAMMAR_PATH>", "The path to the tree-sitter grammar directory, implies --rebuild"⟩,
      ⟨"l", "lib-path", "<LIB_PATH>", "The path to the parser's dynamic library"⟩,
      ⟨"", "lang-name", "<LANG_NAME>", "If `--lib-path` is used, the name of the language used to extract the library's language function"⟩,
      ⟨"u", "update", "", "Update all syntax trees in corpus files with current parser output"⟩,
      ⟨"d", "debug", "", "Show parsing debug log"⟩,
      ⟨"0", "debug-build", "", "Compile a parser in debug mode"⟩,
      ⟨"D", "debug-graph", "", "Produce the log.html file with debug graphs"⟩,
      ⟨"", "open-log", "", "Open `log.html` in the default browser, if `--debug-graph` is supplied"⟩,
      ⟨"", "config-path", "<CONFIG_PATH>", "The path to an alternative config.json file"⟩,
      ⟨"", "show-fields", "", "Force showing fields in test diffs"⟩,
      ⟨"", "stat", "<STAT>", "Show parsing statistics [possible values: all, outliers-and-total, total-only]"⟩,
      ⟨"r", "rebuild", "", "Force rebuild the parser"⟩,
      ⟨"", "overview-only", "", "Show only the pass-fail overview tree"⟩,
      ⟨"", "json-summary", "", "Output the test summary in a JSON format"⟩,
      ⟨"h", "help", "", "Print help"⟩]
  | "version" => [
      ⟨"p", "grammar-path", "<GRAMMAR_PATH>", "The path to the tree-sitter grammar directory"⟩,
      ⟨"", "bump", "<BUMP>", "Automatically bump from the current version [possible values: patch, minor, major]"⟩,
      ⟨"h", "help", "", "Print help (see more with '--help')"⟩]
  | "fuzz" => [
      ⟨"s", "skip", "<SKIP>", "List of test names to skip"⟩,
      ⟨"", "subdir", "<SUBDIR>", "Subdirectory to the language"⟩,
      ⟨"p", "grammar-path", "<GRAMMAR_PATH>", "The path to the tree-sitter grammar directory, implies --rebuild"⟩,
      ⟨"", "lib-path", "<LIB_PATH>", "The path to the parser's dynamic library"⟩,
      ⟨"", "lang-name", "<LANG_NAME>", "If `--lib-path` is used, the name of the language used to extract the library's language function"⟩,
      ⟨"", "edits", "<EDITS>", "Maximum number of edits to perform per fuzz test (Default: 3)"⟩,
      ⟨"", "iterations", "<ITERATIONS>", "Number of fuzzing iterations to run per test (Default: 10)"⟩,
      ⟨"i", "include", "<INCLUDE>", "Only fuzz corpus test cases whose name matches the given regex"⟩,
      ⟨"e", "exclude", "<EXCLUDE>", "Only fuzz corpus test cases whose name does not match the given regex"⟩,
      ⟨"", "log-graphs", "", "Enable logging of graphs and input"⟩,
      ⟨"l", "log", "", "Enable parser logging"⟩,
      ⟨"r", "rebuild", "", "Force rebuild the parser"⟩,
      ⟨"h", "help", "", "Print help"⟩]
  | "query" => [
      ⟨"p", "grammar-path", "<GRAMMAR_PATH>", "The path to the tree-sitter grammar directory, implies --rebuild"⟩,
      ⟨"l", "lib-path", "<LIB_PATH>", "The path to the parser's dynamic library"⟩,
      ⟨"", "lang-name", "<LANG_NAME>", "If `--lib-path` is used, the name of the language used to extract the library's language function"⟩,
      ⟨"t", "time", "", "Measure execution time"⟩,
      ⟨"q", "quiet", "", "Suppress main output"⟩,
      ⟨"", "paths", "<PATHS_FILE>", "The path to a file with paths to source file(s)"⟩,
      ⟨"", "byte-range", "<BYTE_RANGE>", "The range of byte offsets in which the query will be executed"⟩,
      ⟨"", "row-range", "<ROW_RANGE>", "The range of rows in which the query will be executed"⟩,
      ⟨"", "containing-byte-range", "<CONTAINING_BYTE_RANGE>", "The range of byte offsets in which the query will be executed. Only the matches that are fully contained within the provided byte range will be returned"⟩,
      ⟨"", "containing-row-range", "<CONTAINING_ROW_RANGE>", "The range of rows in which the query will be executed. Only the matches that are fully contained within the provided row range will be returned"⟩,
      ⟨"", "scope", "<SCOPE>", "Select a language by the scope instead of a file extension"⟩,
      ⟨"c", "captures", "", "Order by captures instead of matches"⟩,
      ⟨"", "test", "", "Whether to run query tests or not"⟩,
      ⟨"", "config-path", "<CONFIG_PATH>", "The path to an alternative config.json file"⟩,
      ⟨"n", "test-number", "<TEST_NUMBER>", "Query the contents of a specific test"⟩,
      ⟨"r", "rebuild", "", "Force rebuild the parser"⟩,
      ⟨"h", "help", "", "Print help"⟩]
  | "highlight" => [
      ⟨"H", "html", "", "Generate highlighting as an HTML document"⟩,
      ⟨"", "css-classes", "", "When generating HTML, use css classes rather than inline styles"⟩,
      ⟨"", "check", "", "Check that highlighting captures conform strictly to standards"⟩,
      ⟨"", "captures-path", "<CAPTURES_PATH>", "The path to a file with captures"⟩,
      ⟨"", "query-paths", "<QUERY_PATHS>...", "The paths to files with queries"⟩,
      ⟨"", "scope", "<SCOPE>", "Select a language by the scope instead of a file extension"⟩,
      ⟨"t", "time", "", "Measure execution time"⟩,
      ⟨"q", "quiet", "", "Suppress main output"⟩,
      ⟨"", "paths", "<PATHS_FILE>", "The path to a file with paths to source file(s)"⟩,
      ⟨"p", "grammar-path", "<GRAMMAR_PATH>", "The path to the tree-sitter grammar directory, implies --rebuild"⟩,
      ⟨"", "config-path", "<CONFIG_PATH>", "The path to an alternative config.json file"⟩,
      ⟨"n", "test-number", "<TEST_NUMBER>", "Highlight the contents of a specific test"⟩,
      ⟨"r", "rebuild", "", "Force rebuild the parser"⟩,
      ⟨"", "encoding", "<ENCODING>", "The encoding of the input files [possible values: utf8, utf16-le, utf16-be]"⟩,
      ⟨"h", "help", "", "Print help"⟩]
  | "tags" => [
      ⟨"", "scope", "<SCOPE>", "Select a language by the scope instead of a file extension"⟩,
      ⟨"t", "time", "", "Measure execution time"⟩,
      ⟨"q", "quiet", "", "Suppress main output"⟩,
      ⟨"", "paths", "<PATHS_FILE>", "The path to a file with paths to source file(s)"⟩,
      ⟨"p", "grammar-path", "<GRAMMAR_PATH>", "The path to the tree-sitter grammar directory, implies --rebuild"⟩,
      ⟨"", "config-path", "<CONFIG_PATH>", "The path to an alternative config.json file"⟩,
      ⟨"n", "test-number", "<TEST_NUMBER>", "Generate tags from the contents of a specific test"⟩,
      ⟨"r", "rebuild", "", "Force rebuild the parser"⟩,
      ⟨"h", "help", "", "Print help"⟩]
  | "playground" => [
      ⟨"q", "quiet", "", "Don't open in default browser"⟩,
      ⟨"", "grammar-path", "<GRAMMAR_PATH>", "Path to the directory containing the grammar and Wasm files"⟩,
      ⟨"e", "export", "<EXPORT>", "Export playground files to specified directory instead of serving them"⟩,
      ⟨"h", "help", "", "Print help"⟩]
  | "dump-languages" => [
      ⟨"", "config-path", "<CONFIG_PATH>", "The path to an alternative config.json file"⟩,
      ⟨"h", "help", "", "Print help"⟩]
  | "complete" => [
      ⟨"s", "shell", "<SHELL>", "The shell to generate completions for [possible values: bash, elvish, fish, power-shell, zsh, nushell]"⟩,
      ⟨"h", "help", "", "Print help"⟩]
  | _ => [⟨"h","help","","Print help"⟩, ⟨"V","version","","Print version"⟩]

def allFlags (cmd : String) := (flags cmd).flatMap fun f =>
  if f.key == "debug-graph" then
    [f, ⟨"","wasm","","Compile parsers to Wasm instead of native dynamic libraries"⟩]
  else [f]

def header : String → String
  | "init-config" => "Generate a default config file\n\nUsage: executable init-config\n"
  | "init" => "Initialize a grammar repository\n\nUsage: executable init [OPTIONS]\n"
  | "generate" => "Generate a parser\n\nUsage: executable generate [OPTIONS] [GRAMMAR_PATH]\n\nArguments:\n  [GRAMMAR_PATH]  The path to the grammar file\n"
  | "build" => "Compile a parser\n\nUsage: executable build [OPTIONS] [PATH]\n\nArguments:\n  [PATH]  The path to the grammar directory\n"
  | "parse" => "Parse files\n\nUsage: executable parse [OPTIONS] [PATHS]...\n\nArguments:\n  [PATHS]...  The source file(s) to use\n"
  | "test" => "Run a parser's tests\n\nUsage: executable test [OPTIONS]\n"
  | "version" => "Display or increment the version of a grammar\n\nUsage: executable version [OPTIONS] [VERSION]\n\nArguments:\n  [VERSION]  The version to bump to\n"
  | "fuzz" => "Fuzz a parser\n\nUsage: executable fuzz [OPTIONS]\n"
  | "query" => "Search files using a syntax tree query\n\nUsage: executable query [OPTIONS] <QUERY_PATH> [PATHS]...\n\nArguments:\n  <QUERY_PATH>  Path to a file with queries\n  [PATHS]...    The source file(s) to use\n"
  | "highlight" => "Highlight a file\n\nUsage: executable highlight [OPTIONS] [PATHS]...\n\nArguments:\n  [PATHS]...  The source file(s) to use\n"
  | "tags" => "Generate a list of tags\n\nUsage: executable tags [OPTIONS] [PATHS]...\n\nArguments:\n  [PATHS]...  The source file(s) to use\n"
  | "playground" => "Start local playground for a parser in the browser\n\nUsage: executable playground [OPTIONS]\n"
  | "dump-languages" => "Print info about all known language parsers\n\nUsage: executable dump-languages [OPTIONS]\n"
  | "complete" => "Generate shell completions\n\nUsage: executable complete --shell <SHELL>\n"
  | _ => "tree-sitter 0.27.0\nMax Brunsfeld <maxbrunsfeld@gmail.com>\nAmaan Qureshi <amaanq12@gmail.com>\nGenerates and tests parsers\n\nUsage: executable <COMMAND>\n"

def summary (cmd : String) := ((header cmd).splitOn "\n").headD ""
def basicUsage (cmd : String) := (((header cmd).splitOn "Usage: ").getLastD "").splitOn "\n" |>.headD ""

def Flag.full (f : Flag) := "--" ++ f.key ++ (if f.arg == "" then "" else " " ++ f.arg)
def Flag.label (f : Flag) := (if f.short == "" then "      " else "  -" ++ f.short ++ ", ") ++ f.full

def help (c : Ctx) (long : Bool) : String := Id.run do
  let cmd := c.cmd
  if cmd == "version" && long then return "Display or increment the version of a grammar\n\nUsage: executable version [OPTIONS] [VERSION]\n\nArguments:\n  [VERSION]\n          The version to bump to\n          \n          Examples:\n              tree-sitter version: display the current version\n              tree-sitter version <version>: bump to specified version\n              tree-sitter version --bump <level>: automatic bump\n\nOptions:\n  -p, --grammar-path <GRAMMAR_PATH>\n          The path to the tree-sitter grammar directory\n\n      --bump <BUMP>\n          Automatically bump from the current version\n          \n          [possible values: patch, minor, major]\n\n  -h, --help\n          Print help (see a summary with '-h')\n"
  let fs := flags cmd
  let width := fs.foldl (fun n f => max n f.label.length) 0
  let desc := if cmd == "" then "\nCommands:\n" ++ String.join (commands.map fun name =>
    "  " ++ name ++ indent (16 - name.length) ++ summary name ++ "\n") else ""
  let mut out := header cmd ++ desc ++ "\nOptions:\n"
  for f in fs do
    let gap := if cmd == "generate" || cmd == "query" then "\n          " else indent (width + 2 - f.label.length)
    out := out ++ f.label ++ gap ++ (f.desc.replace "\n" "\n          ") ++ "\n"
  for key in ["TREE_SITTER_ABI_VERSION","TREE_SITTER_JS_RUNTIME"] do
    out := out.replace (key ++ "=]") (key ++ "=" ++ c.getenv key ++ "]")
  return out

def values (f : Flag) : List String :=
  match f.desc.splitOn "[possible values: " with
  | [_, xs] => (xs.dropEnd 1).toString.splitOn ", "
  | _ => []

end Ts.Commands
