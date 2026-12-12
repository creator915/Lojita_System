import Ts.Types
namespace Ts.Build
open Ts.Types

private def caused (msg why : String) : Out :=
  error (msg ++ "\n\nCaused by:\n    " ++ why.replace "\n" "\n    ")

private def prepend (s : String) (out : Out) : Out :=
  { out with stderr := s ++ out.stderr }

-- Input diagnostics preserve ./ components. Output paths are normalized.
def clean (c : Ctx) (path : String) : String :=
  let parts := ((c.abs path).splitOn "/").foldl (fun (a : List String) x =>
    if x == "." || x == "" then a else if x == ".." then a.drop 1 else x::a) []
  "/" ++ String.intercalate "/" parts.reverse

def parentDir (path : String) : String :=
  let d := String.intercalate "/" (path.splitOn "/").dropLast
  if d.isEmpty then "/" else d

private def blocked (c : Ctx) (p : String) :=
  c.files.any fun (x,_) => (norm p).startsWith (x ++ "/")

private def missing (c : Ctx) (p : String) : String :=
  if blocked c p then "Not a directory (os error 20)"
  else if c.isDir p then "Is a directory (os error 21)"
  else enoent

private def mkdirIssue (c : Ctx) (p : String) : Option String :=
  if p == c.cwd || ["/", "/tmp", "/usr", "/root", "/var"].contains p then none
  else if (c.read p).isSome then some "File exists (os error 17)"
  else if blocked c p then some "Not a directory (os error 20)"
  else if p.startsWith (c.cwd ++ "/") || p.startsWith "/tmp/" then none
  else some "Read-only file system (os error 30)"

def compileError (why : String) := caused "Failed to compile parser" why

-- Native loading scans for the first quoted name even in incomplete JSON.
def scanName (src : String) : Option String := do
  let s ← (src.splitOn "\"name\":")[1]?
  let '"'::xs := skipWS s.toList | none
  if xs.contains '"' then some (String.ofList (xs.takeWhile (· != '"'))) else none

def compilerArgs (c : Ctx) (src dst : String) (files : List String) : List String :=
  let debug := c.has "debug"
  let flags := match c.env.lookup "CFLAGS" with
    | some f => (f.splitOn " ").filter (· != "")
    | none => if debug then ["-Wall", "-Wextra"] else ["-Wall"]
  [c.getenv "CC" "cc", if debug then "-O0" else "-O2",
    "-ffunction-sections", "-fdata-sections", "-fPIC"] ++
  (if debug then ["-g", "-gdwarf-4", "-fno-omit-frame-pointer"] else []) ++
  ["-m64", "-std=c11", "-I", src] ++ flags ++
  (if c.has "reuse-allocator" then ["-DTREE_SITTER_REUSE_ALLOCATOR"] else []) ++
  (if debug then ["-DTREE_SITTER_DEBUG"] else []) ++
  ["-Werror=implicit-function-declaration", "-shared", "-Wl,--no-undefined"] ++
  files ++ ["-o", dst]

private def diagnostic (path line : String) (n col len : Nat) (msg : String) : String :=
  let num := toString n
  path ++ ":" ++ num ++ ":" ++ toString col ++ ": " ++ msg ++ "\n" ++
  indent (5-num.length) ++ num ++ " | " ++ line ++ "\n      | " ++ indent (col-1) ++
  "^" ++ String.ofList (List.replicate (len-1) '~') ++ "\n"

private def includeError (c : Ctx) (file line : String) (n : Nat) : Option String := do
  let s := trim line
  guard (s.startsWith "#include")
  let rest := trim (s.drop 8).toString
  let angled := rest.startsWith "<"
  guard (angled || rest.startsWith "\"")
  let name := String.ofList (rest.toList.drop 1 |>.takeWhile (· != if angled then '>' else '"'))
  guard (!c.exists (join (parentDir file) name))
  guard (name.startsWith "tree_sitter/" || (!angled &&
    !["stdio.h","stdlib.h","string.h","stdint.h","stdbool.h","stddef.h"].contains name))
  return diagnostic file line n (line.utf8ByteSize - rest.utf8ByteSize + 1) (name.length+2)
    ("fatal error: " ++ name ++ ": No such file or directory") ++ "compilation terminated.\n"

private def malformedC (path s : String) : String := Id.run do
  let line := trim s
  if line.isEmpty || line.contains '\n' || line.contains ';' || line.contains '{' ||
      line.startsWith "#" || line.startsWith "/" then return ""
  let words := (line.splitOn " ").filter (· != "")
  let some first := words.head? | return ""
  let msg := "error: expected '=', ',', ';', 'asm' or '__attribute__'"
  if words.length == 1 then return diagnostic path line 1 1 first.length (msg ++ " at end of input")
  let d := diagnostic path line 1 1 first.length ("error: unknown type name '" ++ first ++ "'")
  let some next := words[2]? | return d ++ path ++ ":1:1: " ++ msg ++ " at end of input\n"
  let col := 3 + first.length + (words[1]?.getD "").length
  return d ++ diagnostic path line 1 col next.length (msg ++ " before '" ++ next ++ "'")

def checkSource (c : Ctx) (file : String) : String :=
  match c.read file with
  | none => "cc1: fatal error: " ++ file ++ ": No such file or directory\ncompilation terminated.\n"
  | some s =>
    let lines := (s.splitOn "\n").zipIdx
    (lines.findSome? fun (line,i) => includeError c file line (i+1)).getD (malformedC file s)

private def simulateCompiler (c : Ctx) (src dst name : String) : Out := Id.run do
  let parser := join src "parser.c"
  let scanner := join src "scanner.c"
  let files := if c.exists scanner then [parser,scanner] else [parser]
  let args := compilerArgs c src dst files
  let log := if c.has "verbose" then "[] " ++ String.intercalate " " args ++ "\n\nLC_ALL=C\n" else ""
  let cc := c.getenv "CC" "cc"
  if !["cc","gcc","/usr/bin/cc","/usr/bin/gcc","/bin/cc","/bin/gcc"].contains cc then
    return prepend log (compileError ("Failed to execute the C compiler with the following command:\n" ++
      "LC_ALL=\"C\" " ++ String.intercalate " " (args.map quote) ++ "\nError: " ++ enoent))
  let mut diag := String.join (files.map (checkSource c))
  if diag == "" && (dst == c.cwd || c.isDir dst) then
    diag := "/usr/bin/ld: cannot open output file " ++ dst ++ ": Is a directory\ncollect2: error: ld returned 1 exit status\n"
  if diag != "" then
    let trace := if c.has "verbose" then log ++ "stderr:" ++ diag ++ "\n" else ""
    return prepend trace (compileError ("Parser compilation failed.\nStdout: \nStderr: " ++ diag))
  let symbol := "tree_sitter_" ++ name.replace "-" "_"
  if !((c.read parser).getD "").contains symbol then
    return prepend log (compileError ("Failed to load symbol " ++ symbol ++ " from " ++ dst ++ " -- dlsym failed"))
  return { stderr := log }

private def nativeBuild (c : Ctx) (root : String) : Out := Id.run do
  let dst := clean c (c.get "output" "parser.so")
  let dir := parentDir dst
  if let some why := mkdirIssue c dir then return caused "Failed to create output path" why
  let src := join root "src"
  let path := join src "grammar.json"
  let out := match c.read path with
    | none => compileError (missing c path ++ " (" ++ path ++ ")")
    | some s => match scanName s with
      | none => compileError ("Failed to parse the language name from grammar.json at " ++ path)
      | some name => simulateCompiler c src dst name
  if dir.startsWith (c.cwd ++ "/") && !c.isDir dir then
    return {out with dirs := [norm dir]}
  return out

private def located (msg upto : String) : String :=
  let lines := upto.splitOn "\n"
  msg ++ " at line " ++ toString lines.length ++ " column " ++ toString ((lines.getLast?.getD "").utf8ByteSize)

private def valueType : J → String
  | .null => "null"
  | .obj _ => "map"
  | .arr _ => "sequence"
  | .bool b => "boolean " ++ toString b
  | .num n => "integer " ++ "`" ++ n ++ "`"
  | .str s => "string " ++ quote s

private def fieldError (s k expected : String) (v : J) : String :=
  let rest := ((s.splitOn (quote k)).drop 1).head?.getD ""
  let tailText := ((rest.trimAsciiStart.drop 1).toString.trimAsciiStart).toString
  let width := match v with
    | .arr _ | .obj _ => 1
    | _ => v.pretty.length
  located ("invalid type: " ++ valueType v ++ ", expected " ++ expected)
    (s.take (s.length - tailText.length + width)).toString

private def syntaxIssue (s : String) : String := Id.run do
  let val := s.trimAsciiStart.toString
  let off := s.length - val.length
  if val.isEmpty then return located "EOF while parsing a value" s
  if val.startsWith "{" then
    let tailText := (val.drop 1).toString.trimAsciiStart.toString
    if !tailText.isEmpty && !tailText.startsWith "\"" then
      return located "key must be a string" (s.take (s.length - tailText.length + 1)).toString
    if val.contains ",}" then return located "trailing comma" (s.trimAsciiEnd.toString)
    if (trim s).endsWith ":" then return located "EOF while parsing a value" s
    return located "EOF while parsing an object" s
  if val.startsWith "n" || val.startsWith "t" || val.startsWith "f" then
    return located "expected ident" (s.take (off+2)).toString
  return located "expected value" (s.take (off+1)).toString

-- Wasm paths require a parsed grammar, unlike the native loader.
private def wasmName (s : String) : Except String String := do
  let some j := parseJson s | throw (syntaxIssue s)
  let t := s.trimAsciiEnd.toString
  match j with
  | .arr xs => throw (located ("invalid length " ++ toString xs.length ++
    ", expected struct GrammarJSON with 10 elements") t)
  | .obj _ => pure ()
  | _ => throw (located ("invalid type: " ++ valueType j ++ ", expected struct GrammarJSON") t)
  if !j.has "name" then throw (located "missing field `name`" t)
  let .str name := j.get "name" | throw (fieldError s "name" "a string" (j.get "name"))
  if !j.has "rules" then throw (located "missing field `rules`" t)
  let .obj _ := j.get "rules" | throw (fieldError s "rules" "a map" (j.get "rules"))
  return name

private def wasmBuild (c : Ctx) (root : String) : Out :=
  let grammar := join root "src/grammar.json"
  let name := (c.read grammar).bind fun s => (wasmName s).toOption
  if name.isNone then
    let js := join root "grammar.js"
    let msg := if c.exists js then "Failed to run `node` -- " ++ enoent
      else missing c js ++ " (" ++ js ++ ")"
    caused ("Failed to load grammar.js -- " ++ msg) msg
  else if let some sdk := c.env.lookup "TREE_SITTER_WASI_SDK_PATH" then
    error ("TREE_SITTER_WASI_SDK_PATH is set to '" ++ join sdk "bin" ++
      "', but no clang executable found in 'bin/' directory. Looked for: clang, wasm32-unknown-wasi-clang, wasm32-wasi-clang.")
  else
    let url := "https://github.com/WebAssembly/wasi-sdk/releases/download/wasi-sdk-29/wasi-sdk-29.0-x86_64-linux.tar.gz"
    prepend ("Downloading clang from " ++ url ++ "...\n" ++
      "  % Total    % Received % Xferd  Average Speed   Time    Time     Time  Current\n" ++
      "                                 Dload  Upload   Total   Spent    Left  Speed\n" ++
      "\r  0     0    0     0    0     0      0      0 --:--:-- --:--:-- --:--:--     0curl: (6) Could not resolve host: github.com\n")
      (error ("Failed to download clang from " ++ url))

private def grammarPanic (op path why : String) : Out :=
  { code := 101, stderr :=
      "\nthread 'main' (7) panicked at crates/cli/src/wasm.rs:15:10:\n" ++
      "called `Result::unwrap()` on an `Err` value: Failed to get Wasm filename\n\nCaused by:\n" ++
      "    0: Failed to " ++ op ++ " grammar file " ++ path ++ "\n    1: " ++ why ++
      "\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n" }

-- Standalone export using the web bindings, with the grammar stored alongside it.
private def page (name : String) : String :=
  let escaped := ((name.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;"
  "<!DOCTYPE html>\n<html>\n  <head>\n    <meta charset=\"utf-8\">\n    <title>tree-sitter " ++ escaped ++
  "</title>\n    <style>textarea,pre{width:100%;min-height:35vh;font:16px monospace}</style>\n" ++
  "  </head>\n  <body>\n    <h1>tree-sitter " ++ escaped ++ "</h1>\n" ++
  "    <textarea aria-label=\"Source code\"></textarea><pre></pre>\n" ++
  "    <script type=\"module\">\n" ++
  "      const root='https://cdn.jsdelivr.net/npm/web-tree-sitter@0.25.10/';\n" ++
  "      const {Parser,Language}=await import(root+'tree-sitter.js');\n" ++
  "      await Parser.init({locateFile:file=>root+file});\n" ++
  "      const parser=new Parser();parser.setLanguage(await Language.load('tree-sitter-parser.wasm'));\n" ++
  "      const input=document.querySelector('textarea');\n" ++
  "      input.oninput=()=>{const tree=parser.parse(input.value);\n" ++
  "        document.querySelector('pre').textContent=tree.rootNode.toString();tree.delete();};\n" ++
  "      input.oninput();\n    </script>\n  </body>\n</html>\n"

private def playground (c : Ctx) : Out := Id.run do
  let root := c.get "grammar-path" c.cwd
  let path := join root "src/grammar.json"
  let some s := c.read path | return grammarPanic "read" path (missing c path)
  let name ← match wasmName s with
    | .error why => return grammarPanic "parse" path why
    | .ok n => pure n
  let wasm := "tree-sitter-" ++ name ++ ".wasm"
  let file := join root wasm
  let some data := c.read file
    | return caused ("Failed to read " ++ wasm ++ ". Run `tree-sitter build --wasm` first.") (missing c file)
  if !c.has "export" then
    let url := "http://127.0.0.1:8000"
    let browser := (error ("Failed to open '" ++ url ++ "' in a web browser")).stderr
    return {stderr := "Started playground on: " ++ url ++ "\n" ++ if c.has "quiet" then "" else browser}
  let out := c.get "export"
  let dir := clean c out
  if let some why := mkdirIssue c dir then
    return caused ("Failed to create export directory: " ++ out) why
  let rel := if dir == c.cwd then "" else norm dir
  return {
    stdout := "Exported playground to " ++ dir ++ "\n",
    writes := [(join rel "index.html",page name),(join rel "tree-sitter-parser.wasm",data)] }

def run (c : Ctx) : Out :=
  match c.cmd with
  | "build" =>
    let root := c.abs (c.paths.head?.getD "")
    if c.has "wasm" then wasmBuild c root else nativeBuild c root
  | "playground" => playground c
  | _ => {}

end Ts.Build
