import RunKit.Types
namespace RunKit.Compiled

open RunKit.Types

private def inDir (dir name : String) : String :=
  if dir.endsWith "/" then dir ++ name else dir ++ "/" ++ name

private def noEntry := "No such file or directory (os error 2)"

private def failed (what : String) : String :=
  "Error: " ++ what ++ "\n\nCaused by:\n    " ++ noEntry ++ "\n"

private def copyFailure (lang src dst reason : String) : String :=
  "Error: failed to copy " ++ lang ++ " source from " ++ src ++ " to " ++ dst ++
  "\n\nCaused by:\n    " ++ reason ++ "\n"

private def runInput (ctx : Context) : StdinMode :=
  match ctx.source with
  | .stdin => .empty  -- already consumed to obtain ctx.text
  | _ => .inheritFd

private def cmd (programs args : List String) (missing : String)
    (stdinMode : StdinMode := .empty) : Cmd :=
  { programs, args, missing, stdinMode }

private def binaryCmd (ctx : Context) (path : String) : Cmd :=
  cmd [path] [] (failed ("failed to execute compiled binary " ++ path)) (runInput ctx)

private def buildRun (ctx : Context) (name : String) (compileTo : String → Cmd) : List Cmd :=
  let exe := inDir ctx.tempDir name
  [compileTo exe, binaryCmd ctx exe]

/-- File mode copies raw bytes, never a decoded/re-encoded version of the file.
    Only inline and piped snippets go through the renderer. -/
private def withCopy (ctx : Context) (name : String) (render : String → String)
    (onMissing : String → String → String → String) (stages : String → List Cmd)
    (textRead : Bool := false) : Plan :=
  let dst := inDir ctx.tempDir name
  match ctx.source with
  | .file src =>
    let reason := (ctx.fileIssue.map (FileIssue.reason textRead)).getD noEntry
    let invalid := textRead && (ctx.fileIssue matches some .invalidText)
    match ctx.fileData with
    | some data => if invalid then { error := some (onMissing src dst reason) }
                   else { files := [(name, data)], cmds := stages dst }
    | none => { error := some (onMissing src dst reason) }
  | _ => { files := [(name, bytes (render ctx.text))], cmds := stages dst }

private def tight (s : String) : String :=
  String.ofList (s.toList.filter fun c => !c.isWhitespace)

private def cSnippet (s : String) : String :=
  if s.contains "main(" || s.contains "#include" then s
  else
    let t := s.replace "\r\n" "\n"
    let ls := t.splitOn "\n"
    let ls := if t.isEmpty || t.endsWith "\n" then ls.dropLast else ls
    let body := String.join (ls.map fun l => (if l.trimAscii.isEmpty then "" else "    " ++ l) ++ "\n")
    "#include <stdio.h>\n\nint main(void)\n{\n" ++ body ++ "    return 0;\n}\n"

private def cFamily (ctx : Context) (cpp : Bool) : Plan :=
  let (lang, name, binary, compilers, std) := if cpp then
    ("C++", "main.cpp", "run_cpp_binary", ["g++", "c++", "clang++"], "-std=c++17")
  else
    ("C", "main.c", "run_c_binary", ["gcc", "cc", "clang"], "-std=c11")
  let missing := "Error: " ++ lang ++ " support requires a " ++ lang ++ " compiler (" ++
    ", ".intercalate compilers ++ "). Install one and ensure it is on your PATH.\n"
  withCopy ctx name (if cpp then id else cSnippet) (copyFailure lang) fun path =>
    buildRun ctx binary fun exe => cmd compilers [std, "-Wall", "-Wextra", path, "-o", exe] missing

/-- Keep the spelling of the script argument. For example, `sub/a.hs` is
    passed as-is with cwd `sub`; the interpreter does not receive `a.hs`. -/
private def scriptDir (path : String) : String :=
  let dir := "/".intercalate (path.splitOn "/").dropLast
  if dir.isEmpty && path.startsWith "/" then "/" else dir

private def haskell (ctx : Context) : Plan :=
  let missing := "Error: Haskell support requires the `runghc` executable. Install the GHC toolchain " ++
     "from https://www.haskell.org/ghc/ (or via ghcup) and ensure `runghc` is on your PATH.\n"
  let run := fun path dir =>
    { (cmd ["runghc"] [path] missing (runInput ctx)) with cwd := some dir }
  match ctx.source with
  | .file path => { cmds := [run path (scriptDir path)] }
  | _ =>
    let path := inDir ctx.tempDir "snippet.hs"
    { files := [("snippet.hs", bytes (if ctx.text.endsWith "\n" then ctx.text else ctx.text ++ "\n"))],
      cmds := [run path ctx.tempDir] }

/-- These drivers accept the user's file as an argument. Launching the tool
    comes before it attempts to open that file. Keep relative imports intact. -/
private def withScript (ctx : Context) (name : String) (render : String → String)
    (stages : String → List Cmd) : Plan :=
  match ctx.source with
  | .file path =>
    let arg := if path.startsWith "-" || path.startsWith "@" then "./" ++ path else path
    { cmds := stages arg }
  | _ =>
    { files := [(name, bytes (render ctx.text))], cmds := stages (inDir ctx.tempDir name) }

private def need (lang tool kind install : String) (subject : String := "it") : String :=
  "Error: " ++ lang ++ " support requires the `" ++ tool ++ "` " ++ kind ++
    ". Install " ++ install ++ " and ensure " ++ subject ++ " is on your PATH.\n"

private def rust (ctx : Context) : Plan :=
  withScript ctx "main.rs" id fun src =>
    buildRun ctx "run_rust_binary" fun exe =>
      cmd ["rustc"] ["--edition=2021", "--crate-name", "run_snippet", src, "-o", exe]
        (need "Rust" "rustc" "executable" "it via Rustup")

/-- The Go driver runs the basename in the lexical parent, without module
    resolution. In particular "x.go" and "./x.go" have different parents. -/
private def goPlan (ctx : Context) : Plan :=
  let (path, files) := match ctx.source with
    | .file p => (p, [])
    | _ => (inDir ctx.tempDir "main.go", [("main.go", bytes
        (if ctx.text.endsWith "\n" then ctx.text else ctx.text ++ "\n"))])
  let name := ((path.splitOn "/").filter (fun s => s != "" && s != ".")).getLast?.getD path
  let dir := if path == "/" then "/" else scriptDir path
  let missing := failed ("failed to invoke /usr/local/go/bin/go to run " ++ path)
  { files, cmds := [{programs := ["go"], args := ["run", name], missing,
                     cwd := some dir, env := [("GO111MODULE", "off")], stdinMode := runInput ctx}] }

private def missingInput (_src _dst reason : String) : String :=
  "Error: " ++ reason ++ "\n"

def nativeExtension (source : Source) (suffix : String) : Bool :=
  match source with
  | .file p => let last := (p.splitOn "/").getLast?.getD ""
               last.endsWith suffix && last != suffix
  | _ => false

private def nim (ctx : Context) : Plan :=
  let stages := fun src =>
    buildRun ctx "run_nim_binary" fun exe =>
      cmd ["nim"] ["c", "--nimcache:" ++ inDir ctx.tempDir "nimcache", "--out:" ++ exe, src]
        (need "Nim" "nim" "executable" "it from https://nim-lang.org/install.html")

  if nativeExtension ctx.source ".nim" then withScript ctx "main.nim" id stages
  else withCopy (textRead := true) ctx "main.nim" id missingInput stages

private def zig (ctx : Context) : Plan :=
  let render := fun s => if (tight s).contains "fnmain(" then s else
    "const std = @import(\"std\");\npub fn main() !void {\n" ++ s ++ "\n}\n"
  let stages := fun src =>
    buildRun ctx "run_zig_binary" fun exe =>
      cmd ["zig"] ["build-exe", src, "-femit-bin=" ++ exe, "--cache-dir", inDir ctx.tempDir "zig-cache"]
        (need "Zig" "zig" "executable" "it from https://ziglang.org/download/")

  if nativeExtension ctx.source ".zig" then withScript ctx "main.zig" id stages
  else withCopy (textRead := true) ctx "main.zig" render missingInput stages

private def swift (ctx : Context) : Plan :=
  withScript ctx "snippet.swift" id fun src =>
    [cmd ["swift"] [src] (need "Swift" "swift" "executable"
      "Xcode command-line tools or the Swift toolchain from https://www.swift.org/download/" "`swift`")
      (runInput ctx)]

private def crystal (ctx : Context) : Plan :=
  withScript ctx "snippet.cr" id fun src =>
    [cmd ["crystal"] ["run", src]
      (need "Crystal" "crystal" "executable" "it from https://crystal-lang.org/install/") (runInput ctx)]

/-- javac and kotlinc copy file inputs by basename (no user-provided parent
    components become part of a temporary file name). -/
private def copiedName (ctx : Context) (fallback : String) : String :=
  match ctx.source with
  | .file path =>
    let names := (path.splitOn "/").filter fun p => !p.isEmpty && p != "."
    match names.getLast? with
    | some name => if name == ".." then fallback else name
    | none => fallback
  | _ => fallback

private def jvmMissing (lang : String) : String :=
  need lang "java" "runtime" "a JDK from https://adoptium.net/ or your vendor of choice"

private def kotlin (ctx : Context) : Plan :=
  let name := copiedName ctx (if (tight ctx.text).contains "funmain(" then "Main.kt" else "snippet.kts")
  let missing := need "Kotlin" "kotlinc" "compiler" "it from https://kotlinlang.org/docs/command-line.html"
  withCopy ctx name id (copyFailure "Kotlin") fun src =>
    if name.endsWith ".kts" then [cmd ["kotlinc"] ["-script", src] missing (runInput ctx)]
    else
      let jar := inDir ctx.tempDir "run_kotlin.jar"
      [cmd ["kotlinc"] [src, "-include-runtime", "-d", jar] missing,
       cmd ["java"] ["-jar", jar] (jvmMissing "Kotlin") (runInput ctx)]

private def javaIdent (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '$'

private def typeWord (w : String) : Bool :=
  ["class", "enum", "record", "interface"].contains w

private def findJavaType : List String → Option String
  | [] => none
  | w :: tail => if typeWord w then tail.head? else findJavaType tail

private def javaType (s : String) : Option String :=
  let ws := ((s.map fun c => if javaIdent c then c else ' ').splitOn " ").filter (!·.isEmpty)
  let pub := (ws.dropWhile (· != "public")).dropWhile
    (fun w => ["public", "final", "abstract", "sealed", "strictfp"].contains w)
  match pub with
  | k :: n :: _ => if typeWord k then some n else findJavaType ws
  | _ => findJavaType ws

private def javaPackage (s : String) : String :=
  match (s.splitOn "\n").find? (fun l => l.trimAsciiStart.startsWith "package ") with
  | none => ""
  | some line =>
    let name := tight (((line.trimAsciiStart.drop 8).toString.splitOn ";").headD "")
    if !name.isEmpty && name.toList.all (fun c => javaIdent c || c == '.') then name ++ "." else ""

private def java (ctx : Context) : Plan :=
  let ty := javaType ctx.text
  let name := copiedName ctx (ty.getD "Main" ++ ".java")
  let cls := ty.getD (if name.endsWith ".java" then (name.dropEnd 5).toString else "Main")
  let render := fun s => if ty.isSome then s else
    let body := if (tight s).contains "staticvoidmain(" then s
      else "public static void main(String[] args) throws Exception {\n" ++ s ++ "\n}"
    "public class Main {\n" ++ body ++ "\n}\n"
  withCopy ctx name render (copyFailure "Java") fun src =>
    [cmd ["javac"] ["-d", ctx.tempDir, src] (need "Java" "javac" "compiler"
       "the JDK from https://adoptium.net/ or your vendor of choice"),
     cmd ["java"] ["-cp", ctx.tempDir, javaPackage ctx.text ++ cls] (jvmMissing "Java") (runInput ctx)]

private def csProject : String :=
  "<Project Sdk=\"Microsoft.NET.Sdk\">\n  <PropertyGroup>\n" ++
    "    <TargetFramework>net8.0</TargetFramework>\n    <OutputType>Exe</OutputType>\n" ++
    "    <ImplicitUsings>enable</ImplicitUsings>\n" ++
    "    <EnableDefaultCompileItems>false</EnableDefaultCompileItems>\n  </PropertyGroup>\n" ++
    "  <ItemGroup><Compile Include=\"Program.cs\" /></ItemGroup>\n</Project>\n"

private def csharp (ctx : Context) : Plan :=
  -- Include Program.cs explicitly. If the file input is absent, the SDK
  -- would diagnose it during build; an absent CLI is diagnosed first.
  let inputs := match ctx.source with
    | .file _ => ctx.fileData.toList.map fun data => ("Program.cs", data)
    | _ => [("Program.cs", bytes ctx.text)]
  let proj := "RunKit.csproj"
  let outDir := inDir ctx.tempDir "build"
  let missing := need "C#" "dotnet" "CLI" "the .NET SDK from https://dotnet.microsoft.com/download" "`dotnet`"
  { files := (proj, bytes csProject) :: inputs
    cmds := [cmd ["dotnet"] ["build", inDir ctx.tempDir proj, "--nologo", "-o", outDir] missing,
             cmd ["dotnet"] [inDir outDir "RunKit.dll"] missing (runInput ctx)] }

private def invalidBase : Source → Bool
  | .file p =>
    match ((p.splitOn "/").filter fun n => !n.isEmpty && n != ".").getLast? with
    | none | some ".." => true
    | _ => false
  | _ => false

def plan (ctx : RunKit.Types.Context) : Plan :=
  match ctx.lang with
  | "c" => cFamily ctx false
  | "cpp" => cFamily ctx true
  | "haskell" => haskell ctx
  | "rust" => rust ctx
  | "go" => goPlan ctx
  | "nim" => nim ctx
  | "zig" => zig ctx
  | "kotlin" => if invalidBase ctx.source then {error := some "Error: invalid Kotlin source path\n"} else kotlin ctx
  | "java" => if invalidBase ctx.source then {error := some "Error: invalid Java source path\n"} else java ctx
  | "csharp" => csharp ctx
  | "swift" => swift ctx
  | "crystal" => crystal ctx
  | lang => { error := some ("Error: Unsupported compiled language: " ++ lang ++ "\n") }

end RunKit.Compiled
