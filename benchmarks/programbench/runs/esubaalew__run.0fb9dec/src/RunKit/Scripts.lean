import RunKit.Types
namespace RunKit.Scripts

open RunKit.Types

private def single (cmd : Cmd) : Plan := { cmds := [cmd] }

/-- The source and file name are single argv entries, not quoted command fragments.
    Only the stdin case replays the source on the interpreter's input. -/
private def byArgv (src : Source) (cmd : Cmd) (inlineArgs : List String)
    (stdinArgs : List String := ["-"]) (fileArgs : List String := []) : Plan :=
  match src with
  | .code s => single { cmd with args := inlineArgs ++ [s] }
  | .file p => single { cmd with args := fileArgs ++ [p] }
  | .stdin  => single { cmd with args := stdinArgs, stdinMode := .sourceText }

private def launchError (context : String) : String :=
  "Error: " ++ context ++ "\n\nCaused by:\n    No such file or directory (os error 2)\n"

private def withStdinDiagnostic (exe : String) (src : Source) : Cmd :=
  let cmd : Cmd := { programs := [exe] }
  match src with
  | .stdin => { cmd with missing := launchError ("failed to start " ++ exe ++ " for stdin execution") }
  | _      => cmd

private def required (exe diagnostic : String) : Cmd :=
  { programs := [exe], missing := "Error: " ++ diagnostic ++ "\n" }

private def deno (src : Source) : Cmd :=
  let action := match src with
    | .code _ => "run Deno for inline execution"
    | .stdin  => "start Deno for stdin execution"
    | .file _ => "run Deno for file execution"
  required "deno" ("failed to " ++ action ++ " because 'deno' was not found in PATH. " ++
    "Install Deno from https://deno.land/manual/getting_started/installation " ++
    "or ensure the binary is available on your PATH.")

/-- Store only the relative name in files. Pass the absolute script path to the
    interpreter so that finding the script does not depend on its working directory. -/
private def tempScript (ctx : Context) (name src : String) (cmd : Cmd) (input : StdinMode) : Plan :=
  { files := [(name, bytes (if src.endsWith "\n" then src else src ++ "\n"))]
    cmds := [{ cmd with args := cmd.args ++ [ctx.tempDir ++ "/" ++ name], stdinMode := input }] }

/-- The lexical parent, including the distinction between "x.pl" and "./x.pl". -/
private def fileParent (p : String) : String :=
  let parts := (p.splitOn "/").reverse.dropWhile (fun s => s.isEmpty || s == ".")
  let parent := "/".intercalate (parts.drop 1).reverse
  if parent.isEmpty && p.startsWith "/" then "/" else parent

private def perlCmd (dir script : String) : Cmd :=
  { programs := ["perl"], cwd := some dir
    missing := launchError ("failed to execute /usr/bin/perl with script " ++ script) }

private def perlPlan (ctx : Context) : Plan :=
  let name := "snippet.pl"
  let scratch := perlCmd ctx.tempDir (ctx.tempDir ++ "/" ++ name)
  match ctx.source with
  | .code s => tempScript ctx name s scratch .inheritFd
  | .stdin  => tempScript ctx name ctx.text scratch .empty
  | .file p =>
    let dir := fileParent p
    let cmd := perlCmd dir p
    -- The Perl launcher changes to the lexical parent but keeps the original
    -- script argument. An empty parent fails at launch, not inside Perl.
    if dir.isEmpty then { error := some cmd.missing }
    else single { cmd with args := [p] }

private def dartPlan (ctx : Context) : Plan :=
  let cmd := required "dart" ("Dart support requires the `dart` executable. " ++
    "Install the Dart SDK from https://dart.dev/get-dart and ensure `dart` is on your PATH.")
  match ctx.source with
  | .file p => single { cmd with args := ["run", p] }
  | .code s => tempScript ctx "main.dart" s { cmd with args := ["run"] } .inheritFd
  | .stdin  => tempScript ctx "main.dart" ctx.text { cmd with args := ["run"] } .empty

/-- Use a regular script file for piped source with file-oriented CLIs, with
    EOF on program stdin since that source has already been consumed. -/
private def evalOrScript (ctx : Context) (cmd : Cmd) (name : String) : Plan :=
  match ctx.source with
  | .stdin => tempScript ctx name ctx.text cmd .empty
  | src    => byArgv src cmd ["-e"]

def plan (ctx : RunKit.Types.Context) : Plan :=
  match ctx.lang with
  | "bash"       => byArgv ctx.source { programs := ["bash"] } ["-c"] ["-s"]
  | "python"     => byArgv ctx.source { programs := ["python3", "python"] } ["-c"]
  | "javascript" => byArgv ctx.source (withStdinDiagnostic "node" ctx.source) ["-e"]
  | "typescript" => byArgv ctx.source (deno ctx.source)
                      ["eval", "--ext=ts"] ["run", "--ext=ts", "-"] ["run"]
  | "php" =>
    let cmd := required "php" ("PHP support requires the `php` CLI executable. " ++
      "Install PHP and ensure it is on your PATH.")
    byArgv ctx.source cmd ["-r"] [] ["-f"]
  | "perl" => perlPlan ctx
  | "ruby" => byArgv ctx.source (withStdinDiagnostic "ruby" ctx.source) ["-e"]
  | "julia" =>
    let cmd := required "julia" ("Julia support requires the `julia` executable. " ++
      "Install Julia from https://julialang.org/downloads/ and ensure `julia` is on your PATH.")
    byArgv ctx.source cmd ["-e"]
  | "r" =>
    let cmd := required "Rscript" ("R support requires the `Rscript` executable. " ++
      "Install R from https://cran.r-project.org/ and ensure `Rscript` is on your PATH.")
    byArgv ctx.source cmd ["-e"]
  | "groovy" =>
    let cmd := required "groovy" ("Groovy support requires the `groovy` executable. " ++
      "Install it from https://groovy-lang.org/download.html and make sure it is available on your PATH.")
    evalOrScript ctx cmd "snippet.groovy"
  | "lua" =>
    let cmd := required "lua" ("Lua support requires the `lua` executable. " ++
      "Install it from https://www.lua.org/download.html and ensure it is on your PATH.")
    byArgv ctx.source cmd ["-e"]
  | "elixir" =>
    let cmd := required "elixir" ("Elixir support requires the `elixir` executable. " ++
      "Install Elixir from https://elixir-lang.org/install.html and ensure `elixir` is on your PATH.")
    evalOrScript ctx cmd "snippet.exs"
  | "dart" => dartPlan ctx
  | _ => { error := some ("Error: unsupported scripting language: " ++ ctx.lang ++ "\n") }

end RunKit.Scripts
