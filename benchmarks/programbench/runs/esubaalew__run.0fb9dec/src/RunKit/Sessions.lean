import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import RunKit.Types
import RunKit.Host
import RunKit.Input
import RunKit.Scratch
import RunKit.Capture
import RunKit.Runner
namespace RunKit.Sessions
open RunKit.Types RunKit.Host RunKit.Capture LojitaCtx.Posix

/-- Each language gets a private directory and a log of the snippets
    accepted so far. Failed snippets do not enter the log. -/
structure Workspace where
  temp : RunKit.Scratch.Temp
  program : String := ""
  previous : Output := {}

abbrev Store := List (String × Workspace)

def release (ws : Store) :=
  cycle (R := Unit) ws fun pending =>
    route <| match pending with
      | [] => .inl (liftR (pure (.inr ())))
      | (_, w) :: rest => .inr ((RunKit.Scratch.remove w.temp).map fun _ => .inl rest)

def reset (ws : Store) (name : String) :=
  let (old, rest) := ws.partition fun p => p.1 == name
  (release old).map fun _ => rest

private def acquire (ws : Store) (lang : String) :=
  match ws.lookup lang with
  | some w => route (.inl (liftR (pure (Except.ok w))))
  | none =>
    let stem := if ["rust","c"].contains lang then ".tmp" else "run-" ++ lang ++ "-repl"
    route (.inr ((RunKit.Scratch.createNamed stem (lang ++ " session")).map (fun r =>
      r.map fun t => {temp := t : Workspace})))

private def stripPrior (s prior : String) :=
  if s.startsWith prior then (s.drop prior.length).toString else s

private def newline (s : String) := if s.isEmpty || s.endsWith "\n" then s else s ++ "\n"

def display (o : Output) (ms : Nat) :=
  let status := if o.rc == 0 then "" else
    "[exit code " ++ toString o.rc ++ "] (" ++ toString ms ++ "ms)\n"
  newline o.out ++ newline o.err ++ status

private def assign (s : String) :=
  (((((s.replace "==" "").replace "!=" "").replace ">=" "").replace "<=" "").replace ":=" "").contains '='

private def pythonExpression (s : String) : Bool :=
  !s.contains '\n' && !s.contains ';' && !s.contains '#' && !assign s &&
  !["print(", "print ", "import ", "from ", "def ", "class ", "async ", "if ", "while ",
    "for ", "try:", "with ", "raise ", "assert ", "return ", "del ", "global ", "pass",
    "yield ", "nonlocal "].any (fun k => s.startsWith k)

-- Only expressions need a display operation. In particular assignments and
-- multi-line suites must be replayed verbatim, with indentation intact.
private def appendCode (lang base code : String) (tryDisplay : Bool) : String :=
  let s := trimName code
  let fragment :=
    if !tryDisplay then code else
    match lang with
    | "python" =>
      if pythonExpression s then "__run_value = (" ++ s ++ ")\nprint(repr(__run_value))" else code
    | "perl" =>
      if s.endsWith ";" || s.endsWith "}" then code
      else if s.startsWith "my " || s.startsWith "use " then code ++ ";"
      else "print scalar(" ++ s ++ "), \"\\n\";"
    | "c" | "cpp" | "rust" =>
      if s.endsWith ";" || s.endsWith "}" || s.startsWith "#" then code
      else if lang == "rust" then "println!(\"{:?}\", " ++ s ++ ");"
      else if lang == "cpp" then "std::cout << (" ++ s ++ ") << std::endl;"
      else "RUN_DISPLAY((" ++ s ++ "));"
    | "go" =>
      if s.contains ":=" || s.startsWith "var " || s.startsWith "fmt." || s.endsWith "}" then code
      else "fmt.Println(" ++ s ++ ")"
    | _ => code
  base ++ fragment ++ "\n"

private def interpreter (w : Workspace) (name src : String) (programs : List String)
    (relative := false) : Plan :=
  let dir := w.temp.path
  let arg := if relative then name else dir ++ "/" ++ name
  { files := [(name, bytes src)],
    cmds := [{programs, args := [arg], stdinMode := .empty, cwd := some dir}] }

private def cHeader : String :=
  "#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n" ++
  "#define RUN_DISPLAY(v) printf(_Generic((v), char*: \"%s\\n\", const char*: \"%s\\n\", " ++
  "double: \"%.17g\\n\", float: \"%.17g\\n\", long: \"%ld\\n\", unsigned: \"%u\\n\", " ++
  "long long: \"%lld\\n\", default: \"%d\\n\"), (v))\n"

private def cppHeader : String :=
  "#include <iostream>\n#include <string>\n#include <vector>\n#include <cmath>\nusing namespace std;\n"

private def nativeProgram (lang : String) (w : Workspace) (program : String) : Plan :=
  let dir := w.temp.path
  let name := if lang == "rust" then "session.rs" else "main." ++ lang
  let body := if lang == "rust" then
      let lines := (program.splitOn "\n").dropLast.map (fun x => "    " ++ x ++ "\n")
      "\n\n\n\n\n\n\nfn main() {\n" ++ String.join lines ++ "}\n"
    else (if lang == "c" then cHeader else cppHeader) ++ "int main() {\n" ++ program ++ "return 0;\n}\n"
  let p := RunKit.Runner.plan {lang, text := body, source := .code body, tempDir := dir}
  let adapt := fun (c : Cmd) =>
    {c with args := c.args.map (fun a => if a == dir ++ "/main.rs" then dir ++ "/" ++ name else a),
            stdinMode := .empty, cwd := some dir, missing := if lang == "rust" then
              c.missing.replace "compiled binary" "compiled Rust session binary" else c.missing}
  { p with files := [(name, bytes body)], cmds := p.cmds.map adapt }

private def programPlan (lang : String) (w : Workspace) (program : String) : Plan :=
  match lang with
  | "python" => interpreter w "session.py" ("\n\n\n" ++ program) ["python3","python"]
  | "bash" => interpreter w "session.sh" ("#!/usr/bin/env bash\nset -e\n" ++ program) ["bash"]
  | "perl" => interpreter w "session.pl" ("use strict;\nuse warnings;\n\n\n" ++ program) ["perl"] true
  | "c" | "cpp" | "rust" => nativeProgram lang w program
  | "go" =>
    let src := "package main\nimport \"fmt\"\nfunc main(){\n" ++ program ++ "}\n"
    RunKit.Runner.plan {lang, text := src, source := .code src, tempDir := w.temp.path}
  | "javascript" =>
    {cmds := [{
      programs := ["node"], args := ["-e", program], stdinMode := .empty,
      missing := ("Error: failed to start javascript session\n\nCaused by:\n" ++
        "    0: failed to start node REPL\n    1: No such file or directory (os error 2)\n") }]}
  | "typescript" =>
    {cmds := [{
      programs := ["deno"], args := ["eval",program], stdinMode := .empty,
      missing := ("Error: failed to start typescript session\n\nCaused by:\n" ++
        "    failed to invoke Deno to check its version because 'deno' was not found in PATH. " ++
        "Install Deno from https://deno.land/manual/getting_started/installation " ++
        "or ensure the binary is available on your PATH.\n") }]}
  | _ => RunKit.Runner.plan {lang, text := program, source := .code program, tempDir := w.temp.path}

private def candidate (dirs : List String) (lang : String) (w : Workspace) (line : String) :=
  cycle (R := String × Result) true fun first =>
    let src := appendCode lang w.program line first
    (RunKit.Capture.run dirs w.temp (programPlan lang w src)).map fun r =>
      match r with
      | .ok output =>
        -- Some apparent expressions turn out to be statements. Retry
        -- verbatim when an added display operation failed.
        if first && output.rc != 0 && lang == "python" &&
           src != appendCode lang w.program line false then .inl false
        else .inr (src, r)
      | .error _ => .inr (src, r)

def submit (dirs : List String) (ws : Store) (lang line : String) :=
  (acquire ws lang).bind fun acquired => route <| match acquired with
    | .error msg => .inl (liftR (pure (ws, Except.error msg)))
    | .ok w =>
      let rest := ws.filter (·.1 != lang)
      .inr <| (liftR clock).bind fun start =>
        (candidate dirs lang w line).bind fun (src,r) =>
          (liftR clock).map fun stop =>
            match r with
            | .error msg => ((lang,w) :: rest, Except.error msg)
            | .ok o =>
              let delta := {o with out := stripPrior o.out w.previous.out,
                                   err := stripPrior o.err w.previous.err}
              let w' := if o.rc == 0 then {w with program := src, previous := o} else w
              ((lang,w') :: rest, Except.ok (display delta ((stop-start)/1000000)))

/-- :load is a standalone file run, not a mutation of the current log. -/
def load (dirs : List String) (lang path : String) :=
  let src := Source.file path
  let copy := ["c","cpp","java","kotlin","csharp","nim","zig"].contains lang
  (RunKit.Input.get src copy).bind fun payload =>
    (RunKit.Scratch.create lang).bind fun scratch =>
      route <| match scratch with
      | .error msg => .inl (liftR (pure (Except.error msg)))
      | .ok t =>
        let p : Plan := match payload with
          | .ok d => RunKit.Runner.plan {
            lang, source := src, text := d.text, fileData := d.fileData,
            fileIssue := d.fileIssue, tempDir := t.path}
          | .error e => {error := some e}
        .inr <| (liftR clock).bind fun start =>
          (RunKit.Capture.run dirs t p).bind fun r =>
            (liftR clock).bind fun stop =>
              (RunKit.Scratch.remove t).map fun _ => r.map fun o =>
                display o ((stop-start)/1000000)

end RunKit.Sessions
