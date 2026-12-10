import RunKit.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
namespace RunKit.Repl

open RunKit.Types LojitaCtx.Posix LojitaCtx.Io

private def native (exe : String) (alternates args : List String := []) : Plan :=
  let names := exe :: alternates
  { cmds := [{
      programs := names, args := args, stdinMode := .inheritFd
      missing := "Cannot start an interactive interpreter (tried " ++
        String.intercalate ", " names ++ ").\n" }] }

/-- A single foreground terminal session, not one process per expression.
    Names and arguments are fixed separately; PATH lookup belongs to the plan runner.
    A missing configured interpreter reports a launch failure; a nonzero exit is
    not evidence that the user's input should be executed a second time. -/
def nativePlan? : String → Option Plan
  | "bash"       => some (native "bash" [] ["-i"])
  | "cpp"        => some (native "cling" ["clang-repl"])
  | "crystal"    => some (native "crystal" [] ["i"])
  | "csharp"     => some (native "csharprepl" ["csharp", "dotnet-script"])
  | "elixir"     => some (native "iex")
  | "groovy"     => some (native "groovysh")
  | "haskell"    => some (native "ghci")
  | "java"       => some (native "jshell")
  | "javascript" => some (native "node" ["nodejs"] ["-i"])
  | "julia"      => some (native "julia" [] ["-i"])
  | "kotlin"     => some (native "kotlinc" [] ["-Xrepl"])
  | "lua"        => some (native "lua" ["lua5.4", "lua5.3"] ["-i"])
  | "nim"        => some (native "nim" [] ["secret"])
  | "perl"       => some (native "perl" [] ["-d", "-e", "0"])
  | "php"        => some (native "php" [] ["-a"])
  | "python"     => some (native "python3" ["python"] ["-i"])
  | "r"          => some (native "R" [] ["--vanilla"])
  | "ruby"       => some (native "irb")
  | "rust"       => some (native "evcxr")
  | "swift"      => some (native "swift" [] ["repl"])
  | "typescript" => some (native "deno" [] ["repl"])
  | _            => none

private def fdIo : .fdIoCap ∈ CoreCaps := .head _

inductive Prompt where
  | choose
  | lines (fixed : Option String)

private def Prompt.text : Prompt → String
  | .choose             => "Language [Enter: python, :auto for independent lines, :help, :quit]: "
  | .lines none         => "auto (line)> "
  | .lines (some name)  => name ++ " (line)> "

private def lineHelp : String :=
  "Each line is a separate program. :lang NAME opens a session, :line NAME fixes a line language, " ++
  ":auto detects each line, :quit exits.\n"

/-- Exactly one owner of input at a time. The active case holds the *remaining*
    callback machine; it never calls the callback factory again to run its next step. -/
inductive Session (S T : Type) where
  | done (status : UInt32)
  | message (writer : WriteProgress) (next : Session S T)
  | reading (mode : Prompt) (last : UInt32) (rev : Bytes)
  | interpreter (child : PosixMachine CoreCaps S UInt32) (back : Option Prompt)
  | program (child : PosixMachine CoreCaps T UInt32) (back : Option Prompt)

private def say (msg : String) (next : Session S T) : Session S T :=
  if msg.isEmpty then next
  else .message (.ready { fd := 2, remaining := bytes msg }) next

private def resumeAt (mode : Option Prompt) (status : UInt32) (msg : String := "") :
    Session S T :=
  match mode with
  | none   => say msg (.done status)
  | some m => say (msg ++ m.text) (.reading m status [])

private def linesAt (name : Option String) (status : UInt32) (eof : Bool) : Session S T :=
  if eof then .done status else resumeAt (some (.lines name)) status lineHelp

private def openLanguage (runPlan : Plan → PosixMachine CoreCaps S UInt32)
    (name : String) (back : Option Prompt) (last : UInt32) (eof : Bool) : Session S T :=
  match nativePlan? name with
  | some plan => .interpreter (runPlan plan) back
  | none => linesAt (some name) last eof

private def controlWords (s : String) : String × String :=
  let cs := s.toList
  let word := fun (c : Char) => !c.isWhitespace
  (String.ofList (cs.takeWhile word),
   String.ofList ((cs.dropWhile word).dropWhile Char.isWhitespace))

private def onLine (canonical : String → Option String) (detect : String → String)
    (runPlan : Plan → PosixMachine CoreCaps S UInt32)
    (batch : String → String → PosixMachine CoreCaps T UInt32)
    (mode : Prompt) (last : UInt32) (input : Bytes) (eof : Bool) : Session S T :=
  let back := if eof then none else some mode
  match String.fromUTF8? input.toByteArray with
  | none => resumeAt back 2 "Input is not valid UTF-8.\n"
  | some source =>
    -- Only the selector and control words are trimmed, never batch source.
    let trimmed := source.trimAscii.toString
    let launch := fun (name : String) =>
      -- A session selected at startup exits with the interpreter's status. From a
      -- line prompt it is an excursion: after the child exits one can switch again.
      openLanguage runPlan name (match mode with | .choose => none | .lines _ => back) last eof
    let selectName := fun (raw : String) (lineOnly : Bool) =>
      match canonical raw with
      | none => resumeAt back 2 "Unknown language.\n"
      | some name => if lineOnly then linesAt (some name) last eof else launch name
    match controlWords trimmed with
    | (":quit", "") => .done last
    | (":auto", "") => linesAt none last eof
    | (":help", "") => resumeAt back last lineHelp
    | (":lang", "") | (":line", "") => resumeAt back 2 "Expected a language name.\n"
    | (":lang", name) => selectName name false
    | (":line", name) => selectName name true
    | (":quit", _) | (":auto", _) | (":help", _) => resumeAt back 2 "Unexpected argument.\n"
    | _ =>
      match mode with
      | .choose =>
        if trimmed.isEmpty then
          if eof then .done last else launch "python"
        else selectName trimmed false
      | .lines fixed =>
        if trimmed.isEmpty then resumeAt back last
        else
          match fixed <|> (canonical (detect source)) with
          | some name => .program (batch name source) back
          | none => resumeAt back 2 "Could not detect a supported language; use :line NAME.\n"

private def advance (m : PosixMachine CoreCaps U UInt32)
    (more : PosixMachine CoreCaps U UInt32 → Session S T) (back : Option Prompt) :
    FreeSys CoreCaps (Session S T ⊕ UInt32) := do
  match ← m.step m.init with
  | .inl s => return .inl (more { m with init := s })
  | .inr rc =>
    match back with
    | none => return .inr rc
    | some prompt => return .inl (resumeAt (some prompt) rc)

private def sessionStep (canonical : String → Option String) (detect : String → String)
    (runPlan : Plan → PosixMachine CoreCaps S UInt32)
    (batch : String → String → PosixMachine CoreCaps T UInt32) :
    Session S T → FreeSys CoreCaps (Session S T ⊕ UInt32)
  | .done rc => .pure (.inr rc)
  | .interpreter m back => advance m (fun m' => .interpreter m' back) back
  | .program m back => advance m (fun m' => .program m' back) back
  | .message w next =>
    match writeStep fdIo w with
    | .done (.ok (), _) => .pure (.inl next)
    | .done _ => .pure (.inr 1)
    | .ask op h k => .step op h (fun r => .pure (.inl (.message (k r) next)))
  | .reading mode last rev => do
    -- Do not read past a selector or program line: the next byte might belong
    -- to a just-launched interpreter/program, not to this machine. Accumulate
    -- bytes in reverse so even a fragmented UTF-8 line takes linear work.
    let r ← FreeSys.call (PolyOp.observe (.stream 0 1 none)).toSys fdIo
    let line := onLine canonical detect runPlan batch mode last
    match r with
    | .ok packed =>
      match packed.data.toList with
      | [] => if rev.isEmpty then return .inr last
              else return .inl (line rev.reverse true)
      | [b] => if b == 10 then return .inl (line ((b :: rev).reverse) false)
               else return .inl (.reading mode last (b :: rev))
      | _ => return .inl (resumeAt none 1 "Invalid terminal read length.\n")
    | .err .EINTR => return .inl (.reading mode last rev)
    | .err _ | .wouldBlock _ => return .inl (resumeAt none 1 "Cannot read terminal input.\n")

/-- Entry point for a blocking terminal (the caller performs the tty check).
    An explicit language starts immediately. Without one, Enter at the language
    selector starts native Python; a name selects that language; :auto opts in
    to per-line detection. Native input/output, prompts and exit commands are
    the interpreter's own. The runner must keep the child on the foreground tty.

    In line mode `batch canonicalName source` receives the original UTF-8 line,
    including a terminator if present. There is no source replay or synthetic
    expression printer. EOF or :quit returns the last status (initially 0). -/
def repl {S T : Type} (lang : Option String) (canonical : String → Option String)
    (detect : String → String) (runPlan : Plan → PosixMachine CoreCaps S UInt32)
    (batch : String → String → PosixMachine CoreCaps T UInt32) :
    PosixMachine CoreCaps (Session S T) UInt32 :=
  { init := match lang with
      | none => resumeAt (some .choose) 0
      | some raw =>
        match canonical raw with
        | none => resumeAt none 2 "Unknown language.\n"
        | some name => openLanguage runPlan name none 0 false
    step := sessionStep canonical detect runPlan batch }

private theorem bind_toPrefix {A B C : Type} (p : FreeSys CoreCaps A)
    (k : A → FreeSys CoreCaps B) (finish : B → Prefix CoreCaps C)
    (direct : A → Prefix CoreCaps C) (h : ∀ a, (k a).toPrefix finish = direct a) :
    (p.bind k).toPrefix finish = p.toPrefix direct := by
  induction p with
  | pure a => exact h a
  | step op allowed _ ih => exact congrArg (Prefix.ask op allowed) (funext ih)

private theorem native_observeFrom (lang : Option String) (canonical : String → Option String)
    (detect : String → String) (runPlan : Plan → PosixMachine CoreCaps S UInt32)
    (batch : String → String → PosixMachine CoreCaps T UInt32)
    (m : PosixMachine CoreCaps S UInt32) (n : Nat) (s : S) :
    (repl lang canonical detect runPlan batch).observeFrom n
        (.interpreter { m with init := s } none) = m.observeFrom n s := by
  induction n generalizing s with
  | zero =>
    rw [PosixMachine.observeFrom, PosixMachine.observeFrom]
    rw [show (repl lang canonical detect runPlan batch).step
            (.interpreter { m with init := s } none) =
          (m.step s).bind (fun
            | .inl s' => .pure (.inl (.interpreter { m with init := s' } none))
            | .inr rc => .pure (.inr rc)) from rfl]
    cases h : m.step s with
    | pure a => cases a <;> rfl
    | step => rfl
  | succ n ih =>
    apply bind_toPrefix
    intro a
    cases a with
    | inl s' => exact ih s'
    | inr _ => rfl

/-- An explicit native session has exactly the runner's finite POSIX observations,
    including terminal reads/writes, intermediate suspensions and exit status. -/
theorem repl_native_observe (raw name : String) (canonical : String → Option String)
    (detect : String → String) (runPlan : Plan → PosixMachine CoreCaps S UInt32)
    (batch : String → String → PosixMachine CoreCaps T UInt32) (plan : Plan)
    (hc : canonical raw = some name) (hp : nativePlan? name = some plan) (n : Nat) :
    (repl (some raw) canonical detect runPlan batch).observe n = (runPlan plan).observe n := by
  have start : (repl (some raw) canonical detect runPlan batch).init =
      .interpreter (runPlan plan) none := by simp [repl, hc, openLanguage, hp]
  rw [PosixMachine.observe, start]
  exact native_observeFrom (some raw) canonical detect runPlan batch (runPlan plan) n (runPlan plan).init

end RunKit.Repl
