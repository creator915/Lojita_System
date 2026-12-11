import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import RunKit.Types
import RunKit.Host
import RunKit.Process
import RunKit.Input
import RunKit.Scripts
import RunKit.Compiled
import RunKit.Scratch
namespace RunKit.Runner
open LojitaCtx.Posix RunKit.Types RunKit.Host

def compiled (lang : String) : Bool :=
  ["c", "cpp", "haskell", "rust", "go", "nim", "zig", "kotlin", "java", "csharp",
   "swift", "crystal"].contains lang

def plan (ctx : Context) : Plan :=
  if compiled ctx.lang then RunKit.Compiled.plan ctx else RunKit.Scripts.plan ctx

def drive (dirs : List String) (dir : Fd) (input : String) (p : Plan) :=
  route <| match p.error with
  | some msg => .inl (message 1 "" msg)
  | none => .inr (RunKit.Process.runCommands dirs dir input p.cmds)

def staged (dirs : List String) (ctx : Context) :=
  (RunKit.Scratch.create ctx.lang).bind fun t? => route <| match t? with
    | .error msg => .inl (message 1 "" msg)
    | .ok t =>
      let p := plan {ctx with tempDir := t.path}
      .inr <| ((RunKit.Scratch.stage t p.files).bind fun ready =>
        route <| if ready then .inr (drive dirs t.fd ctx.text p)
          else .inl (message 1 "" "Error: could not stage source files\n")).bind fun code =>
          (RunKit.Scratch.remove t).map (fun _ => code)

def execute (dirs : List String) (lang : String) (src : Source) (data : RunKit.Input.Payload) :=
  let ctx : Context := {lang, source := src, text := data.text, fileData := data.fileData, fileIssue := data.fileIssue, tempDir := ""}
  let p := plan ctx
  let build := ["c","cpp","java","kotlin","rust"].contains lang
  let checkFirst := if lang == "csharp" then findProgram dirs ["dotnet"] else pure (some "")
  (liftR checkFirst).bind fun tool =>
    route <| if (build || !p.files.isEmpty) && tool.isSome then .inr (staged dirs ctx)
      else .inl (drive dirs 0 data.text p)

def request (dirs : List String) (req : RunKit.Types.Request)
    (detect : String → String) (byPath : String → Option String) :=
  let fixed := match req.lang with
    | some s => some s
    | none => if req.noDetect then some "python" else
        match req.source with
        | .file path => some ((byPath path).getD "python")
        | _ => none
  let copy := fixed.any fun lang =>
    ["c", "cpp", "java", "kotlin", "csharp"].contains lang ||
    (["nim", "zig"].contains lang && !RunKit.Compiled.nativeExtension req.source ("." ++ lang))
  (RunKit.Input.get req.source copy).bind fun d => route <| match d with
    | .error e => .inl (message 1 "" e)
    | .ok payload =>
      let lang := match fixed with | some l => l | none => detect payload.text
      .inr (execute dirs lang req.source payload)

end RunKit.Runner
