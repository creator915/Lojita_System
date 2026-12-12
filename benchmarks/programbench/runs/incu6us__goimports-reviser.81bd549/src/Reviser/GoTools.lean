import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Reviser.Platform
namespace Reviser.GoTools
open LojitaCtx.Posix LojitaCtx.Io Reviser.Platform

/-- Direct, non-shell invocation of the Go toolchain. The child reads either a
    complete translation unit (gofmt) or empty input (go list). -/
def invoke (program : String) (argv : List String) (input : Bytes)
    (dir : Option String := none) : Sys (Nat × String) := do
  let .ok (client,server) ← FreeSys.call (PolyOp.acquire (.socketPair false false true)).toSys hNet
    | return (127, "cannot create socket pair")
  let .ok (rd,wr) ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo
    | closeFd client
      closeFd server
      return (127, "cannot create input pipe")
  let spec : SpawnSpec := {
    program := b program
    argv := (program :: argv).map b
    fdMap := [(rd,0),(server,1),(server,2)]
    cwd := dir.map b
  }
  let res ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
  closeFd server
  closeFd rd
  let .ok proc := res
    | closeFd client
      closeFd wr
      return (127, "cannot start " ++ program)
  if !input.isEmpty then
    let _ ← buffered ((writeAll hIo {fd := wr, remaining := input}).map Prod.fst)
  closeFd wr
  let output ← readFd client
  closeFd client
  let status ← FreeSys.call (PolyOp.observe (.childReap proc false)).toSys hProc
  closeFd proc
  let code := match status with
    | .ok (some {status := .exited x, ..}) => x
    | _ => 1
  return (code, match output with | .ok bytes => str bytes | _ => "")

/-- Naming the pipe makes gofmt parse a complete file, not a fragment. -/
def gofmt (src : String) : Sys (Nat × String) :=
  invoke "/usr/local/go/bin/gofmt" ["/dev/stdin"] (b src)

/-- P: package-to-name map; I: direct import of a target package;
    E: dependency diagnostic with source position. -/
def listTemplate :=
  "{{if .Error}}E{{.Error.Pos}}: {{.Error.Err}}{{if eq (printf \"%v\" .Error.Err) \"import cycle not allowed\"}}: import stack: {{.Error.ImportStack}}{{end}}{{else}}P{{.ImportPath}} {{.Name}}{{end}}" ++
  "{{if not .DepOnly}}{{range .Imports}}\nI{{.}}{{end}}" ++
  "{{range .TestImports}}\nI{{.}}{{end}}{{range .XTestImports}}\nI{{.}}{{end}}{{end}}"

def packages (dir : String) (tags : String := "") : Sys (Nat × String) :=
  let opt := if tags.isEmpty then [] else ["-tags=" ++ tags]
  invoke "/usr/local/go/bin/go" (["list","-e","-test","-deps"] ++ opt ++ ["-f",listTemplate,"."]) [] (some dir)

end Reviser.GoTools
