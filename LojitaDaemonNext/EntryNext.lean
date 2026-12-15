import LojitaDaemonNext.DriverNext
import LojitaDaemonNext.ServerDaemonNext
import LojitaDaemonNext.WorkerPoolNext

namespace LojitaDaemonNext.EntryNext
open System LojitaSys.Resource.ElementSpec
open LojitaDaemonNext.Kernel LojitaDaemonNext.DriverNext
open LojitaDaemonNext.ServerDaemonNext LojitaDaemonNext.WorkerPoolNext

/-- Unified `lojita-lean4d` entrypoint accepting an optional NixOS-generation-linked custom
    `EvictStrategy Snapshot`. Keeps all 15 base daemon modules cached across `nixos-rebuild` runs. -/
def runMain (customEvict? : Option (String × EvictStrategy Snapshot)) (args : List String) : IO UInt32 := do
  if let some (nm, strat) := customEvict? then
    registerCustomEvictStrategy nm strat
  match args with
  | "--worker" :: rest =>
    let sockPath : FilePath := FilePath.mk (rest[0]?.getD ".lojita/workers/w0.sock")
    let casDir   : FilePath := FilePath.mk (rest[1]?.getD ".lojita/cas")
    let libPath  : FilePath := FilePath.mk (rest[2]?.getD ".lake/build/lib/lean")
    let host ← mkKernelServerHost casDir libPath
    runKernelServerForever host sockPath none
  | "--unsafe-single-no-cgroup" :: rest =>
    let sockPath : FilePath := FilePath.mk (rest[0]?.getD ".lojita/lean4d.sock")
    let casDir   : FilePath := FilePath.mk (rest[1]?.getD ".lojita/cas")
    let libPath  : FilePath := FilePath.mk (rest[2]?.getD ".lake/build/lib/lean")
    let pidPath  : FilePath := sockPath.withExtension "pid"
    let host ← mkKernelServerHost casDir libPath
    runKernelServerForever host sockPath (some pidPath)
  | _ =>
    let sockPath : FilePath := FilePath.mk (args[0]?.getD ".lojita/lean4d.sock")
    let casDir   : FilePath := FilePath.mk (args[1]?.getD ".lojita/cas")
    let libPath  : FilePath := FilePath.mk (args[2]?.getD ".lake/build/lib/lean")
    let pidPath  : FilePath := sockPath.withExtension "pid"
    let selfExe ← IO.appPath
    runPoolCoordinatorForever selfExe sockPath casDir libPath (some pidPath)

end LojitaDaemonNext.EntryNext
