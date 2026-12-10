import LojitaDaemonNext.ServerDaemonNext
import LojitaDaemonNext.WorkerPoolNext

open System LojitaDaemonNext.ServerDaemonNext LojitaDaemonNext.WorkerPoolNext

def main (args : List String) : IO UInt32 := do
  match args with
  | "--worker" :: rest =>
    let sockPath : FilePath := FilePath.mk (rest[0]?.getD ".lojita/workers/w0.sock")
    let casDir   : FilePath := FilePath.mk (rest[1]?.getD ".lojita/cas")
    let libPath  : FilePath := FilePath.mk (rest[2]?.getD ".lake/build/lib/lean")
    let host ← mkKernelServerHost casDir libPath
    runKernelServerForever host sockPath none
  | _ =>
    let sockPath : FilePath := FilePath.mk (args[0]?.getD ".lojita/kerneld.sock")
    let casDir   : FilePath := FilePath.mk (args[1]?.getD ".lojita/cas")
    let libPath  : FilePath := FilePath.mk (args[2]?.getD ".lake/build/lib/lean")
    let pidPath  : FilePath := sockPath.withExtension "pid"
    let cfg ← readPoolConfig
    if cfg.numWorkers == 0 then
      let host ← mkKernelServerHost casDir libPath
      runKernelServerForever host sockPath (some pidPath)
    else
      let selfExe ← IO.appPath
      runPoolCoordinatorForever selfExe sockPath casDir libPath (some pidPath)
