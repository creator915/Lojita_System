import LojitaDaemonNext.ServerDaemonNext

open System LojitaDaemonNext.ServerDaemonNext

def main (args : List String) : IO UInt32 := do
  let sockPath : FilePath := FilePath.mk (args[0]?.getD ".lojita/kerneld.sock")
  let casDir   : FilePath := FilePath.mk (args[1]?.getD ".lojita/cas")
  let libPath  : FilePath := FilePath.mk (args[2]?.getD ".lake/build/lib/lean")
  let pidPath  : FilePath := sockPath.withExtension "pid"
  let host ← mkKernelServerHost casDir libPath
  runKernelServerForever host sockPath (some pidPath)
