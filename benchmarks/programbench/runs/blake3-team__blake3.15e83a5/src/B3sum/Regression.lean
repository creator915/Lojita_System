import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.Vfs
import LojitaCtx.Posix.Vfs.Graph
import LojitaCtx.Posix.Kernel.State
import LojitaCtx.Posix.Kernel
import B3sum.Types
import B3sum.Digest
import B3sum.Main
namespace B3sum.Regression

open LojitaCtx.Posix B3sum.Types

private def install (m : Machine) (path data : Bytes) : Except Errno (InodeId × Machine) := do
  let (id, t) ← vfsOpenat m.kernel.vfs 1 1 path {create := true}
  return (id, m.setVfs (← inodeWrite t id 0 data))

private def stdfd (m : Machine) (path data : Bytes) (access : Access) : Except Errno (InodeId × Machine) := do
  let (id, m) ← install m path data
  let (_, m) ← m.allocate (.inode id) {access}
  return (id, m)

-- Read and write slices may be as short as one byte, interspersed with EINTR.
private def schedule : List StepSlice :=
  (List.range 512).map fun i => {maxBytes := 1 + i % 5, intrBefore := i % 4 == 0}

private def scenario (argv : List Bytes) (stdin : Bytes) (files : List (Bytes × Bytes))
    (status : UInt32) (stdout stderr : Bytes) : Bool :=
  let run : Except Errno Bool := do
    let m : Machine := {proc := {argv}}
    let (_, m) ← stdfd m (bytes ".input") stdin .readOnly
    let (out, m) ← stdfd m (bytes ".out") [] .writeOnly
    let (err, m) ← stdfd m (bytes ".err") [] .writeOnly
    let m ← files.foldlM (fun s (name, data) => Prod.snd <$> install s name data) m
    let (.done result, endState) := runPrefix (Main.app.observe 512) m schedule | return false
    let o ← inodeRead endState.kernel.vfs out 0 65536
    let e ← inodeRead endState.kernel.vfs err 0 65536
    return result == status && o == stdout && e == stderr && endState.fds.size == 3
  run.toOption.getD false

private def abc := "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85"
private def abcKeyed := "afe3d7ad8d5833d736ab4f589515187829143f7f6fea514659bd53f4eaf74d62"

def streamScenarios : List Bool := [
  scenario [] (bytes "abc") [] 0 (bytes (abc ++ "  -\n")) [],
  scenario [bytes "--keyed", bytes "a"] (List.replicate 32 107) [(bytes "a", bytes "abc")]
    0 (bytes (abcKeyed ++ "  a\n")) [],
  scenario [bytes "--keyed", bytes "a"] (List.replicate 33 107) []
    1 [] (bytes "Error: read more than 32 key bytes from stdin\n"),
  scenario [bytes "-c"] (bytes (abc ++ "  a\r\ninvalid\n" ++ abc ++ "  a"))
    [(bytes "a", bytes "abc")] 1 (bytes "a: OK\na: OK\n")
    (bytes "b3sum: Invalid check line format\nb3sum: WARNING: 1 computed checksum did NOT match\n"),
  scenario [bytes "--no-names", [102,255]] []
    [([102,255], bytes "abc"), (bytes "f�", [])] 0 (bytes (abc ++ "\n")) []
]

-- Nonaligned boundaries between successive update calls, with both serial
-- and parallel evaluation. In particular the first read need not end on a chunk.
def fragmentedTree : Bool :=
  let bs := ((List.range 45191).map fun i => (i % 251).toUInt8).toByteArray
  let st := Digest.init (Digest.derivation "split tree")
  let expected := Digest.xof (Digest.finish (Digest.update st bs)) 61 131
  [0,1,63,64,65,1000,1024,1025,8190,8321,17001,21029].all fun cut =>
    let a := Digest.updateParallel 4 st (bs.extract 0 cut)
    let b := Digest.updateParallel 4 a (bs.extract cut bs.size)
    Digest.xof (Digest.finish b) 61 131 == expected

end B3sum.Regression
