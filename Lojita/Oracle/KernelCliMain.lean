import LojitaCtx.Oracle.PosixFunctor
import Lojita.Runtime.WorldRunner

/-!
# 极简 4 指令常驻编译器客户端 `lojita-kernel-cli`（`Lojita.Oracle.KernelCliMain`）

依托 `LojitaCtx.Oracle.PosixFunctor.runOverUnixOracle`（零 `fuel` 冻结 IO 状态机），
向本工作区常驻 `lojita-kerneld` 提交 4 条核心编译器指令与连通性探测：
- `ping`
- `check-module`（别名 `check-closed`）
- `build-exe`
- `verify-seal`
- `eval-fast`
-/

open System LojitaCtx.Posix LojitaCtx.Oracle

private def toB (s : String) : Bytes := s.toUTF8.data.toList
private def fromB (bs : Bytes) : String := String.fromUTF8Lossy bs.toByteArray

private theorem hIo : .fdIoCap ∈ CoreCaps := List.Mem.head _
private theorem hNet : .netCap ∈ CoreCaps :=
  List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

private def loadModRef (arg : String) : IO ModRef := do
  if arg.startsWith "cas:" then
    return .casBlob (toB (arg.drop 4).toString)
  else
    let raw ← IO.FS.readBinFile arg
    return .inline raw.data.toList

private structure CliFlags where
  sockPath : String := ".lojita/kerneld.sock"
  casDir   : String := ".lojita/cas"
  deps     : List String := []
  rest     : List String := []

private def parseFlags : List String → Except String CliFlags
  | [] => .ok {}
  | "--sock" :: s :: tail => do
      let f ← parseFlags tail
      return { f with sockPath := s }
  | "--cas" :: c :: tail => do
      let f ← parseFlags tail
      return { f with casDir := c }
  | "--dep" :: d :: tail => do
      let f ← parseFlags tail
      return { f with deps := d :: f.deps }
  | x :: tail => do
      let f ← parseFlags tail
      return { f with rest := x :: f.rest }

private def evalFreeSys {A : Type} : FreeSys CoreCaps A → IO A
  | .pure v => return v
  | .step op _ next => do evalFreeSys (next (← Lojita.Runtime.WorldRunner.perform [] op))

private def runOp (sockPath : String) (op : KernelOp) :
    IO (Except String (KernelReply op.retKind)) := do
  let m := runOverUnixOracle hIo hNet (toB sockPath) op
  let mut st := m.init
  let mut finalRes : Option (Except Bytes (KernelReply op.retKind)) := none
  while finalRes.isNone do
    match ← evalFreeSys (m.step st) with
    | .inl nextSt => st := nextSt
    | .inr res    => finalRes := some res
  match finalRes with
  | some (.ok v)    => return .ok v
  | some (.error e) => return .error (fromB e)
  | none            => return .error "CLI_INTERNAL_NO_RESULT"

private def usage : String := String.intercalate "\n" [
  "Usage: lojita-kernel-cli <command> [options] <args...>",
  "Commands:",
  "  ping         [--sock <p>]",
  "  check-module [--sock <p>] [--dep <d.lean>...] <main.lean>",
  "  build-exe    [--sock <p>] [--cas <dir>] [--dep <d.lean>...] <main.lean> <Entry.QName> [outBinPath]",
  "  verify-seal  [--sock <p>] <64-hex-sha256> <Entry.QName>",
  "  eval-fast    [--sock <p>] [--dep <d.lean>...] <main.lean> <Decl.QName>"
]

def main (args : List String) : IO UInt32 := do
  let cmd :: rawTail := args | do IO.eprintln usage; return 2
  let flags ← match parseFlags rawTail with
    | .ok f => pure f
    | .error e => IO.eprintln e; return 2
  let deps ← flags.deps.mapM loadModRef

  match cmd, flags.rest with
  | "ping", [] =>
    let probe := "namespace Gen.Ping\ntheorem ok : 1 = 1 := rfl\nend Gen.Ping\n"
    match ← runOp flags.sockPath (.checkModule [] (.inline (toB probe))) with
    | .ok (.ok c) =>
      IO.println s!"OK mod={fromB c.modName} snap={fromB c.snapHash}"
      return 0
    | .ok (.error e) => IO.eprintln s!"KERNEL_ERR: {fromB e}"; return 1
    | .error e       => IO.eprintln s!"TRANSPORT_ERR: {e}"; return 1

  | "check-module", [modFile] | "check-closed", [modFile] =>
    let mod ← loadModRef modFile
    match ← runOp flags.sockPath (.checkModule deps mod) with
    | .ok (.ok c) =>
      IO.println s!"OK mod={fromB c.modName} snap={fromB c.snapHash}"
      return 0
    | .ok (.error e) => IO.eprintln s!"REJECTED: {fromB e}"; return 1
    | .error e       => IO.eprintln s!"TRANSPORT_ERR: {e}"; return 1

  | "build-exe", modFile :: entry :: outOpt =>
    let mod ← loadModRef modFile
    match ← runOp flags.sockPath (.buildExe (deps ++ [mod]) (toB entry)) with
    | .ok (.ok eSeal) =>
      let sha := fromB eSeal.binBlobHash
      if let outBin :: _ := outOpt then
        let blobPath : FilePath := (flags.casDir : FilePath) / "blob" / sha
        let bytes ← IO.FS.readBinFile blobPath
        IO.FS.writeBinFile outBin bytes
        discard <| IO.Process.output { cmd := "chmod", args := #["0755", outBin] }
      IO.println s!"OK binBlob={sha} entry={fromB eSeal.entry}"
      return 0
    | .ok (.error e) => IO.eprintln s!"REJECTED: {fromB e}"; return 1
    | .error e       => IO.eprintln s!"TRANSPORT_ERR: {e}"; return 1

  | "verify-seal", [sha, entry] =>
    let cand : ExeSeal := ⟨toB sha, toB entry⟩
    match ← runOp flags.sockPath (.verifyExeSeal cand) with
    | .ok (.ok (valid : Bool)) =>
      IO.println s!"VALID={valid}"
      return (if valid then 0 else 1)
    | .ok (.error e) => IO.eprintln s!"REJECTED: {fromB e}"; return 1
    | .error e       => IO.eprintln s!"TRANSPORT_ERR: {e}"; return 1

  | "eval-fast", [modFile, declName] =>
    let mod ← loadModRef modFile
    match ← runOp flags.sockPath (.evalFast deps mod (toB declName)) with
    | .ok (.ok r) =>
      IO.println s!"OK engine={fromB r.engine} value={fromB r.value}"
      return 0
    | .ok (.error e) => IO.eprintln s!"REJECTED: {fromB e}"; return 1
    | .error e       => IO.eprintln s!"TRANSPORT_ERR: {e}"; return 1

  | _, _ =>
    IO.eprintln usage
    return 2
