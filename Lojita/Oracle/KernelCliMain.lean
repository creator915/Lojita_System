import LojitaCtx.Oracle.PosixFunctor
import Lojita.Runtime.WorldRunner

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
  stubs    : List String := []
  specFlag : Bool := false
  subFlag  : Bool := false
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
  | "--stub" :: s :: tail => do
      let f ← parseFlags tail
      return { f with stubs := s :: f.stubs }
  | "--spec" :: tail => do
      let f ← parseFlags tail
      return { f with specFlag := true }
  | "--subspec" :: tail => do
      let f ← parseFlags tail
      return { f with subFlag := true }
  | x :: tail => do
      let f ← parseFlags tail
      return { f with rest := x :: f.rest }

private def evalFreeSys {A : Type} : FreeSys CoreCaps A → IO A
  | .pure v => return v
  | .step op _ next => do evalFreeSys (next (← Lojita.Runtime.WorldRunner.perform [] op))

private def runQuery {s : DataSort} (sockPath : String)
    (w : OraclePolyHom [.srv] [.srv, .val s]) : IO (Except String s.Denote) := do
  let m := runOverUnixOracle hIo hNet (toB sockPath) w
  let mut st := m.init
  let mut finalRes : Option (Except Bytes s.Denote) := none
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
  "  ping [--sock <path>]",
  "  check-closed [--sock <p>] [--dep <d.lean>...] <main.lean>",
  "  check-glue   [--sock <p>] [--spec] [--dep <d.lean>...] [--stub <s.lean>...] <main.lean>",
  "  satisfies    [--sock <p>] [--subspec] [--dep <d.lean>...] [--stub <s.lean>...] <spec.lean> <impl.lean>",
  "  check-refute [--sock <p>] [--dep <d.lean>...] <spec.lean> <witness.lean>",
  "  build-exe    [--sock <p>] [--cas <dir>] [--dep <d.lean>...] <main.lean> <Entry.QName> [outBinPath]",
  "  verify-seal  [--sock <p>] <64-hex-sha256> <Entry.QName>"
]

def main (args : List String) : IO UInt32 := do
  let cmd :: rawTail := args | do IO.eprintln usage; return 2
  let flags ← match parseFlags rawTail with
    | .ok f => pure f
    | .error e => IO.eprintln e; return 2
  let deps ← flags.deps.mapM loadModRef
  let stubs ← flags.stubs.mapM loadModRef

  match cmd, flags.rest with
  | "ping", [] =>
    let probe := "namespace Gen.Ping\ntheorem ok : 1 = 1 := rfl\nend Gen.Ping\n"
    match ← runQuery flags.sockPath (OraclePolyCat.callCheckClosed [] (.inline (toB probe))) with
    | .ok (.ok c) =>
      IO.println s!"OK mod={fromB c.modName} snap={fromB c.snapHash}"
      return 0
    | .ok (.error e) => IO.eprintln s!"KERNEL_ERR: {fromB e}"; return 1
    | .error e       => IO.eprintln s!"TRANSPORT_ERR: {e}"; return 1

  | "check-closed", [modFile] =>
    let mod ← loadModRef modFile
    match ← runQuery flags.sockPath (OraclePolyCat.callCheckClosed deps mod) with
    | .ok (.ok c) =>
      IO.println s!"OK mod={fromB c.modName} snap={fromB c.snapHash}"
      return 0
    | .ok (.error e) => IO.eprintln s!"REJECTED: {fromB e}"; return 1
    | .error e       => IO.eprintln s!"TRANSPORT_ERR: {e}"; return 1

  | "check-glue", [modFile] =>
    let mod ← loadModRef modFile
    match ← runQuery flags.sockPath (OraclePolyCat.callCheckGlue deps stubs mod flags.specFlag) with
    | .ok (.ok o) =>
      let pending := String.intercalate "," (o.pendingAxioms.map fromB)
      IO.println s!"OK snap={fromB o.snapHash} pending=[{pending}]"
      return 0
    | .ok (.error e) => IO.eprintln s!"REJECTED: {fromB e}"; return 1
    | .error e       => IO.eprintln s!"TRANSPORT_ERR: {e}"; return 1

  | "satisfies", [specFile, implFile] =>
    let spec ← loadModRef specFile
    let impl ← loadModRef implFile
    match ← runQuery flags.sockPath (OraclePolyCat.callSatisfies deps stubs spec impl flags.subFlag) with
    | .ok (.ok s) =>
      IO.println s!"OK spec={fromB s.specHash} impl={fromB s.implHash} subspec={s.subspec}"
      return 0
    | .ok (.error e) => IO.eprintln s!"REJECTED: {fromB e}"; return 1
    | .error e       => IO.eprintln s!"TRANSPORT_ERR: {e}"; return 1

  | "check-refute", [specFile, witFile] =>
    let spec ← loadModRef specFile
    let wit  ← loadModRef witFile
    match ← runQuery flags.sockPath (OraclePolyCat.callCheckRefute deps spec wit) with
    | .ok (.ok r) =>
      let culprits := String.intercalate "," (r.culprits.map fromB)
      IO.println s!"OK spec={fromB r.specHash} culprits=[{culprits}]"
      return 0
    | .ok (.error e) => IO.eprintln s!"REJECTED: {fromB e}"; return 1
    | .error e       => IO.eprintln s!"TRANSPORT_ERR: {e}"; return 1

  | "build-exe", modFile :: entry :: outOpt =>
    let mod ← loadModRef modFile
    match ← runQuery flags.sockPath (OraclePolyCat.callBuildExe (deps ++ [mod]) (toB entry)) with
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
    match ← runQuery flags.sockPath (OraclePolyCat.callVerifyExeSeal cand) with
    | .ok (.ok valid) =>
      IO.println s!"VALID={valid}"
      return (if valid then 0 else 1)
    | .ok (.error e) => IO.eprintln s!"REJECTED: {fromB e}"; return 1
    | .error e       => IO.eprintln s!"TRANSPORT_ERR: {e}"; return 1

  | _, _ =>
    IO.eprintln usage
    return 2
