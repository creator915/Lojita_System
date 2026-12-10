import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
import Ownership.PosixFunctor
import LojitaSys.Chassis.JsonRpc
import LojitaSys.Chassis.OrchEngine

namespace LojitaSys.ProgramBench.QueueBuilderMain
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Ownership.PosixFunctor
open LojitaSys.Chassis.JsonRpc LojitaSys.Chassis.OrchEngine

private def b (s : String) : Bytes := s.toUTF8.data.toList

private def bytesToStr (bs : Bytes) : String :=
  String.fromUTF8! (ByteArray.mk bs.toArray)

private def hasAnySubstr (hay : Bytes) (needles : List String) : Bool :=
  needles.any fun n => containsSubstr (b n) hay

private def tier0List : List String := [
  "cmatsuoka__figlet.202a0a8",
  "miserlou__loop.209927c",
  "wfxr__csview.8ac4de0"
]

private def tier1Explicit : List String := [
  "tomnomnom__gron.88a6234",
  "nachoparker__dutree.44e877d",
  "rbakbashev__elfcat.52f8cc7",
  "clog-tool__clog-cli.7066cba",
  "psampaz__go-mod-outdated.bb79367",
  "sirwart__ripsecrets.34c9e03",
  "drew-alleman__datasurgeon.d257cee",
  "sclevine__yj.8016400",
  "sharkdp__hexyl.2e26437",
  "sitkevij__hex.61ae69b",
  "oppiliappan__eva.41ae245",
  "riquito__tuc.16fb471",
  "sstadick__hck.b66c751",
  "chmln__sd.87d1ba5",
  "brocode__fblog.3b54330",
  "mookid__diffr.2152742",
  "bensadeh__tailspin.6278437",
  "sharkdp__pastel.b60e899",
  "wfxr__code-minimap.0ddeea5",
  "yoav-lavi__melody.f4af9b4",
  "pemistahl__grex.fa3e8ed",
  "nikolassv__bartib.6b9b5ce",
  "shashwatah__jot.a92aad8",
  "nikoladucak__caps-log.2cf2d1e",
  "wgunderwood__tex-fmt.3f1aef6",
  "mfridman__tparse.2416b4b",
  "kyoh86__richgo.313114f",
  "altdesktop__i3-style.f93821b",
  "epistates__treemd.825c6dd",
  "sigoden__argc.04a08f1",
  "esubaalew__run.0fb9dec",
  "ecumene__rust-sloth.051c559"
]

private def tier4Keys : List String := [
  "pandoc", "sqlite", "duckdb", "ffmpeg", "php-src", "gromacs", "typst",
  "doxygen", "gdal", "7zip", "quickjs", "luajit", "tinycc", "cppcheck",
  "tree-sitter", "lightningcss", "atlas", "solar", "rustowl", "samtools",
  "bedtools2", "fasttext", "dropbear", "quinn"
]

private def tuiKeys : List String := [
  "cmatrix", "tty-clock", "json-tui", "jplot", "ngrrram", "fzf", "peco",
  "htop", "lazygit", "broot", "nnn", "xplr", "felix", "kiro-editor",
  "tui-journal", "ov.", "tig.", "flamelens", "calcurse", "gittype",
  "thokr", "pipr", "walk.", "gdu.", "hwatch", "keifu", "lnav"
]

private def mediaCodecKeys : List String := [
  "pixterm", "jp2a", "ascii-image-converter", "caesium-clt", "chafa",
  "ditaa", "codesnap", "svgbob", "sox.", "lz4.", "zstd.", "xz.", "brotli",
  "pigz", "parqeye", "age.", "blake3", "zip-password-finder", "monolith"
]

private def heavyLangKeys : List String := [
  "errcheck", "dupl.", "go-critic", "revive", "wrapcheck", "gotests",
  "goimports-reviser", "gowsdl", "htmlq", "html-to-markdown", "shellharden",
  "deadnix", "statix", "ast-grep", "ctags", "delta.", "sharkdp__bat",
  "chroma", "mdbook", "crowbook", "marmite", "oranda", "rumdl", "lua.",
  "hush.", "nsh.", "jq.", "yq.", "miller", "jsonschema", "gomplate",
  "trdsql", "dsq.", "skeema", "svd2rust", "ethabi", "stgit", "fselect",
  "angle-grinder", "halite", "proj.", "ninja.", "zk.", "hashcards",
  "dep-tree", "genact"
]

private def osNetKeys : List String := [
  "entr.", "curlie", "pingu", "xh.", "oha.", "miniserve", "bore.", "dog.",
  "gping", "masscan", "muffet", "dirble", "chamber", "hostctl", "pueue",
  "hyperfine", "fd.", "ripgrep", "the_silver_searcher", "amber", "serpl",
  "igrep", "xcp.", "dust.", "duc.", "parallel-disk-usage", "dua-cli",
  "zoxide", "direnv", "git-graph", "git-trim", "onefetch", "tokei",
  "scc.", "xsv.", "rnr.", "nomino", "handlr", "eureka", "pier.",
  "cheat.", "dstask", "rhit", "srgn", "fx.", "xq.", "pls.", "astaxie__bat"
]

structure TaskEntry where
  iid      : Bytes
  tier     : Nat
  slots    : Nat
  origDiff : Bytes
  lang     : Bytes
  nTests   : Nat
  riskTags : Bytes
  cached   : Bool
  deriving Repr, DecidableEq, Inhabited

private def parseYamlField (raw : Bytes) (key : String) : Bytes :=
  let pre := b (key ++ ":")
  let lines := splitByte 10 raw
  match lines.find? (fun l => hasPrefixBytes pre (trimBytes l)) with
  | some l => trimBytes ((trimBytes l).drop pre.length)
  | none   => []

private def jField? (jv : JVal) (k : String) : Option JVal :=
  match jv with
  | .obj fs => (fs.find? (fun p => p.1 == b k)).map Prod.snd
  | _       => none

private def countActiveTestsInJson (raw : Bytes) : Nat :=
  match parseJson raw with
  | none => 0
  | some jv =>
    match jField? jv "branches" with
    | some (.obj brs) =>
      brs.foldl (fun acc (_, bval) =>
        let isIgn := match jField? bval "ignored" with | some (.bool true) => true | _ => false
        if isIgn then acc
        else
          match jField? bval "tests" with
          | some (.arr ts) => acc + ts.length
          | _              => acc
      ) 0
    | _ => 0

private def imageRepoForIid (iid : Bytes) : Bytes :=
  -- Replace "__" with "_1776_"
  let rec go : Bytes → Bytes
    | [] => []
    | 95 :: 95 :: rest => b "_1776_" ++ go rest
    | c :: rest => c :: go rest
  b "programbench/" ++ go iid ++ b ":task_cleanroom_v6"

private def classifyTask (iid origDiff lang : Bytes) (nTests : Nat) (cached : Bool) : TaskEntry :=
  let iidS := bytesToStr iid
  let isT0 := tier0List.contains iidS
  let isT1 := tier1Explicit.contains iidS
  let isT4 := hasAnySubstr iid tier4Keys
  let isTui := hasAnySubstr iid tuiKeys
  let isMedia := hasAnySubstr iid mediaCodecKeys
  let isLang := hasAnySubstr iid heavyLangKeys
  let isOsNet := hasAnySubstr iid osNetKeys
  let tags : List String :=
    (if isT4 then ["monolith"] else []) ++
    (if isTui then ["tui"] else []) ++
    (if isMedia then ["codec_media"] else []) ++
    (if isLang then ["lang_parser"] else []) ++
    (if isOsNet then ["os_net"] else [])
  let tagBytes :=
    if tags.isEmpty then b "pure_cli"
    else b (String.intercalate "," tags)
  let (tier, slots) :=
    if isT0 then (0, 1)
    else if isT4 then (4, 4)
    else if isTui || isMedia || isLang then (3, 2)
    else if isT1 then (1, 1)
    else if isOsNet then (2, 2)
    else if origDiff == b "hard" then (3, 2)
    else if origDiff == b "medium" then (2, 2)
    else if nTests > 350 then (2, 2)
    else (1, 1)
  { iid := iid
    tier := tier
    slots := slots
    origDiff := if origDiff.isEmpty then b "unset" else origDiff
    lang := if lang.isEmpty then b "unknown" else lang
    nTests := nTests
    riskTags := tagBytes
    cached := cached }

private def bytesLt (a c : Bytes) : Bool :=
  let rec go : Bytes → Bytes → Bool
    | [], [] => false
    | [], _ :: _ => true
    | _ :: _, [] => false
    | x :: xs, y :: ys =>
      if x != y then x < y else go xs ys
  go a c

private def taskLt (a c : TaskEntry) : Bool :=
  if a.tier != c.tier then a.tier < c.tier
  else if a.tier == 0 then
    -- Keep exact Tier 0 order
    bytesLt a.iid c.iid
  else if a.cached != c.cached && a.tier == 1 then
    a.cached
  else if a.nTests != c.nTests then
    a.nTests < c.nTests
  else
    bytesLt a.iid c.iid

private def insertSorted (x : TaskEntry) : List TaskEntry → List TaskEntry
  | [] => [x]
  | y :: ys => if taskLt x y then x :: y :: ys else y :: insertSorted x ys

private def sortTasks (xs : List TaskEntry) : List TaskEntry :=
  xs.foldl (fun acc x => insertSorted x acc) []

private def listCachedDockerImagesFree : FreeSys CoreCaps (List Bytes) := do
  let sp ← FreeSys.call (PolyOp.acquire (.socketPair false false true)).toSys hNet
  let nfd ← FreeSys.call (PolyOp.acquire (.openFile none (b "/dev/null") { access := .readOnly, cloexec := true } 0)).toSys hFs
  match sp, nfd with
  | .ok (pfd, cfdOut), .ok nullFd =>
    let spec : SpawnSpec := {
      program := b "/usr/bin/docker"
      argv := [b "/usr/bin/docker", b "images", b "--format", b "{{.Repository}}:{{.Tag}}"]
      envOverride := none
      cwd := none
      fdMap := [(nullFd, 0), (cfdOut, 1), (cfdOut, 2)]
      newProcessGroup := false
    }
    let ch ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
    let _ ← FreeSys.call (PolyOp.release (.fd nullFd)).toSys hIo
    let _ ← FreeSys.call (PolyOp.release (.fd cfdOut)).toSys hIo
    match ch with
    | .ok cfd =>
      let rd : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream pfd 131072 none)).toSys hIo
      let _ ← FreeSys.call (PolyOp.observe (.childReap cfd false)).toSys hProc
      let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIo
      let _ ← FreeSys.call (PolyOp.release (.fd pfd)).toSys hIo
      let raw := match rd with | .ok ba => ba.data.toList | _ => []
      return (splitByte 10 raw).filterMap fun l =>
        let t := trimBytes l
        if t.isEmpty then none else some t
    | _ =>
      let _ ← FreeSys.call (PolyOp.release (.fd pfd)).toSys hIo
      return []
  | _, _ => return []

private def loadAllTasksMachine (tasksRoot : Bytes) (cachedImgs : List Bytes) :=
  (FsLib.readDir hIo hFs tasksRoot).bind fun dRes =>
    PosixMachine.doneOr (A := List TaskEntry) <|
      match dRes with
      | .err _ | .wouldBlock _ => .inl []
      | .ok entries =>
        let dirs := entries.filterMap fun e =>
          if e.name == b "testorg__calculator.abc1234" then none
          else some e.name
        .inr <|
          PosixMachine.loop (dirs, ([] : List TaskEntry)) fun (rem, acc) =>
            PosixMachine.doneOr (A := (List Bytes × List TaskEntry) ⊕ List TaskEntry) <|
              match rem with
              | [] => .inl (.inr (sortTasks acc))
              | iid :: rest =>
                let tDir := joinPath tasksRoot iid
                let yPath := joinPath tDir (b "task.yaml")
                let jPath := joinPath tDir (b "tests.json")
                .inr <|
                  (readFileBytesMachine yPath).bind fun yRes =>
                    (readFileBytesMachine jPath).map fun jRes =>
                      match yRes with
                      | .error _ => .inl (rest, acc)
                      | .ok yRaw =>
                        let origDiff := parseYamlField yRaw "difficulty"
                        let lang := parseYamlField yRaw "language"
                        let nTests := match jRes with | .ok jRaw => countActiveTestsInJson jRaw | .error _ => 0
                        let img := imageRepoForIid iid
                        let isCached := cachedImgs.contains img
                        let ent := classifyTask iid origDiff lang nTests isCached
                        .inl (rest, ent :: acc)

private def formatTsv (tasks : List TaskEntry) : Bytes :=
  let hdr := b "rank\tiid\ttier\tslots\torig_diff\tlang\tn_tests\trisk_tags\tcached\n"
  let rec go (idx : Nat) : List TaskEntry → Bytes
    | [] => []
    | t :: ts =>
      natToBytes idx ++ [9] ++
      t.iid ++ [9] ++
      natToBytes t.tier ++ [9] ++
      natToBytes t.slots ++ [9] ++
      t.origDiff ++ [9] ++
      t.lang ++ [9] ++
      natToBytes t.nTests ++ [9] ++
      t.riskTags ++ [9] ++
      (if t.cached then b "1" else b "0") ++ [10] ++
      go (idx + 1) ts
  hdr ++ go 1 tasks

private def formatSummaryMd (tasks : List TaskEntry) : Bytes :=
  let tierCount (k : Nat) := (tasks.filter (fun t => t.tier == k)).length
  let tierCached (k : Nat) := (tasks.filter (fun t => t.tier == k && t.cached)).length
  let tierTests (k : Nat) := (tasks.filter (fun t => t.tier == k)).foldl (fun a t => a + t.nTests) 0
  let row (k : Nat) (desc : String) (sl : String) : Bytes :=
    b "| Tier " ++ natToBytes k ++ b " | " ++ b desc ++ b " | " ++
    natToBytes (tierCount k) ++ b " | " ++ natToBytes (tierCached k) ++ b " | " ++
    natToBytes (tierTests k) ++ b " | " ++ b sl ++ b " |\n"
  let topPreview (k : Nat) (n : Nat) : Bytes :=
    let xs := (tasks.filter (fun t => t.tier == k)).take n
    let lines := xs.map fun t =>
      b "- `" ++ t.iid ++ b "` (orig=" ++ t.origDiff ++ b ", lang=" ++ t.lang ++
      b ", tests=" ++ natToBytes t.nTests ++ b ", tags=" ++ t.riskTags ++
      (if t.cached then b ", docker=CACHED" else b "") ++ b ")"
    b "### Tier " ++ natToBytes k ++ b " (first " ++ natToBytes xs.length ++ b " of " ++ natToBytes (tierCount k) ++ b ")\n" ++
    joinLines lines ++ b "\n\n"
  b "# ProgramBench Lean 4 / Lojita Tiered Execution Queue\n\n" ++
  b "- Total real instances: **" ++ natToBytes tasks.length ++ b "** (excluding `testorg__calculator.abc1234`)\n" ++
  b "- Locally cached Docker images: **" ++ natToBytes (tasks.filter (·.cached)).length ++ b "**\n\n" ++
  b "| Tier | Lean 4 Friction Category | Tasks | Cached | Active Tests | Slot Weight |\n" ++
  b "| :--- | :--- | ---: | ---: | ---: | :---: |\n" ++
  row 0 "Smoke Calibration (ultra-clean CLI)" "1" ++
  row 1 "Lean 4 Friendly (text/structured/FS CLI)" "1" ++
  row 2 "OS / Network / Subprocess Orchestration" "2" ++
  row 3 "Heavy Libs / TUI / Codecs / Language Frontends (incl. easy traps)" "2" ++
  row 4 "Giant Systems (DB / Compiler / Media / Office)" "4" ++
  b "\n" ++
  topPreview 0 5 ++
  topPreview 1 15 ++
  topPreview 2 10 ++
  topPreview 3 10 ++
  topPreview 4 10

def app :=
  (PosixMachine.ofFree (A := Bytes × List Bytes) do
    let cwdRes : Ret Bytes ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
    let cwd := match cwdRes with | .ok p => p | _ => b "."
    let cached ← listCachedDockerImagesFree
    return (cwd, cached)
  ).bind fun (ws, cachedImgs) =>
    let tasksRoot := b "/root/pb-venv/lib/python3.12/site-packages/programbench/data/tasks"
    let outDir := joinPath ws (b "benchmarks/programbench")
    let tsvPath := joinPath outDir (b "queue.tsv")
    let mdPath := joinPath outDir (b "QUEUE_SUMMARY.md")
    (PosixMachine.ofFree (mkdirIfMissingFree (joinPath ws (b "benchmarks")))).bind fun _ =>
    (PosixMachine.ofFree (mkdirIfMissingFree outDir)).bind fun _ =>
    (loadAllTasksMachine tasksRoot cachedImgs).bind fun tasks =>
      (writeFileBytesMachine tsvPath (formatTsv tasks) 0o644).bind fun _ =>
      (writeFileBytesMachine mdPath (formatSummaryMd tasks) 0o644).bind fun _ =>
        let msg :=
          b "OK_QUEUE total=" ++ natToBytes tasks.length ++
          b " t0=" ++ natToBytes (tasks.filter (·.tier == 0)).length ++
          b " t1=" ++ natToBytes (tasks.filter (·.tier == 1)).length ++
          b " t2=" ++ natToBytes (tasks.filter (·.tier == 2)).length ++
          b " t3=" ++ natToBytes (tasks.filter (·.tier == 3)).length ++
          b " t4=" ++ natToBytes (tasks.filter (·.tier == 4)).length ++
          b " cached=" ++ natToBytes (tasks.filter (·.cached)).length ++
          b " out=" ++ tsvPath ++ [10]
        (writeFdMachine 1 msg).map fun () => (0 : UInt32)

end LojitaSys.ProgramBench.QueueBuilderMain
