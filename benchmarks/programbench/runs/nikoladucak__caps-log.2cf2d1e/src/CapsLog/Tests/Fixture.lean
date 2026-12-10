import CapsLog.Types
import CapsLog.Runtime
import CapsLog.Filenames
import CapsLog.Boot
import CapsLog.Storage
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.PolyOp
namespace CapsLog.Tests.Fixture
open CapsLog.Types CapsLog.Runtime CapsLog.Storage LojitaCtx.Posix

def data1 := bytes "# not a section\n* root tag (details): longer body\n# exercise\n* cycling\n"
def data2 : Bytes := [0xff, 0xfe, 0x01, 0x00, 0x41, 0x0a]
def data3 := bytes "Private scratch note\n"
def otherData := bytes "Leave this file unchanged.\n"
def records : List (String × Bytes) :=
  [("d24_02_29.md",data1), ("d24_03_01.md",data2), ("scratchpad/note-0001.md",data3)]
def ignored : List (String × Bytes) :=
  [("d23_02_29.md", otherData), ("unrelated.md",otherData), ("scratchpad/other.md",otherData)]

def valid (p : String) : Bool :=
  p.startsWith "caps-check-" && (p.drop 11).toString.length == 16 &&
    (p.drop 11).toString.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))

def setup : Job String := letI := workMonad; do
  let tag ← entropy 8
  let root := "caps-check-" ++ String.ofList (tag.flatMap fun (b : UInt8) =>
    [(b.toNat / 16).digitChar, (b.toNat % 16).digitChar])
  let _ ← insist "create fixture" (← request (.mutate (.graph (.mkdir none (bytes root) 0o700))) hFs)
  let dir := joinPath root "days"
  mkdirs (scratchDir dir)
  for (n,d) in records ++ ignored do createOnly (joinPath dir n) d
  let ini := "log-dir-path=" ++ dir ++ "\nlog-filename-format=d%y_%m_%d.md\nsunday-start=true\n" ++
    "[calendar-events.birthdays.0]\nname=Jamie\ndate=29.02.\n" ++
    "[view.annual-view.theme.log-date]\nfgcolor=#aaff00\nbold=true\n"
  createOnly (joinPath root "caps.ini") (bytes ini)
  return root

def inspectData (root : String) (encrypted : Bool) : Job Unit := letI := workMonad; do
  let dir := joinPath root "days"
  let marked := (← readOpt (keyPath dir)).isSome
  if marked != encrypted then throw "Unexpected marker state"
  for (n,want) in ignored do
    if (← readFile (joinPath dir n)) != want then throw ("Unmatched file changed: " ++ n)
  for (n,want) in records do
    let bs ← readFile (joinPath dir n)
    if encrypted then
      if bs == want || bs.length <= want.length then throw ("Expected envelope for " ++ n)
    else if bs != want then throw ("Did not round-trip " ++ n)
  console 1 (if encrypted then "All selected files transformed; unmatched bytes intact\n"
    else "All original bytes intact\n")

def cleanup (root : String) : Job Unit := letI := workMonad; do
  let dir := joinPath root "days"
  for (n,_) in records ++ ignored do remove (joinPath dir n)
  if (← readOpt (keyPath dir)).isSome then remove (keyPath dir)
  for path in [scratchDir dir,dir] do
    let _ ← insist path (← request (.mutate (.graph (.unlink none (bytes path) true))) hFs)
  remove (joinPath root "caps.ini")
  insist "cleanup" (← request (.mutate (.graph (.unlink none (bytes root) true))) hFs)

def checkScan (root : String) : Job Unit := letI := workMonad; do
  let dir := joinPath root "days"
  withLock dir do
    let files ← scan dir (CapsLog.Filenames.parseDate "d%y_%m_%d.md")
    if files.length != 3 then throw ("Unexpected number of candidate files: " ++ toString files.length)
    for (n,data) in records do
      let target := joinPath dir n
      if !(files.any (fun f => filePath dir f.kind f.name == target && f.data == data)) then
        throw ("Did not find expected fixture " ++ n)
    match ← attempt (withLock dir (pure ())) with
    | .ok _ => throw "Lock did not exclude a second descriptor"
    | .error _ => return ()

def runTests : Job UInt32 := letI := workMonad; do
  let root ← setup
  finallyJob (do
    inspectData root false
    checkScan root
    console 1 "Directory scanner and exclusive access checks passed\n"
    return 0) (cleanup root)

def app := (CapsLog.Boot.result runTests).machine

end CapsLog.Tests.Fixture
