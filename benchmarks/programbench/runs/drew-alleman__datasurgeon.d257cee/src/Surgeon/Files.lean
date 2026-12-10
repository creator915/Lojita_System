import Surgeon.Types
import Surgeon.RegexChar
namespace Surgeon.Files
open Surgeon.Types

private def stemChar (c : Char) : Bool :=
  c == ',' || c == '-' || Surgeon.RegexChar.word true c || Surgeon.RegexChar.unicodeSpace c

private def shortExt := ["db", "gz", "js", "py", "rb", "sh", "7z"]
private def midExt :=
  ["aes", "bak", "bat", "bmp", "cfg", "csv", "dll", "doc", "drv", "exe", "gif",
   "gpg", "ini", "jpg", "log", "mdb", "ocx", "old", "pdf", "pgp", "png", "ps1",
   "rar", "sql", "sys", "tar", "tgz", "txt", "xls", "xml", "zip"]
private def longExt := ["jpeg", "json", "yaml", "conf", "pcap"]

private def extLen (a : Chars) (i : Nat) : Nat :=
  if slice a i 6 == "backup" then 6 else
  if longExt.contains (slice a i 4) then 4 else
  if midExt.contains (slice a i 3) then 3 else
  if shortExt.contains (slice a i 2) then 2 else 0

-- start is the beginning of the current stem; do not rescan it on failure.
private def collect (a : Chars) : Nat → Nat → Nat → List String → List String
  | 0, _, _, acc => acc.reverse
  | k+1, i, start, acc =>
    if h : i < a.size then
      let c := a[i]
      if c == '.' then
        let n := if start < i then extLen a (i+1) else 0
        let j := i+1+n
        collect a k j j (if n == 0 then acc else slice a start (j-start) :: acc)
      else collect a k (i+1) (if stemChar c then start else i+1) acc
    else acc.reverse

def detectors : List Detector :=
  [{ flag := "F", label := "files", scan := fun s =>
      let a := s.toList.toArray
      collect a a.size 0 0 [] }]

end Surgeon.Files
