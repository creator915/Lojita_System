import Ck.Base
import Ck.Lint
import Ck.Catalog
import Ck.Format
namespace Ck.Sidecar
open Ck.Base Ck.Lint Ck.Format

-- 64-bit string hash used for Linux plist file names.
def stringHash (s : String) : UInt64 := Id.run do
  let bytes := s.toUTF8.data
  let m : UInt64 := 0xc6a4a7935bd1e995
  let mut h := 0xc70f6907 ^^^ (UInt64.ofNat bytes.size * m)
  let mut k : UInt64 := 0
  for byte in bytes, i in [:bytes.size] do
    k := k ||| (byte.toUInt64 <<< (UInt64.ofNat ((i%8)*8)))
    if i%8 == 7 then
      k := k*m
      k := (k ^^^ (k >>> 47))*m
      h := (h ^^^ k)*m
      k := 0
  if bytes.size % 8 != 0 then h := (h ^^^ k)*m
  h := (h ^^^ (h >>> 47))*m
  return h ^^^ (h >>> 47)

def stem (p : String) : String :=
  let name := (p.splitOn "/").getLast?.getD ""
  if name.contains '.' then String.intercalate "." (name.splitOn ".").dropLast else name

def loc (d : Diag) (n : Nat) : String :=
  let sp := spaces n
  sp ++ "<dict>\n" ++
    sp ++ " <key>line</key><integer>" ++ toString d.line ++ "</integer>\n" ++
    sp ++ " <key>col</key><integer>" ++ toString d.col ++ "</integer>\n" ++
    sp ++ " <key>file</key><integer>0</integer>\n" ++ sp ++ "</dict>\n"

def plistItem (d : Diag) : String :=
  let val := fun s => "<string>" ++ esc s ++ "</string>\n"
  "  <dict>\n   <key>path</key>\n   <array>\n    <dict>\n     <key>kind</key><string>event</string>\n" ++
    "     <key>location</key>\n" ++ loc d 5 ++ "     <key>ranges</key>\n     <array>\n       <array>\n" ++
    loc d 8 ++ loc d 8 ++ "       </array>\n     </array>\n     <key>depth</key><integer>0</integer>\n" ++
    "     <key>extended_message</key>\n     " ++ val (detailed d) ++ "     <key>message</key>\n     " ++ val d.msg ++
    "    </dict>\n   </array>\n   <key>description</key>" ++ val d.msg ++
    "   <key>category</key>" ++ val d.severity ++ "   <key>type</key>" ++ val d.msg ++
    "   <key>check_name</key>" ++ val d.id ++ "   <!-- This hash is experimental and going to change! -->\n" ++
    "   <key>issue_hash_content_of_line_in_context</key><string>0</string>\n" ++
    "  <key>issue_context_kind</key><string></string>\n  <key>issue_context</key><string></string>\n" ++
    "  <key>issue_hash_function_offset</key><string></string>\n  <key>location</key>\n" ++ loc d 2 ++ "  </dict>\n"

def plist (p : String) (ds : List Diag) : String :=
  let body := "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<!DOCTYPE plist PUBLIC \"-//Apple Computer//DTD PLIST 1.0//EN\" \"http://www.apple.com/DTDs/PropertyList-1.0.dtd\">\n" ++
    "<plist version=\"1.0\">\n<dict>\n <key>clang_version</key>\n<string>cppcheck version " ++ Catalog.version ++
    "</string>\n <key>files</key>\n <array>\n  <string>" ++ esc p ++ "</string>\n </array>\n" ++
    " <key>diagnostics</key>\n <array>\n" ++ String.join (ds.map plistItem) ++ " </array>\n</dict>\n</plist>"
  body.replace "\n" "\r\n"

def symbols (p : String) (ts : List Tok) : List Tok :=
  let a := ts.toArray
  (functions a (indexTokens p a)).filterMap fun f => a[f.name]?

def declarations (p : String) (syms : List Tok) : String :=
  "  <FileInfo check=\"CheckUnusedFunctions\">\n" ++
    String.join (syms.map fun t =>
      "    <functiondecl file=\"" ++ esc p ++ "\" functionName=\"" ++ esc t.s ++ "\" lineNumber=\"" ++
      toString t.line ++ "\" column=\"" ++ toString t.col ++ "\"/>\n") ++
    "  </FileInfo>\n"

def files (o : Opts) (ps : List String) (units : List (String × List Tok)) (ds : List Diag)
    (checks : List String) : Files := Id.run do
  let folder := o.val "plist-output"
  let build := o.val "cppcheck-build-dir"
  if folder == "" && build == "" then return []
  let mut seen : List String := []
  let mut index := ""
  let mut writes := []
  for p in ps do
    let own := ds.filter (·.file == p)
    if folder != "" then
      let file := stem p ++ "_" ++ toString (stringHash p) ++ ".plist"
      writes := (joinPath folder file,plist p own) :: writes
    if build == "" then continue
    let name := stem p
    let n := toString ((seen.filter (· == name)).length + 1)
    seen := name :: seen
    let ts := (units.lookup p).getD []
    let syms := symbols p ts
    let file := name ++ ".a" ++ n
    index := index ++ file ++ ":::" ++ p ++ "\n"
    let digest := stringHash (String.intercalate ";" o.enabled ++ "\n" ++ String.intercalate " " (ts.map Tok.s))
    let errors := own.filter (·.id != "unusedFunction")
    let info := "<?xml version=\"1.0\"?>\n<analyzerinfo hash=\"" ++ toString digest ++ "\">\n" ++
      String.join (errors.map (xmlError o)) ++
      (if o.isOn "unusedFunction" && !syms.isEmpty then declarations p syms else "") ++ "</analyzerinfo>\n"
    writes := (joinPath build file,info) :: writes
    if !syms.isEmpty then
      let names := (syms.map Tok.s).eraseDups.mergeSort
      writes := (joinPath build (name ++ ".s" ++ n),String.intercalate "\n" names ++ "\n") :: writes
  if build != "" then
    writes := (joinPath build "files.txt",index) ::
      (joinPath build "checkers.txt",String.intercalate "\n" checks ++ "\n") :: writes
  return writes

end Ck.Sidecar
