import Std
import Got.Types
import Got.Lex
import Got.Parser
namespace Got.Format
open Got.Types Got.Lex Got.Parser

abbrev Imports := List (String × String)

def simpleImports : List String :=
  ["bufio","bytes","cmp","context","crypto","embed","errors","expvar","flag","fmt",
   "hash","html","image","io","iter","log","maps","math","mime","net","os","path",
   "reflect","regexp","runtime","slices","sort","strconv","strings","sync","syscall",
   "testing","time","unicode","unsafe"]

def pkgName (path : String) :=
  let parts := path.splitOn "/"
  let last := parts.getLast?.getD ""
  let name := if last.startsWith "v" && (last.drop 1).toString.toNat?.isSome
              then parts.dropLast.getLast?.getD last else last
  ((name.splitOn ".").headD name)

def known : List String :=
  ["net/http","net/url","net/netip","net/rpc","net/smtp","net/http/httptest","net/http/cookiejar",
   "encoding/json","encoding/xml","encoding/binary","encoding/base64","encoding/csv","encoding/hex",
   "encoding/gob","encoding/pem","encoding/asn1","encoding","database/sql","database/sql/driver",
   "sync/atomic","log/slog","path/filepath","math/big","math/rand","math/bits","math/cmplx",
   "crypto/tls","crypto/sha256","crypto/sha1","crypto/rsa","crypto/ed25519","crypto/x509","crypto/md5",
   "io/fs","io/ioutil","os/exec","os/signal","os/user","container/list","container/heap","container/ring",
   "text/template","text/scanner","text/tabwriter","go/token","go/ast","go/parser","go/format","go/types",
   "go/printer","image/color","image/draw","image/jpeg","image/png","unicode/utf8","unicode/utf16",
   "archive/zip","archive/tar","compress/gzip","compress/zlib","compress/flate","regexp/syntax",
   "runtime/debug","runtime/pprof","testing/fstest","testing/quick","testing/iotest","mime/multipart"]

def selectors (body : String) : List String := Id.run do
  let mut prev := ""
  let mut before := ""
  let mut result := []
  let mut locals := []
  for t in (tokenize body).1 do
    if t.s == ":=" && ident prev then locals := prev :: locals
    if prev == "." && ident before && ident t.s && !result.contains before then
      result := before :: result
    before := prev
    prev := t.s
  return result.filter (!locals.contains ·)

def moduleName (p : String × String) := if p.1 == "" then pkgName p.2 else p.1

def resolve (original : Imports) (body : String) : Imports := Id.run do
  let used := selectors body
  let mut needed := original.filter (fun p => used.contains (moduleName p) || p.1 == "_" || p.1 == ".")
  for name in used do
    if needed.any (fun p => moduleName p == name) then continue
    let path := if name == "cmp" && (body.contains "cmp.Diff(" || body.contains "cmp.Equal(") then "github.com/google/go-cmp/cmp"
      else if name == "assert" then "github.com/stretchr/testify/assert"
      else if name == "require" then "github.com/stretchr/testify/require"
      else if simpleImports.contains name then name
      else (known.find? (fun p => pkgName p == name)).getD ""
    if path != "" then needed := ("",path) :: needed
  if body.contains "cmp.Diff(" then needed := ("", "github.com/google/go-cmp/cmp") :: needed
  return needed.eraseDups.mergeSort (fun a b => a.2 ≤ b.2)

def specText (p : String × String) :=
  (if p.1 == "" then "" else p.1 ++ " ") ++ "\"" ++ p.2 ++ "\""

def importBlock (original : Imports) (body : String) : String := Id.run do
  let needed := resolve original body
  if needed.isEmpty then return ""
  if let [one] := needed then
    if !original.contains one then return "import " ++ specText one ++ "\n\n"
  let (ext,base) := needed.partition (fun p => ((p.2.splitOn "/").headD "").contains ".")
  let lines := [base,ext].filterMap (fun ps =>
    if ps.isEmpty then none else some (String.intercalate "\n" (ps.map (fun p => "\t" ++ specText p))))
  return "import (\n" ++ String.intercalate "\n\n" lines ++ "\n)\n\n"

def plusBuild (xs : List String) : String :=
  String.intercalate " && " (xs.map fun l =>
    let terms := (((l.drop 10).toString.splitOn " ").filter (!·.isEmpty))
    let clause := String.intercalate " || " <| terms.map fun t =>
      let term := t.replace "," " && "
      if t.contains "," && terms.length > 1 then "(" ++ term ++ ")" else term
    if terms.length > 1 && xs.length > 1 then "(" ++ clause ++ ")" else clause)

def headerText (s : String) : String := Id.run do
  let clean := (s.replace "\r" "").replace "//+build" "// +build"
  let ls := ((trim clean).splitOn "\n").map trim
  if trim clean == "" then return ""
  let separated := clean.endsWith "\n\n"
  let mut xs := if separated then ls else ls.map (fun l =>
    if l.startsWith "//" && !l.startsWith "// " && !l.startsWith "///" && !l.contains ":" && l != "//"
    then "// " ++ (l.drop 2).toString else l)
  let isBuild := fun (l : String) => l.startsWith "//go:build " || l.startsWith "// +build "
  let mut tags := xs.filter isBuild
  if tags.isEmpty then return String.intercalate "\n" xs ++ (if separated then "\n\n" else "\n")
  let legacy := tags.filter (·.startsWith "// +build ")
  match tags.find? (·.startsWith "//go:build ") with
  | some b =>
    let expr := (b.drop 11).toString
    if !legacy.isEmpty && !expr.contains "(" then
      tags := [b, "// +build " ++ ((expr.replace " && " ",").replace " || " " ")]
  | none => tags := ("//go:build " ++ plusBuild legacy) :: legacy
  let intro := xs.takeWhile (!isBuild ·)
  let intro := if intro.any (·.startsWith "/*") then [] else intro
  let remaining := ((xs.drop intro.length).filter (!isBuild ·)).dropWhile (· == "")
  let leading := String.intercalate "\n" (intro ++ tags) ++ "\n\n"
  return if remaining.isEmpty then leading else leading ++ String.intercalate "\n" remaining ++ (if separated then "\n\n" else "\n")

def tidyFunc (line : String) : String :=
  if !line.startsWith "func " || !line.contains "{" then line
  else
    let pieces := line.splitOn "{"
    let sig := trim (pieces.headD "")
    let rest := trim (String.intercalate "{" (pieces.drop 1))
    let content := if rest.endsWith "}" then trim (rest.dropEnd 1).toString else ""
    sig ++ " {" ++ (if content.isEmpty then rest else " " ++ content ++ " }")

def tidy (body : String) : String := Id.run do
  let mut depth := 0
  let mut lines := []
  let mut compact := []
  for l in ((trim body).replace "\r" "").splitOn "\n" do
    let line := tidyFunc (trim l)
    if depth == 0 && line.startsWith "func " && line.endsWith "}" && line.contains " {" then
      let bits := line.splitOn " {"
      compact := compact ++ [(bits.headD "", "{" ++ String.intercalate " {" (bits.drop 1))]
      continue
    lines := lines ++ align compact
    compact := []
    let level := if line.startsWith "}" || line == ")" then depth-1 else depth
    lines := lines ++ [if line == "" then "" else String.ofList (List.replicate level '\t') ++ line]
    let ts := (tokenize line).1
    for t in ts do
      if t.s == "{" then depth := depth+1
      if t.s == "}" then depth := depth-1
    if line.endsWith "(" then depth := depth+1
    if line == ")" then depth := depth-1
  return String.intercalate "\n" (lines ++ align compact)

def file (src : Source) (existing : Option Parsed) (generated : List String) : String :=
  let head := (existing.map (·.src)).getD src
  let orig := if let some prev := existing then prev.src.imports ++ src.imports else src.imports
  let rest := (existing.map fun p => tidy p.rest).getD ""
  let body := String.intercalate "\n\n" ((rest :: generated).filter (!·.isEmpty))
  headerText head.header ++ "package " ++ head.pkg ++ "\n\n" ++ importBlock orig body ++ body ++ "\n"

end Got.Format
