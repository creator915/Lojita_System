import Pix.Types
import Pix.Cli
import Pix.Inflate
namespace Pix.Http
open Pix.Types

def isURL (p : String) : Bool := p.startsWith "http://" || p.startsWith "https://"
def failure := "ANSImage: image download failed"
def limit : Nat := 67108864
def getError (s msg : String) := "Get \"" ++ s ++ "\": " ++ msg

structure Url where
  text : String
  tls : Bool
  authority : String
  host : String
  port : Nat
  path : String
  deriving Repr

def ipv4 (s : String) : Option Nat := do
  if s.toLower == "localhost" then return 0x7f000001
  let octets := s.splitOn "."
  if octets.length != 4 then return ← none
  let mut n := 0
  for v in octets do
    let some k := v.toNat? | none
    if k > 255 then return ← none
    n := 256*n+k
  return n

def encodePath (s : String) : String := Id.run do
  let mut str := ""
  let digit := fun (i : Nat) => Char.ofNat (if i < 10 then 48+i else 55+i)
  for b in s.toUTF8.data do
    let n := b.toNat
    let c := Char.ofNat n
    if n > 126 || n ≤ 32 || "\"<>\\^`{|}".contains c then
      str := ((str.push '%').push (digit (n/16))).push (digit (n%16))
    else str := str.push c
  return str

def parse (s : String) : Except String Url := do
  if !isURL s then throw (getError s "unsupported protocol scheme")
  let problem := "parse \"" ++ s ++ "\": "
  let tls := s.startsWith "https:"
  let base := (s.drop (if tls then 8 else 7)).toString
  if s.toList.any (fun c => c.toNat < 32 || c.toNat == 127) then
    throw (problem ++ "net/url: invalid control character in URL")
  let rest := (base.splitOn "#").headD ""
  let auth := String.ofList (rest.toList.takeWhile fun c => c != '/' && c != '?')
  let tail := (rest.drop auth.length).toString
  if auth.isEmpty then
    throw (getError (if rest.isEmpty then (if tls then "https:" else "http:") else s)
      "http: no Host in request URL")
  if auth.contains ' ' then throw (problem ++ "invalid character \" \" in host name")
  let domain := (auth.splitOn "@").getLast?.getD auth
  let parts := domain.splitOn ":"
  let mut host := domain
  let mut port := if tls then 443 else 80
  if domain.startsWith "[" && !(domain.contains ']') then
    throw (problem ++ "missing ']' in host")
  if parts.length > 1 && !domain.endsWith "]" then
    let tok := parts.getLast?.getD ""
    host := String.intercalate ":" parts.dropLast
    if tok != "" then
      let some n := tok.toNat? | throw (problem ++ "invalid port \":" ++ tok ++ "\" after host")
      if n > 65535 then throw (getError s ("dial tcp: address " ++ tok ++ ": invalid port"))
      port := n
  let path := (if tail.startsWith "/" then "" else "/") ++ tail
  for xs in (((path.splitOn "?").headD "").splitOn "%").tail do
    let esc := xs.toList.take 2
    if esc.length != 2 || esc.any (fun c => Cli.digit c ≥ 16) then
      throw (problem ++ "invalid URL escape \"%" ++ String.ofList esc ++ "\"")
  return ⟨s.replace " " "%20",tls,domain,host,port,encodePath path⟩

def redirect (u : Url) (location : String) : String :=
  if location.contains "://" then location
  else
    let scheme := if u.tls then "https:" else "http:"
    if location.startsWith "//" then scheme ++ location
    else
      let prev := (u.path.splitOn "?").headD ""
      let folder := String.intercalate "/" (prev.splitOn "/").dropLast ++ "/"
      let joined := if location.startsWith "/" then location
                    else if location.startsWith "?" then prev ++ location
                    else folder ++ location
      let parts := joined.splitOn "?"
      let components := ((parts.headD "").splitOn "/").tail
      let normalized := components.foldl (fun (acc : List String) part =>
        if part == ".." then acc.tail else if part == "." then acc else part :: acc) []
      let query := if parts.length > 1 then "?" ++ String.intercalate "?" parts.tail else ""
      scheme ++ "//" ++ u.authority ++ "/" ++ String.intercalate "/" normalized.reverse ++ query

def request (u : Url) (referrer : String) : ByteArray :=
  ("GET " ++ u.path ++ " HTTP/1.1\r\nHost: " ++ u.authority ++
    "\r\nUser-Agent: Go-http-client/1.1\r\n" ++
    (if referrer == "" || (!u.tls && referrer.startsWith "https:") then ""
     else "Referer: " ++ referrer ++ "\r\n") ++
    "Accept-Encoding: gzip\r\n" ++ (if u.tls then "Connection: close\r\n" else "") ++ "\r\n").toUTF8

def line (bs : ByteArray) (start : Nat) : Except String (String × Nat) := do
  for i in [start:min bs.size (start+65536)] do
    if byte bs i == 10 then
      let stop := if i > start && byte bs (i-1) == 13 then i-1 else i
      return ((String.fromUTF8? (bs.extract start stop)).getD "", i+1)
  throw "unexpected EOF"

def unchunk (bs : ByteArray) (start : Nat) : Except String ByteArray := do
  let mut out := ByteArray.empty
  let mut i := start
  for _ in [:bs.size/3] do
    let (size,j) ← line bs i
    let some n := Cli.parseUint ("0x" ++ (size.splitOn ";").headD "") | throw failure
    if n == 0 then return out
    if j+n+2 > bs.size then throw "unexpected EOF"
    out := out ++ bs.extract j (j+n)
    i := j+n+2
  throw failure

inductive Response where
  | image (data : ByteArray)
  | follow (location : String)

structure Metadata where
  start : Nat
  status : Nat
  location : String
  chunks : Bool
  gzip : Bool
  length : Option Nat

def metadata (bs : ByteArray) : Except String Metadata := do
  let (first,start) ← line bs 0
  let status := (((first.splitOn " ")[1]?).getD "").toNat?.getD 0
  let mut location := ""
  let mut chunks := false
  let mut gzip := false
  let mut length := none
  let mut i := start
  for _ in [:1024] do
    let (header,j) ← line bs i
    i := j
    if header == "" then return ⟨i,status,location,chunks,gzip,length⟩
    let parts := header.splitOn ":"
    let value := (String.intercalate ":" parts.tail).trimAscii.toString
    match (parts.headD "").toLower with
    | "location" => location := value
    | "content-length" => length := value.toNat?
    | "transfer-encoding" => chunks := value.toLower == "chunked"
    | "content-encoding" => gzip := value.toLower == "gzip"
    | _ => pure ()
  throw failure

-- A peer can keep the TCP connection open after the response.
def complete (bs : ByteArray) : Bool :=
  match metadata bs with
  | .error _ => false
  | .ok m =>
    if m.status != 200 then true
    else if m.chunks then
      bs.size ≥ 5 && be32 bs (bs.size - 4) == 0x0d0a0d0a && (unchunk bs m.start).isOk
    else match m.length with
      | none => false
      | some n => bs.size ≥ m.start+n

def response (u : Url) (bs : ByteArray) : Except String Response := do
  if bs.size == 0 then throw (getError u.text "EOF")
  let ⟨i,status,location,chunks,gzip,length⟩ ← metadata bs
  if [301,302,303,307,308].contains status && location != "" then
    return .follow location
  if status != 200 then throw failure
  let data ← if chunks then unchunk bs i else pure (bs.extract i (i + length.getD bs.size))
  if gzip then
    match Inflate.gunzip data limit with
    | .ok img => return .image img
    | .error _ => throw "image: unknown format"
  return .image data

end Pix.Http
