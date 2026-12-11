import JsV.RegexSyntax
import JsV.NetFormat
namespace JsV.UriFormat

open JsV.RegexSyntax (dec letter hex)
open JsV.NetFormat (inRange ipv6)

def ucschar (n : Nat) := inRange n 0xa0 0xd7ff || inRange n 0xf900 0xfdcf ||
  inRange n 0xfdf0 0xffef ||
  ((inRange n 0x10000 0xdfffd || inRange n 0xe1000 0xefffd) && n%65536 < 65534)
def iprivate (n : Nat) :=
  inRange n 0xe000 0xf8ff || inRange n 0xf0000 0xffffd || inRange n 0x100000 0x10fffd

def unreserved (iri : Bool) (c : Char) := letter c || dec c || "-._~".toList.contains c ||
  (iri && ucschar c.toNat)
def subDelim (c : Char) := "!$&'()*+,;=".toList.contains c
def regChar (iri : Bool) (c : Char) := unreserved iri c || subDelim c
def pchar (iri : Bool) (c : Char) := regChar iri c || c == ':' || c == '@'

def scanPct (raw : Char → Bool) : List Char → Bool
  | '%' :: h :: l :: t => hex h && hex l && scanPct raw t
  | '%' :: _ => false
  | c :: t => raw c && scanPct raw t
  | [] => true

def splitFirst (c : Char) (cs : List Char) : List Char × Option (List Char) :=
  (cs.takeWhile (· != c), (cs.dropWhile (· != c)).tail?)

def ipLiteral (cs : List Char) : Bool :=
  match cs with
  | v :: t =>
    if v == 'V' || v == 'v' then
      let (ver, addr) := splitFirst '.' t
      !ver.isEmpty && ver.all hex &&
        addr.any (fun a => !a.isEmpty && a.all fun c => regChar false c || c == ':')
    else ipv6 (String.ofList cs)
  | [] => false

def hostPort (iri : Bool) : List Char → Bool
  | '[' :: t =>
    let (host, tail) := splitFirst ']' t
    ipLiteral host && match tail with
    | some [] => true
    | some (':' :: port) => port.all dec
    | _ => false
  | t =>
    let (host, port) := splitFirst ':' t
    scanPct (regChar iri) host && (port.getD []).all dec

def authority (iri : Bool) (cs : List Char) : Bool :=
  let (left, right) := splitFirst '@' cs
  match right with
  | none => hostPort iri left
  | some hp => scanPct (fun c => regChar iri c || c == ':') left && hostPort iri hp

def hierarchy (iri : Bool) (cs : List Char) : Bool :=
  let pathChar := fun c => pchar iri c || c == '/'
  match cs with
  | '/' :: '/' :: rest =>
    let (auth,path) := splitFirst '/' rest
    authority iri auth && scanPct pathChar (path.getD [])
  | _ => scanPct pathChar cs

def scheme (cs : List Char) : Bool :=
  cs.head?.any letter && cs.all fun c => letter c || dec c || "+.-".toList.contains c

def uri (s : String) (iri relativeOK : Bool) : Bool :=
  let (pq,fragment) := splitFirst '#' s.toList
  let (path,query) := splitFirst '?' pq
  let qchar := fun c => pchar iri c || c == '/' || c == '?'
  scanPct qchar (fragment.getD []) &&
  scanPct (fun c => qchar c || (iri && iprivate c.toNat)) (query.getD []) &&
  (let first := fun c => c != ':' && c != '/'
   match path.dropWhile first with
   | ':' :: t => scheme (path.takeWhile first) && hierarchy iri t
   | _ => relativeOK && hierarchy iri path)

def varSpec (s : String) : Bool :=
  let cs := s.toList
  let before := fun c => c != '*' && c != ':'
  let nm := cs.takeWhile before
  let parts := (String.ofList nm).splitOn "."
  parts.all (fun p => !p.isEmpty && scanPct (fun c => letter c || dec c || c == '_') p.toList) &&
  match cs.dropWhile before with
  | [] | ['*'] => true
  | ':' :: t => !t.isEmpty && t.head? != some '0' && t.length ≤ 4 && t.all dec
  | _ => false

def expression (cs : List Char) : Bool :=
  let vars := match cs with
    | c :: t => if "+#./;?&=,!@|".toList.contains c then t else cs
    | [] => []
  ((String.ofList vars).splitOn ",").all varSpec

def litChar (c : Char) : Bool :=
  let n := c.toNat
  n == 0x21 || inRange n 0x23 0x24 || n == 0x26 || inRange n 0x28 0x3b ||
  n == 0x3d || inRange n 0x3f 0x5b || n == 0x5d || n == 0x5f || inRange n 0x61 0x7a ||
  n == 0x7e || ucschar n || iprivate n

def templateLoop : Nat → List Char → Bool
  | _, [] => true
  | n+1, '{' :: t =>
    let (expr,after) := splitFirst '}' t
    expression expr && after.any (templateLoop n)
  | n+1, '%' :: h :: l :: t => hex h && hex l && templateLoop n t
  | n+1, c :: t => litChar c && templateLoop n t
  | 0, _ :: _ => false

def uriTemplate (s : String) : Bool := templateLoop s.toList.length s.toList

end JsV.UriFormat
