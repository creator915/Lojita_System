import Ws.Core
import Ws.Names
import Ws.Schema
import Ws.Ports
import Ws.Server
import Ws.Raw
namespace Ws.Client
open Ws.Core Ws.Names Ws.Schema Ws.Ports Ws.Server

def preludeGo := r#"// against "unused imports"
var _ time.Time
var _ xml.Name

type AnyType struct {
	InnerXML string `xml:",innerxml"`
}

type AnyURI string

type NCName string"#

def header (pkg : String) (raw := false) : String :=
  let libs := ["context","encoding/xml"] ++ if raw then ["time","github.com/hooklift/gowsdl/soap"]
    else ["github.com/hooklift/gowsdl/soap","time"]
  (if raw then "\n" else "") ++ heading pkg ++ imports libs raw ++ preludeGo

def renderClient (o : Options) (root : Node) (schemas : List Node) (ss : List Service) : String :=
  let types := generate o root schemas
  blocks ([header (effectivePkg o).trimAscii.toString,types] ++ ss.map render) ++ "\n"

def numeric (s : String) :=
  let digits := String.ofList (s.toList.takeWhile Char.isDigit)
  if !digits.isEmpty && (s.drop digits.length).startsWith "i" then digits ++ "i" else digits

def packageError (pkg : String) : Option String := Id.run do
  let s := pkg.trimAscii.toString
  let extra := " (and 1 more errors)"
  let first := "4:9: expected 'IDENT', found "
  let num := numeric s
  if !num.isEmpty then
    if (s.drop num.length).startsWith "p" then
      return some ("4:" ++ toString (9+num.length) ++ ": 'p' exponent requires hexadecimal mantissa" ++ extra)
    return some (first ++ num)
  let name := String.ofList (s.toList.takeWhile (fun c => alpha c || c.isDigit))
  if keywords.contains name then return some (first ++ "'" ++ name ++ "'" ++ extra)
  if name == s then return none
  let tail := (s.drop name.length).toString.trimAsciiStart.toString
  let pos := "4:" ++ toString (9+s.utf8ByteSize-tail.utf8ByteSize) ++ ": "
  let c := tail.toList.headD ' '
  if c == '@' then return some (pos ++ "illegal character U+0040 '@'")
  if c == '$' then return some (pos ++ "illegal character U+0024 '$'")
  let token := if alpha c then String.ofList (tail.toList.takeWhile alpha) else "'" ++ String.singleton c ++ "'"
  return some (if name.isEmpty then first ++ token ++ (if s.length == 1 then extra else "") else pos ++ "expected ';', found " ++ token)

def rawClient (o : Options) (root : Node) (schemas : List Node) (ss : List Service) : String :=
  Ws.Raw.layout (header (effectivePkg o) true) o root schemas ss

def badName (s : String) := !s.isEmpty && s.toList.head?.any Char.isDigit

def errorIn (line : String) : Option (Nat × String) := Id.run do
  let s := line.trimAsciiStart.toString
  let col := line.utf8ByteSize - s.utf8ByteSize + 1
  if s.startsWith "type " then
    let rest := (s.drop 5).toString
    let name := (rest.splitOn " ").headD ""
    if rest.startsWith " struct" then
      return some (col+6, "expected 'IDENT', found 'struct' (and 1 more errors)")
    if keywords.contains name then
      let count := if name == "map" then "5" else "4"
      return some (col+5, "expected 'IDENT', found '" ++ name ++ "' (and " ++ count ++ " more errors)")
    if badName name then
      let more := if s.endsWith "interface {" then " (and 2 more errors)" else ""
      return some (col+5, "expected 'IDENT', found " ++ numeric name ++ more)
    let lhs := String.ofList (name.toList.takeWhile (fun c => alpha c || c.isDigit))
    if lhs != name then
      let token := ((name.drop lhs.length).take 1).toString
      return some (col+5+lhs.utf8ByteSize,"expected type, found '" ++ token ++ "' (and 3 more errors)")
    let t := (rest.drop (name.length+1)).toString
    if badName t then return some (col+6+name.utf8ByteSize,"expected type, found " ++ numeric t)
  if s.startsWith "err := service.client.CallContext" then
    let parts := s.splitOn "\""
    if parts.length > 3 then
      let pos := col + (parts.headD "").utf8ByteSize + (parts[1]?.getD "").utf8ByteSize + 2
      return some (pos, "missing ',' in argument list")
  if badName s then
    let msg := if s.contains "(" then " (and 4 more errors)" else ""
    return some (col,"expected '}', found " ++ numeric s ++ msg)
  return none

def diagnostics (o : Options) (root : Node) (schemas : List Node) (ss : List Service) : Option String := Id.run do
  if let some error := packageError (effectivePkg o) then return some error
  let invalid := ss.any fun s => s.name.toList.any (fun c => !(alpha c || c.isDigit)) ||
    badName s.name || s.priv == "" || keywords.contains s.priv || s.methods.any (fun m => badName m.name || m.action.contains '"' )
  if !invalid && !(schemas.any fun s => (descend s).any fun e =>
    badName e.name || badName (unqual e.typ)) then return none
  let mut num := 0
  for line in (rawClient o root schemas ss).splitOn "\n" do
    num := num + 1
    if let some (col,msg) := errorIn line then
      return some (toString num ++ ":" ++ toString col ++ ": " ++ msg)
  return none

end Ws.Client
