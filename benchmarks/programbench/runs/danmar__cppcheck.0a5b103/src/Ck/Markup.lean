import Ck.Base
import Ck.World
namespace Ck.Markup
open Ck.Base Ck.World

structure Element where
  name : String
  raw : String
  depth : Nat
  body : String
  line : Nat
  deriving Inhabited, Repr

def prop (e : Element) (key : String) : Option String := Id.run do
  let s := (e.raw.replace "\t" " ").replace "\n" " "
  let pat := " " ++ key
  for item in (s.splitOn pat).tail do
    let w := clean item
    if !w.startsWith "=" then continue
    let v := clean (skip w 1)
    let q := (v.take 1).toString
    if q == "\"" || q == "'" then return some (before (skip v 1) q)
  return none

structure XmlError where
  kind : String
  line : Nat
  elem : String := ""
  deriving Inhabited, Repr

def XmlError.format (e : XmlError) : String :=
  let n := match e.kind with
    | "EMPTY_DOCUMENT" => "13 (0xd)"
    | "MISMATCHED_ELEMENT" => "14 (0xe)"
    | "PARSING_ELEMENT" => "6 (0x6)"
    | "PARSING_ATTRIBUTE" => "7 (0x7)"
    | "PARSING_TEXT" => "8 (0x8)"
    | "PARSING_COMMENT" => "10 (0xa)"
    | _ => "15 (0xf)"
  "Error=XML_ERROR_" ++ e.kind ++ " ErrorID=" ++ n ++ " Line number=" ++ toString e.line ++
    (if e.elem == "" then "" else ": XMLElement name=" ++ e.elem)

-- Read elements in preorder. The depth field preserves enough nesting for
-- structural validation of configuration and suppression documents.
def elements (s : String) : Except XmlError (List Element) := do
  let s := if s.startsWith "\uFEFF" then skip s 1 else s
  if clean s == "" then throw ⟨"EMPTY_DOCUMENT",0,""⟩
  let parts := s.splitOn "<"
  if parts.length == 1 then throw ⟨"PARSING_TEXT",1,""⟩
  let mut ln := ((parts.headD "").splitOn "\n").length
  let mut stack : List Element := []
  let mut out := []
  let mut comment := false
  for part in parts.tail do
    let n := ln
    ln := ln + (part.splitOn "\n").length - 1
    if comment || part.startsWith "!--" then
      comment := !part.contains "-->"
      continue
    if part.startsWith "?" || part.startsWith "!" then continue
    let raw := clean (before part ">")
    if raw.isEmpty then throw ⟨"PARSING",n,""⟩
    let close := raw.startsWith "/"
    let tag := if close then skip raw 1 else raw
    let name := String.ofList (tag.toList.takeWhile fun c => !c.isWhitespace && c != '/')
    if !part.contains ">" then throw ⟨"PARSING_ELEMENT",n,name⟩
    if close then
      let some e := stack.head? | throw ⟨"PARSING",n,""⟩
      if e.name != name then throw ⟨"MISMATCHED_ELEMENT",e.line,e.name⟩
      stack := stack.tail
    else
      let e : Element := ⟨name,raw,stack.length,clean (after part ">"),n⟩
      out := e :: out
      if !raw.endsWith "/" then stack := e :: stack
  if comment then throw ⟨"PARSING_COMMENT",ln,""⟩
  if let some e := stack.head? then throw ⟨"MISMATCHED_ELEMENT",e.line,e.name⟩
  return out.reverse

def checkPlatform (p : String) : Run Unit := do
  if p == "" then fail "empty platform specified."
  if ["native","unspecified","unix32","unix64","win32A","win32W","win64"].contains p then return
  traceLookup ("looking for platform '" ++ p ++ "'")
  let filename := if ((p.splitOn "/").getLast?.getD "").contains '.' then p else p ++ ".xml"
  for root in ["/work","/work/platforms","/workspace","/workspace/platforms","/usr/local/share/Cppcheck/platforms"] do
    let path := joinPath root filename
    let note := "try to load platform file '" ++ path ++ "' ... "
    match ← content path with
    | none => traceLookup (note ++ "Error=XML_ERROR_FILE_NOT_FOUND ErrorID=3 (0x3) Line number=0: filename=" ++ path)
    | some xml =>
      match elements xml with
      | .ok (e :: _) =>
        if e.name == "platform" then
          traceLookup (note ++ "Success")
          return
      | .error er => traceLookup (note ++ er.format)
      | _ => pure ()
    if p.startsWith "/" then break
  fail ("unrecognized platform: '" ++ p ++ "'.")

def checkDef (es : List Element) : Except String (List String) := do
  let some root := es.head? | throw "Bad XML"
  let badVersion := "File is of unsupported format version"
  if root.name != "def" then throw (badVersion ++ " '" ++ root.name ++ "'")
  let v := ((prop root "format").getD "1").toInt?.getD 1
  if v != 1 && v != 2 then throw badVersion
  let mut unknown := []
  for e in es.tail do
    let mut needed := []
    if e.depth == 1 then
      match e.name with
      | "define" | "platformtype" => needed := ["name","value"]
      | "function" | "podtype" | "reflection" => needed := ["name"]
      | "container" | "smart-pointer" => needed := ["id"]
      | "markup" => needed := ["ext"]
      | "resource" | "memory" | "entrypoint" | "type-checks" | "keyword" => pure ()
      | _ => unknown := e.name :: unknown
    else if e.name == "arg" && e.depth == 2 then needed := ["nr"]
    for k in needed do
      if (prop e k).isNone then throw ("Missing attribute '" ++ k ++ "'")
  return unknown.eraseDups.mergeSort

def loadLibrary (name : String) : Run Bool := do
  let filename := if ((name.splitOn "/").getLast?.getD "").contains '.' then name else name ++ ".cfg"
  let msg := "cppcheck: Failed to load library configuration file '" ++ name ++ "'. "
  for root in ["","/workspace/","/workspace/cfg/","/usr/local/share/Cppcheck/cfg/"] do
    let file := root ++ filename
    traceLookup ("looking for library '" ++ file ++ "'")
    if let some src ← content file then
      match elements src with
      | .error er => logText (er.format ++ "\n" ++ msg ++ "Bad XML\n")
      | .ok [] => logText ("\n" ++ msg ++ "Bad XML\n")
      | .ok es =>
        match checkDef es with
        | .error why => logText (msg ++ why ++ "\n")
        | .ok unknown =>
          if !unknown.isEmpty then
            logText ("cppcheck: Found unknown elements in configuration file '" ++ name ++ "': " ++
              String.intercalate ", " unknown ++ "\n")
          return true
      return false
    if filename.startsWith "/" then break
  traceLookup ("library not found: '" ++ name ++ "'")
  logText (msg ++ "File not found\n")
  return false

def loadLibraries : Run Unit := do
  unless ← loadLibrary "std.cfg" do
    abortText ("Failed to load std.cfg. Your Cppcheck installation is broken, please re-install. " ++
      "The Cppcheck binary was compiled with FILESDIR set to \"/usr/local/share/Cppcheck\" and " ++
      "will therefore search for std.cfg in /usr/local/share/Cppcheck/cfg.\n")
  let o ← options
  let mut ok := true
  for name in (o.values "library").eraseDups do
    if !(← loadLibrary name) then ok := false
  if !ok then abortText ""

end Ck.Markup
