import Quill.Types
import Quill.Cli
import Quill.Wire
namespace Quill.Media
open Quill.Types Quill.Cli

def digits := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray
def digit (n : Nat) := digits[n%64]?.getD '='
def base64 (bs : List UInt8) : String := Id.run do
  let mut bits := 0
  let mut v := 0
  let mut s := ""
  for b in bs do
    v := v * 256 + b.toNat
    bits := bits+8
    if bits >= 12 then
      s := s.push (digit (v / 64))
      s := s.push (digit v)
      v := 0
      bits := 0
    else
      bits := bits-6
      s := s.push (digit (v / (2^bits)))
      v := v % (2^bits)
  if bits == 2 then return (s.push (digit (v*16))) ++ "=="
  if bits == 4 then return (s.push (digit (v*4))).push '='
  return s

def toHex (bs : List UInt8) : String :=
  let ds := "0123456789abcdef".toList.toArray
  bs.foldl (fun s b => (s.push (ds[b.toNat / 16]?.getD '0')).push (ds[b.toNat % 16]?.getD '0')) ""

def mime (f : String) :=
  match (suffixOf f).toLower with
  | ".svg" => "image/svg+xml"
  | ".png" => "image/png"
  | ".jpeg" | ".jpg" => "image/jpeg"
  | ".webp" => "image/webp"
  | ".gif" => "image/gif"
  | ".bmp" => "image/bmp"
  | ".ico" => "image/x-icon"
  | _ => "application/octet-stream"

def embedded (o : Opt) := (o.flag "self-contained" || o.flag "embed-resources") &&
  ["html","html4","html5","revealjs"].contains o.writer

def prop (tagName s : String) : String :=
  (splitOnce "\"" (splitOnce (tagName ++ "=\"") s).2).1

def sources (o : Opt) (r : Result) : KV := Id.run do
  if r.code != 0 || o.flag "sandbox" then return []
  let paths := if embedded o then
      let tags := ((r.out.splitOn "<img").drop 1).map fun s => prop "src" (splitOnce ">" s).1
      tags.map (fun s => ("img",s)) ++ (if o.standalone then (o.vals "css").map (fun s => ("css",s)) else [])
    else if o.writer == "rtf" then
      ((r.out.splitOn "[image: ").drop 1).map fun s => ("rtf",(splitOnce "]" s).1)
    else []
  let mut fs := []
  for (kind,f) in paths.eraseDups do
    if f == "" || f.contains ":" || f.startsWith "/" || (f.splitOn "/").contains ".." then continue
    for dir in (o.get "resource-path" ".").splitOn ":" ++ ["."] do
      let path := if dir == "." || dir == "" then f else dir ++ "/" ++ f
      fs := ("media-" ++ kind,path) :: fs
  return fs.reverse.eraseDups

def compactCss (s : String) : String :=
  let p := s.splitOn "/*"
  let stripped := p.headD "" ++ String.join ((p.drop 1).map (fun x => (splitOnce "*/" x).2))
  String.intercalate "\n" ((stripped.splitOn "\n").map trim)

def findFile (o : Opt) (files : KV) (f : String) : Option String :=
  ((o.get "resource-path" ".").splitOn ":" ++ ["."]).findSome? fun dir =>
    files.lookup (if dir == "." || dir == "" then f else dir ++ "/" ++ f)

def attach (o : Opt) (r : Result) (files : KV) : Result := Id.run do
  if r.code != 0 then return r
  let mut err := r.err
  let mut out := r.out
  if o.writer == "rtf" then
    for s in ((r.out.splitOn "[image: ").drop 1) do
      let f := (splitOnce "]" s).1
      if let some data := findFile o files f then
        let tagName := if mime f == "image/jpeg" then "jpegblip" else "pngblip"
        out := out.replace ("{\\cf1 [image: " ++ f ++ "]\\cf0}") ("{\\pict\\" ++ tagName ++ " " ++ data ++ "}")
      else
        err := err ++ "[WARNING] Could not fetch resource " ++ f ++ ": PandocResourceNotFound " ++ Wire.quote f ++ "\n"
  if embedded o then
    if out.contains "<style>" then
      let (a,b) := splitOnce "<style>" out
      let (sheet,rest) := splitOnce "</style>" b
      out := a ++ "<style>" ++ compactCss sheet ++ "</style>" ++ rest
    for f in o.vals "css" do
      let key := "<link rel=\"stylesheet\" href=\"" ++ f ++ "\" />"
      if out.contains key then
        if let some css := findFile o files f then
          out := out.replace key ("<style type=\"text/css\">" ++ css ++ "</style>")
        else err := err ++ "[WARNING] Could not fetch resource " ++ f ++ "\n"
    let tags := out.splitOn "<img"
    out := tags.headD ""
    for x in tags.drop 1 do
      let (a,b) := splitOnce ">" x
      let mut attrs := a.replace "\n" " "
      let f := prop "src" attrs
      let alt := prop "alt" attrs
      if f != "" && !f.startsWith "data:" then
        if let some data := findFile o files f then
          attrs := attrs.replace ("src=\"" ++ f ++ "\"") ("src=\"data:" ++ mime f ++ ";base64," ++ data ++ "\"")
        else err := err ++ "[WARNING] Could not fetch resource " ++ f ++ "\n"
      out := out ++ "<img role=\"img\"" ++ (if alt == "" then "" else " aria-label=\"" ++ alt ++ "\"") ++ attrs ++ ">" ++ b
  return {r with out,err}

end Quill.Media
