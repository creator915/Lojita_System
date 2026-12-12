import Ditaa.Types
namespace Ditaa.Markup
open Ditaa.Types

def attrs (cs : List Char) : List (String × String) := Id.run do
  let mut rest := cs
  let mut pairs := []
  for _ in [:cs.length] do
    rest := rest.dropWhile Char.isWhitespace
    if rest.isEmpty then break
    let name := rest.takeWhile (fun c => !c.isWhitespace && c != '=')
    rest := ((rest.drop name.length).dropWhile Char.isWhitespace)
    if rest.head? != some '=' then continue
    rest := rest.tail.dropWhile Char.isWhitespace
    let q := rest.headD ' '
    let quoted := q == '"' || q == '\''
    if quoted then rest := rest.tail
    let value := rest.takeWhile (fun c => if quoted then c != q else !c.isWhitespace)
    rest := rest.drop (value.length + if quoted then 1 else 0)
    pairs := ((String.ofList name).toLower,String.ofList value) :: pairs
  return pairs

def hash (s : String) : Nat :=
  let h := s.toList.foldl (fun a c => (a*31+c.toNat)%4294967296) 0
  (h ^^^ (h >>> 16)) % 16

def convert (s ext : String) : String × List (String × String) := Id.run do
  let cs := s.toList.toArray
  let mut i := 0
  let mut result := ""
  let mut num := 1
  let mut files : List (String × String) := []
  let mut comment := false
  let word := fun start n => (String.ofList (cs.extract start (start+n)).toList).toLower
  for _ in [:cs.size] do
    let some c := cs[i]? | break
    if c == '<' && word i 4 == "<!--" then comment := true
    if comment && c == '>' && word (i-2) 3 == "-->" then comment := false
    if !comment && c == '<' && word i 4 == "<pre" && (cs[i+4]?.getD ' ').isWhitespace then
      let mut j := i+4
      let mut quoted := ' '
      for _ in [i+4:cs.size] do
        let ch := cs[j]?.getD ' '
        if quoted != ' ' then
          if ch == quoted then quoted := ' '
        else if ch == '"' || ch == '\'' then quoted := ch
        else if ch == '>' then break
        j := j+1
      let a := attrs (cs.extract (i+4) j).toList
      if a.lookup "class" == some "textdiagram" && j < cs.size then
        let mut k := j+1
        for _ in [j+1:cs.size] do
          if cs[k]? == some '<' && word k 6 == "</pre>" then break
          k := k+1
        let body := if k == cs.size then "" else String.ofList (cs.extract (j+1) k).toList
        let name := (a.lookup "id").getD ("ditaa_diagram_" ++ toString num)
        if (a.lookup "id").isNone then num := num+1
        let filename := "images/" ++ name ++ ext
        files := (files.filter fun kv => kv.1 != filename) ++ [(filename,body)]
        result := result ++ "<img src=\"" ++ filename ++ "\" />"
        i := if k == cs.size then j+1 else k+6
        continue
    result := result.push c
    i := i+1
  return (result, files.mergeSort fun a b => hash a.1 <= hash b.1)

end Ditaa.Markup
