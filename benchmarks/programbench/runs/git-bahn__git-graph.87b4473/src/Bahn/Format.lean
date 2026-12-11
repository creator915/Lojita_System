import Bahn.Types
import Bahn.WrapText
import Bahn.Graph
namespace Bahn.Format
open Bahn.Types Bahn.Graph

def abbr (s : String) := (s.take 7).toString

def shortDate (s : String) : String :=
  match (s.splitOn " ").filter (!·.isEmpty) with
  | _::month::day::_::year::_ =>
    let ms := ["Jan","Feb","Mar","Apr","May","Jun","Jul","Aug","Sep","Oct","Nov","Dec"]
    let pad := fun x : String => if x.length < 2 then "0" ++ x else x
    year ++ "-" ++ pad (toString (ms.idxOf month + 1)) ++ "-" ++ pad day
  | _ => s

def relative (now tm : Int) : String :=
  let n := (now - tm).natAbs
  let (v,unit) := if n >= 31536000 then (n / 31536000,"year")
    else if n >= 2592000 then (n / 2592000,"month")
    else if n >= 604800 then (n / 604800,"week")
    else if n >= 86400 then (n / 86400,"day")
    else if n >= 3600 then (n / 3600,"hour")
    else if n >= 60 then (n / 60,"minute") else (n,"second")
  if tm > now then toString (now-tm) ++ " seconds ago"
  else toString v ++ " " ++ unit ++ "s ago"

def summary (s : String) : String :=
  let lines := ((s.splitOn "\n").dropWhile String.isEmpty).takeWhile (!·.isEmpty)
  String.intercalate " " (lines.take 1 ++ (lines.drop 1).map fun x => x.trimAscii.toString)

def who (a : Identity) := a.name ++ " <" ++ a.email ++ ">"

def builtIn (c : Commit) (fmt refs : String) (colors : Bool) : List String :=
  if fmt == "o" || fmt == "oneline" then
    [ink colors 11 (abbr c.hash) ++ refs ++ " " ++ summary c.message]
  else
    let short := fmt == "s" || fmt == "short"
    let full := fmt == "f" || fmt == "full"
    let body := if short then [summary c.message,""] else c.message.splitOn "\n"
    ["commit " ++ ink colors 11 c.hash ++ refs] ++
    (if c.parents.length > 1 then ["Merge: " ++ String.intercalate " " (c.parents.map abbr)] else []) ++
    ["Author: " ++ who c.author] ++ (if full then ["Commit: " ++ who c.committer] else []) ++
    (if short then [] else ["Date:   " ++ c.author.date]) ++ [""] ++
    body.map (fun s => if s.isEmpty then "" else "    " ++ s)

def person (now : Int) (x : Identity) : Char → Option String
  | 'n' => some x.name
  | 'e' => some x.email
  | 'd' => some x.date
  | 's' => some (shortDate x.date)
  | 'r' => some (relative now x.epoch)
  | _ => none

def value (c : Commit) (refs : String) (colors : Bool) (now : Int) (k : List Char) : Option String :=
  match k with
  | ['H'] => some (ink colors 11 c.hash)
  | ['h'] => some (ink colors 11 (abbr c.hash))
  | ['P'] => some (String.intercalate " " c.parents)
  | ['p'] => some (String.intercalate " " (c.parents.map abbr))
  | ['d'] => some refs
  | ['n'] => some "\n"
  | ['B'] => some c.message
  | ['b'] => some (String.intercalate "\n" ((c.message.splitOn "\n").drop 2))
  | ['s'] => some (summary c.message)
  | ['a',ch] => person now c.author ch
  | ['c',ch] => person now c.committer ch
  | _ => none

def expand (f : List Char → Option String) (fmt : String) : String := Id.run do
  let mut cs := fmt.toList
  let mut s := ""
  for _ in [:fmt.length] do
    let ch::xs := cs | break
    cs := xs
    if ch == '%' then
      let m := xs.headD '!'
      let modif := ['+','-',' '].contains m
      let raw := if modif then xs.drop 1 else xs
      let k := raw.take (if raw.head? == some 'a' || raw.head? == some 'c' then 2 else 1)
      if let some v := f k then
        let rest := raw.drop k.length
        if modif then
          let later := String.ofList rest
          let key := String.ofList k
          if later.contains ("%" ++ key) || (m != ' ' && later.contains ("% " ++ key)) ||
             (m == '-' && later.contains ("%+" ++ key)) then
            s := s.push '%'
            continue
          if v.isEmpty then
            if m == '-' then s := String.ofList ((s.toList.reverse.dropWhile (· == '\n')).reverse)
          else if m == '+' then s := s.push '\n'
          else if m == ' ' then s := s.push ' '
        s := s ++ v
        cs := rest
        continue
    s := s.push ch
  return s

def formatLines (g : Layout) (o : Opts) (w : Wrap) (colors : Bool) (now : Int) (i : Nat) : List String :=
  let c := g.history.commits[i]!
  let refs := decorations g colors i
  let lines := if ["o","oneline","s","short","m","medium","f","full"].contains o.format then
      builtIn c o.format refs colors
    else ((expand (value c refs colors now) o.format).splitOn "\n").filter (!·.isEmpty)
  let w' := if o.wrap.headD "auto" == "auto" then
      let width := w.width.getD 0 - (g.width * 2 + 3)
      {w with width := if width >= 40 then some width else none}
    else w
  lines.flatMap (Bahn.WrapText.wrap w')

end Bahn.Format
