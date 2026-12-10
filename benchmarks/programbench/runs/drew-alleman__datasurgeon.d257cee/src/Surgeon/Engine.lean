import Surgeon.Types
import Std.Data.HashSet.Basic
namespace Surgeon.Engine
open Surgeon.Types

structure Plan where
  detectors : List Detector
  accept : String → Bool
  clean : Bool
  thorough : Bool
  display : Bool
  lineNums : Bool
  hide : Bool
  csv : Bool

def makePlan (c : Config) (ds : List Detector) (accept : String → Bool) : Plan :=
  let selected := ds.filter fun d => c.on d.flag
  ⟨if selected.isEmpty then ds else selected, accept, c.on "C", c.on "T",
   c.on "D", c.on "l", c.on "X", c.output.endsWith ".csv"⟩

def csvHeader (p : Plan) : String :=
  (if p.hide then "" else "content_type, ") ++
  (if p.display then "file, " else "") ++
  (if p.lineNums then "line, " else "") ++ "data\n"

def formatItem (p : Plan) (file : String) (n : Nat) (tag value : String) : String :=
  if p.csv then
    (if p.hide then "" else tag ++ ", ") ++
    (if p.display then file ++ ", " else "") ++
    (if p.lineNums then toString n ++ ", " else "") ++ value ++ "\n"
  else
    (if p.hide then "" else tag ++ (if p.lineNums || p.display then ", " else ": ")) ++
    (if p.display then "file: " ++ file ++ " " else "") ++ value ++
    (if p.lineNums then ", line: " ++ toString n else "") ++ "\n"

-- The whole input line can be reported once per match. Keep references here;
-- formatting it eagerly for every hit could require quadratic peak memory.
def lineHits (p : Plan) (line : String) : List (String × String) := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut rev := []
  let showLine := !p.clean && p.accept line
  for d in p.detectors do
    for value in d.scan line do
      if showLine then
        rev := (d.label,line) :: rev
        if !p.thorough then return rev.reverse
      if !seen.contains value then
        seen := seen.insert value
        if p.accept value then
          rev := (d.label,value) :: rev
          if !p.thorough then return rev.reverse
  return rev.reverse

def lineOutput (p : Plan) (file : String) (n : Nat) (line : String) : String :=
  (lineHits p line).foldl (fun out pair => out ++ formatItem p file n pair.1 pair.2) ""

end Surgeon.Engine
