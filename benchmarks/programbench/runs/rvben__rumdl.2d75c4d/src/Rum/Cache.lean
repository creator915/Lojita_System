import Rum.Types
import Rum.Args
import Rum.Config
import Rum.Engine
import Rum.Convert
import Rum.Output
import Rum.Space
namespace Rum.Cache
open Rum.Types Rum.Args Rum.Engine Rum.Convert

-- Results are local to this implementation/version. Include the file set:
-- changing another path can invalidate the relative-link analysis.
def fingerprint (s : String) : String :=
  toString (hash s) ++ "-" ++ toString (hash (s ++ "rumdl:0.1.13"))

def context (c : Cli) (cfg : Config.Data) (files : List String) : String :=
  fingerprint (reprStr (cfg.raw, c.opts, files.mergeSort (· <= ·)))

def key (root ctx path src : String) :=
  root ++ "/0.1.13/" ++ fingerprint (path ++ "\n" ++ src) ++ "_" ++ ctx ++ ".json"

def field (obj : Value) (k : String) : Option Value :=
  match obj with | .obj fields => fields.lookup k | _ => none

def number (v : Value) (k : String) : Option Nat := do
  let .atom s ← field v k | none
  s.toNat?

def stringVal (v : Value) (k : String) : Option String := do
  let .str s ← field v k | none
  return s

def fromJson (v : Value) : Option Issue := do
  let name ← stringVal v "rule"
  let rule ← (cut name 2).toNat?
  let line ← number v "line"
  let col ← number v "column"
  let msg ← stringVal v "message"
  let severity ← stringVal v "severity"
  let value ← field v "fix"
  let fix ← match value with
    | .atom "null" => some none
    | _ => do
      let span ← field value "range"
      let a ← number span "start"
      let z ← number span "end"
      let s ← stringVal value "replacement"
      some (some (Fix.mk a z s))
  return ⟨rule,line,col,msg,fix,severity⟩

def restore (c : Cli) (cfg : Config.Data) (files : List String) (cwd path src data : String) : Option Report := do
  let .arr vs ← (parseFlow data false false).toOption | none
  let issues ← vs.mapM fromJson
  let name := if has c.opts "show-full-path" then cwd ++ "/" ++ path else path
  let norm := src.replace "\r\n" "\n"
  let d : Doc := ⟨Space.scan norm,norm,name,c.opts ++ cfg.options,false,files⟩
  return ⟨d,issues,d,issues,false,0,path⟩

def run (c : Cli) (cfg : Config.Data) (files : List String) (cwd : String)
    (inputs : List (String × String × String)) (cached : Options) (fixing : Bool) : List Report × Options := Id.run do
  let mut reports := #[]
  let mut writes := []
  for (path,src,target) in inputs do
    -- Never apply edits from a cache. Formatting always re-parses the document.
    if !fixing && !target.isEmpty then
      if let some data := cached.lookup target then
        if let some r := restore c cfg files cwd path src data then
          reports := reports.push r
          continue
    let r := analyze c cfg files cwd path src fixing
    reports := reports.push r
    if !target.isEmpty && !has cached target then
      writes := (target,Output.render "json" [(r.doc,r.issues)] false false 0) :: writes
  return (reports.toList,writes)

end Rum.Cache
