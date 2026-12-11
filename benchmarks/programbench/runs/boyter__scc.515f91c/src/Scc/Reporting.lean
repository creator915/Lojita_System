import Scc.Types
import Scc.Driver
import Scc.Frontend
namespace Scc.Reporting
open Scc.Types Scc.Driver Scc.Frontend

def dataFormats : List String := ["json","json2","csv","csv-stream","sql","sql-insert","openmetrics","cloc-yaml","html","html-table"]

abbrev Renderer := String → Config → List FileStat → String

def makeOutputs (render : Renderer) (c : Config) (files : List FileStat) : List Output := Id.run do
  let multi := c.get "format-multi"
  let mut separate : Array Output := #[]
  let mut stdout := ""
  if multi.isEmpty then
    let fmt := (c.get "format" "tabular").toLower
    let s := render fmt c files
    if fmt == "csv-stream" then separate := separate.push (.fd 1,s) else stdout := s
  else
    for spec in multi.splitOn "," do
      if let [fmtRaw,dst] := spec.splitOn ":" then
        let fmt := fmtRaw.toLower
        let conf := put (put c "wide" (toString (fmt == "wide"))) "format" fmt
        let s := if dataFormats.contains fmt || fmt == "wide" || fmt == "tabular" then render fmt conf files else ""
        if fmt == "csv-stream" then separate := separate.push (.fd 1,s)
        else if dst == "stdout" then stdout := stdout ++ s ++ "\n"
        else separate := separate.push (.reportFile dst fmtRaw,s)
  if c.get "output" != "" then
    let dest := c.get "output"
    separate := separate.push (.file dest 0o644,stdout)
    stdout := "results written to " ++ dest ++ "\n"
  return (separate.push (.fd 1,stdout)).toList

end Scc.Reporting
