import Rhit.Types
import Rhit.Log
import Rhit.Hist
import Rhit.Tables
import Rhit.Filters
import Rhit.Report
import Rhit.Driver
namespace Rhit.Main
def app := Rhit.Driver.run {
  filter := Rhit.Filters.build
  fmt := Rhit.Hist.fmt
  field := fun c calendar hs f => if f == "date" || f == "time" then Rhit.Hist.renderOn c calendar hs f
    else Rhit.Tables.renderOn c calendar hs f
  exportHits := Rhit.Log.exportHits }
end Rhit.Main
