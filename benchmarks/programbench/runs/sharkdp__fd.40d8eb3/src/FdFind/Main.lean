import FdFind.Types
import FdFind.Engine
import FdFind.Walk
import FdFind.Ignore
import FdFind.Meta
import FdFind.Pattern
import FdFind.Output
import FdFind.Ui
import FdFind.Cli
namespace FdFind.Main
open FdFind.Types

def parts := FdFind.Engine.Parts.mk
  FdFind.Cli.parse
  FdFind.Pattern.compile
  FdFind.Meta.prepare
  FdFind.Ignore.validate
  (fun cfg rt => {
    start := FdFind.Ignore.prepare cfg rt
    enter := FdFind.Ignore.enterDir cfg
    skip := FdFind.Ignore.skipped (fun p s cs => FdFind.Pattern.globTest p s cs) cfg
  })
  FdFind.Output.output
  FdFind.Ui.style

def app := FdFind.Engine.run parts

end FdFind.Main
