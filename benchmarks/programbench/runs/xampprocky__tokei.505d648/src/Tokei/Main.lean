import Tokei.Types
import Tokei.Platform
import Tokei.Scan
import Tokei.Driver
import Tokei.Cli
import Tokei.Detect
import Tokei.Ignore
import Tokei.Logging
import Tokei.Lex
import Tokei.Embed
import Tokei.Json
import Tokei.Table
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
namespace Tokei.Main

def backend : Tokei.Driver.Backend Tokei.Ignore.Rule := {
  walk := {
    compile := Tokei.Ignore.compile
    excludes := Tokei.Ignore.compileExcludes
    ignored := Tokei.Ignore.ignored
    mark := Tokei.Ignore.mark
    describeSet := fun patterns mode => Tokei.Logging.globset patterns mode
    explain? := Tokei.Ignore.explain?
    detect := Tokei.Detect.language
    trace := Tokei.Logging.traceWithDocStrings
    count := Tokei.Embed.countDecoded Tokei.Lex.countDecoded }
  parse := Tokei.Cli.parse
  checkImport := fun s => (Tokei.Json.load s).isSome
  json := Tokei.Json.render
  jsonLine := Tokei.Json.streamLine
  table := Tokei.Table.render
  simpleHeader := Tokei.Table.simpleHeader
  simpleLine := Tokei.Table.simpleLine }

def app := Tokei.Driver.run backend

end Tokei.Main
