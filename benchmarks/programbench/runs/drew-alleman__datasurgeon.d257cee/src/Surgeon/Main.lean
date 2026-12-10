import Surgeon.Driver
import Surgeon.Extract
import Surgeon.Tokens
import Surgeon.Cli
import Surgeon.Plugins
namespace Surgeon.Main

def services : Surgeon.Driver.Services Surgeon.Plugins.State where
  startup := Surgeon.Plugins.startup
  rules := Surgeon.Plugins.rules
  parse := Surgeon.Cli.parseWith
  manage := Surgeon.Plugins.manage
  prepare := Surgeon.Extract.prepare
  mask := Surgeon.Tokens.maskSecret

def app := Surgeon.Driver.appWith services

end Surgeon.Main
