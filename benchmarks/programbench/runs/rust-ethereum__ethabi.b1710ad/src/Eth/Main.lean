import Eth.Types
import Eth.Request
import Eth.Parse
import Eth.Codec
import Eth.Hash
import Eth.Contract
import Eth.Cli
import Eth.Driver
import Eth.Runtime
namespace Eth.Main

def library : Eth.Driver.Library where
  parseTy := Eth.Parse.parseTy
  tyName := Eth.Parse.tyName
  parseVal := Eth.Parse.parseVal
  encode := Eth.Codec.encode
  decode := Eth.Codec.decode
  showVal := Eth.Codec.showVal
  hashString := Eth.Hash.hashString
  parseFile := Eth.Contract.parseBytes Eth.Parse.parseTy

def app := Eth.Runtime.machine Eth.Cli.parse library

end Eth.Main
