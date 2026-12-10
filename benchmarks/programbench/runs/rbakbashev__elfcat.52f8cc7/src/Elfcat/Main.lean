import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import Elfcat.Parser
import Elfcat.Driver
import Elfcat.Dump
import Elfcat.Page
import Elfcat.Tables
import Elfcat.Contents
namespace Elfcat.Main
open LojitaCtx.Posix

def format : Driver.Format where
  parseFile := Parser.parse
  startPage := fun path f => Page.opening path f (Tables.render f) (Contents.render f)
  hexRows := Dump.chunk
  finishPage := Page.closing

def app : PosixMachine CoreCaps Driver.State UInt32 := Driver.run format

end Elfcat.Main
