import Elfcat.Types
import Elfcat.Command
import Elfcat.Page
import Elfcat.Summary
import Elfcat.Dump
import Elfcat.Tables
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.Types
namespace Elfcat.Main
open Elfcat.Types LojitaCtx.Posix

def render (path base : String) (e : Elf) : String :=
  Elfcat.Page.beginPage base ++ Elfcat.Summary.summary path e ++ Elfcat.Dump.dump e ++
    Elfcat.Tables.tables e ++ Elfcat.Page.endPage e

def app : PosixMachine CoreCaps Elfcat.Command.State UInt32 := Elfcat.Command.run render

end Elfcat.Main
