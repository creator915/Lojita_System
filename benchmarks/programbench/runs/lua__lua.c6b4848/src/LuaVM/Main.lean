import LuaVM.Types
import LuaVM.Cli
import LuaVM.Driver
import LuaVM.ModuleLib
import LuaVM.ChunkLift
import LuaVM.Parser
import LuaVM.Eval
import LuaVM.BaseLib
import LuaVM.Gc
import LuaVM.StringLib
import LuaVM.MathTable
import LuaVM.FileLib
import LuaVM.ProcLib
import LuaVM.ProcHost
namespace LuaVM.Main
open LuaVM.Types

def natives (invoke : Invoke) (name : String) (args : List Val) : M (List Val) := do
  if name == "require" || name == "load" || name == "dofile" || name == "loadfile" || name.startsWith "package." then
    LuaVM.ModuleLib.run LuaVM.Parser.parse invoke name args
  else if name == "os.exit" && (args[1]?.getD Val.nil).truth then
    LuaVM.Gc.shutdown invoke
    LuaVM.FileLib.run invoke name args
  else if name.startsWith "(chunk." then LuaVM.ChunkLift.helper name args
  else if name.startsWith "math." || name.startsWith "table." then LuaVM.MathTable.run invoke name args
  else if ["os.execute","io.popen","file.close","io.close","file.__close","file.__gc","file.seek"].contains name then LuaVM.ProcLib.run invoke name args
  else if name.startsWith "io." || name.startsWith "file." || name.startsWith "os." then LuaVM.FileLib.run invoke name args
  else if name.startsWith "string." || name.startsWith "utf8." then LuaVM.StringLib.run invoke name args
  else LuaVM.BaseLib.run invoke name args

def language : LuaVM.Cli.Language where
  parse := LuaVM.Parser.parse
  eval := LuaVM.Eval.run natives
  invoke := LuaVM.Eval.invoke natives
  finalize := LuaVM.Gc.shutdown (LuaVM.Eval.invoke natives)

def app := LuaVM.Driver.app language LuaVM.ProcHost.app

end LuaVM.Main
