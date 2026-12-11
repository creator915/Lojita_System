import LuaVM.Types
import LuaVM.MathTableArgs
import LuaVM.MathTableNumbers
import LuaVM.MathTableSequence
import LuaVM.MathTableSort
namespace LuaVM.MathTable

open LuaVM.Types LuaVM.MathTableArgs

def run (invoke : Invoke) (name : String) (args : List Val) : M (List Val) :=
  let c : Call := ⟨name, args⟩
  match name with
  | "table.create" => LuaVM.MathTableSequence.create c
  | "table.pack" => LuaVM.MathTableSequence.pack args
  | "table.unpack" => LuaVM.MathTableSequence.unpack c invoke
  | "table.concat" => LuaVM.MathTableSequence.concat c invoke
  | "table.insert" => LuaVM.MathTableSequence.insert c invoke
  | "table.remove" => LuaVM.MathTableSequence.remove c invoke
  | "table.move" => LuaVM.MathTableSequence.move c invoke
  | "table.sort" => LuaVM.MathTableSort.run c invoke
  | _ => LuaVM.MathTableNumbers.run invoke c

end LuaVM.MathTable
